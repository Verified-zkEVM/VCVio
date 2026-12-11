// The CI report comment on a pull request: the declarations a change adds and removes, then the
// build timing, in one bot comment that each run edits in place.
//
// Two workflows post it. The `Build Project` job in `build.yml` posts it for pull requests from
// this repository. A pull request from a fork runs that job with a read-only token, so the job
// uploads the report as the `ci-report` artifact instead, and `ci-report-comment.yml`, which runs
// from `main` once the build workflow finishes, posts it. That artifact was written by the pull
// request's own code, so `readReportFile` and `verifiedPullRequest` treat it as untrusted text.
//
// `scripts/test-ci-report-comment.js` is the self-test.

'use strict';

const fs = require('fs');
const path = require('path');

const MARKER = '<!-- vcvio-build-timing-report -->';
// GitHub rejects a comment longer than 65,536 characters.
const LIMIT = 60000;
// The largest artifact file read; the job summary caps a step's summary at 1 MiB.
const MAX_FILE_BYTES = 1024 * 1024;

/**
 * The comment body: the marker, then the report. A report over the limit keeps the declaration
 * counts and, if it fits, the timing report, and links the job summary for the rest.
 */
function commentBody(report, timing, summaryUrl) {
  const full = `${MARKER}\n\n${report}`;
  if (full.length <= LIMIT) {
    return full;
  }
  const summary = `[job summary](${summaryUrl})`;
  const [heading, counts] = report.split('\n\n', 2);
  const declarations = heading === '## Declarations'
    ? `${heading}\n\n${counts}\n\nThe ${summary} has the declaration lists.\n\n`
    : '';
  const start = `${MARKER}\n\n${declarations}`;
  return start + (start.length + timing.length <= LIMIT
    ? timing
    : `## Build Timing Report\n\nThe ${summary} has the full timing report.\n`);
}

/** Edits the bot comment that carries the marker, or creates it. Returns what it did. */
async function upsertComment(github, { owner, repo, issue_number, body }) {
  const comments = await github.paginate(
    github.rest.issues.listComments,
    { owner, repo, issue_number, per_page: 100 },
  );
  const existing = comments.find(comment =>
    comment.user?.type === 'Bot' && comment.body?.includes(MARKER));
  if (existing) {
    await github.rest.issues.updateComment({ owner, repo, comment_id: existing.id, body });
    return 'updated';
  }
  await github.rest.issues.createComment({ owner, repo, issue_number, body });
  return 'created';
}

/**
 * The text of one file of a downloaded report. Only a regular file directly in `dir` counts: an
 * artifact can carry a symbolic link, and following one could put a runner file in the comment.
 */
function readReportFile(dir, name) {
  const file = path.join(dir, name);
  const stat = fs.lstatSync(file);
  if (!stat.isFile()) {
    throw new Error(`${name} in the report is not a regular file`);
  }
  if (stat.size > MAX_FILE_BYTES) {
    throw new Error(`${name} in the report is larger than ${MAX_FILE_BYTES} bytes`);
  }
  return fs.readFileSync(file, 'utf8');
}

/**
 * The pull request a fork run's report belongs to: `{ number }`, or `{ skip }` with the reason.
 * The number comes from the artifact, so it counts only for an open pull request whose head is
 * still the commit and repository that the run built. A newer push skips an older run's report.
 */
async function verifiedPullRequest(github, { owner, repo, number, headSha, headRepo }) {
  if (!/^[1-9][0-9]{0,9}$/.test(number)) {
    return { skip: 'The report names no pull request.' };
  }
  let pr;
  try {
    ({ data: pr } = await github.rest.pulls.get({ owner, repo, pull_number: Number(number) }));
  } catch (error) {
    return { skip: `Pull request #${number} could not be read: ${error.message}` };
  }
  if (pr.state !== 'open') {
    return { skip: `Pull request #${number} is ${pr.state}.` };
  }
  if (pr.head?.repo?.full_name !== headRepo) {
    return { skip: `Pull request #${number} comes from ${pr.head?.repo?.full_name}, not ${headRepo}.` };
  }
  if (pr.head.sha !== headSha) {
    return { skip: `Pull request #${number} is at ${pr.head.sha}, not ${headSha}.` };
  }
  return { number: pr.number };
}

module.exports = {
  LIMIT,
  MARKER,
  MAX_FILE_BYTES,
  commentBody,
  readReportFile,
  upsertComment,
  verifiedPullRequest,
};
