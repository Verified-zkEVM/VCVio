// Self-test of `scripts/ci-report-comment.js`: run `node --test scripts/test-ci-report-comment.js`.

'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const test = require('node:test');

const {
  LIMIT, MARKER, MAX_FILE_BYTES, commentBody, readReportFile, upsertComment, verifiedPullRequest,
} = require('./ci-report-comment.js');

const SUMMARY = 'https://github.com/o/r/actions/runs/1';
const declarations = rows =>
  `## Declarations\n\n**${rows}** added, **0** removed.\n\n${'| `def x` | `X.lean` |\n'.repeat(rows)}`;

test('a short report is the comment after the marker', () => {
  const report = `${declarations(2)}\n## Build Timing Report\n\nfast\n`;
  assert.equal(commentBody(report, '## Build Timing Report\n\nfast\n', SUMMARY),
    `${MARKER}\n\n${report}`);
});

test('a long report keeps the declaration counts and the timing report', () => {
  const timing = '## Build Timing Report\n\nfast\n';
  const body = commentBody(`${declarations(5000)}\n${timing}`, timing, SUMMARY);
  assert.ok(body.length <= LIMIT);
  assert.ok(body.startsWith(`${MARKER}\n\n## Declarations\n\n**5000** added, **0** removed.\n\n`));
  assert.ok(body.includes(`The [job summary](${SUMMARY}) has the declaration lists.`));
  assert.ok(body.endsWith(timing));
});

test('a long timing report becomes a link to the job summary', () => {
  const timing = `## Build Timing Report\n\n${'x'.repeat(LIMIT)}\n`;
  const body = commentBody(`${declarations(1)}\n${timing}`, timing, SUMMARY);
  assert.ok(body.length <= LIMIT);
  assert.ok(body.endsWith(`The [job summary](${SUMMARY}) has the full timing report.\n`));
});

function fakeGitHub({ comments = [], pr = null } = {}) {
  const calls = [];
  return {
    calls,
    paginate: async (_method, params) => { calls.push(['list', params.issue_number]); return comments; },
    rest: {
      issues: {
        listComments: () => {},
        updateComment: async ({ comment_id }) => { calls.push(['update', comment_id]); },
        createComment: async ({ issue_number }) => { calls.push(['create', issue_number]); },
      },
      pulls: {
        get: async ({ pull_number }) => {
          if (pr === null) throw new Error('Not Found');
          return { data: { number: pull_number, ...pr } };
        },
      },
    },
  };
}

test('the bot comment with the marker is edited in place', async () => {
  const github = fakeGitHub({ comments: [
    { id: 1, user: { type: 'User' }, body: `quoting ${MARKER}` },
    { id: 2, user: { type: 'Bot' }, body: `${MARKER}\n\nold` },
  ] });
  const action = await upsertComment(github, { owner: 'o', repo: 'r', issue_number: 7, body: 'new' });
  assert.equal(action, 'updated');
  assert.deepEqual(github.calls, [['list', 7], ['update', 2]]);
});

test('a person quoting the marker does not stop the bot comment', async () => {
  const github = fakeGitHub({ comments: [{ id: 1, user: { type: 'User' }, body: MARKER }] });
  const action = await upsertComment(github, { owner: 'o', repo: 'r', issue_number: 7, body: 'new' });
  assert.equal(action, 'created');
  assert.deepEqual(github.calls, [['list', 7], ['create', 7]]);
});

const run = { owner: 'o', repo: 'r', headSha: 'abc', headRepo: 'fork/r' };
const openPr = { state: 'open', head: { sha: 'abc', repo: { full_name: 'fork/r' } } };

test('the pull request counts when its head is the commit the run built', async () => {
  assert.deepEqual(await verifiedPullRequest(fakeGitHub({ pr: openPr }), { ...run, number: '12' }),
    { number: 12 });
});

test('a pull request number that the run did not build is skipped', async () => {
  const cases = [
    [{ pr: openPr }, '12abc'],
    [{ pr: openPr }, '0'],
    [{ pr: null }, '12'],
    [{ pr: { ...openPr, state: 'closed' } }, '12'],
    [{ pr: { ...openPr, head: { sha: 'def', repo: { full_name: 'fork/r' } } } }, '12'],
    [{ pr: { ...openPr, head: { sha: 'abc', repo: { full_name: 'other/r' } } } }, '12'],
    [{ pr: { ...openPr, head: { sha: 'abc', repo: null } } }, '12'],
  ];
  for (const [state, number] of cases) {
    const result = await verifiedPullRequest(fakeGitHub(state), { ...run, number });
    assert.ok(result.skip, `expected a skip for ${JSON.stringify([state, number])}`);
  }
});

test('only a regular file of bounded size is read from the report', t => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'ci-report-'));
  t.after(() => fs.rmSync(dir, { recursive: true, force: true }));
  fs.writeFileSync(path.join(dir, 'report.md'), 'text');
  assert.equal(readReportFile(dir, 'report.md'), 'text');
  fs.symlinkSync(path.join(dir, 'report.md'), path.join(dir, 'link.md'));
  assert.throws(() => readReportFile(dir, 'link.md'), /not a regular file/);
  fs.writeFileSync(path.join(dir, 'large.md'), Buffer.alloc(MAX_FILE_BYTES + 1));
  assert.throws(() => readReportFile(dir, 'large.md'), /larger than/);
});
