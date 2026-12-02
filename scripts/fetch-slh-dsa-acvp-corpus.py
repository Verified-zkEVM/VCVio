#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Download the six pinned NIST ACVP-Server files that `check-slh-dsa-byte-vectors.py` reads.

Pass the directory to write as the only argument; it then serves as the checker's corpus argument.
The revision, file paths and SHA-256 digests are the checker's own. Each file is downloaded from
that revision and written at its path below `gen-val/json-files/`. A file whose digest differs
from the pinned digest is an error and is not written. A file already present with the pinned
digest is not downloaded again.
"""

import hashlib
import http.client
import importlib.util
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.request

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("byte_vectors",
                                              HERE / "check-slh-dsa-byte-vectors.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

RAW_PREFIX = checker.REPOSITORY.replace("https://github.com/", "https://raw.githubusercontent.com/")
ATTEMPTS = 3


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def download(url: str) -> bytes:
    """The body at `url`, with up to `ATTEMPTS` tries on a network error, an HTTP protocol error,
    an HTTP server error (status 500 or above), a request timeout (408) or a rate limit (429). Any
    other HTTP error status, such as 404, fails at once."""
    for attempt in range(1, ATTEMPTS + 1):
        try:
            with urllib.request.urlopen(url, timeout=120) as response:
                return response.read()
        except urllib.error.HTTPError as error:
            if error.code < 500 and error.code not in (408, 429):
                raise SystemExit(f"FAIL: {url}: {error}") from None
            failure = error
        except (http.client.HTTPException, OSError) as error:
            failure = error
        if attempt == ATTEMPTS:
            raise SystemExit(f"FAIL: {url}: {failure}")
        print(f"{url}: {failure}; retrying", file=sys.stderr)
        time.sleep(5 * attempt)
    raise AssertionError("unreachable")


def fetch(corpus_dir: Path) -> None:
    for relative, expected in checker.SOURCES.items():
        target = corpus_dir / relative.removeprefix(checker.SOURCE_PREFIX)
        if target.is_file() and digest(target.read_bytes()) == expected:
            print(f"{relative}: present, digest matches")
            continue
        raw = download(f"{RAW_PREFIX}/{checker.COMMIT}/{relative}")
        if digest(raw) != expected:
            raise SystemExit(f"FAIL: {relative}: SHA-256 {digest(raw)}, pinned {expected}")
        target.parent.mkdir(parents=True, exist_ok=True)
        partial = target.with_name(target.name + ".partial")
        partial.write_bytes(raw)
        os.replace(partial, target)
        print(f"{relative}: {len(raw)} bytes, digest matches")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: fetch-slh-dsa-acvp-corpus.py CORPUS_JSON_DIRECTORY")
    fetch(Path(sys.argv[1]))
