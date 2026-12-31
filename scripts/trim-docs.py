#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Replace dependency pages of the API reference with redirects to their published copies.

doc-gen4 writes a page for every module that the documented libraries import, so most of VCVio's
site is Mathlib, Lean core and their dependencies, which leanprover-community already publishes
at mathlib4_docs. This script replaces such a page with a small page that redirects to the
published copy, keeping the URL fragment, when the published site has the module and documents
every declaration of the local page on that same page. A page whose declarations differ there,
for example because VCVio pins older versions, stays as doc-gen4 wrote it. Every page path still
exists afterwards, so links, search results and the navigation bar need no rewriting.

If the published index cannot be read, the site is left unchanged and the script warns; the
workflow's size check then decides whether the site can be published.

Usage: trim-docs.py SITE [--published-index FILE_OR_URL] [--published-root URL] [--dry-run]
"""

from collections import defaultdict
from pathlib import Path
import argparse
import html
import json
import sys
import time
import urllib.request

PUBLISHED_ROOT = "https://leanprover-community.github.io/mathlib4_docs/"
INDEX_PATH = Path("declarations") / "declaration-data.bmp"
# Top-level module roots that mathlib4_docs documents. Other roots (VCVio's own libraries and the
# pinned PolyFun, CSLib and QuantumFoundations) are never redirected.
REDIRECTED_ROOTS = frozenset({
    "Aesop", "Batteries", "ImportGraph", "Init", "Lake", "Lean", "LeanSearchClient", "Mathlib",
    "Plausible", "ProofWidgets", "Qq", "Std",
})

REDIRECT_PAGE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>{title}</title>
<link rel="canonical" href="{url_attr}">
<script>location.replace({url_js} + location.hash);</script>
<meta http-equiv="refresh" content="0; url={url_attr}">
</head>
<body><p><a href="{url_attr}">{title}</a></p></body>
</html>
"""


def load_index(source, attempts=3):
    """Read a doc-gen4 declaration index from a file path or an HTTP(S) URL."""
    source = str(source)
    if not source.startswith(("https://", "http://")):
        with open(source, encoding="utf-8") as handle:
            return json.load(handle)
    for attempt in range(1, attempts + 1):
        try:
            with urllib.request.urlopen(source, timeout=300) as response:
                return json.load(response)
        except (OSError, ValueError):
            if attempt == attempts:
                raise
            time.sleep(10 * attempt)
    raise AssertionError("unreachable")


def page_of(doc_link):
    """The site-relative page of a doc-gen4 `docLink` such as `./Mathlib/A.html#x`."""
    return doc_link.split("#", 1)[0].removeprefix("./")


def module_page(module):
    return module.replace(".", "/") + ".html"


def plan(local, published):
    """Split the local pages under the redirected roots into those to redirect and those to keep."""
    published_modules = set(published.get("modules", {}))
    published_page = {
        name: page_of(entry["docLink"]) for name, entry in published.get("declarations", {}).items()
    }
    names_by_page = defaultdict(list)
    for name, entry in local.get("declarations", {}).items():
        names_by_page[page_of(entry["docLink"])].append(name)
    redirect, keep = [], []
    for module in sorted(local.get("modules", {})):
        if module.split(".", 1)[0] not in REDIRECTED_ROOTS:
            continue
        page = module_page(module)
        names = names_by_page.get(page, ())
        if module in published_modules and all(published_page.get(n) == page for n in names):
            redirect.append((module, page))
        else:
            keep.append((module, page))
    return redirect, keep


def redirect_page(module, page, published_root):
    url = published_root + page
    return REDIRECT_PAGE.format(
        title=html.escape(module), url_attr=html.escape(url, quote=True), url_js=json.dumps(url)
    )


def site_size(site):
    return sum(path.stat().st_size for path in site.rglob("*") if path.is_file())


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("site", type=Path, help="the doc-gen4 output directory")
    parser.add_argument("--published-index",
                        default=PUBLISHED_ROOT + INDEX_PATH.as_posix(),
                        help="the published declaration index (file or URL)")
    parser.add_argument("--published-root", default=PUBLISHED_ROOT,
                        help="the URL that published pages are relative to")
    parser.add_argument("--dry-run", action="store_true", help="report without writing")
    args = parser.parse_args(argv)

    local = load_index(args.site / INDEX_PATH)
    try:
        published = load_index(args.published_index)
    except (OSError, ValueError) as error:
        print(f"::warning::Could not read {args.published_index} ({error}); "
              "dependency pages are left as generated.")
        return 0

    redirect, keep = plan(local, published)
    before = site_size(args.site)
    written = 0
    for module, page in redirect:
        path = args.site / page
        if not path.is_file():
            continue
        if not args.dry_run:
            path.write_text(redirect_page(module, page, args.published_root), encoding="utf-8")
        written += 1
    after = site_size(args.site)
    action = "Would redirect" if args.dry_run else "Redirected"
    print(f"{action} {written} dependency pages to {args.published_root}; kept {len(keep)} whose "
          "declarations differ there.")
    print(f"Site size: {before} bytes before, {after} bytes after.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
