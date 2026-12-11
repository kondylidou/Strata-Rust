#!/usr/bin/env python3
"""Render `<out>/results.json` as an HTML report, `<out>/report/index.html`.

The index has one table per Verus test binary, one row per test (split into
one sub-row per module); each test links to a page showing its .rs sources,
and each result links to a page with the actual and expected results and the
Core program StrataRustFrontEnd produced. These pages are `<section>`s of
index.html (by default), and CSS `:target` shows whichever one the URL fragment
names (the index when it names none). The raw logs stay in `<out>/` and are linked.

By default the report is that one file, with the Core programs, CSS and
JavaScript embedded. With --multi-file, every page is a file of its own
(`src/<binary>/<test>.html`, `res/<binary>/<test>/<module>.html`,
`core/<binary>/<test>/<module>.html`), index.html holds just the result
tables, and the CSS and JavaScript are `report.css` and `report.js`. No mode
uses inline `style=` attributes, and --multi-file has no inline `<script>` or
`<style>`, as a strict Content Security Policy requires.
"""

import argparse
import html
import os
import posixpath
import shutil
import urllib.parse
from collections import Counter
from pathlib import Path

from common import DEFAULT_OUT, read_json, span_str

STATUS = {
    "green": ("#2e9d4c", "match", "StrataRustFrontEnd matches Verus"),
    "yellow": ("#e0c020", "incomplete", "StrataRustFrontEnd does not verify everything that Verus verifies"),
    "blue": ("#3a6fd0", "expected divergence", "StrataRustFrontEnd verifies obligations Verus fails, each one a "
                                               "listed expected divergence (e.g. a loop_isolation(true) loop); "
                                               "otherwise it matches Verus"),
    "red": ("#d03030", "UNSOUND", "StrataRustFrontEnd verifies some obligation that Verus does not verify"),
    "orange": ("#f08a24", "timeout", "StrataRustFrontEnd timed out"),
    "gray": ("#a0a0a0", "ingest error", "ingestion error from StrataRustFrontEnd"),
    "brown": ("#8b5a2b", "harness error", "miscellaneous test harness error, e.g. an SST log without an AIR log, "
                                            "or the AIR binary failed"),
    "darkgray": ("#555555", "irrelevant", "irrelevant test: Verus produced no SST log"),
}
ORDER = ["green", "blue", "yellow", "red", "orange", "gray", "brown", "darkgray"]

# source-line highlights: Verus failure, StrataRustFrontEnd failure, both
EXPFAIL_BG, ACTFAIL_BG, BOTHFAIL_BG = "#ffe3e3", "#fff3c4", "#ffd0a8"

CSS = """
body { font-family: -apple-system, "Segoe UI", Helvetica, Arial, sans-serif; margin: 2em; color: #222; }
h1, h2, h3 { font-weight: 600; }
a { color: #0550ae; text-decoration: none; }
a:hover { text-decoration: underline; }
table.results { border-collapse: collapse; margin-bottom: 2em; min-width: 60em; }
table.results td, table.results th { border: 1px solid #ccc; padding: 3px 8px; vertical-align: top; }
table.results th.binary { background: #eef1f5; font-size: 1.15em; text-align: center; padding: 6px; }
td.test { font-family: ui-monospace, Menlo, Consolas, monospace; }
td.module { font-family: ui-monospace, Menlo, Consolas, monospace; color: #555; }
td.expl { font-size: 0.85em; color: #444; max-width: 50em; }
.badge { display: inline-block; min-width: 7em; text-align: center; color: white; border-radius: 3px;
         padding: 1px 6px; font-size: 0.85em; font-weight: 600; }
.badge a { color: white; }
.legend td { padding: 2px 8px; }
.summary { margin-bottom: 1.5em; }
pre.code { font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.85em; background: #f7f7f7;
           border: 1px solid #ddd; padding: 0.5em 0; overflow-x: auto; line-height: 1.35; }
pre.code span.l { display: block; padding-right: 1em; }
/* line numbers: a CSS counter for whole files, explicit spans for excerpts (which start mid-file) */
pre.code { counter-reset: line; }
pre.code span.l::before, pre.code span.ln { display: inline-block; width: 4em; margin-right: 1em; padding-right: 0.5em;
                   text-align: right; color: #999; border-right: 1px solid #ddd; user-select: none; }
pre.code:not(.excerpt) span.l::before { counter-increment: line; content: counter(line); }
pre.code.excerpt span.l::before { content: none; display: none; }
pre.code span.l.expfail, .hl-exp { background: EXPFAIL_BG; }
pre.code span.l.actfail, .hl-act { background: ACTFAIL_BG; }
pre.code span.l.expfail.actfail, .hl-both { background: BOTHFAIL_BG; }
pre.plain { font-family: ui-monospace, Menlo, Consolas, monospace; font-size: 0.85em; background: #f7f7f7;
            border: 1px solid #ddd; padding: 0.5em; overflow-x: auto; white-space: pre-wrap; }
table.outcomes { border-collapse: collapse; font-size: 0.9em; }
table.outcomes td, table.outcomes th { border: 1px solid #ccc; padding: 2px 8px; text-align: left; }
.mono { font-family: ui-monospace, Menlo, Consolas, monospace; }
details { margin: 0.5em 0; }
/* one page at a time: the section the URL fragment targets, else the index */
section.page { display: none; }
section.page:target, section#index { display: block; }
body:has(section.page:target) section#index:not(:target) { display: none; }
pre.excerpt { margin: 0.3em 0; }
STATUS_COLORS
""".replace("EXPFAIL_BG", EXPFAIL_BG).replace("ACTFAIL_BG", ACTFAIL_BG).replace("BOTHFAIL_BG", BOTHFAIL_BG).replace(
    "STATUS_COLORS", "\n".join(f".st-{s} {{ background: {color}; }}" for s, (color, _, _) in STATUS.items()))


# Shows only the rows whose status is checked in the legend. A test's name
# cell spans its module rows, so it moves to the first visible row; tests and
# binaries with nothing visible are hidden entirely.
FILTER_JS = """
function applyFilter() {
  const shown = new Set([...document.querySelectorAll("input.show-status:checked")].map(c => c.value));
  for (const table of document.querySelectorAll("table.results")) {
    let anyVisible = false;
    for (const tbody of table.tBodies) {
      const rows = [...tbody.rows];
      const visible = rows.filter(r => shown.has(r.dataset.status));
      rows.forEach(r => r.style.display = shown.has(r.dataset.status) ? "" : "none");
      tbody.style.display = visible.length ? "" : "none";
      if (visible.length) {
        anyVisible = true;
        const testCell = tbody.querySelector("td.test");
        testCell.rowSpan = visible.length;
        if (testCell.parentElement !== visible[0]) visible[0].insertBefore(testCell, visible[0].firstChild);
      }
    }
    table.style.display = anyVisible ? "" : "none";
  }
}
document.querySelectorAll("input.show-status").forEach(c => c.addEventListener("change", applyFilter));
applyFilter();
"""


def esc(s):
    return html.escape(str(s), quote=True)


def badge(status, href=None):
    color, label, _ = STATUS[status]
    inner = f'<a href="{esc(href)}">{label}</a>' if href else label
    return f'<span class="badge st-{status}">{inner}</span>'


def code_line(n, line, cls=(), numbered=False):
    number = f'<span class="ln">{n}</span>' if numbered else ""
    return f'<span class="{" ".join(("l",) + tuple(cls))}">{number}{esc(line) or " "}</span>'


def code_block(text, first_line=1, classes=None, extra_class=None):
    """Code with line numbers starting at first_line; classes maps line number -> CSS classes."""
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    classes = classes or {}
    # excerpts carry their numbers explicitly; whole files are numbered by the CSS counter
    numbered = extra_class == "excerpt"
    out = [code_line(n, line, classes.get(n, ()), numbered) for n, line in enumerate(lines, first_line)]
    cls = "code" + (f" {extra_class}" if extra_class else "")
    return f'<pre class="{cls}">' + "".join(out) + "</pre>"


def read_text(path):
    try:
        return Path(path).read_text(errors="replace")
    except OSError as e:
        return f"(could not read {path}: {e})"


def span_lines(span, file_name):
    if span is None or span["file"] != file_name:
        return set()
    return set(range(span["start"][0], span["end"][0] + 1))


def sources_html(out_dir, entry):
    return "".join(f"<h3 class=mono>{esc(os.path.basename(src))}</h3>" + code_block(read_text(out_dir / src))
                   for src in entry["sources"])


def excerpts_html(out_dir, entry, expected_spans, actual_spans, context=2):
    """The source lines of each failure, with a little context, highlighted by who reports it."""
    parts = []
    for src in entry["sources"]:
        name = os.path.basename(src)
        classes = {}
        for spans, cls in [(expected_spans, "expfail"), (actual_spans, "actfail")]:
            for sp in spans:
                for n in span_lines(sp, name):
                    classes.setdefault(n, []).append(cls)
        if not classes:
            continue
        lines = read_text(out_dir / src).split("\n")
        # merge overlapping context windows
        windows = []
        for n in sorted(classes):
            lo, hi = max(1, n - context), min(len(lines), n + context)
            if windows and lo <= windows[-1][1] + 1:
                windows[-1][1] = max(windows[-1][1], hi)
            else:
                windows.append([lo, hi])
        parts.append(f"<h3 class=mono>{esc(name)}</h3>")
        for lo, hi in windows:
            parts.append(code_block("\n".join(lines[lo - 1:hi]), lo, classes, extra_class="excerpt"))
    return "".join(parts)


def src_id(r):
    return f"src/{r['test_binary']}/{r['test_name']}"


def res_id(r, module_name):
    return f"res/{r['test_binary']}/{r['test_name']}/{module_name}"


def core_id(r, module_name):
    return f"core/{r['test_binary']}/{r['test_name']}/{module_name}"


def bin_id(binary):
    return f"bin/{binary}"


class Report:
    """Where each page goes, and how pages link to each other.

    Pages are named by ids like `src/<binary>/<test>`. In the single-file
    report every page is a `<section id="...">` of index.html and links are
    fragments; with --multi-file, page `<id>` is the file `<id>.html`, links
    are relative paths, and only the index tables (with their `bin/<binary>`
    anchors) stay in index.html."""

    def __init__(self, out_dir, report_dir, multi_file):
        self.out_dir = out_dir
        self.report_dir = report_dir
        self.multi_file = multi_file
        self.sections = []  # single-file pages, in order

    def file_of(self, page_id):
        """The file (relative to the report directory) that holds page_id, and the anchor in it."""
        if not self.multi_file or page_id == "index":
            return "index.html", (None if page_id == "index" else page_id)
        if page_id.startswith("bin/"):
            return "index.html", page_id
        return page_id + ".html", None

    def href(self, from_id, to_id):
        """Link from page from_id to page to_id."""
        to_file, anchor = self.file_of(to_id)
        from_file, _ = self.file_of(from_id)
        frag = "#" + urllib.parse.quote(anchor) if anchor else ""
        if to_file == from_file:
            return frag or "#index"
        return urllib.parse.quote(posixpath.relpath(to_file, posixpath.dirname(from_file))) + frag

    def out_href(self, from_id, path):
        """Link from page from_id to a file in <out>/ (the report directory's parent)."""
        from_file, _ = self.file_of(from_id)
        return urllib.parse.quote(posixpath.relpath("../" + path, posixpath.dirname(from_file)))

    def emit(self, page_id, title, body, back_id, back_label):
        """Add a page: a section of index.html, or a file of its own."""
        back = f'<p><a href="{esc(self.href(page_id, back_id))}">&larr; {esc(back_label)}</a></p>'
        content = f"{back}<h1 class=mono>{esc(title)}</h1>{body}"
        if not self.multi_file:
            self.sections.append(f'<section class="page" id="{esc(page_id)}">{content}</section>\n')
            return
        rel, _ = self.file_of(page_id)
        css = posixpath.relpath("report.css", posixpath.dirname(rel))
        path = self.report_dir / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text('<!DOCTYPE html>\n<html><head><meta charset="utf-8">'
                        f'<title>{esc(title)}</title><link rel="stylesheet" href="{esc(urllib.parse.quote(css))}">'
                        f"</head><body>{content}</body></html>\n")


def source_page(rep, entry):
    out_dir = rep.out_dir
    body = ""
    if entry["options"]:
        body += f"<p>Verus test options: <span class=mono>{esc(' '.join(entry['options']))}</span></p>"
    if entry["verus_exit_code"] is not None:
        body += f"<p>Verus exit code: {entry['verus_exit_code']}</p>"
    if entry["skipped"]:
        body += f"<p>{badge(entry['skip_status'])} {esc(entry['skipped'])}</p>"
    if entry["notes"]:
        body += "<ul>" + "".join(f"<li>{esc(n)}</li>" for n in entry["notes"]) + "</ul>"
    if entry["verus_result"]:
        verus = read_json(out_dir / entry["verus_result"])
        if verus.get("stderr", "").strip():
            body += ("<details><summary>Verus output (stderr)</summary>"
                     f'<pre class="plain">{esc(verus["stderr"])}</pre></details>')
    body += sources_html(out_dir, entry)
    rep.emit(src_id(entry), f"{entry['test_binary']} :: {entry['test_name']}", body,
             bin_id(entry["test_binary"]), "all results")


def module_page(rep, entry, mres):
    out_dir = rep.out_dir
    me = res_id(entry, mres["name"])
    title = f"{entry['test_binary']} :: {entry['test_name']} :: {mres['name']}"
    src_link = esc(rep.href(me, src_id(entry)))
    body = f"<p>{badge(mres['status'])} {esc(mres['explanation'] or '')}</p>"
    body += f'<p><a href="{src_link}">test source</a>'
    module = next(m for m in entry["modules"] if m["name"] == mres["name"])
    for label, key in [("SST log", "vir"), ("AIR log", "air"), ("expected (JSON)", "expected")]:
        body += f' &middot; <a href="{esc(rep.out_href(me, module[key]))}">{label}</a>'
    for s in module.get("air_spinoffs", []):
        body += f' &middot; <a href="{esc(rep.out_href(me, s))}">AIR spinoff {esc(os.path.basename(s))}</a>'
    if mres.get("stdout"):
        body += f' &middot; <a href="{esc(rep.out_href(me, mres["stdout"]))}">StrataRustFrontEnd stdout</a>'
    body += "</p>"
    if mres.get("excused"):
        body += ("<h2>Expected divergences</h2><p>Verus failures StrataRustFrontEnd is expected to prove "
                 "(<span class=mono>expected_divergences.py</span>); the result above ignores them.</p>"
                 '<table class="outcomes"><tr><th>span</th><th>reason</th></tr>'
                 + "".join(f"<tr><td class=mono>{esc(span_str(e['span']))}</td><td>{esc(e['reason'])}</td></tr>"
                           for e in mres["excused"]) + "</table>")

    expected = read_json(out_dir / module["expected"])
    exp_spans = []
    body += "<h2>Expected (Verus)</h2>"
    if expected.get("error"):
        body += f'<pre class="plain">{esc(expected["error"])}</pre>'
    elif expected["verified"]:
        body += "<p>All obligations verified.</p>"
    else:
        body += '<table class="outcomes"><tr><th>function</th><th>query</th><th>failure</th><th>span</th></tr>'
        for f in expected["failures"]:
            exp_spans.append(f["span"])
            body += (f"<tr><td class=mono>{esc(f['function'])}</td><td>{esc(f['kind'])}</td>"
                     f"<td>{esc(f['note'])}</td><td class=mono>{esc(span_str(f['span']))}</td></tr>")
        for t in expected["timeouts"]:
            body += (f"<tr><td class=mono>{esc(t['function'])}</td><td>{esc(t['kind'])}</td>"
                     f"<td>rlimit exceeded</td><td></td></tr>")
        body += "</table>"

    act_spans = []
    body += "<h2>Actual (StrataRustFrontEnd)</h2>"
    if mres.get("exit_code", "n/a") != "n/a":
        body += f"<p>Exit code: {esc(mres['exit_code'])}</p>"
    if mres.get("outcomes"):
        body += '<table class="outcomes"><tr><th>outcome</th><th>obligation</th><th>span</th><th></th></tr>'
        for o in mres["outcomes"]:
            if o["outcome"] != "proved":
                act_spans.append(o["span"])
            body += (f"<tr><td>{esc(o['outcome'])}</td><td class=mono>{esc(o['label'])}</td>"
                     f"<td class=mono>{esc(span_str(o['span']))}</td><td>{esc(o['message'] or '')}</td></tr>")
        body += "</table>"
    if mres.get("stdout"):
        out = read_text(out_dir / mres["stdout"])
        err = read_text(out_dir / mres["stderr"])
        body += f'<details><summary>stdout</summary><pre class="plain">{esc(out)}</pre></details>'
        if err.strip():
            body += f'<details open><summary>stderr</summary><pre class="plain">{esc(err)}</pre></details>'
    excerpts = excerpts_html(out_dir, entry, exp_spans, act_spans)
    if excerpts:
        body += ("<h2>Failures in the source</h2><p>Lines with Verus failures are "
                 '<span class="hl-exp">red</span>, with StrataRustFrontEnd failures '
                 '<span class="hl-act">yellow</span>, with both '
                 '<span class="hl-both">orange</span>; '
                 f'see the <a href="{src_link}">test source</a> for the whole file.</p>')
        body += excerpts
    if mres.get("core"):
        body += "<h2>Core program (<span class=mono>--emit-core</span>)</h2>"
        core = code_block(read_text(out_dir / mres["core"]))
        if rep.multi_file:
            cid = core_id(entry, mres["name"])
            rep.emit(cid, f"Core program: {title}", core, me, "result")
            body += f'<p><a href="{esc(rep.href(me, cid))}">Core program</a></p>'
        else:
            body += core
    rep.emit(me, title, body, bin_id(entry["test_binary"]), "all results")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="database directory (default: %(default)s)")
    ap.add_argument("--multi-file", action="store_true",
                    help="write every source, result, and Core page as a file of its own and the CSS and "
                         "JavaScript as separate files, instead of one index.html (no inline <script> or <style>)")
    args = ap.parse_args()
    out_dir = args.out.resolve()
    report_dir = out_dir / "report"
    # start from an empty directory, so files of the other mode don't linger
    if report_dir.exists():
        shutil.rmtree(report_dir)
    report_dir.mkdir(parents=True)
    rep = Report(out_dir, report_dir, args.multi_file)
    manifest = {(e["test_binary"], e["test_name"]): e for e in read_json(out_dir / "manifest.json")}
    results = read_json(out_dir / "results.json")

    by_binary = {}
    for r in results:
        by_binary.setdefault(r["test_binary"], []).append(r)
    counts = Counter()
    tables = []
    for binary in sorted(by_binary):
        rows = []
        bcounts = Counter()
        for r in sorted(by_binary[binary], key=lambda r: r["test_name"]):
            entry = manifest[(r["test_binary"], r["test_name"])]
            source_page(rep, entry)
            src_href = rep.href("index", src_id(r))
            test_cell = f'<a href="{esc(src_href)}">{esc(r["test_name"])}</a>'
            if not r["modules"]:
                status = r.get("status") or "darkgray"
                bcounts[status] += 1
                rows.append(f'<tbody><tr data-status="{status}"><td class="test">{test_cell}</td><td class="module"></td>'
                            f'<td>{badge(status, src_href)}</td><td class="expl">{esc(r["skipped"] or "")}</td></tr></tbody>')
                continue
            n = len(r["modules"])
            test_rows = []
            for i, m in enumerate(r["modules"]):
                bcounts[m["status"]] += 1
                href = None
                # a result page needs a run; skipped modules have none
                if "outcomes" in m:
                    module_page(rep, entry, m)
                    href = rep.href("index", res_id(r, m["name"]))
                first = f'<td class="test" rowspan="{n}">{test_cell}</td>' if i == 0 else ""
                test_rows.append(f'<tr data-status="{m["status"]}">{first}<td class="module">{esc(m["name"])}</td>'
                                 f'<td>{badge(m["status"], href)}</td><td class="expl">{esc(m["explanation"] or "")}</td></tr>')
            rows.append("<tbody>" + "".join(test_rows) + "</tbody>")
        counts.update(bcounts)
        summary = " ".join(f'{badge(s)}&nbsp;{bcounts[s]}' for s in ORDER if bcounts[s])
        tables.append(f'<table class="results"><thead><tr><th class="binary" colspan="4" id="{esc(bin_id(binary))}">'
                      f'{esc(binary)}<br><small>{summary}</small></th></tr>'
                      '<tr><th>test</th><th>module</th><th>result</th><th>details</th></tr></thead>'
                      + "".join(rows) + "</table>")

    total = sum(counts.values())
    body = '<section class="page" id="index"><h1>StrataRustFrontEnd vs. Verus</h1>'
    body += '<table class="legend">' + "".join(
        f'<tr><td><input type="checkbox" class="show-status" value="{s}"'
        f'{"" if s == "darkgray" else " checked"}></td>'
        f"<td>{badge(s)}</td><td>{esc(STATUS[s][2])}</td><td>{counts[s]}</td>"
        f"<td>{100 * counts[s] / total if total else 0:.1f}%</td></tr>" for s in ORDER) + "</table>"
    body += f'<p class="summary">{len(results)} tests, {total} results. Test binaries: ' + ", ".join(
        f'<a href="{esc(rep.href("index", bin_id(b)))}">{esc(b)}</a>' for b in sorted(by_binary)) + "</p>"
    body += "".join(tables) + "</section>\n"
    if args.multi_file:
        (report_dir / "report.css").write_text(CSS)
        (report_dir / "report.js").write_text(FILTER_JS)
        head_assets = '<link rel="stylesheet" href="report.css">'
        tail_assets = '<script src="report.js"></script>'
    else:
        head_assets = f"<style>{CSS}</style>"
        tail_assets = f"<script>{FILTER_JS}</script>"
    with open(report_dir / "index.html", "w") as f:
        f.write('<!DOCTYPE html>\n<html><head><meta charset="utf-8"><title>StrataRustFrontEnd vs. Verus</title>'
                f"{head_assets}</head><body>\n")
        f.write(body)
        f.writelines(rep.sections)
        f.write(tail_assets + "</body></html>\n")
    size = sum(p.stat().st_size for p in report_dir.rglob("*") if p.is_file())
    print(f"wrote {report_dir / 'index.html'} ({size / 1e6:.0f} MB in total)")


if __name__ == "__main__":
    main()
