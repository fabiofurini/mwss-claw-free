#!/usr/bin/env python3
"""Check (and with --fix, repair) the links to Lean declarations in the documentation
(Markdown links, and <a data-lean="..."> links of the website).

A link has the form [`Name`](lean/MwssClawFree/File.lean#L123), optionally followed by
" (File.lean:123)". The script finds the line where `Name` is declared in that file and
reports every link whose line number is wrong or whose declaration cannot be found.
Usage: python3 scripts/check-links.py [--fix] FILE...
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
    r"(?:theorem|lemma|def|structure|abbrev|inductive|class|instance)\s+([A-Za-z0-9_.'?!₀-₉]+)")
NS_OPEN = re.compile(r"^namespace\s+(\S+)")
NS_END = re.compile(r"^end\s+(\S+)")
LINK = re.compile(r"\[`([^`]+)`\]\((lean/[^)#]+\.lean)#L(\d+)\)( \(([^():]+\.lean):(\d+)\))?")
HTML = re.compile(r'<a data-lean="(lean/[^"#]+\.lean)#L(\d+)"><code>([^<]+)</code></a>')


def index(path):
    """Map each fully qualified (relative to MwssClawFree) declaration name to its line."""
    names = {}
    stack = []
    for i, line in enumerate((ROOT / path).read_text().splitlines(), 1):
        m = NS_OPEN.match(line)
        if m:
            stack.append(m.group(1))
            continue
        m = NS_END.match(line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
            continue
        m = DECL.match(line)
        if m:
            full = ".".join(stack + [m.group(1)])
            for k in range(len(full.split("."))):
                names.setdefault(".".join(full.split(".")[k:]), []).append(i)
            if line.lstrip().startswith("structure"):
                # fields are reachable as Name.field; not indexed
                pass
    return names


def main():
    fix = "--fix" in sys.argv
    files = [a for a in sys.argv[1:] if a != "--fix"]
    cache, bad = {}, 0
    for f in files:
        text = (ROOT / f).read_text()

        def repl(m):
            nonlocal bad
            name, path, line = m.group(1), m.group(2), int(m.group(3))
            if path not in cache:
                cache[path] = index(path) if (ROOT / path).exists() else None
            idx = cache[path]
            key = name.removeprefix("MwssClawFree.")
            hits = None if idx is None else idx.get(key)
            if not hits:
                bad += 1
                print(f"{f}: NOT FOUND {name} in {path}")
                return m.group(0)
            if len(set(hits)) > 1:
                bad += 1
                print(f"{f}: AMBIGUOUS {name} in {path}: {sorted(set(hits))}")
                return m.group(0)
            new = hits[0]
            if new != line or (m.group(6) and int(m.group(6)) != new):
                if not fix:
                    bad += 1
                    print(f"{f}: {name} {path}#L{line} -> L{new}")
            tail = f" ({m.group(5)}:{new})" if m.group(4) else ""
            return f"[`{name}`]({path}#L{new}){tail}"

        def hrepl(m):
            path, line, name = m.group(1), m.group(2), m.group(3)
            fake = re.match(LINK, f"[`{name}`]({path}#L{line})")
            new = repl(fake)
            nl = re.search(r"#L(\d+)", new).group(1)
            return f'<a data-lean="{path}#L{nl}"><code>{name}</code></a>'

        out = LINK.sub(repl, text)
        out = HTML.sub(hrepl, out)
        if fix and out != text:
            (ROOT / f).write_text(out)
    print("bad links:", bad)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
