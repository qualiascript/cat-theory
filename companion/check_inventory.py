"""Check inventory links, chapter prerequisites, evidence and index counts."""
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
MATHLIB = HERE / ".lake/packages/mathlib"
UPSTREAM = "https://github.com/leanprover-community/mathlib4/blob/v4.19.0/"
LEAN = {"Checked", "Refuted", "Stronger"}
OTHER = ("Open", "Repair", "Context")


def check(condition, message):
    if not condition:
        raise ValueError(message)


def check_links(page, text):
    for url in re.findall(r'\]\(([^)]+)\)', text):
        if url.startswith(UPSTREAM) and MATHLIB.is_dir():
            target = MATHLIB / url[len(UPSTREAM):]
        elif url.startswith("https://"):
            continue
        else:
            target = page.parent / url.split("#")[0]
        check(target.is_file(), f"{page.name} has a broken link to {url}")


def check_row(page, row, chapter, source, lines, seen):
    claim, location, status, statement, notes = map(str.strip, row.split("|")[1:-1])
    check(re.fullmatch(rf"{re.escape(chapter)}\.\d{{2,}}", claim) and claim not in seen,
          f"Invalid or duplicate ID {claim}")
    seen.add(claim)
    check(statement and notes and (status in LEAN or status in OTHER), claim)
    match = re.fullmatch(r'\[(\d+)–(\d+)\]\(\.\./\.\./' + re.escape(str(source)) +
                         r'#L\1-L\2\)', location)
    check(match, f"{claim} invalid source link {location}")
    start, end = map(int, match.groups())
    check(1 <= start <= end <= len(lines) and any(s.strip() for s in lines[start-1:end]),
          f"{claim} invalid range {start}–{end}")
    proofs = re.findall(r'\[`([^`]+)`\]\(([^)]+\.lean)#L(\d+)\)', notes)
    check(bool(proofs) == (status in LEAN), f"{claim} check evidence for {status}")
    for name, path, number in proofs:
        code = (page.parent / path).read_text().splitlines()
        pattern = r"^(?:noncomputable )?(?:theorem|lemma|abbrev|def|structure|class|instance) "
        check(1 <= int(number) <= len(code) and
              re.match(pattern + re.escape(name) + r"(?:\s|$)", code[int(number)-1]),
              f"{claim} cannot find {name} at {path}:{number}")
    return status


def counts(stats):
    return [stats.total(), sum(stats[s] for s in LEAN), *(stats[s] for s in OTHER)]


def main():
    index = (HERE / "README.md").read_text()
    for doc in HERE.glob("*.md"):
        check_links(doc, doc.read_text())
    sources = sorted((HERE.parent / "sections").glob("*/*.md"))
    pages = set((HERE / "claims").glob("*.md"))
    check(len(sources) == len(pages) == 24, "Expected 24 chapters and inventories")
    graph, seen, total = {}, set(), Counter()
    for source in sources:
        part = "I" * int(source.parent.name[0])
        number = int(source.name[:2])
        chapter = f"{part}.{number}"
        page = HERE / "claims" / f"{part}{number:02}.md"
        pages.remove(page)
        text = page.read_text()
        check_links(page, text)
        title = text.splitlines()[0].removeprefix("# ")
        check(title.startswith(chapter + " · "), f"Wrong chapter in {page}")
        graph[page.name] = re.findall(r'\]\((I{1,2}\d{2}\.md)\)', text)
        lines = source.read_text().splitlines()
        rows = [r for r in text.splitlines() if r.startswith("| ") and not r.startswith("| ID |")]
        stats = Counter(check_row(page, r, chapter, source.relative_to(HERE.parent), lines, seen)
                        for r in rows)
        entry = f"| [{title}](claims/{page.name}) | " + " | ".join(map(str, counts(stats))) + " |"
        check(stats and index.splitlines().count(entry) == 1, f"Expected index row {entry}")
        total.update(stats)
    list(TopologicalSorter(graph).static_order())
    footer = "| **Total** | " + " | ".join(f"**{n}**" for n in counts(total)) + " |"
    check(footer in index, f"Expected total row {footer}")
    print(f"{len(graph)} chapters, {total.total()} entries, {counts(total)[1]} with Lean evidence")


if __name__ == "__main__":
    main()
