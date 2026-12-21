"""Check the independent statements, proof coverage, manuscript index and local links."""

import json
import re
from pathlib import Path

from line_figure import FIGURE, render

PALOMAR = Path("Palomar")
PAPER = Path("docs/paper")


def same(label, actual, expected):
    if actual != expected:
        raise SystemExit(f"{label}\nFound {actual}\nExpected {expected}")


def check_proofs():
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    definitions = Path("Hausdorff/Defs.lean").read_text()
    if not challenge.startswith(definitions):
        raise SystemExit(
            "The Challenge must start with the contents of Hausdorff/Defs.lean"
        )

    def signatures(text):
        return re.findall(r"^theorem (\w+)(.*?) :=", text, re.DOTALL | re.MULTILINE)

    targets = signatures(challenge)
    same("Theorem statements", signatures(solution), targets)
    names = [f"HD.Results.{name}" for name, _ in targets]
    if not names or len(names) != len(set(names)):
        raise SystemExit("Expected distinct comparison targets")
    cfg = json.loads((PALOMAR / "comparator.json").read_text())
    same("Comparator targets", cfg["theorem_names"], names)
    same("Challenge module", cfg["challenge_module"], "Palomar.Challenge")
    same("Solution module", cfg["solution_module"], "Palomar.Solution")
    metadata = (PALOMAR / "formalization.yaml").read_text()
    aligned = re.findall(
        r"^ +lean: (\S+)\n +module: (\S+)\n +status: (\S+)$", metadata, re.MULTILINE
    )
    same(
        "Metadata alignment",
        aligned,
        [(n, "Palomar.Solution", "proved") for n in names],
    )
    readme = Path("README.md").read_text()
    for name, _ in targets:
        if f"`{name}`" not in readme:
            raise SystemExit(f"Missing README result {name}")

    audit = Path("scripts/Audit.lean").read_text()
    modules = [
        Path("Hausdorff.lean"),
        *Path("Hausdorff").rglob("*.lean"),
        PALOMAR / "Solution.lean",
    ]
    expected = {".".join(p.with_suffix("").parts) for p in modules}
    same(
        "Proof imports",
        set(re.findall(r"^import all (.+)$", audit, re.MULTILINE)),
        expected,
    )
    for file in [*modules, Path("scripts/Audit.lean")]:
        if re.search(
            r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", file.read_text()
        ):
            raise SystemExit(f"Check prohibited proof features in {file}")


def check_index():
    kinds = {"thm": "Theorem", "lem": "Lemma", "prop": "Proposition"}
    section = index = 0
    rows = []

    def lines(path):
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if match := re.match(r"\\input\{([^}]+)\}", line):
                yield from lines(PAPER / (match[1] + ".tex"))
            else:
                yield path, number, line

    for path, number, line in lines(PAPER / "main.tex"):
        if line.startswith(r"\section{"):
            section += 1
            index = 0
        if match := re.match(r"\\begin\{(thm|lem|prop)\}", line):
            index += 1
            rows.append(
                f"[{kinds[match[1]]} {section}.{index}](paper/{path.name}#L{number})"
            )
    body = Path("docs/results.md").read_text()
    same(
        "Manuscript index",
        re.findall(
            r"^\| (\[(?:Theorem|Lemma|Proposition) [^\]]+\]\([^)]+\)) \|",
            body,
            re.MULTILINE,
        ),
        rows,
    )
    indexed = set(re.findall(r"`(\w+)`", body))
    for module in Path("Hausdorff").rglob("*.lean"):
        declarations = re.findall(
            r"^(?:@\[.*?\] )?(?:theorem|lemma) (\w+)",
            module.read_text(),
            re.MULTILINE,
        )
        missing = sorted(set(declarations) - indexed)
        if missing:
            raise SystemExit(f"Missing results from {module}: {', '.join(missing)}")


def check_links():
    files = [
        Path("README.md"),
        Path("experiments/README.md"),
        *Path("docs").rglob("*.md"),
    ]
    for path in files:
        content = path.read_text()
        for href in re.findall(r"\]\(([^)]+)\)", content):
            if "://" in href:
                continue
            target, _, anchor = href.partition("#")
            dest = path.parent / target if target else path
            if not dest.exists():
                raise SystemExit(f"Broken link in {path}: {href}")
            if anchor and dest.suffix == ".md":
                headings = re.findall(r"^#+ (.+)$", dest.read_text(), re.MULTILINE)
                if not any(h.lower().replace(" ", "-") == anchor for h in headings):
                    raise SystemExit(f"Missing heading in {path}: {href}")


if __name__ == "__main__":
    check_proofs()
    check_index()
    check_links()
    if FIGURE.read_text() != render():
        raise SystemExit("Run python3 scripts/line_figure.py to regenerate the example")
    print(
        "Proof targets, manuscript index, local links and figure agree with the sources."
    )
