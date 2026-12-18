"""Offline helper for research contributions. Never forks, pushes or opens a PR."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ISSUES = {"Q1A": 1, "Q1B": 2, "Q2A": 3, "Q2B": 4, "Q3": 5}
TEMPLATE = ROOT / "contributions/TEMPLATE.md"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def prompt(task, language):
    text = (ROOT / "prompts" / f"{task}.md").read_text(encoding="utf8")
    blocks = re.findall(r"^\x60{3}text\n(.*?)\n\x60{3}$", text, flags=re.M | re.S)
    require(len(blocks) == 2, "Expected Chinese and English copy blocks")
    result = blocks[0 if language == "zh" else 1]
    require(f"Refs #{ISSUES[task]}" in result and task in result, "Check task / issue pair")
    return result


def result_path(task, slug):
    require(re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)+", slug) and len(slug) <= 75,
            "Use a short lowercase slug such as lin-orbit-three")
    path = ROOT / "contributions" / task / slug / "RESULT.md"
    require(path.resolve() == path, "Use an ordinary directory without links")
    return path


def start(task, slug):
    path = result_path(task, slug)
    base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    text = TEMPLATE.read_text(encoding="utf8").replace("{{ID}}", task)
    text = text.replace("{{ISSUE}}", str(ISSUES[task])).replace("{{BASE}}", base)
    path.parent.mkdir(parents=True, exist_ok=False)
    with path.open("x", encoding="utf8", newline="\n") as f:
        f.write(text)
    print(path.relative_to(ROOT).as_posix())


def check(task, slug):
    path = result_path(task, slug)
    text = path.read_text(encoding="utf-8-sig")
    require("<replace:" not in text, "Finish all template fields")
    require(text.startswith(f"# {task} · ") and text.splitlines()[0].split("·", 1)[1].strip(),
            "Keep the task ID and supply a title")
    for expected in (f"Task: {task}", f"Issue: Refs #{ISSUES[task]}"):
        require(text.splitlines().count(expected) == 1, f"Expected {expected}")
    require(re.search(r"^Base: [0-9a-f]{40}$", text, flags=re.M), "Record the initial base SHA")
    require(re.search(r"^Status: (candidate|partial|counterexample|obstruction)$", text, flags=re.M),
            "Select one status from the template")
    headings = re.findall(r"^## (.+)$", TEMPLATE.read_text(encoding="utf8"), flags=re.M)
    parts = re.split(r"^## (.+)$", text, flags=re.M)
    require(parts[1::2] == headings, "Keep the template headings in order")
    for heading, body in zip(headings, parts[2::2]):
        require(body.strip(), f"Empty section: {heading}")
    print(f"{path.relative_to(ROOT).as_posix()} — structure only. Mathematical review pending.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="command", required=True)
    for op in ("prompt", "start", "check"):
        parser = commands.add_parser(op)
        parser.add_argument("task", choices=ISSUES)
        if op == "prompt":
            parser.add_argument("--lang", choices=["zh", "en"], default="zh")
        else:
            parser.add_argument("slug")
    args = cli.parse_args()
    if args.command == "prompt":
        print(prompt(args.task, args.lang))
    elif args.command == "start":
        start(args.task, args.slug)
    else:
        check(args.task, args.slug)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
