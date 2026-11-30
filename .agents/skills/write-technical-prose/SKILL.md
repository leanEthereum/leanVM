---
name: write-technical-prose
description: Write or revise prose in leanVM to the repository's writing guide, WRITING.md. Use for documentation, AGENTS.md and skills, Rust doc comments and comments, Lean docstrings and comments, the LaTeX specifications in doc/, commit messages, pull request and issue text, and review comments. Also use when asked to tighten, clarify, proofread or edit leanVM text, or to check text against WRITING.md.
---

# Write technical prose

The rules are [`WRITING.md`](../../../WRITING.md). This skill is the order in which to apply them. A prose task covers the text the person asked about. It does not authorize a change to code, a change to unrelated text, or posting anything.

**Done means:**

- every claim in the text has a source you read: the code, a check you ran, or a document you cite
- the text has the tense and mood of its type, and no rule of `WRITING.md` is broken where a clearer form exists
- each changed passage keeps the meaning, conditions and scope of the original
- the checker's suggestions are read, and each was either applied or left with a reason
- every changed link, identifier and path resolves

## 1. Read the source first

Before you state what code does, read the code. Before you state what a check shows, run it or quote someone who did. Before you cite a section, a label or a theorem, open it. If the text and the source disagree, report the disagreement instead of choosing one.

## 2. Classify the text

Decide its type (`WRITING.md`, "Text types"):

- **Reference** (`AGENTS.md`, doc comments, docstrings, READMEs, the specifications): present tense, what something is or does, no history.
- **Procedure** (skills, build and release steps): imperative steps, numbered when their order matters.
- **Change** (commit messages, pull request descriptions, issues, review comments): what changed, why, and what shows it.

## 3. Put the reader's need first

State the result, the rule or the action in the first sentence of a paragraph, then the details. Give a paragraph one topic. Introduce a list with a sentence that ends with a colon.

## 4. Apply the rules

Read the passage once for each group, in this order, because a later group depends on an earlier one:

1. **Claims** (`C1` to `C9`): Is each claim as strong as its evidence, and no stronger? Does each security claim give its model and bound? Is there history in reference text, or a measurement in code?
2. **Words** (`W1` to `W8`): Is each term the one in `WRITING.md`, "Terms"? Is each identifier in backticks? Is each abbreviation spelled out the first time?
3. **Verbs and sentences** (`V1` to `V4`, `S1` to `S5`): Is the actor named? Does each sentence have one topic? Does a condition come before its instruction?
4. **Punctuation and format** (`P1` to `P5`): No em-dashes or en-dashes, no semicolon where two sentences work, no hard wrap.
5. **Code comments** (`D1` to `D5`, then `R1` and `R2` for Rust, `F1` to `F4` for Lean), **change text** (`G1` to `G5`) and **mathematics** (`M1` to `M4`), where they apply.

## 5. Run the checker

Run it on the files of a branch, or on a draft description. `--base` takes the branch that the pull request targets: `origin/main`, or the parent branch of a stacked branch.

```sh
python3 -I scripts/check-writing.py --base "${TARGET:-origin/main}"
python3 -I scripts/check-writing.py path/to/file.md
python3 -I scripts/check-writing.py --stdin description < "${TMPDIR:-/tmp}/description.md"
```

The checker covers Markdown and Lean comments. It suggests `W1`, `W6`, `W7`, `S1`, `S5` and `C3`. Read each suggestion in context. Do not change clear, correct text only to silence a suggestion. Check Rust comments and LaTeX by reading, because the checker does not read them.

## 6. Compare the passages

Read the old and the new passage side by side. Check that the new one keeps every condition, quantifier, bound and exception of the old one, and that it is clearer for a stated reason. If you cannot say why the new text is clearer, keep the old text.

## 7. Leave correct text alone

Edit only what has a clarity or accuracy problem. A repository habit is not by itself a reason to keep unclear text. A rule of `WRITING.md` is not by itself a reason to rewrite clear text.
