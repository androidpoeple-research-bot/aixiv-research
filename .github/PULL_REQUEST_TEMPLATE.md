<!-- PR Title: use English Conventional Commits, e.g. feat(paper): add exact proof for ... -->

<details>
<summary>简体中文</summary>

<!-- 用简体中文简述改了什么、为什么改、涉及哪些论文/许可证或自动化流水线，方便维护者快速审阅 -->

</details>

## Summary

<!-- Describe what changed, why it matters, and any verification or publishing pipeline impact in English. -->

## Verification

<!-- Check `[x]` only for checks you actually ran; leave unrun items as `[ ]`. -->

- [ ] Pure-kernel Lean 4 & axiom audit passed (`lean` + `python3 scripts/audit_lean_imports_and_axioms.py`)
- [ ] Paper preflight / license consistency audit passed
- [ ] Unit tests passed (`python3 -m unittest discover -s scripts -p "test_*.py"`)
