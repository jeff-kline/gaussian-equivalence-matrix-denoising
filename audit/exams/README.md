# Examinations and checks

Process-separated AI reviews of the proofs and claims. They are not independent expert peer review; no independent human expert has examined the proofs.

| Report | What it checked | Outcome |
|---|---|---|
| [module-exam.md](module-exam.md) | The source proof modules (graph rules, polynomial calculus, continuous comparison, Gaussian reference) against He et al.'s Conjecture 1, attack first. The module files themselves are not in this repository; the paper contains them | All sections used by the paper VERIFIED; an unused uncapped polynomial argument checked in outline only and omitted from the paper; six expository fixes, now in the paper |
| [manuscript-exam.md](manuscript-exam.md) (called exam-main.md in the fix log) | The assembled paper at an earlier commit: every new or reworded passage, fidelity of transcribed proofs to the modules, end to end | Nothing false; three gaps (a wording overreach in Section 4 and two in the comparison table) and expository items, fixed (see fix log). Later edits (the table's new column and NLS row, the rewritten What-is-new paragraph) were checked by a final cold claims check |
| [claims-check.md](claims-check.md) | Claims across the abstract, README introduction, paper introduction, main results and related work, and each cell of Table 1 against its source | Fifteen findings, fixed; of two abstract items, the missing positive second moment was added and the omission of $v(0)=0$ and positive variances was left to the theorem statement |
| [fix-log.md](fix-log.md) | Disposition of every finding from the two checks above | Applied or modified as recorded |

The two examinations state the model, its reasoning effort and what context they saw; both were run from a session that had seen earlier assessments of the work, and both disclose this.
