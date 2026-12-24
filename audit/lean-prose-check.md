# Cold check of the sentences that describe the Lean formalization

Rounds in order. Round 1 checked draft v1 against the Lean source at d280da9; round 2 checked draft v2 against c04ea5a. Draft v3 applied the round 2 findings. Round 3 checked the integrated README, paper, `CORRECTIONS.md` and `lean/README.md` on `main`.

## Round 1: Lean-prose check R1: v1.1.0 draft against the Lean source

- Draft checked: `reviews/gaussian-equivalence-release-work/v1.1.0-lean-prose-draft.md`, SHA-256 `4dd544840b99445b50b383ab28552c48e29cf2112a854669e25d323891b64874` (44 lines).
- Lean source: `gaussian-equivalence-matrix-denoising-lean/lean/`, branch `lean`, HEAD `d280da9` (local checkout). I read every audited declaration and its definitions in full: Letters, Restricted, Recovery, Decomposition (statements), Overlap, Classify, Entrywise, PosteriorMean, SpectralPositivity, Correction, PCAAlgebra, Criterion. Of the Aux files I read the statement lists only.
- Paper: `gaussian-equivalence-matrix-denoising_release/paper/main.tex`: Theorems 1, 2, 4, Corollary 3, Sections 3.1–3.4, 6.3–6.5 and 7.1–7.3, and a scan of Section 5.
- Reviewer: Claude Opus 5.5 (`claude-opus-5-5`), reasoning effort 15 (inherited). Context seen: the coordinator's task prompt, the user's short approvals to the coordinator ("go", "approved", and similar), the global CLAUDE.md and the auto-memory index, which includes entries on this release. This is **not** a blind or fresh review.
- I ran no Lean, no Python and made no installs.

## CI verification (done)

`gh run view 51515507289`: conclusion `success`, branch `lean`, headSha `d280da98…`. The build log reads "Build completed successfully … 0 sorry, 0 other" and "last Built line: Built GaussEq". There are 24 `depends on axioms` lines (23 theorems plus `setup_check`), each exactly `[propext, Classical.choice, Quot.sound]`. The CI also greps for `sorry|admit|native_decide|^axiom`. My own local grep for `sorry`, `admit`, `native_decide`, `^axiom`, `implemented_by`, `extern`, `unsafe` and `opaque` over all 19 `.lean` files finds nothing.

`GaussEq.lean` imports all 17 `GaussEq/*.lean` modules: the two Aux files come in through Classify and Entrywise. `GaussEqAudit.lean` is elaborated by `lake env lean`. So "compiles every Lean file in it" holds for all 19 files, and "every formal proof uses only the standard axioms" (paper, section D) holds by inference from the source grep.

## Task 1: map from declarations to results

"Covers" means that the declaration proves a step of that result's own proof in the paper.

| # | Declaration | Result / paper step | Supports cell? | Scope vs paper |
|---|---|---|---|---|
| 1 | `IsLetter.structure` | Thm 4, §3.4 "Graph structure": edges on simple paths; a letter has no internal separator | yes | broader (no types or colors) |
| 2 | `IsWord.structure` | Thm 4, same: edges on simple paths for words | yes | broader |
| 3 | `separating_iff_join` | Thm 4: the internal separators of a word are exactly the joins | yes | broader |
| 4 | `risk_lt_variance` | Thm 1, §6.4: $M<t$ (also used in Cor 3(a), §7.2) | yes | any real inner product space |
| 5 | `corrected_output` | Thm 1, §6.4: zero noise overlap and error $tM/(t-M)$ (also used in Cor 3(a)) | yes | same |
| 6 | `one_sub_dL` | Cor 3: check of He et al.'s hypotheses (text after Cor 3) | yes | exact |
| 7 | `dL_mem_Ioo` | Cor 3: $0<d_L<1$, a hypothesis of He et al.'s Thm 1, used in the proof of (b) | yes | exact, under $0<\beta\le1$, $0<\gamma<1$ |
| 8 | `D_eq_one_iff` | §7.3 **remark** that $D\ne1$ removes exactly the curve $\gamma_{\rm loc}$; not a step of the proof of Cor 3 | weakly ("hypothesis algebra") | broader (iff, $\gamma<1$ only) |
| 9, 10 | `IsLetterR.toIsLetter`, `IsWordR.toIsWord` | infrastructure: restricted ⊂ unrestricted | n/a | — |
| 11 | `first_letter_recovered` | Thm 4: cutting at the first join recovers the first letter | yes | words of ≥2 letters (the one-letter case is vacuous) |
| 12 | `Overlap.exists_survivor` | Thm 4(ii): "at least one shared vertex does not disappear" | yes | broader ($P$ arbitrary; no types) |
| 13 | `Overlap.unique_survivor` | Thm 4(ii): exactly one survivor ⇒ concatenation or cancellation | yes | broader (the restrictions are only used via `toIsLetter`) |
| 14, 15 | `…concatenation_unique_survivor`, `…cancellation_unique_survivor` | Thm 4(ii): converse, both patterns are leading | yes | — |
| 16 | `decomposition_unique` | Thm 4: a word determines its letters, in order | yes, but **uncolored** isomorphism | colors absent |
| 17 | `OverlapE.creation_or_removal` | Thm 4(i): creation/removal classification | **narrower: excludes the empty scalar graph** | otherwise broader (no parity, no single-edge limit on $Q$) |
| 18 | `OverlapE.removal_disappears` | Thm 4(i): in removal every internal vertex disappears | yes | any $A$ |
| 19 | `posteriorMean_regular` | Thm 1, §6.4: $F$ continuous, at most linear growth | yes (for the Bayes-formula ratio; identification with $\mathbb E[s\mid y]$ disclosed as not formalized) | broader (first moment, not variance) |
| 20 | `commutator_bound` | Thm 1, §6.5: displayed inequality | yes | general $K\ge\lVert T\rVert_{\rm op}$ |
| 21 | `commutator_second_moment` | Thm 1, §6.5: "conditional mean of its square given $B$" | yes for the computation; $B$ is **fixed**, so the conditioning is not formalized | broader in $Z$ (second moments only) |
| 22 | `sequential_recovery_iff` | Cor 3(b) proof: the criterion paragraph | yes | all $U_{n,t}$ on one $\Omega$: harmless, since only marginals enter |
| 23 | `iso_split_compatible` | Thm 4: "an automorphism of a word acts separately on each letter" (one split; the per-letter statement needs iteration) | yes | uncolored, with explicit restriction maps |

**Do the omitted vertex types (and colors) make Lean broader or narrower?** Broader. Every hypothesis is class membership (`IsLetter`, `IsLetterR`, …) or an arbitrary partial injection `σ`. Dropping types enlarges both the graph classes and the set of overlaps: a type-respecting overlap is still a partial injection. Every theorem is universally quantified, so it specializes to the paper's objects.

The conclusions assert graph isomorphisms that need not preserve types. For connected bipartite graphs, an isomorphism that sends a terminal to a vertex of the same type preserves types automatically, so nothing is lost. The one real gap is colors in `decomposition_unique`: its letter isomorphisms are not color-preserving (see S2). `iso_split_compatible` gives explicit restrictions, so a color-preserving isomorphism restricts to color-preserving pieces.

**Does pairing every eligible edge make the overlap encoding narrower?** No, for the classification direction.

- Fix a term of the paper's expansion, that is, a choice of which equal-colored shared edges become constants. A vertex that disappears in that term has every incident edge, on both sides, erased. So every such edge is eligible, and the vertex satisfies Lean's `Disappears`. Hence Lean's survivors ⊆ the term's survivors.
- Rule (ii): if the term has exactly one survivor, Lean's set of survivors is nonempty (`exists_survivor`) and contained in a singleton. So it has exactly one element, and `unique_survivor` applies.
- Rule (i): "every shared internal vertex disappears in the term" implies Lean's hypothesis `h`.
- The converses (`*_unique_survivor`, `removal_disappears`) are proved for the all-paired term, which is the term whose coefficient the paper computes ("the constant-edge coefficients are one").

So the encoding is sound for what the cells claim. The draft's phrase "which is the term that decides survival" is imprecise (S4).

**Theorem 2 = `no`: correct.** The paper says "Sections 3 and 5 prove Theorem 2". Section 5 only *cites* rules (ii) and (iii) and Theorem 4(iii), and no Lean declaration proves a step of Section 5 or of §3.3. The formalized §3.4 steps are steps of Theorem 4's proof and belong in Theorem 4's row under the one-row-per-result rule. Theorem 1's row is likewise populated only by its own §6.4–6.5 steps, not by inheritance from Theorem 2, so the rows are consistent.

**Theorem 1 cell: correct attribution.** §6.4 is titled "Correction algebra and the proof of Theorem 1". It contains the correction algebra and the posterior-mean regularity. §6.5 ends "This completes the proof of Theorem 1", and Theorem 1 asserts that "the variances remain positive at every fixed step". All three listed items are steps of Theorem 1's proof.

## Task 3: non-vacuity

Every hypothesis set below has an instance.

- `risk_lt_variance` / `corrected_output`: $E=\mathbb R^2$, $x=(1,0)$, $z=(0,1)$, $P=t=1$, $M=\tfrac12$, $F=(\tfrac12,\tfrac12)$. Then $\lVert F\rVert^2=\langle F,x\rangle=\tfrac12$ and $\langle F,x+z\rangle=1$. The corrected output is $0$ and the error is $1=tM/(t-M)$.
- `dL_mem_Ioo`: $\beta=\gamma=\tfrac12$.
- `D_eq_one_iff`: $\beta=1$, $\rho=\tfrac14$, $\gamma=\tfrac12$ makes both sides true ($d_L=\tfrac34$, $\gamma_{\rm loc}=\tfrac12$).
- `posteriorMean_regular`: the Dirac measure at 0, with $h=1$.
- `commutator_bound`: $B=F=T=0$, $K=0$. Nontrivially, $F=T$ with $K=\lVert T\rVert_{\rm op}$.
- `commutator_second_moment`: i.i.d. Rademacher or Gaussian entries scaled to variance $v$ (a product measure).
- `sequential_recovery_iff`: $U\equiv0$, $u\equiv0$.
- `Overlap.exists_survivor`: $B=P=$ `K2` with only the join shared.
- `unique_survivor` (∃! hypothesis): the same concatenation (the join survives because its other edge is unpaired).
- `cancellation_unique_survivor`: $B=L=$ `K2`, $\varphi$ the swap, constant colorings, $\sigma=$ `firstEmb ∘ φ`.
- `creation_or_removal`: $A=$ `seriesList K2 [K2,K2]` ($n=3$) and $F=$ `K2` with internal vertices unshared (creation). For removal, take $F=A$ (`IsFactorR.word`, $n=3$ odd) and the identity.
- `removal_disappears`: the removal instance just given.
- Graph-structure theorems: the hypotheses are class membership plus an isomorphism; `K2`, its series compositions and identity isomorphisms instantiate them.

## Task 2: sentence-by-sentence findings

### MUST-FIX

**M1. The paper's table has no target for "(see below)" (section D).** The draft says the paper's inline table has "the same four rows and cells as the README table". Three of those cells end "(see below)", but the bullets they point to exist only in the README. This breaks the rule that every "see below" lands on a bullet. Replacement, in the paper table only:
- Theorem 1: `partial: the correction algebra, the regularity of the posterior mean and two steps of the positivity argument (see the README)`
- Corollary 3: `partial: the hypothesis algebra and the sequential-limit criterion (see the README)`
- Theorem 4: `partial: … (see the README)`, with the same text as the README cell after M2.

**M2. The rule (i) classification is checked only in a narrower case than the proof needs.** The paper's rule (i) multiplies "a scalar graph", and the paper says a scalar graph "includes … the empty product (terminals with no edges)". `OverlapE.creation_or_removal` takes $Q=$ `parallelList F Fs`, which has at least one factor. Its own docstring says "The empty scalar graph (no factors) is not covered". The missing case is mathematically trivial: $Q$ has no internal vertex, so nothing internal is shared, and the result is creation. Under the stated rule ("a step Lean checks only in a narrower case than the proof needs does not count"), the Theorem 4 cell ("classification … behind rules (i) and (ii)"), the README *What is new* bullet ("behind both multiplication rules"), the README paragraph and the abstract all overclaim. Two remedies:
- **Remedy A (recommended, cheap):** add a Lean lemma for the empty scalar graph. Define a two-vertex, edgeless `TTG` with distinct terminals. Show that every `OverlapE A Q₀` has `σ v = none` for internal `v`, by injectivity, since `Q₀` has only its terminals. Add it to `GaussEqAudit.lean` and rerun strict CI. Then update "23 audited theorems" to 24 in the header and cite the lemma in the rule (i) bullet: "…for a scalar graph, empty or a parallel collection of factors, …".
- **Remedy B (if Lean is frozen):** qualify everywhere.
  - Cell: `partial: the graph structure of words, and the classification of leading overlap patterns behind rule (ii) and, for nonempty scalar graphs, rule (i) (see below)`.
  - Append to the "Not formalized in Theorem 4" bullet: "Rule (i) for the empty scalar graph, where only the terminals can be shared, is not formalized."
  - Abstract: use the remedy B version of S1.

  Under a literal reading of the narrower-case rule, even the qualified cell lists a narrower step. Remedy A removes the conflict.

### SHOULD-FIX

**S1. Abstract (A).** "The combinatorial classification behind the multiplication rules" uses a term the abstract never defines: the abstract speaks only of "a graph expansion". "The classification" also reads as complete, and Theorem 4 has a part (iii). Replacement after remedy A:
> Parts of the proofs are formalized in Lean 4: the graph structure and the classification of leading overlap patterns behind the two multiplication rules of the graph expansion, and several algebraic and analytic steps of the other proofs.

After remedy B:
> Parts of the proofs are formalized in Lean 4, among them the graph structure behind the graph expansion and several combinatorial, algebraic and analytic steps.

**S2. README graph-structure bullet: colors are omitted, and the isomorphism is uncolored.** `IsLetter`/`IsWord` carry no colors, and colors enter only as separate `Coloring` functions in the overlap theorems. `decomposition_unique` gives `Nonempty (TTG.Iso L L')`, a terminal-preserving **uncolored** isomorphism. The paper identifies graphs "by terminal-, type- and color-preserving isomorphism", so "up to isomorphism" reads stronger than Lean. Replacements:
- "Vertex types are omitted, so every letter or word of the paper is isomorphic to one of these graphs." → "Vertex types and colors are omitted (colors enter the overlap theorems below as arbitrary edge labels). Dropping constraints only enlarges these classes, so the underlying graph of every letter or word of the paper is isomorphic to one of them."
- "that a word determines its letters in order up to isomorphism (`decomposition_unique`)" → "that a word determines its letters in order up to terminal-preserving graph isomorphism (`decomposition_unique`)"
- "and that every isomorphism of words restricts to the first letters and to the rest (`iso_split_compatible`), so an automorphism acts on each letter separately." → "and that every terminal-preserving isomorphism of words restricts to an isomorphism of the first letters and one of the remaining words (`iso_split_compatible`); applied repeatedly, an automorphism acts on each letter separately."

**S3. The cell says "the graph structure of words", but parts of the paper's "Graph structure" paragraph are not formalized:** the recovery of the long factors of a bundle as internal components, the automorphism count of a bundle (product of factor counts times factorials) and its invariance under reversal. The not-formalized bullet should say so (see S4 for the full replacement).

**S4. "Not formalized in Theorem 4" bullet.** "which is the term that decides survival" is imprecise, and "the count of patterns is not formalized" repeats "the counting bound". Replacement:
> - **Not formalized in Theorem 4.** The counting bound that gives each overlap pattern its order; the coefficients, including the automorphism count of a bundle and its invariance under reversal; the recovery of a bundle's long factors as its internal components; the error estimates; and part (iii). The overlap encoding pairs every eligible shared edge. That expansion term has the fewest surviving vertices, so both classifications apply to every term, and it is the term whose coefficient the paper computes.

(Under remedy B, add the empty-scalar-graph sentence from M2.)

**S5. Theorem 1 bullet, correction algebra: the hypotheses are missing.** The bullet gives only the conclusions, so a reader cannot tell that the overlaps ($\lVert F\rVert^2=\langle F,x\rangle=P-M$, $\langle F,x+z\rangle=P$, $x\perp z$, $t>0$) are *assumed*. In the paper they come from posterior orthogonality and the §6.3 limits, which are not formalized. The full replacement bullet is in S6.

**S6. Theorem 1 bullet, second-moment identity.** `commutator_second_moment` has a fixed (deterministic) $B$; the paper's step is a conditional mean given the random $B$. "Zero cross moments" should be the raw moments $\mathbb E[Z_{ij}Z_{kl}]=0$, not covariances. `posteriorMean_regular` also needs $h>0$ and a probability prior. Full replacement bullet:
> - **Theorem 1.** The correction algebra, in any real inner product space: if the signal $x$ and noise $z$ are orthogonal with $\lVert x\rVert^2=P$ and $\lVert z\rVert^2=t>0$, and the estimate $F$ has $\lVert F\rVert^2=\langle F,x\rangle=P-M$ and $\langle F,x+z\rangle=P$, then $M<t$, and with $a=M/t$ the corrected output $(F-a(x+z))/(1-a)$ has zero overlap with $z$ and squared error $tM/(t-M)$ (`risk_lt_variance`, `corrected_output`). For channel variance $h>0$ and any probability prior with finite first moment, the Bayes formula for the posterior mean, a ratio of Gaussian-kernel integrals, is continuous and of at most linear growth (`posteriorMean_regular`); that this ratio is a version of the conditional expectation is not formalized. In the positivity argument: the bound $\lVert BT^\top-TB^\top\rVert_F\le 2K\lVert B-F\rVert_F$ when $FT^\top=TF^\top$ and $K$ bounds the operator norm of $T$; and, for a fixed matrix $B$, the identity $\mathbb E\lVert BZ^\top-ZB^\top\rVert_F^2=2v(m-1)\lVert B\rVert_F^2$ for any random matrix $Z$ with $\mathbb E[Z_{ij}Z_{kl}]=v$ when $(i,j)=(k,l)$ and $0$ otherwise (`commutator_bound`, `commutator_second_moment`). The overlap identities that feed the correction algebra, the conditioning on the random signal, the limits and the rest of the proof are not formalized.

**S7. Corollary 3 bullet.**
- The bounds and the equation are stated without the hypotheses Lean needs: $0<\beta\le1$, $0<\gamma<1$ for `dL_mem_Ioo`, and $0<\beta\le1$, $\rho\ge0$, $\gamma<1$ for `D_eq_one_iff`.
- `D_eq_one_iff` supports a §7.3 remark, not a step of the proof of Cor 3.
- "Part (a) … not formalized" is slightly false: §7.2 proves (a) with "the correction algebra of Section 6.4", which is `corrected_output`.

Replacement:
> - **Corollary 3.** For He et al.'s $d_L=\gamma(1+\beta-\beta\gamma)$: the identity $1-d_L=(1-\gamma)(1-\beta\gamma)$ and, for $0<\beta\le1$ and $0<\gamma<1$, the bounds $0<d_L<1$, which give hypotheses of He et al.'s Theorem 1 in part (b) (`one_sub_dL`, `dL_mem_Ioo`); the criterion of part (b): if $U_{n,t}\to u_t\ge 0$ in probability for each $t$, recovery in the sequential limit holds exactly when $u_t\to 0$ (`sequential_recovery_iff`); and, for the remark in Section 7.3, that for $0<\beta\le1$, $\rho\ge0$ and $\gamma<1$ the equation $D=1$ holds exactly on $\gamma=\gamma_{\rm loc}(\rho;\beta)$ (`D_eq_one_iff`). Part (a) uses the correction algebra listed under Theorem 1; the rest of part (a), He et al.'s formulas for $d_L$ and $d_s$, and their Theorem 1 are not formalized.

Optionally, the cell may become `partial: the hypothesis algebra, the sequential-limit criterion and, for part (a), the correction algebra (see below)`. The current cell under-claims, which is allowed.

**S8. README paragraph after the table.** "Combinatorial core" overstates: the counting bound and the coefficient and automorphism counts are combinatorial too, and they are not formalized. "The rest … is random-matrix probability and asymptotic analysis" mislabels those counts and omits the §6 reference-channel analysis (resolvent, boundary values, Hilbert-transform identities) and the §7.1 model check. The comparison and completion arguments are Theorem 2's (§5), not "Theorems 1 and 2". Replacement:
> Lean checks the graph-theoretic part of the proof of Theorem 4 (the structure of letters and words and the classification of the overlap patterns that produce rules (i) and (ii)) and several algebraic and analytic steps of Theorem 1 and Corollary 3. Not formalized: the counting bound, the coefficients and part (iii) of Theorem 4; the comparison and completion arguments of Theorem 2; the reference-channel analysis of Section 6; and the model check of Section 7. These rest on random-matrix moment bounds and on asymptotic and complex analysis; formalizing them was outside the budget for this release. The paper's proofs were checked by process-separated AI reviews; independent expert review is pending.

(The last sentence matches the README status line, "independent expert review is pending".)

**S9. README section C duplicates a sentence.** C replaces only the first sentence of README line 42. That line continues "The proofs were checked by process-separated AI reviews; independent human expert review is pending. See the [release record](../ADMISSION.md)." The new paragraph also ends with an AI-review sentence, so the README would say it twice. Fix: state that C replaces the whole line-42 paragraph, and end the new paragraph with "See the [release record](../ADMISSION.md)."

### NIT

- **N1 (graph-structure bullet).** "the edges on paths up to it" → "the edges on simple paths from the start to it". Lean uses `IsPath`; with walks the claim is false.
- **N2 (rule (ii) bullet).** "and it is not an output (`Overlap`)" → "and it is not an output vertex, that is, neither the start of $B$ nor matched to the end of $P$ (`Overlap.Disappears`)". The predicate is `Overlap.Disappears`; `Overlap` is the structure.
- **N3 (rule (ii) bullet).** Name the hypotheses: "Lean proves, for a restricted letter $B$, that some shared vertex survives (`Overlap.exists_survivor`), and, when the letters of $P$ are also restricted, that exactly one survives if and only if …".
- **N4 (C).** "The CI build compiles every Lean file in it, contains no `sorry`, and its axiom report shows only …" → "The CI build compiles every Lean file in it; the source contains no `sorry`; and the axiom report for its 23 theorems lists only `propext`, `Classical.choice` and `Quot.sound`." (A build does not "contain".)
- **N5 (D).** "Its build compiles every Lean file in it, contains no unproved statement, and every formal proof uses only Lean's standard axioms." → "Its build compiles every Lean file in it; the source contains no unproved statement; and every formal proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`)." True as stated: CI checks the 23 theorems and their dependencies, and the source has no `axiom`, `sorry` or `native_decide`.
- **N6 (B).** "behind both multiplication rules of Theorem 4" → "behind rules (i) and (ii) of Theorem 4". Optional: the README already calls Theorem 4 "Two multiplication rules", but part (iii) exists.
- **N7 (E).** Mirror the existing CORRECTIONS format (`- 1.0.0: admitted …`): "- 1.1.0 (release candidate): adds a Lean 4 formalization of parts of the proofs (directory `lean/`; coverage in the README table). No theorem, proof or mathematical claim of version 1.0.0 changed." The 1.0.0 README statement "there is no formalization" does change.
- **N8 (README bullet order).** The Theorem 4 bullets run graph structure, rule (ii), rule (i). Rule (i) before (ii) would match the theorem. Optional.
- **N9 (Lean side, outside the draft).** The module docstring of `lean/GaussEq/Classify.lean`, lines 9–11, quotes the paper ("Equality requires the letter … by Lemma 1 the shared part is then all of `B`. This happens exactly when `P = B* Q`."). Neither sentence occurs in `main.tex`, and the paper has no Lemma 1 (grep count 0). Fix in the next Lean commit, for example with remedy A: quote the current text ("Otherwise $u$ disappears. … the copy, having no internal separator, is exactly the first letter in reverse.").

## Checks that passed (no change needed)

- Every declaration named in the draft exists with exactly that name, in namespace `GaussEq`, and is in the audit list.
- The listed phrases match the Lean source:
  - "odd factor lengths of at least three letters" (`IsFactorR.word`: `3 ≤ n`, `Odd n`, with `n` = letters).
  - "at most one single-edge factor" (`Pairwise (X = K2 → Y ≠ K2)`).
  - "nonempty scalar graph" (`parallelList F Fs`).
  - "long factor" (`IsWordR A n`, `3 ≤ n`, parity not required).
  - "for any prior with finite first moment" (`Integrable id μ`; only $h>0$ and "probability" are missing, see S6).
  - "the edges … are those of the first letter" (`first_letter_recovered` part 2).
  - "exactly one survives if and only if …" (G3b with both G3b′).
  - "in the second case every internal vertex disappears" (`removal_disappears`).
  - "the separating vertex nearest the start" (`first_letter_recovered` part 1).
- The axiom triple, "no `sorry`" and the CI run id are verified against the run log.
- Theorem 2 = `no` is correct, and the Theorem 1 cell's items belong to Theorem 1's proof (details under Task 1).
- Every README "see below" has a matching bullet: Theorem 1 and Corollary 3 each have their own, and Theorem 4 has three. The paper does not (M1).
- The "23 audited theorems" in the draft header matches the audit (24 lines including `setup_check`).

## Round 2: Lean-prose check R2: v1.1.0 draft v2 against the Lean source

- Draft checked: `reviews/gaussian-equivalence-release-work/v1.1.0-lean-prose-draft-v2.md`, SHA-256 `ec34743c96bf19d07ad4a7b6d0d75f8ea7fa0afaebf9aa29b674ec566b37be27` (44 lines). I compared it word by word with v1 (`v1.1.0-lean-prose-draft.md`) using `git diff --no-index --word-diff`.
- Lean source: `gaussian-equivalence-matrix-denoising-lean/lean/`, branch `lean`, HEAD `c04ea5a` (local worktree, clean). I read the c04ea5a diff in full. I reread the statements and definitions behind every name in the draft: `TTG`, `IsLetter`/`IsFactor`/`IsWord`, `IsLetterR`/`IsFactorR`/`IsWordR`, `Overlap`, `Overlap.Disappears`, `IsConcatenation`, `IsCancellation`, `OverlapE`, `OverlapE.Disappears`, `IsRemoval`, `emptyScalar`, all 24 audited theorems, `IsWordR.long` and `IsFactorR.long`.
- Paper: `gaussian-equivalence-matrix-denoising_release/paper/main.tex`. I read the abstract, §3.1 definitions, Theorem 4 and its proof (§3.4), Corollary 3 and the text after it, the definitions of sequential-limit recovery and $D$ (§2.3), §6.4, §6.5, §7.1–7.3, and Role of AI. I also read the current README and CORRECTIONS.md.
- Reviewer: Claude Opus 5.5 (`claude-opus-5-5`), reasoning effort 15. Context seen: the coordinator's task prompt, the user's short approvals to the coordinator ("go", "approved", "yes" and similar), the global CLAUDE.md and the auto-memory index, which includes entries on this release. This is **not** a blind or fresh review.
- I ran no Lean, no Python and made no installs.

## Verdict

**There are zero MUST-FIX findings.** I found four SHOULD-FIX items and seven NITs, listed below. All of R1's findings are fixed as R1 specified. `OverlapE.empty_creation` with `emptyScalar` faithfully models the paper's empty scalar graph, and together with `creation_or_removal` it now covers every scalar graph in the paper.

## CI verification (done)

`gh run view 51519036833 -R jeff-kline/gaussian-equivalence-matrix-denoising`:
- conclusion `success`, workflow `lean`, branch `lean`, headSha `c04ea5ab…` (matches the local HEAD).
- The log reads "Build completed successfully (18286 jobs)", "0 sorry, 0 other", "last Built line: … Built GaussEq", "axiom report lines: 25" and "No placeholders found; every audited declaration uses only the standard axioms."
- There are exactly 25 `depends on axioms` lines: 24 theorems plus `setup_check`. Each reads exactly `[propext, Classical.choice, Quot.sound]`, and `GaussEq.OverlapE.empty_creation` is among them.
- The nanoda step was skipped (`nanoda: false`). The draft makes no claim about it.

My local grep over all `.lean` files for `sorry`, `admit`, `native_decide`, `^axiom`, `implemented_by`, `@[extern`, `unsafe` and `opaque` finds nothing.

## Task 1: R1 findings

| R1 | Fixed? | Note |
|---|---|---|
| M1 | yes | Section D now specifies "(see the README)" in place of "(see below)". The LaTeX table itself is not drafted yet (see the release-step list). |
| M2 | yes (remedy A) | See the next subsection. |
| S1 | yes | R1's remedy-A abstract text is used verbatim. R2 S-1 narrows it further. |
| S2 | yes | All three replacements are verbatim. |
| S3/S4 | yes | The not-formalized bullet is verbatim. |
| S5/S6 | yes | The Theorem 1 bullet is verbatim. Its hypotheses match `risk_lt_variance`, `corrected_output`, `posteriorMean_regular` (`IsProbabilityMeasure`, `Integrable id`, `0 < h`), `commutator_bound` (`0 ≤ K`, operator bound, `F Tᵀ = T Fᵀ`) and `commutator_second_moment`. One implicit hypothesis is unstated (NIT N-e). |
| S7 | yes | The bullet is verbatim, and the optional cell change was taken. §7.2 does use "the correction algebra of Section 6.4" for part (a), so the new cell is supported. `D_eq_one_iff` proves `dL β γ + ρ = 1 ↔ γ = gammaLoc ρ β`, and the paper defines $D=\gamma(1+\beta-\beta\gamma)+\rho$, so this matches. `sequential_recovery_iff` uses exactly the paper's definition (limsup in $t$ of limsup in $n$). |
| S8 | yes, verbatim | However, R1's own replacement still reads as complete; see R2 S-3. |
| S9 | yes | The heading says "replaces the whole paragraph", and the new text ends with the release-record link. |
| N1–N3 | yes | The wording matches `first_letter_recovered` (`p.IsPath`), `Overlap.Disappears` (`v ≠ B.s`, `w ≠ P.t`) and the hypotheses of `exists_survivor` (`hB` only, `P` arbitrary), `unique_survivor` (`hB, hL, hLs`), `concatenation_unique_survivor` (`hB`) and `cancellation_unique_survivor` (`hLs`). |
| N4/N5 | yes | The wording is fixed. The count in N4 now says 24; see S-2. |
| N6, N7, N8 | yes | — |
| N9 | yes | The `Classify.lean` docstring now quotes "Otherwise `x` is a separating vertex, and the copy, having no internal separator, is exactly the first letter in reverse." This is verbatim from main.tex §3.4. A minor wording point is in NIT N-f. |

### `empty_creation` and `emptyScalar`: faithful

- **Paper.** "Use finite simple bipartite graphs with two ordered distinct terminal vertices." A scalar graph "includes a singleton and the empty product (terminals with no edges)".
- **Lean.** `emptyScalar` has `V := Bool`, `G := ⊥`, `s := false`, `t := true`: two distinct terminals, no edges and no internal vertex. Vertex types are omitted, as everywhere else in the formalization.
- **The theorem.** For any `A` and any `O : OverlapE A emptyScalar`, every internal `v` has `O.σ v = none`. The proof uses injectivity against `map_s` and `map_t`. This matches the paper's case: only the terminals can be shared, so the pattern is creation.
- **Scope.** The Lean theorem is broader than the paper's case. It needs no long-factor hypothesis and no disappearance hypothesis.
- **Non-vacuity.** `OverlapE A emptyScalar` is inhabited whenever `A.s ≠ A.t` (map `s ↦ false`, `t ↦ true`, everything else to `none`), which holds for every long factor.
- **Isomorphism.** The theorem is stated for one concrete empty graph. The paper identifies graphs up to isomorphism, and every two-vertex edgeless graph with distinct terminals is isomorphic to `emptyScalar`, so nothing is lost.
- **Coverage of rule (i) is now complete.** A paper scalar graph is (a) empty, which `empty_creation` covers, or (b) a nonempty parallel collection of long scalar factors with at most one extra edge. Each long scalar factor is a row-to-column word of length at least three in paper letters. Row-to-column forces odd length, so the word is an `IsWordR X n` with `n ≥ 3`, `Odd n`, that is `IsFactorR.word`. The extra edge is `IsFactorR.edge`. A lone direct edge is `parallelList K2 []`. So (b) is `parallelList F Fs` with all factors `IsFactorR`, which `creation_or_removal` covers; Lean even allows several single edges.

## Task 2: sentence-by-sentence findings

### MUST-FIX

None.

### SHOULD-FIX

**S-1. Abstract (A): "the graph structure" claims more than the table.**
- The table cell says "the graph structure *of words*". The abstract says "the graph structure and the classification … behind the two multiplication rules". Read naturally, "behind the two multiplication rules" attaches to both nouns. "The graph structure" then reads as the whole of the paper's "Graph structure" paragraph.
- That paragraph also contains the recovery of a bundle's long factors as internal components, the automorphism count of a bundle, and its invariance under reversal. None of these is formalized (README not-formalized bullet).
- Replacement (recommended, the simplest one that does not overclaim):
  > Parts of the proofs are formalized in Lean 4: the classification of leading overlap patterns behind the two multiplication rules of the graph expansion, and several algebraic and analytic steps of the other proofs.
- Alternative that keeps a graph-structure mention:
  > Parts of the proofs are formalized in Lean 4: the classification of leading overlap patterns behind the two multiplication rules of the graph expansion, with the graph-structure facts it uses, and several algebraic and analytic steps of the other proofs.

  This is true by construction: the classification proofs are complete in Lean, and they use `IsWordR.long`, the no-internal-separator property and the edges-on-paths property, all of which are proved.
- Because A was already approved once, the owner's new approval should cover the narrowed text.

**S-2. README C: "the axiom report for its 24 theorems" is a wrong count if read literally.**
- `lean/GaussEq/*.lean` contains 101 `theorem` declarations. Only 24 are in the audit file `GaussEqAudit.lean`, and two of those are infrastructure (`IsLetterR.toIsLetter`, `IsWordR.toIsWord`).
- `#print axioms` reports transitive dependencies, so the axiom claim is true for the 24 and for everything they use. The phrase "its 24 theorems" says the formalization has 24 theorems.
- Replacement:
  > The formalization is in [`lean/`](../lean/) (Lean 4 with Mathlib). The CI build compiles every Lean file in it; the source contains no `sorry`; and the axiom report, which covers the 24 theorems listed in [`lean/GaussEqAudit.lean`](../lean/GaussEqAudit.lean) and everything they use, lists only `propext`, `Classical.choice` and `Quot.sound`.

**S-3. README paragraph after the table: "the graph-theoretic part" and the "Not formalized:" list both read as complete, and neither is.**
- The paragraph opens "Lean checks the graph-theoretic part of the proof of Theorem 4 (…)". The definite article claims all of it. The recovery of a bundle's long factors is graph-theoretic, it is not formalized, and it is absent from the paragraph's list.
- "Not formalized: A; B; C; D." reads as an exhaustive list. The bullets below are more complete. For example, the automorphism count sits under "the coefficients" there, and Theorem 1's overlap identities and conditioning are named there.
- R1's own S8 text introduced this wording, so this is a residual from R1, not a new regression.
- Replacement:
  > Lean checks the structure of letters and words and the classification of the overlap patterns that produce rules (i) and (ii) of Theorem 4, and several algebraic and analytic steps of Theorem 1 and Corollary 3. The main parts not formalized are the counting bound, the coefficients and part (iii) of Theorem 4; the comparison and completion arguments of Theorem 2; the reference-channel analysis of Section 6; and the model check of Section 7. These rest on random-matrix moment bounds and on asymptotic and complex analysis; formalizing them was outside the budget for this release. The bullets below give the details for each result. The paper's proofs were checked by process-separated AI reviews; independent human expert review is pending. See the [release record](../ADMISSION.md).

  ("human" is restored here; see NIT N-b.)

**S-4. Scope gap: the README introduction mirrors the abstract, and the draft does not update it.**
- README lines 7 and 9 are the abstract's two paragraphs, verbatim. Line 9 ends "…with the dimension growing before the number of iterations.", exactly as main.tex line 32 does.
- If A is appended only to the paper's abstract, the README introduction silently diverges from it. CITATION.cff carries no abstract, so it needs no change.
- Fix: add to section A: "Append the same sentence to the end of the README's second introductory paragraph (line 9), which mirrors the abstract." If the Zenodo description for v1.1.0 is built from the abstract, it should carry the sentence too.

### NIT

- **N-a (draft header, internal).** "Lean source: branch `lean` with G4₀ added (24 audited theorems)." no longer names a commit or CI run, as v1 did. Suggested: "Lean source: branch `lean` at c04ea5a, strict CI run 51519036833 (0 sorry, standard axioms only, 24 audited theorems)."
- **N-b (C, dropped qualification).** The replaced README line 42 says "independent **human** expert review is pending", and the paper's Role of AI says "no independent human expert has examined the proofs". v2 drops "human". The README status line also omits it, but next to "process-separated AI reviews" the word carries meaning. Keep "independent human expert review is pending" (already in the S-3 text).
- **N-c (A, "the other proofs").** In the abstract's own framing, the graph expansion is the key step of the comparison theorem, and that theorem has no formalized step of its own (table: Theorem 2 = no). "Several … steps of the other proofs" is true collectively, but a more exact version is: "…and several algebraic and analytic steps of the proofs of the conjecture and of the robust PCA consequence." Optional, since it lengthens the abstract.
- **N-d (rule (i) bullet).** In "if it is a parallel collection of factors", "factors" means Lean's `IsFactorR` (single edges or restricted words of odd length at least three). The graph-structure bullet introduced "factors" as the unrestricted class. "A maps by a color-preserving isomorphism" omits "terminal-preserving"; `IsRemoval` uses `TTG.Iso`. Optional replacement: "if it is a nonempty parallel collection of restricted factors and every shared internal vertex of $A$ disappears, then either no internal vertex is shared or $A$ maps by a terminal- and color-preserving isomorphism onto one whole factor, …"
- **N-e (Theorem 1 bullet).** `commutator_second_moment` also assumes `MemLp (Z i j) 2` (square-integrable entries). The prose "$\mathbb E[Z_{ij}Z_{kl}]=v$ …" presupposes that these expectations exist, which is the usual reading, so no change is required. To be fully explicit: "for any random matrix $Z$ with square-integrable entries and $\mathbb E[Z_{ij}Z_{kl}]=v$ when …".
- **N-f (Lean side, outside the draft).** In `Classify.lean`, "The paper's argument ends:" is slightly loose: the paper's paragraph continues with "This excludes any extra vanished pieces, …" and the coefficient computation. Suggested: "The paper's classification step ends:". Only for a future Lean commit; do not rerun CI for this alone.
- **N-g (optional, table).** A reader who has just read in the abstract that the graph expansion is the comparison theorem's key step may be surprised by "Theorem 2: no". The one-row-per-result rule makes "no" correct. If wanted, the cell could read "no (its proof uses Theorem 4, partly formalized above)". This is optional and arguably adds noise; it is the owner's call.

## Task 3: new problems from the fixes

- **Rule (i) bullet (new).** It is accurate for both cases, and the two cases are exhaustive for the paper's scalar graphs (Task 1 above). It introduces no new problem beyond NIT N-d.
- **"24".** The header is correct (24 audited theorems plus `setup_check` = 25 report lines). The README count wording is S-2.
- **Abstract (rewritten).** The S-1 issue was introduced with R1's own text.
- **Paragraph after the table.** "The graph-theoretic part" (S-3) came in through R1's S8 text, as did the dropped "human" (N-b).
- **No other hypothesis or qualification was dropped relative to v1.** Each v1 clause removed in v2 is replaced by an equal or stronger statement:
  - "count of patterns" → "counting bound that gives each overlap pattern its order";
  - "Gaussian limits of Theorem 4" → "part (iii)";
  - "for $\gamma<1$" → "for $0<\beta\le1$, $\rho\ge0$, $\gamma<1$";
  - "for any prior with finite first moment" → "for $h>0$ and any probability prior with finite first moment";
  - "nonempty scalar graph" → the two explicit cases.
- **Every declaration name in the draft exists with exactly that name** in namespace `GaussEq`: 22 theorems, the predicate `Overlap.Disappears`, and the classes `IsLetter`, `IsWord`, `IsLetterR`, `IsWordR`. The 22 theorems plus `IsLetterR.toIsLetter` and `IsWordR.toIsWord` are exactly the 24 audited.
- **Every "see below" lands on a bullet.** Theorem 1 → "Theorem 1." bullet; Corollary 3 → "Corollary 3." bullet; Theorem 4 → the four Theorem 4 bullets. "The table under *Paper*" (section B) exists. The paper's "the repository's README names the formal declarations" holds.
- **The abstract claims no more than the table,** once S-1 is applied. Without S-1 it is borderline on "the graph structure".
- **Section E** is correct. Version 1.0.0's paper makes no formalization claim (grep for "formaliz"/"Lean" in main.tex: 0 hits). Only README line 42 said "there is no formalization", and C replaces it.

## Release-step checks (not draft defects)

1. The README link [`lean/`](../lean/) and the S-2 link to `lean/GaussEqAudit.lean` need `lean/` in the release tree. The release checkout `gaussian-equivalence-matrix-denoising_release/` has no `lean/` directory yet.
2. The CI claims in C and D should be re-verified on the merged release commit, not only on `c04ea5a` on branch `lean`.
3. The paper's inline table (D) is still a placeholder. Check the final TeX for `\label{tab:lean}`, cell text identical to the README table with "(see the README)", and `\ref` for result numbers.
4. The README status line, the title-page version line ("Version 1.0.0") and the citation block need the v1.1.0 update. These are outside this draft.

## Round 3: Lean-prose check R3: v1.1.0 candidate (working tree) against the Lean source, paper and external sources

**Verdict: PASS. No must-fix findings. Two should-fix items: a count that a reader can see is off by one, and a date that disagrees with the project's own prior-work record. Six nits follow.** Every declaration named in the prose exists. Its hypotheses and conclusion match the sentence that names it. No statement claims more is formalized than is. The credit sentences match their sources.

- Reviewer: Claude Opus 5.5 (`claude-opus-5-5`), reasoning effort inherited from the spawning session. Context came from the coordinator's task prompt, the user's two short messages to the coordinator ("does the lean work help the paper?", "yes"), the global CLAUDE.md and the auto-memory index. This is not a blind review. I formed my view before reading `audit/lean-prose-check.md`.
- Repository: `gaussian-equivalence-matrix-denoising_release`, working tree. HEAD is `8c81354` (local `main`, 35 commits ahead of `origin/main`, not pushed). The candidate changes are staged and uncommitted.
- I ran no Lean and made no installs. I used no Python. The only write is this file. Scratch downloads went to the session scratchpad.

## Verified facts (how)

- **The `lean/` tree equals c04ea5a.** `git diff --stat c04ea5a HEAD -- lean/` is empty. Relative to c04ea5a, the working tree adds only `lean/README.md` (staged, 15 lines). There are no unstaged `lean/` changes and no `lean/ALLOW_SORRY`.
- **CI run 51519036833.**
  - `gh run view` reports head SHA `c04ea5ab…`, branch `lean`, conclusion success.
  - The log shows "OK: no warnings other than sorry (0 sorry warnings)", "axiom report lines: 25" and "No placeholders found; every audited declaration uses only the standard axioms."
  - I downloaded the `lean-axioms` artifact. `cmp` shows it is byte-identical to `evidence/lean-axioms.txt`.
- **Every file is compiled.** CI builds the `GaussEq` target and runs `lake env lean GaussEqAudit.lean`.
  - `GaussEq.lean` imports 15 files directly. `ClassifyAux` comes in through `Classify`, and `EntrywiseAux` through `Entrywise`.
  - All 17 files in `lean/GaussEq/` are therefore compiled, as is `GaussEqAudit.lean`.
- **No placeholders or extra axioms in the source.** A grep of `lean/**/*.lean` for `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by`, `unsafe`, `opaque` and `extern` finds nothing outside comments and `#print axioms`.
- **Counts.**
  - `GaussEqAudit.lean` has 25 `#print axioms` lines: `setup_check` plus 24 others. Every entry reports `[propext, Classical.choice, Quot.sound]`.
  - The README names 22 of the 24 theorems. The other two are `IsLetterR.toIsLetter` and `IsWordR.toIsWord`, which the README mentions only through the classes `IsLetterR` and `IsWordR`.
- **PDF.** `paper/main.pdf` (04:46) is newer than `main.tex` (04:43). In the `pdftotext` output:
  - Theorems 1 and 2, Corollary 3 and Theorem 4 resolve.
  - The coverage table is "Table 2". Table 1, the related-work comparison, is unchanged.
  - The output contains no "??".
  - The section numbers used in the prose match the TeX: §3.4 is the proof of Theorem 4, §6.4 the correction algebra, §6.5 positivity, §7.2 the fixed-iteration errors and §7.3 the recovery regimes.

## Claim-by-claim check (README and paper)

| Claim | Lean declaration and statement | Verdict |
|---|---|---|
| Letters, factors and words are built from single edges by series and parallel composition. The restricted classes add "at most one single-edge factor" and "odd factor lengths of at least three letters". | `IsLetter`/`IsFactor`/`IsWord` are mutual inductives over `K2`, `parallelList` and `seriesList`. `IsLetterR.bundle` has `Pairwise (X = K2 → Y ≠ K2)`, and `IsFactorR.word` has `3 ≤ n`, `Odd n`. | matches |
| "Vertex types and colors are omitted (colors enter … as arbitrary edge labels)" | `TTG` has no types. `Coloring C X := Sym2 X.V → C`. | matches |
| Edges lie on simple terminal-to-terminal paths, and a letter has no internal separator (`IsLetter.structure`, `IsWord.structure`). | Letter: `s ≠ t ∧ EdgesOnPaths ∧ ∀ v internal, ¬Separates`. Word: `s ≠ t ∧ Reachable ∧ EdgesOnPaths`. `EdgesOnPaths` uses `Walk.IsPath`. | matches |
| The internal separators of a word are exactly the joins (`separating_iff_join`). | An iff with `v ∈ joins L Ls`, for an `IsLetter` head and tail. | matches |
| The first join is the separating vertex nearest the start, and its simple paths carry exactly the first letter's edges (`first_letter_recovered`). | Both conjuncts, for `series A B` with `IsLetter A` and `IsWord B`. | matches (words of at least two letters; the one-letter case is vacuous) |
| A word determines its letters in order up to terminal-preserving graph isomorphism (`decomposition_unique`). | `Nonempty (TTG.Iso L L') ∧ Forall₂ (Nonempty ∘ TTG.Iso) Ls Ls'`. | matches (uncolored, as stated) |
| A terminal-preserving isomorphism restricts to the first letters and the rest; "applied repeatedly, an automorphism acts on each letter separately" (`iso_split_compatible`). | Gives ψ and χ with explicit compatibility on `inl` and `seriesRight`. | matches. The iteration is informal and is worded as such ("applied repeatedly"). |
| Rule (i): an empty scalar graph gives no shared internal vertex (`OverlapE.empty_creation`). | `emptyScalar` is `Bool` with `⊥`. The theorem holds for any `A`. | matches (Lean is broader) |
| Rule (i): a collection of restricted factors gives creation or a terminal- and color-preserving isomorphism onto one whole factor, in which case every internal vertex disappears (`creation_or_removal`, `removal_disappears`). | Hypotheses: `IsWordR A n`, `3 ≤ n`, `IsFactorR F` and every element of `Fs`, plus "every shared internal vertex disappears". `IsRemoval` uses `TTG.Iso`, color agreement and `σ = e ∘ φ`. | matches (Lean is broader: no parity on `A`, and any number of `K2` factors) |
| Rule (ii): the overlap encoding and `Overlap.Disappears` ("neither the start of B nor matched to the end of P"). | `σ : B.V → Option P.V`, injective, `σ B.t = some P.s`. `Disappears`: `v ≠ B.s ∧ σ v = some w ∧ w ≠ P.t ∧` all edges paired on both sides with equal colors. | matches |
| Rule (ii): for a restricted letter some shared vertex survives. With restricted letters of P, exactly one survives iff concatenation or reversed color-preserving isomorphism onto the first letter. | `exists_survivor` (`IsLetterR B`, any `P`). `unique_survivor` (`IsLetterR` on `B`, `L` and all of `Ls`). The converses: `concatenation_unique_survivor` (`IsLetterR B`) and `cancellation_unique_survivor` (`IsLetterR` on `Ls`). `IsCancellation` has `φ B.t = L.s`, `φ B.s = L.t`, colors and `σ`. | matches. The iff holds under the stated hypotheses. |
| Theorem 1: the correction algebra in any real inner product space, with the hypotheses as listed. | `risk_lt_variance` and `corrected_output`, with exactly these hypotheses (the first does not need ⟨F,x⟩). | matches §6.4 |
| `posteriorMean_regular`: h>0, a probability prior with finite first moment, the Bayes ratio continuous with at most linear growth. The conditional-expectation identification is disclosed as not formalized. | `[IsProbabilityMeasure μ]`, `Integrable id μ`, `0 < h`. Conclusion: `Continuous ∧ ∃K, |F y| ≤ K(1+|y|)`. The kernel is `exp(-(y-s)²/(2h))`. | matches (the paper says finite variance; Lean is broader) |
| `commutator_bound` and `commutator_second_moment`, with "B fixed", "square-integrable entries" and raw moments. | `F*Tᵀ = T*Fᵀ`, `0 ≤ K`, `‖Tx‖² ≤ K²‖x‖²`. Then `MemLp (Z i j) 2` and `∫ Z_ij Z_kl = if … then v else 0`. Result: `2v(m-1)‖B‖_F²`. | matches §6.5 (v=τ/n; the paper's /m normalization is consistent) |
| Corollary 3: `one_sub_dL`, `dL_mem_Ioo` (0<β≤1, 0<γ<1), `sequential_recovery_iff`, `D_eq_one_iff` (0<β≤1, ρ≥0, γ<1). "Part (a) uses the correction algebra". | The statements are as written. The recovery definition is the paper's limsup–limsup criterion. §7.2 says "the correction algebra of Section 6.4 give \|S−S^t\|²→Φ_s(h_t)". | matches (see nit N2 on "give hypotheses") |
| Table rows, README and paper. | The cells are identical apart from "(see below)" versus "(see the README)". Theorem 2 = no is correct. | matches |
| The "not formalized" list and bullet. | Checked against §3.4 (counting bound, coefficients and automorphism counts, recovery of a bundle's long factors, errors, part (iii)) and §§5–7. Nothing listed as not formalized is in fact formalized, and nothing formalized is omitted. | accurate (see nit N3 on "Section 6") |
| CORRECTIONS 1.1.0: "No theorem, proof or mathematical claim of version 1.0.0 changed." | The `main.tex` diff has three hunks: header and version, the abstract sentence, and the new Formal verification section. | accurate |

## External credit checks (read-only `gh api`)

- **TauCeti, `TauCeti/Probability/ScoreBasedDiffusion/Denoiser/Continuity.lean`.**
  - `continuousOn_denoiser (hμ₀ : ∫⁻ ‖x‖ₑ ∂μ₀ < ∞)` states `ContinuousOn (fun p ↦ denoiser μ₀ p.1 p.2.1 p.2.2) {p | p.2.1 ≠ 0}`.
  - `denoiser` is the Bayes ratio `p(y)⁻¹ ∫ φ_{s²}(y − c•x) x dμ₀`, on `EuclideanSpace ℝ ι`.
  - So "proves that the Gaussian posterior-mean denoiser is continuous for priors with finite first moment" is accurate. That result is multivariate and jointly continuous in (c, s, y). It implies the continuity half of `posteriorMean_regular` (take ι = Fin 1, c = 1, s = √h) but is not literally the same statement (nit N4).
  - The file has no growth bound.
  - The only commit to the file is `fc1305c4`: author date 2026-12-18T20:56Z, committer date 2026-12-19T04:46Z (should-fix S2).
- **google-deepmind/formal-papers-2024, `arxiv/2404.07881`.**
  - The README says: "A complete Lean 4 formalization of Chris Jones and Lucas Pesenti, *Fourier Analysis of Iterative Algorithms* (arXiv:2404.07881v2)". Its mapping includes "Theorem 1.1 & Theorem 4.11 (Classification theorem)".
  - The paper's §1 says "Rule (i) parallels the description of tree diagrams as Hermite products … [JP, Theorem 4.11]". So "which the paper cites as an antecedent of rule (i)" is accurate.
- **google-deepmind/formal-papers, `PaperLib/Combinatorics/Graph/TwoTerminalComposition.lean`.** It defines `Graph.TwoTerminal` (multigraphs), `singleEdge`, `Iso`, `seriesComp` and `parallelComp`. "Defines series and parallel composition of two-terminal multigraphs" is accurate.
- **Not used.**
  - `lake-manifest.json` lists only mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli.
  - A grep of `lean/` for TauCeti, PaperLib, formal-papers, arxiv_2404, denoiser, seriesComp, parallelComp, smoothedDensity and multivariateGaussian finds nothing.
  - The constructions differ: this formalization uses SimpleGraph with Sum-typed vertices, while PaperLib uses `Graph α β` with setoid quotients.
- **"found them after the proofs were written".** The P1 rescan's GitHub searches ran at 06:00–06:06. The last Lean proof commit, c04ea5a, is at 2026-12-23T23:35−06:00 (05:35Z). The searches came after the proofs under either reading of the timestamps (local time or UTC).
- **Links.** The three linked repositories are public with default branch `main`, so the `tree/main/…` link resolves.

## MUST-FIX

None.

## SHOULD-FIX

| # | Where | Exact quote | Problem | Proposed replacement |
|---|---|---|---|---|
| S1 | README *Paper*, paragraph before the table | "the axiom report, which covers the 24 theorems listed in [`lean/GaussEqAudit.lean`](../lean/GaussEqAudit.lean) and everything they use" | The linked file lists 25 theorems: `setup_check` is declared `theorem` and has a `#print axioms` line. `evidence/lean-axioms.txt` has 25 lines, and the CI log prints "axiom report lines: 25". A reader who checks will find 25, not 24. This residual comes from R2's own S-2 text. | "the axiom report, which covers the 24 theorems listed in [`lean/GaussEqAudit.lean`](../lean/GaussEqAudit.lean) (plus a trivial setup check) and everything they use" |
| S2 | README, "Earlier formalizations" bullet | "([TauCeti](https://github.com/TauCetiProject/TauCeti), committed 18 December 2026)" | The commit fc1305c4 has author date 18 Dec 20:56 UTC and committer date (the merge to main) 19 Dec 04:46 UTC. The project's own record, `audit/reports/p1-rescan-v1.1.0-2026-12-24.md` line 9, gives "2026-12-19". "Committed" is the git term for the committer date, so the README disagrees with git and with the record. It is immaterial to priority, since both dates precede this Lean work. | "merged 19 December 2026", or "dated 18 December 2026". Then make the P1 record agree. |

## NIT

| # | Where | Exact quote | Note and proposed replacement |
|---|---|---|---|
| N1 | Abstract (README line 9, `main.tex` line 33) | "and several algebraic and analytic steps of the other proofs" | This is R2's N-c, still not applied, and optional. "The other proofs" includes Theorem 2, which has no formalized step. The sentence is true collectively, but a more exact version is: "…and several algebraic and analytic steps of the proofs of the conjecture and of the robust principal component analysis consequence." |
| N2 | README, Corollary 3 bullet | "the bounds $0<d_L<1$, which give hypotheses of He et al.'s Theorem 1 in part (b)" | The bounds give one hypothesis (the paper lists three: β∈(0,1], 0<d_L<1 and 0≤d_s<1). Replacement: "which is one of the hypotheses of He et al.'s Theorem 1 in part (b)". |
| N3 | README, paragraph after the table | "the reference-channel analysis of Section 6" | §6.4 (correction algebra, posterior-mean regularity) and §6.5 (two positivity steps) are partly formalized, as the Theorem 1 bullet says. A precise version is "the reference-channel analysis of Sections 6.1–6.3". This is optional, because the bullet below already gives the details. |
| N4 | README, "Earlier formalizations" bullet | "which is the continuity half of `posteriorMean_regular`" | TauCeti's result is multivariate (`EuclideanSpace ℝ ι`) and jointly continuous in (c, s, y). It implies our continuity half but is not literally it. Replacement: "which contains, in multivariate form, the continuity half of `posteriorMean_regular`". |
| N5 | `lean/README.md` | "`GaussEq/Basic.lean`: a setup check of the toolchain." | `Basic.lean` is also the shared `public import Mathlib` that every file builds on. The layout list also omits the root `GaussEq.lean` (which imports every file) and `scripts/build-log.awk` (the log filter `build.sh` calls). Suggested: "`GaussEq.lean`: imports every file; this is the build target." and "`GaussEq/Basic.lean`: the shared Mathlib import and a setup check." Optionally add "`scripts/build-log.awk`: the log filter used by `build.sh`." |
| N6 | `main.tex`, Formal verification | "and every formal proof uses only Lean's standard axioms" | This is true, but by inference: the source has no `axiom`, `sorry` or `native_decide`, and the CI grep enforces that. The axiom report directly covers the 25 audited declarations and their dependencies. A few helpers outside that cone exist (for example `IsFactor.good`). R1's N5 judged the sentence acceptable, and I agree. Optional wording that matches the README: "and the axiom report for the audited theorems lists only Lean's standard axioms". |

## Checks passed

- Every declaration named in README and paper exists with that name in namespace `GaussEq`: the 22 named theorems, `Overlap.Disappears`, `IsLetter`, `IsWord`, `IsLetterR` and `IsWordR`. Each named theorem is in the audit list.
- Each formal statement's hypotheses and conclusion match the prose (table above). Every place where Lean is broader than the paper is either stated (first moment rather than variance, no parity on `A`, arbitrary `P` in `exists_survivor`, `γ<1` without a lower bound) or harmless.
- Nothing is described as formalized that is not. The disclosed gaps are all real gaps: the conditional-expectation identification, the conditioning on random B, the overlap identities, the counting bound, the coefficients and automorphism counts, the recovery of a bundle's long factors, the error estimates, part (iii), Theorem 2, §§6.1–6.3, §7.1, and He et al.'s formulas and Theorem 1.
- Compilation, the sorry-free source and the standard-axiom report are verified against CI run 51519036833 and its artifact.
- The README and paper tables are identical in substance. Every "see below" lands on a bullet, and "(see the README)" lands on the README. Theorem and table numbers in the PDF are correct.
- `lean/README.md`:
  - The pins are right: v4.36.0 in `lean-toolchain`, and the mathlib `inputRev` is v4.36.0 at `fc4f59e5…`.
  - The file-to-result mapping is correct.
  - `make lean` uses `scripts/build.sh`.
  - Without `ALLOW_SORRY`, `build.sh` fails on any warning, including sorry and module advisories, and the log is capped at 512 KiB.
  - `compare_statements.py` does what is described.
  - The CI path `.github/workflows/lean.yml` exists.
- CORRECTIONS 1.1.0 entry: accurate, and it mirrors the 1.0.0 entry's format.
- Earlier rounds, no regressions:
  - R1: M1, M2 (`empty_creation` added), S1–S9 and N1–N7 remain applied. N9 and N-f are fixed in the `Classify.lean` docstring, which now quotes main.tex verbatim.
  - R2: S-1 (narrowed abstract), S-2 (count wording, see S1 above), S-3, S-4 (README intro mirrors the abstract), N-b ("human" restored), N-d and N-e remain applied.
  - R2 release-step checks 1, 3 and 4 are done: `lean/` is in the release tree; the table uses `\label{tab:lean}` and `\ref`; the status line and title page show v1.1.0.
  - R2 release-step check 2 (CI on the merged release commit) is still open. `main` (8c81354) is not pushed, so no CI has run on it. The `lean/` tree is identical to c04ea5a, so the evidence carries over. Pushing `main` will trigger the workflow, because `lean/README.md` matches `lean/**`. Confirm that run is green before tagging.

## Dispositions of round 3 (coordinator, 24 December 2026)

- S1: applied; the README now reads "the 24 theorems listed in `lean/GaussEqAudit.lean` (besides a one-line setup check)", approved by the author ("yes").
- S2: no text change. Commit fc1305c48 has author date 2026-12-18T20:56:15Z and commit date 2026-12-19T04:46:08Z; both are 18 December 2026 in Chicago time, which the release records use. A note in the rescan report gives both timestamps.
- N5: applied to `lean/README.md` (library root, shared import, build-log script).
- N1–N4, N6: not applied; each would change approved wording, and none makes a sentence false.
- Release-step check: CI on the merged `main` runs on push; it must be green before the tag.
