# A Lean companion to the 24 chapters

This is a separate working notebook for the guide. The original chapters remain the reading path. Each entry here points to a passage, identifies a mathematical assertion or question, and records what a proof would need. The wording in the tables is a paraphrase. Some rows deliberately test a stronger reading or a converse.

**Current inventory** · 238 entries across 24 chapters. 90 have local Lean evidence, including definitions, strengthened results and counterexamples. The other 148 cover proposed proof work, qualifications and context. A single entry can require several theorems, and a review note may concern a missing hypothesis. Related sentences are grouped when they would use the same proof.

[Annotated reader](reader/index.html) · [Build and migration plan](MATHLIB.md) · [Lean entry point](Guide.lean) · [Inventory checker](check_inventory.py)

### Read the original chapters with annotations

Open [the reader](reader/index.html) in a browser from the local checkout. Choose any chapter and select a colored passage to see its exact claim and explanation. The file links in the margin open the corresponding Lean declarations with line numbers. Try [the sheaf classifier](reader/index.html#II.7.11) or [the fixed-point counterexample](reader/index.html#I.12.05).

A color belongs to an inventory entry. Multiple numbered labels can share the same lines. For example, a proof about a section of application and a counterexample about arbitrary set functions both refer to the same passage in I.12. The red label identifies the reading ruled out by the counterexample. A repair note describes a gap or a qualification, which can leave the conclusion intact.

The reader works offline. After editing a chapter, claim or proof, run `python3 companion/reader/build.py` from the repository root to regenerate the snapshot. Add `--check` to verify it without writing files.

### II.3–5 in Lean

The [proof walkthrough](MATHLIB.md#from-substitution-to-logic) follows [base change](claims/II03.md) through [local closure](claims/II04.md) to [subobject classifiers](claims/II05.md). Of 40 entries in those chapters, 36 now link to Lean evidence. Some record counterexamples or corrected statements. The [elementary topos proof](MATHLIB.md#why-every-elementary-topos-is-locally-cartesian-closed) now derives cartesian closure of every slice from finite limits, cartesian closure of the base and a subobject classifier. The [image construction](MATHLIB.md#images-and-existential-quantification) uses the same axioms to complete ∃_g ⊣ g* ⊣ ∀_g on subobjects. The [finite colimit proof](MATHLIB.md#finite-colimits-from-compatible-predicates) extends the image construction to a whole cocone and supplies the remaining ingredients for a Heyting algebra on each subobject poset. [Substitution](MATHLIB.md#substitution-and-the-heyting-operations) ties these algebras together into the functor Sub : Cᵒᵖ → HeytAlg. Both quantifiers satisfy [Beck–Chevalley](MATHLIB.md#substitution-under-a-universal-quantifier).

### II.6–7 in Lean

[From sieves to sheafification](MATHLIB.md#from-sieves-to-sheafification) compares the guide’s matching families and gluing test with Mathlib. It then uses the same families to describe plus, checks left exact sheafification for set-valued presheaves on a small site, and exhibits every such sheaf as a colimit of sheafified representables. The [closed-sieve classifier](MATHLIB.md#closed-sieves-and-the-sheaf-topos) completes the proof that set-valued sheaves form an elementary topos and brings the logic of II.5 to sheaves.

### What connects the chapters?

In [I.8](claims/I08.md), a map from a representable into a presheaf is determined by one element. In [II.7](claims/II07.md), taking *all* those elements together reconstructs the presheaf. In [II.10](claims/II10.md), the probes become standard simplices. Each simplex of a simplicial set is a map from one such probe. This gives the last chapters a precise way to ask whether partial data extend to a whole simplex.

That last question changes the proof obligation. A universal property often gives a **unique** map. A horn-filling condition can ask for **some** extension. Keeping track of that difference is useful all the way from [cones](claims/I06.md) to [fibrations](claims/II12.md).

### Three places to start

1. **[What information does a graph forget?](claims/I03.md)** Two loops on a single vertex can compose by XOR or OR. Both tables are associative with the same identity. Lean rules out every relabelling that would identify the two compositions. This sharpens the distinction between a graph and the functorial data in Yoneda.
2. **[What does substitution remember?](claims/II03.md)** At length three the splits (0,3) and (1,2) carry the same vector of unit entries. A dependent sum remembers which split was used. Lean computes the forgotten factor and proves that the return map can fail to be injective.
3. **[How far does the pullback argument go?](claims/II12.md)** A square alone cannot produce a lift. Once a lift is available on the original side, a pullback transports it. The companion uses this observation to prove stability for simplicial-set fibrations in Mathlib.

### How to read a row

| Status | Meaning |
|---|---|
| Checked | A linked Lean declaration implements the indicated definition or proves the stated result under the recorded assumptions. |
| Stronger | A linked proof gives a more general result. |
| Refuted | A linked Lean counterexample rules out the reading in that row. Some rows ask about a tempting extension of the text. |
| Open | A formalization task for this companion. It may already have a library proof. |
| Repair | Revisit the argument, scope, notation or hypotheses before formalizing it. The conclusion may still be true. Suggested repairs are review notes. |
| Context | Motivation, an interpretation, or a claim requiring a choice of foundations or model. |

**Lean** in the index combines Checked, Stronger and Refuted. The source ranges refer to the chapters at revision `e2e6452`. Each chapter lists conceptual prerequisites and relevant files in the pinned Mathlib source. Only the three Lean statuses indicate local formal evidence.

### Chapter index

| Chapter | Entries | Lean | Open | Repair | Context |
|---|---:|---:|---:|---:|---:|
| [I.1 · Categories](claims/I01.md) | 9 | 2 | 4 | 2 | 1 |
| [I.2 · Category of Categories](claims/I02.md) | 8 | 2 | 3 | 3 | 0 |
| [I.3 · Homfunctors](claims/I03.md) | 7 | 2 | 2 | 3 | 0 |
| [I.4 · Functor Categories](claims/I04.md) | 8 | 1 | 3 | 3 | 1 |
| [I.5 · Currying and Uncurrying](claims/I05.md) | 8 | 1 | 2 | 4 | 1 |
| [I.6 · Diagonal Functor](claims/I06.md) | 9 | 1 | 5 | 3 | 0 |
| [I.7 · Cartesian Closed Categories](claims/I07.md) | 8 | 0 | 2 | 6 | 0 |
| [I.8 · Presheaves](claims/I08.md) | 8 | 6 | 0 | 0 | 2 |
| [I.9 · Equalizers and Coequalizers](claims/I09.md) | 8 | 2 | 5 | 1 | 0 |
| [I.10 · Algebras and Coalgebras](claims/I10.md) | 9 | 6 | 1 | 2 | 0 |
| [I.11 · Monoids and Comonoids](claims/I11.md) | 11 | 1 | 4 | 6 | 0 |
| [I.12 · Fixed Points](claims/I12.md) | 10 | 5 | 1 | 2 | 2 |
| [II.1 · Comma Categories](claims/II01.md) | 9 | 1 | 4 | 3 | 1 |
| [II.2 · Kan Extensions](claims/II02.md) | 8 | 1 | 4 | 2 | 1 |
| [II.3 · Base Changes](claims/II03.md) | 11 | 11 | 0 | 0 | 0 |
| [II.4 · Locally Cartesian Closed Categories](claims/II04.md) | 11 | 9 | 0 | 2 | 0 |
| [II.5 · Subobject Classifiers](claims/II05.md) | 18 | 16 | 0 | 1 | 1 |
| [II.6 · Sheaves](claims/II06.md) | 10 | 7 | 0 | 2 | 1 |
| [II.7 · Category of Sheaves](claims/II07.md) | 13 | 11 | 0 | 2 | 0 |
| [II.8 · n-Categories](claims/II08.md) | 11 | 1 | 3 | 5 | 2 |
| [II.9 · Homotopies](claims/II09.md) | 10 | 0 | 3 | 5 | 2 |
| [II.10 · Simplicial Sets](claims/II10.md) | 11 | 0 | 1 | 9 | 1 |
| [II.11 · Quasicategories](claims/II11.md) | 11 | 2 | 0 | 6 | 3 |
| [II.12 · Kan Fibrations](claims/II12.md) | 12 | 2 | 2 | 7 | 1 |
| **Total** | **238** | **90** | **49** | **79** | **20** |

### Keeping the inventory useful

Keep the chapter files as the primary prose. Record a proposed correction alongside its source here, including a witness or the missing hypothesis when possible. Keep IDs stable when inserting rows. For example, II.3.08 names the failed inverse claim and II.3.07 records its replacement. A proof of the replacement does not make the original inverse claim true.

When promoting a row to a Lean status, state the exact scope, link a local declaration in a module imported by the build, and update the counts. Run the builds and the checker described in [the plan](MATHLIB.md). The checker validates references and counts. Comparing a theorem’s hypotheses with the prose still takes mathematical review.
