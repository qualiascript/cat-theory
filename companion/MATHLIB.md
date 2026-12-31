# Building the guide on Mathlib

## Decision and build

Keep two Lake projects. The [original project](../lakefile.toml) still builds with Lean alone. The [companion](lakefile.toml) depends on the parent by relative path and on Mathlib by release tag. Its [manifest](lake-manifest.json) locks the dependency graph. Both use Lean 4.19.0, matching [Mathlib’s toolchain](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/lean-toolchain). This avoids changing the toolchain while comparing the proofs.

From the repository root, with Lean and Lake available through elan or on PATH, run

```sh
lake build
cd companion
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' Guide/*.lean | sort -u)
lake build
python3 check_inventory.py
```

The first companion build needs network access for the pinned dependencies and cache. Subsequent builds use the local checkout. The cache command limits the download to the imports and their dependencies. The broader [Lean project instructions](https://leanprover-community.github.io/install/project.html) explain Lake and the cache. For a single module use `lake env lean Guide/BaseChange.lean` inside this directory. Open this directory as the Lean project in an editor. Python 3.10 or newer is only needed for the inventory checker.

## What the companion establishes

| Files | Result and scope |
|---|---|
| [Foundations](Guide/Foundations.lean) | Tests transport on hom-sets, functor-category currying, both versions of Lambek’s lemma and the multiplication of an adjunction monad. The two-loop and parallel-arrow counterexamples are independent of the main chapters. |
| [Bridge](Guide/Bridge.lean) | Views a Mathlib category locally as a guide category. Translates a representable probe and verifies that the two Yoneda evaluations agree by definition. Uses Mathlib’s density colimit to detect equality of maps. This adapter is one-way and limited to the data needed here. |
| [Base change](Guide/BaseChange.lean) | Obtains the categorical counit from `Over.mapPullbackAdj`. Computes the forgetful function in families. The slice comparison is now proved below. |
| [Horns](Guide/Horns.lean) | Checks the ordinary nerve and Kan-complex instances for small quasicategories. Proves stability under pullback for a genuine simplicial-set fibration, with arbitrary simplicial universe in that proof. |

### Example of a repair worth keeping

For a family A over Y and g from X to Y, the content of [II.3.07–08](claims/II03.md) is

```text
(Σ_g g* A)(y)  ≃  {x // g x = y} × A(y)
        counit ↘                  ↓ second projection
                                A(y)
```

The equality witness transports an element of A(g x) to A(y). The inverse transports it back. Choosing the same vector with two different split points makes the projection noninjective. If the fiber has exactly one inhabitant the projection is an equivalence. This explains when the original intuition works. Lean checks the splitting, the counterexample and the [singleton case](Guide/LogicExamples.lean).

## From substitution to logic

### II.3. What is a map into a dependent product?

Fix g : X → Y, a family A over Y and a family B over X. For a map h that sends each a in A(g x) to an element of B(x), fix y and a in A(y). Someone asking for a section can hand you any x with a witness p that g x = y. Transport a along p in reverse and apply h at x. This is the forward direction of the second bijection below.

```text
Hom(Σ_g B, A)  ≃  Hom(B, g* A)
Hom(g* A, B)   ≃  Hom(A, Π_g B)
```

In the reverse direction, evaluate the section at x with the reflexive equality g x = g x. One composite reduces immediately. For the other, eliminate p and the same computation applies. [Families](Guide/Families.lean) proves both inverses, both naturality conditions and the two adjunctions using Mathlib’s pointwise category. The indices and values live in the same universe. The construction works for empty fibers too. The product then has one section, the empty function.

[Slices](Guide/Slices.lean) passes between families and maps of types. Flattening a dependent sum identifies it with postcomposition, so uniqueness of right adjoints identifies reindexing with Mathlib’s pullback. The theorem `forgetIndex_apply` computes the actual slice counit after this identification. The result `pullbackPi` supplies the right adjoint to that same pullback functor.

### II.4. Which way does the exponential go?

Let B be a map into Y. Pulling A back along B and then taking a dependent product chooses an A-value for each B-value over y. This gives A^B. As a test, take the fiber of B to be empty and A to be a singleton. The computed exponential is inhabited and its reversal is empty.

[Local closure](Guide/LocalClosure.lean) proves the abstract criterion in both directions for a fixed Y in a category with pullbacks. Given the right adjoints, compose them in reverse order to obtain exponentials. Conversely, work inside D = C/Y. The functor sending A to the projection B × A → B factors through D/1 and D/B. The first slice is equivalent to D, the second to C over the domain of B. Between them, product with B induces a left adjoint by Mathlib’s `Over.postAdjunctionLeft`. This gives the required right adjoint to base change. A terminal object enters separately when recovering finite completeness and closure of the base.

### II.5. What survives when witnesses are hidden?

- [Quantifiers](Guide/Quantifiers.lean) proves ∃_g ⊣ g* ⊣ ∀_g on subobjects when images exist and the slice over Y is cartesian closed. The left side takes an image. The right side restricts Π_g to monos because maps into a subterminal object are unique whenever they exist. For predicates on sets the proof is constructive. Turning pointwise nonemptiness of arbitrary types into a section uses choice in `inhabited_product`.
- [Classifier](Guide/Classifier.lean) proves both directions of representability for the subobject presheaf with a terminal object and pullbacks. The truth arrow comes from the maximal subobject of the terminal object. With cartesian closure, evaluation classifies membership and every relation is its pullback along a unique parameter map.
- [Implication](Guide/Implication.lean) equalizes the characteristic maps of A and A ∧ B. On U those maps agree exactly when U ∧ A = U ∧ A ∧ B, equivalently U ∧ A ≤ B. This gives implication with only a classifier, pullbacks and equalizers over a category with a terminal object. The [finite colimit proof](MATHLIB.md#finite-colimits-from-compatible-predicates) and the image construction supply the other ingredients for the full Heyting algebra.
- [Powers](Guide/Powers.lean) proves the contravariant adjunction by swapping the two inputs, for any fixed target in a cartesian closed category. Preservation of existing colimits does not construct finite colimits. [Logic examples](Guide/LogicExamples.lean) includes the finite-cardinality obstruction to a natural numbers object. The finite-set topos itself is outside this proof.

### Why every elementary topos is locally cartesian closed

[II.5.14](claims/II05.md) closes the gap between the two adjunctions in II.3 and the topos axioms in II.5. Fix g : X → Y and B → X. We need an object Π_g B over Y such that, naturally in Z → Y,

```text
Hom over X (Z ×_Y X, B)  ≃  Hom over Y (Z, Π_g B).
```

The useful trick is to extend **predicates**. An arbitrary function defined on part of an object may have no extension. A predicate on U ↪ V always has one. Represent it by a mono S ↪ U, compose to get S ↪ V, then take the characteristic map into Ω. Restricting back recovers the original predicate.

1. [Fiber inclusion](Guide/FiberInclusion.lean) embeds Z ×_Y X into X × Z. As Z varies over Y, the naturality squares of these inclusions are pullbacks. They remain pullbacks after taking a product with any A. These facts make predicate extension natural in Z.
2. [Predicate extension](Guide/PredicateExtension.lean) uses this to represent predicates on Z ×_Y X. Predicates on X × Z already have a representing object in the slice by ordinary currying and the right adjoint to the forgetful functor. Restricting and extending again gives an idempotent on this object. Its equalizer with the identity represents exactly the predicates on the fiber product.
3. Carrying A through step 2 and currying gives maps into Ω^A. The diagonal of A defines the singleton inclusion A ↪ Ω^A. A map into Ω^A comes from an A-valued map precisely when its composite with the characteristic map of this inclusion is constantly true. [Representability](Guide/Representability.lean) imposes this equation by an equalizer. This works with arbitrary generalized points.
4. [Topos](Guide/Topos.lean) takes A to be the domain of B → X. A second equation requires the composite to X to be the projection. The resulting object represents the desired slice maps. Mathlib assembles the natural bijections into an adjunction. Applying the II.4 criterion gives exponentials in every slice.

Use `Guide.Topos.pullbackAdj` for the adjunction and `Guide.Topos.sliceClosed` for the slice structure with an explicit classifier. The theorem `Guide.Topos.ofFiniteLimits` takes its choice of products from finite limits. The construction uses Lean’s ordinary classical choice to select representing objects. It requires no internal choice principle for the topos, no images and no colimits. Restricting the new right adjoint to subobjects proves `Guide.Topos.universalQuantifier`.

### Images and existential quantification

The equalizer idea in [II.5](claims/II05.md) works a second time. For implication we asked where two particular predicates agree. For the image of f from X to Y we ask where **every pair of predicates agreeing on f** agrees.

1. Restricting predicates along f gives a map Ω^Y → Ω^X. Pull this map back along itself. The resulting object R has projections p and q to Ω^Y. Together they parametrize pairs of predicates with equal restrictions.
2. Transpose the two projections using [the power adjunction](Guide/Powers.lean) to get two maps Y → Ω^R. Their equalizer I ↪ Y contains f because the two restrictions agree by construction.
3. Suppose f factors through another mono M ↪ Y. Its characteristic predicate and constant truth agree on f. They therefore determine a pair in R. The equalizer forces those predicates to agree on I, so I factors through M. This proves minimality. [Images](Guide/Images.lean) packages the construction as Mathlib’s `ImageFactorisation`.

This argument uses the whole object R. It works even when global points do not distinguish maps. In particular, it needs neither a set of all external subobjects nor arbitrary intersections.

For g from X to Y and a predicate represented by i : S ↪ X, take the image of i ≫ g. This forgets the choice of a witness. The universal property gives

```text
∃_g S ≤ T    iff    S ≤ g* T.
```

[Existential](Guide/Existential.lean) makes the derived images available locally to Mathlib’s `Subobject.existsPullbackAdj`. The theorem `exists_mk` identifies the resulting subobject with the explicit equalizer above. The theorem `quantifiersOfFiniteLimits` supplies both quantifiers and images from just the elementary topos axioms.

There is also a connection to the earlier proof of local closure. Taking an image and then pulling back, or pulling back and then taking an image, gives two left adjoints to the same functor. Its action takes the dependent product of the underlying mono. Uniqueness of left adjoints gives stability of images. This yields the Beck–Chevalley law for substitution and the rule for moving an independent condition T outside the quantifier, known as Frobenius reciprocity.

```text
∃_g (S ∧ g* T) = (∃_g S) ∧ T
```

### Finite colimits from compatible predicates

The hom-set calculation in [II.5.06](claims/II05.md) gives exactly the transposition we need. The subtlety is that the power functor from Cᵒᵖ to C is the **right** adjoint in [`powerAdj`](Guide/Powers.lean#L27). Even preservation of colimits would only cover diagrams in the image of that functor. How can we start with an arbitrary diagram F in C?

1. Form the limit L of the reversed diagram of powers Ω^(F j). Its projections record predicates compatible along the arrows of F. Transposing them gives a cocone F j → Ω^L. A cocone with target Ω^A transposes to a cone with vertex A, giving A → L and hence an extension Ω^L → Ω^A.
2. The extension can have extra freedom. In sets, take a diagram with a single singleton and only its identity arrow. L has two elements, so Ω^L has four. The evaluation leg hits just one of them. Its image is the desired singleton.
3. For a general diagram take the **joint image** I ↪ Ω^L of the evaluation legs. [CompatiblePredicates](Guide/CompatiblePredicates.lean) constructs it without assuming a coproduct. In the image proof above, replace restriction along one arrow by simultaneous restriction Ω^(Ω^L) → L. The same pullback and equalizer give the smallest subobject containing every leg. Two maps out of I agreeing on the legs are equal because their equalizer would also contain all the legs.
4. For an arbitrary target A, compose the given cocone with the singleton mono A ↪ Ω^A and use step 1. The extension lands in the singleton subobject on every leg, so it does so on I by minimality. This gives the required map I → A. Step 3 proves uniqueness.

[FiniteColimits](Guide/FiniteColimits.lean) packages this as a Mathlib `ColimitCocone`. Finiteness enters when we supply L. More generally, `colimitsOfOppositeLimits` gives colimits of any shape J for which the topos has limits of shape Jᵒᵖ. The empty diagram gives the initial object and a discrete pair gives binary coproducts.

For [II.5.07–08](claims/II05.md), take the image of a copairing for the join. The initial arrow into X gives bottom since cartesian closure makes that arrow monic. Together with the earlier implication proof, [`subobjectLogic`](Guide/FiniteColimits.lean#L71) constructs a Heyting algebra on Subobject X from the elementary topos axioms.

### Substitution and the Heyting operations

[II.5.17](claims/II05.md) completes the functor proposed at the start of the chapter’s discussion of Heyting algebras. An arrow g from X to Y takes a predicate on Y to a predicate on X by pullback. This is why [`Sub`](Guide/Substitution.lean#L76) starts at Cᵒᵖ.

Since ∃_g ⊣ g*, substitution preserves meets and truth. Since g* ⊣ ∀_g, it preserves joins and falsehood. Implication needs one more step. For A and B on Y, test against any S on X.

```text
S ≤ g*(A ⇒ B)    iff    ∃_g S ≤ A ⇒ B         by ∃_g ⊣ g*
                 iff    (∃_g S) ∧ A ≤ B       by implication
                 iff    ∃_g (S ∧ g* A) ≤ B    by Frobenius
                 iff    S ∧ g* A ≤ g* B       by ∃_g ⊣ g*
                 iff    S ≤ (g* A ⇒ g* B)     by implication
```

Thus g*(A ⇒ B) = (g* A ⇒ g* B). Taking B to be false gives preservation of negation. [`substitution`](Guide/Substitution.lean#L31) bundles these laws as a Mathlib `HeytingHom`. The identity and composition laws are the usual pullback laws on subobjects. [`Sub_forget`](Guide/Substitution.lean#L89) proves by reflexivity that forgetting the algebra structure recovers the presheaf represented by Ω in II.5.02.

To use the logical notation on ordinary subobjects, enable the derived algebra locally. For example, after importing `Guide` the simplifier can push substitution through a compound formula.

```lean
open CategoryTheory Limits Guide.Topos
attribute [local instance] subobjectLogic

example {C : Type*} [Category C] [HasFiniteLimits C] [ChosenFiniteProducts C]
    [CartesianClosed C] [HasClassifier C] {X Y : C} (g : X ⟶ Y) (A B : Subobject Y) :
    (Guide.Topos.Sub C).map g.op (A ⇨ Bᶜ) =
      ((Subobject.pullback g).obj A ⇨ ((Subobject.pullback g).obj B)ᶜ) := by
  simp
```

### Substitution under a universal quantifier

Fix a pullback square and a predicate A on X.

```text
P ──s──▶ X
│        │
q        f
│        │
▼        ▼
Z ──g──▶ Y
```

To prove g* ∀_f A = ∀_q s* A, test both predicates against an arbitrary T on Z. The middle step is the [existential Beck–Chevalley law](Guide/Existential.lean#L70) with the two directions of the square exchanged.

```text
T ≤ g* ∀_f A   iff   ∃_g T ≤ ∀_f A
               iff   f* ∃_g T ≤ A
               iff   ∃_s q* T ≤ A
               iff   q* T ≤ s* A
               iff   T ≤ ∀_q s* A
```

[Universal](Guide/Universal.lean) uses the same dependent product as the earlier quantifier construction. The proof works in every elementary topos.

## From sieves to sheafification

### II.6. What does a matching family determine?

A sieve S on X selects arrows into X and is closed under precomposition. Thus it selects a subpresheaf of the representable yX. Conversely, take a mono into yX and collect the arrows in the image of each component. The components are injective, so each maps bijectively onto its image. [SieveSubobjects](Guide/SieveSubobjects.lean) assembles these bijections into an isomorphism over yX and proves the order isomorphism between sieves and subobjects. For f from Y to X, the pullback consists of arrows h into Y for which h ≫ f belongs to S. This identifies sieve restriction with substitution along y(f).

The guide’s [matching family](../CatTheory/Sieves.lean#L88) assigns a section to each arrow of S. The restriction equation says precisely that these assignments give a natural transformation S → P. By Yoneda, a section over X amounts to a map yX → P. Hence the gluing test asks whether restriction

```text
Hom(yX, P) → Hom(S, P)
```

is bijective. [Gluing](Guide/Gluing.lean) proves this for a single sieve and compares the test on all covers with Mathlib’s sheaf condition. It checks both extremes. Every presheaf glues over a maximal sieve. If every sieve covers, the empty family forces exactly one section over each object.

### II.7. What changes after one application of plus?

For a small site and set-valued presheaf P, [Plus](Guide/Plus.lean) identifies the guide’s matching families with the compatible tuples used by Mathlib. Every section of P⁺ has a representative on a cover. Two representatives give the same section precisely when they agree on some common covering refinement.

One application gives separation, so two sections that agree locally coincide. To get existence of amalgamations, use Mathlib’s theorem that plus sends a separated presheaf to a sheaf. The resulting P⁺⁺ passes the guide’s gluing test on **every** cover. The maximal sieve alone would have passed before either application.

[Sheafification](Guide/Sheafification.lean) specializes Mathlib’s left exactness and adjunction results to this double-plus construction. Every map P → F into a sheaf factors uniquely through the unit P → P⁺⁺. That unit is invertible precisely when P was already a sheaf.

[SheafDensity](Guide/SheafDensity.lean) needs only the left adjoint to inclusion. Present the underlying presheaf of F as a colimit of representables indexed by its category of elements taken oppositely. The left adjoint preserves that colimit. Its counit identifies the new vertex with F, giving a presentation by **sheafified** representables even on sites where representables fail the sheaf condition.

### Closed sieves and the sheaf topos

The question in [II.7.11](claims/II07.md) is why the classifier for sheaves uses **closed** sieves. Fix a mono i from F to G and a section x of G over X. Its truth value records where x belongs to F.

```text
χᵢ(x) = { f : Y → X  |  there is a y in F(Y) with i_Y(y) = x restricted along f }
```

Restricting x pulls this sieve back. Now suppose the restriction along f lifts on a covering sieve of Y. The local lifts agree on overlaps because i is injective at each stage. They glue in F, and their image agrees with the original restriction by separation in G. Thus f itself belongs to χᵢ(x). This is precisely J-closedness.

Mathlib proves that the presheaf of closed sieves is a sheaf. [SheafClassifier](Guide/SheafClassifier.lean) gives it the remaining classifier data. Truth selects the maximal sieve. A section has maximal truth value exactly when it lifts through i, as one sees by testing the identity arrow. Factoring through the pointwise range gives the pullback square. For uniqueness, evaluate any competing square at each stage. An arrow belongs to a sieve exactly when restriction along that arrow is maximal, so the square determines the entire sieve.

[SheafTopos](Guide/SheafTopos.lean) combines this classifier with Mathlib’s finite limits and cartesian closure. The inclusion preserves exponentials. In fact, for any presheaf A and sheaf G, the presheaf exponential G^A is a sheaf. The proof uses the fact that sheafification preserves binary products. The theorem `elementaryTopos` takes only the base category and a Grothendieck topology. For object and arrow universes u and v it uses sheaves valued in `Type (max u v)`. The functor `subobjects` specializes the Heyting algebra construction of II.5 to these sheaves.

On a small site, write a for sheafification. The following bijections explain the relation to the sieve calculation in II.6.

```text
J-closed sieves on X  ≃  Hom(yX, Ωⱼ)  ≃  Hom(a(yX), Ωⱼ)  ≃  Sub(a(yX))
```

The first hom-set is in presheaves and the second is in sheaves. Yoneda gives the first bijection, the reflection adjunction gives the second and the classifier gives the third. The theorem `closedSieveEquiv_pullback` checks that these bijections respect restriction along every arrow. This works even when yX itself fails the sheaf condition.

## Order of work

The chapter numbers remain the reading order. Use the following order for shared definitions and proofs. The “Builds on” links in the inventory are conceptual dependencies. They do not require importing a chapter wholesale.

| Pass | Chapters | Mathlib interfaces and completion test |
|---|---|---|
| 1. Arrows and probes | I.1–5, I.8 | Use `CategoryTheory.Category`, `Iso`, `Functor`, `NatTrans`, `Functor.hom`, `currying` and `yonedaEquiv`. Check variance at a single arrow. Reconstruct both transformations from identity components and compare the guide's recovered isomorphism. |
| 2. Universal properties | I.6–7, I.9, II.1–2 | Use cones, `IsLimit`, `IsColimit`, `Over`, `Adjunction` and `Functor.IsLeftKanExtension`. Recover products from a discrete pair and equalizers from a parallel pair. Then port the proof for arbitrary H in the [existing Kan file](../CatTheory/Kan.lean) and derive the dual. |
| 3. Computation | I.10–12 | Package the existing tree layer as a Mathlib endofunctor. Supply `IsInitial` and `IsTerminal` from fold and unfold uniqueness. Use `Adjunction.toMonad` for state. Instantiate the guide's evaluation laws from cartesian closure. Keep term conversion separate from termination. |
| 4. Indexed logic | II.3–5 | Both adjunctions, the local closure criterion and local closure of elementary topoi are checked. Images, both quantifiers, finite colimits and the Heyting-algebra-valued subobject functor follow from the elementary topos axioms. |
| 5. Descent | II.6–7 | Sieve substitution, gluing, both extreme topologies and density are checked. The small-site construction connects matching families to double plus and left exact sheafification. The closed-sieve classifier completes the elementary topos proof. |
| 6. Higher structure | II.8–12 | Use bicategories for interchange, then paths modulo endpoint-fixed homotopy for the fundamental groupoid. Specialize density to simplicial sets. Compare inner and outer horns on the walking-arrow nerve. Use explicit paths for higher identity questions. |

**Recommended next proof.** Compute the Heyting operations on closed sieves. In particular, show how taking the J-closure of a union computes disjunction, then test excluded middle on a concrete site.

## Interfaces and limits

- Keep new results in namespace `Guide`. Write public categorical statements with Mathlib types. Keep translations of existing structures local. Opening the guide's notation and Mathlib's notation together can make the identical arrow symbols refer to different classes.
- The guide’s `f . g` reads as Mathlib’s `f ≫ g`. Functor composition is `F ⋙ G`. Use `≃` for equivalences of types, `≅` for categorical isomorphisms and `≌` for equivalences of categories. Use equality for the unique mediating map.
- Declare object and hom universes separately. In [the bridge](Guide/Bridge.lean), `C : Type u` has `Category.{v} C` in Mathlib and `CatTheory.Category.{u,v} C` in the guide. The presheaf values there are in `Type v`. Generalizing universe levels requires explicit lifts where appropriate.
- Prefer narrow imports and inspect the tagged source linked from each chapter. Check the direction, assumptions and conclusion of any reused declaration. No global equivalence of the two libraries is assumed. Keep the original project as the executable, dependency-free reference.
- For II.8–12, distinguish definitions in a model from an equivalence between models. Native Lean equality is proof-irrelevant. An explicit path type can model different loops. Univalence, a universe of small fibrations, higher inductive eliminators and the semantics of infinity-topoi each need separate specifications. The pilot proves none of those large claims.
