import Guide.Images

/-! II.5.06. A limit of power objects gives a cocone that extends all
compatible families of maps to power objects. The joint image of a
cocone is constructed by testing pairs of predicates on all its legs. -/
namespace Guide.CompatiblePredicates
open CategoryTheory Limits Opposite
open Guide.Powers
noncomputable section
universe u v w t
variable {C : Type u} [Category.{v} C] [ChosenFiniteProducts C] [CartesianClosed C]
variable {J : Type w} [Category.{t} J] {F : J ⥤ C} {W : C}

/-- Restriction reverses the arrows of the diagram. -/
abbrev diagram (W : C) (F : J ⥤ C) := F.op ⋙ power W

/-- A family of maps to a power object transposes to a cone. -/
def transpose {A : C} (h : ∀ j, F.obj j ⟶ A ⟹ W)
    (w : ∀ {j k} (f : j ⟶ k), F.map f ≫ h k = h j) : Cone (diagram W F) where
  pt := A
  π := {
    app := fun j => swap (h j.unop)
    naturality := by
      intro j k f
      change 𝟙 A ≫ swap (h k.unop) = swap (h j.unop) ≫ (pre (F.map f.unop)).app W
      rw [Category.id_comp, ← swap_natural, w] }

/-- Each leg evaluates a compatible predicate at the given diagram object. -/
def evaluation (W : C) (F : J ⥤ C) [HasLimit (diagram W F)] : Cocone F where
  pt := limit (diagram W F) ⟹ W
  ι := {
    app := fun j => swap (limit.π (diagram W F) (op j))
    naturality := by
      intro j k f
      erw [Functor.const_obj_map, Category.comp_id]
      have h : limit.π (diagram W F) (op k) ≫ (pre (F.map f)).app W =
          limit.π (diagram W F) (op j) := limit.w _ f.op
      apply Function.LeftInverse.injective (g := swap) (f := swap) swap_swap
      rw [swap_natural, swap_swap, swap_swap]
      exact h }

/-- Any cocone into a power object factors through evaluation. At this
stage the factorization need not be unique. -/
theorem extendPower [HasLimit (diagram W F)] {A : C}
    (h : ∀ j, F.obj j ⟶ A ⟹ W) (w : ∀ {j k} (f : j ⟶ k), F.map f ≫ h k = h j) :
    ∃ l : (evaluation W F).pt ⟶ A ⟹ W, ∀ j, (evaluation W F).ι.app j ≫ l = h j := by
  let c := transpose h w
  let a : A ⟶ limit (diagram W F) := limit.lift _ c
  refine ⟨(pre a).app W, fun j => ?_⟩
  change swap (limit.π (diagram W F) (op j)) ≫ (pre a).app W = _
  have e : a ≫ limit.π (diagram W F) (op j) = swap (h j) := limit.lift_π c (op j)
  rw [← swap_natural, e, swap_swap]

/-- Restrict a predicate on the vertex of a cocone to each of its legs. -/
def restriction (W : C) [HasLimit (diagram W F)] (c : Cocone F) :
    (c.pt ⟹ W) ⟶ limit (diagram W F) :=
  limit.lift (diagram W F) {
    pt := c.pt ⟹ W
    π := {
      app := fun j => (pre (c.ι.app j.unop)).app W
      naturality := by
        intro j k f
        change 𝟙 _ ≫ (pre (c.ι.app k.unop)).app W =
          (pre (c.ι.app j.unop)).app W ≫ (pre (F.map f.unop)).app W
        rw [Category.id_comp, ← c.w f.unop, pre_map]
        rfl } }

theorem restriction_π (W : C) [HasLimit (diagram W F)] (c : Cocone F) (j : J) :
    restriction W c ≫ limit.π (diagram W F) (op j) = (pre (c.ι.app j)).app W :=
  by unfold restriction; exact limit.lift_π _ _

variable [HasFiniteLimits C] (K : Classifier C)

/-- A subobject containing all the legs of c. Predicates on the original
vertex that agree on the legs agree everywhere on this subobject. -/
structure JointImage (K : Classifier C) (c : Cocone F) where
  cocone : Cocone F
  inclusion : cocone.pt ⟶ c.pt
  [mono : Mono inclusion]
  fac (j : J) : cocone.ι.app j ≫ inclusion = c.ι.app j
  agree (p q : c.pt ⟶ K.Ω) (h : ∀ j, c.ι.app j ≫ p = c.ι.app j ≫ q) :
    inclusion ≫ p = inclusion ≫ q

attribute [instance] JointImage.mono

/-- Generalize the two tests from the image of one map to the image of
a cocone. Only the limit of the reversed power diagram is needed here. -/
def jointImage [HasLimit (diagram K.Ω F)] (c : Cocone F) : JointImage K c := by
  let r := restriction K.Ω c
  let p := pullback.fst r r
  let q := pullback.snd r r
  let m := equalizer.ι (swap p) (swap q)
  have eq (j : J) : c.ι.app j ≫ swap p = c.ι.app j ≫ swap q := by
    apply (Images.test_iff _ _ _).mpr
    rw [← restriction_π, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ limit.π (diagram K.Ω F) (op j)) (pullback.condition (f := r) (g := r))
  let d : Cocone F := {
    pt := equalizer (swap p) (swap q)
    ι := {
      app := fun j => equalizer.lift _ (eq j)
      naturality := by
        intro j k f
        apply (cancel_mono m).mp
        change (F.map f ≫ equalizer.lift _ (eq k)) ≫ m =
          (equalizer.lift _ (eq j) ≫ 𝟙 _) ≫ m
        rw [Category.comp_id, Category.assoc]
        simp only [m, equalizer.lift_ι, c.w] } }
  refine { cocone := d, inclusion := m, fac := fun j => equalizer.lift_ι _ (eq j), agree := ?_ }
  intro a b h
  have w : Images.name a ≫ r = Images.name b ≫ r := by
    apply limit.hom_ext
    intro j
    change (Images.name a ≫ restriction K.Ω c) ≫ limit.π _ (op j.unop) =
      (Images.name b ≫ restriction K.Ω c) ≫ limit.π _ (op j.unop)
    rw [Category.assoc, Category.assoc, restriction_π, Images.name_pre, Images.name_pre, h]
  let t := pullback.lift _ _ w
  have hp : t ≫ p = Images.name a := pullback.lift_fst _ _ w
  have hq : t ≫ q = Images.name b := pullback.lift_snd _ _ w
  have e := (Images.test_iff m p q).mp (equalizer.condition _ _)
  apply Images.name_injective
  rw [← Images.name_pre, ← Images.name_pre, ← hp, ← hq, Category.assoc, Category.assoc]
  exact congrArg (t ≫ ·) e

namespace JointImage
variable {K} {c : Cocone F} (I : JointImage K c)

omit [CartesianClosed C] [HasFiniteLimits C] in
/-- If every leg lands in a subobject, so does their joint image.
Compare the characteristic predicate of the subobject with truth. -/
theorem factors {A B : C} (i : A ⟶ B) [Mono i] (f : c.pt ⟶ B)
    (h : ∀ j, ∃ k, k ≫ i = c.ι.app j ≫ f) :
    ∃ k, k ≫ i = I.inclusion ≫ f := by
  rw [PredicateExtension.factors K, Category.assoc]
  have w := I.agree (f ≫ K.χ i) (terminal.from c.pt ≫ K.truth) (by
    intro j
    erw [← Category.assoc, ← Category.assoc, terminal.comp_from]
    exact (PredicateExtension.factors K i _).mp (h j))
  rw [← Category.assoc I.inclusion (terminal.from _), terminal.comp_from] at w
  exact w

omit [CartesianClosed C] in
/-- The new legs are jointly epic. Their equalizer test works for
arbitrary targets, including those with too few global points. -/
theorem hom_ext {A : C} (f g : I.cocone.pt ⟶ A)
    (h : ∀ j, I.cocone.ι.app j ≫ f = I.cocone.ι.app j ≫ g) : f = g := by
  let e := equalizer.ι f g
  obtain ⟨a, ha⟩ := I.factors (e ≫ I.inclusion) (𝟙 c.pt) (fun j => by
    refine ⟨equalizer.lift _ (h j), ?_⟩
    erw [← Category.assoc, Category.comp_id]
    exact (congrArg (· ≫ I.inclusion) (equalizer.lift_ι _ (h j))).trans (I.fac j))
  have he : a ≫ e = 𝟙 _ := by
    apply (cancel_mono I.inclusion).mp
    rw [Category.assoc, ha, Category.comp_id, Category.id_comp]
  calc
    f = (a ≫ e) ≫ f := by rw [he, Category.id_comp]
    _ = (a ≫ e) ≫ g := by rw [Category.assoc, Category.assoc, equalizer.condition]
    _ = g := by rw [he, Category.id_comp]

end JointImage
end
end Guide.CompatiblePredicates
