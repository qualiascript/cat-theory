import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! Represent maps subject to equations, then assemble a right adjoint.
The source category needs equalizers for the first two constructions. -/
namespace Guide.Representability
open CategoryTheory Limits
noncomputable section
universe u v w t
variable {D : Type u} [Category.{v} D] {C : Type w} [Category.{t} C]

/-- The presheaf of maps from F into a fixed target. -/
abbrev Maps (F : D ⥤ C) (B : C) := F.op ⋙ yoneda.obj B

variable {F : D ⥤ C} {B : C} {R S : D}

/-- Encode the desired maps by arrows into R. When the image is cut out
by one equation, the equalizer represents precisely the desired maps. -/
theorem byEquation [HasEqualizers D]
    (code : ∀ Z, (F.obj Z ⟶ B) → (Z ⟶ R))
    (nat : ∀ {Z Z'} (f : Z' ⟶ Z) (h : F.obj Z ⟶ B), code Z' (F.map f ≫ h) = f ≫ code Z h)
    (inj : ∀ Z, Function.Injective (code Z))
    (p q : R ⟶ S)
    (valid : ∀ Z (k : Z ⟶ R), (∃ h, code Z h = k) ↔ k ≫ p = k ≫ q) :
    (Maps F B).IsRepresentable := by
  let enc (Z : D) (h : F.obj Z ⟶ B) : Z ⟶ equalizer p q :=
    equalizer.lift (code Z h) ((valid Z _).mp ⟨h, rfl⟩)
  have fac (Z : D) (h : F.obj Z ⟶ B) : enc Z h ≫ equalizer.ι p q = code Z h :=
    equalizer.lift_ι _ _
  have bij (Z : D) : Function.Bijective (enc Z) := by
    constructor
    · intro h k e
      apply inj Z
      rw [← fac, ← fac, e]
    · intro k
      obtain ⟨h, he⟩ := (valid Z (k ≫ equalizer.ι p q)).mpr (by
        rw [Category.assoc, Category.assoc, equalizer.condition])
      exact ⟨h, (cancel_mono (equalizer.ι p q)).mp ((fac _ _).trans he)⟩
  refine Functor.RepresentableBy.isRepresentable (Y := equalizer p q) {
    homEquiv := (Equiv.ofBijective (enc _) (bij _)).symm
    homEquiv_comp := ?_ }
  intro Z Z' f k
  let e := Equiv.ofBijective (enc Z') (bij Z')
  apply (Equiv.ofBijective (enc Z) (bij Z)).symm_apply_eq.mpr
  change f ≫ k = enc Z (F.map f ≫ e.symm k)
  apply (cancel_mono (equalizer.ι p q)).mp
  rw [fac, nat, Category.assoc, ← fac Z']
  exact congrArg (fun a => f ≫ a ≫ equalizer.ι p q) (e.apply_symm_apply k).symm

/-- A natural retraction is represented by the fixed points of its
idempotent on R. -/
theorem byRetraction [HasEqualizers D]
    (code : ∀ Z, (F.obj Z ⟶ B) → (Z ⟶ R))
    (read : ∀ Z, (Z ⟶ R) → (F.obj Z ⟶ B))
    (nat : ∀ {Z Z'} (f : Z' ⟶ Z) (h : F.obj Z ⟶ B), code Z' (F.map f ≫ h) = f ≫ code Z h)
    (rnat : ∀ {Z Z'} (f : Z' ⟶ Z) (k : Z ⟶ R), read Z' (f ≫ k) = F.map f ≫ read Z k)
    (split : ∀ Z h, read Z (code Z h) = h) : (Maps F B).IsRepresentable := by
  refine byEquation code nat (fun Z => Function.LeftInverse.injective (split Z))
    (code R (read R (𝟙 R))) (𝟙 R) ?_
  intro Z k
  rw [← nat, ← rnat, Category.comp_id]
  constructor
  · rintro ⟨h, rfl⟩
    rw [split]
  · exact fun hk => ⟨_, hk⟩

theorem leftAdjoint (G : D ⥤ C) (h : ∀ A, (Maps G A).IsRepresentable) :
    G.IsLeftAdjoint := by
  letI := h
  exact (Adjunction.adjunctionOfEquivRight (F := G) (G_obj := fun A => (Maps G A).reprX)
    (fun _ A => (Maps G A).representableBy.homEquiv.symm)
    (fun _ _ A f g => ((Maps G A).representableBy.comp_homEquiv_symm g f).symm)).isLeftAdjoint

/-- Once maps to B and W are represented, impose the equation h ≫ k = b.
This covers both factoring through a classified mono and commuting with a
projection in a slice. The maps satisfying the equation may live in a
different category from B and W. -/
theorem byRestriction [HasEqualizers D] {E : Type*} [Category E] {G : D ⥤ E} {A : E} {W : C}
    (hB : (Maps F B).IsRepresentable) (hW : (Maps F W).IsRepresentable)
    (inc : ∀ Z, (G.obj Z ⟶ A) → (F.obj Z ⟶ B))
    (nat : ∀ {Z Z'} (f : Z' ⟶ Z) (h : G.obj Z ⟶ A), inc Z' (G.map f ≫ h) = F.map f ≫ inc Z h)
    (inj : ∀ Z, Function.Injective (inc Z))
    (k : B ⟶ W) (b : ∀ Z, F.obj Z ⟶ W)
    (bnat : ∀ {Z Z'} (f : Z' ⟶ Z), F.map f ≫ b Z = b Z')
    (valid : ∀ Z (h : F.obj Z ⟶ B), (∃ a, inc Z a = h) ↔ h ≫ k = b Z) :
    (Maps G A).IsRepresentable := by
  let R := (Maps F B).reprX
  let e := (Maps F B).representableBy
  let d := (Maps F W).representableBy
  let u : F.obj R ⟶ B := e.homEquiv (𝟙 R)
  refine byEquation (fun Z a => e.homEquiv.symm (inc Z a)) ?_
    (fun Z => e.homEquiv.symm.injective.comp (inj Z))
    (d.homEquiv.symm (u ≫ k)) (d.homEquiv.symm (b R)) ?_
  · intro Z Z' f a
    dsimp only
    rw [nat]
    exact (e.comp_homEquiv_symm (inc Z a) f).symm
  · intro Z f
    have ev : e.homEquiv f = F.map f ≫ u := by
      exact (congrArg e.homEquiv (Category.comp_id f).symm).trans (e.homEquiv_comp f (𝟙 R))
    rw [d.comp_homEquiv_symm, d.comp_homEquiv_symm, d.homEquiv.symm.injective.eq_iff]
    change (∃ a, e.homEquiv.symm (inc Z a) = f) ↔ F.map f ≫ u ≫ k = F.map f ≫ b R
    simp only [Equiv.symm_apply_eq, ev, valid, Category.assoc]
    rw [bnat f]

end
end Guide.Representability
