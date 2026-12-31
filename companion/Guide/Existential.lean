import Guide.Images
import Guide.Topos
import Guide.Implication

/-! II.5.09. The two quantifiers on subobjects of an elementary topos.
Use the derived images locally so that importing this file does not
change image choices in other developments. -/
namespace Guide.Topos
open CategoryTheory Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
  [ChosenFiniteProducts C] [CartesianClosed C] [HasClassifier C]
variable {X Y Z P : C}

theorem hasImages (C : Type u) [Category.{v} C] [HasFiniteLimits C]
    [ChosenFiniteProducts C] [CartesianClosed C] [HasClassifier C] : HasImages C := by
  obtain ⟨K⟩ := HasClassifier.exists_classifier (C := C)
  exact Images.hasImages K

attribute [local instance] hasImages

/-- Existential quantification takes the image after postcomposition. -/
def existsAlong (g : X ⟶ Y) : Subobject X ⥤ Subobject Y := Subobject.exists g

def existsAdj (g : X ⟶ Y) : existsAlong g ⊣ Subobject.pullback g :=
  Subobject.existsPullbackAdj g

/-- This computes the existential on a mono using the explicit equalizer
in Images, independently of Mathlib's chosen representative of the image. -/
theorem exists_mk (K : Classifier C) (g : X ⟶ Y) {A : C} (i : A ⟶ X) [Mono i] :
    (existsAlong g).obj (Subobject.mk i) = Subobject.mk (Images.candidate K (i ≫ g)).m := by
  let h := Image.isImage (i ≫ g)
  let h' := (Images.factorisation K (i ≫ g)).isImage
  exact Subobject.mk_eq_mk_of_comm (image.ι (i ≫ g)) _ (h.isoExt h') (h.isoExt_hom_m h')

theorem exists_le (g : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    (existsAlong g).obj S ≤ T ↔ S ≤ (Subobject.pullback g).obj T :=
  let e := (existsAdj g).homEquiv S T
  ⟨fun h => leOfHom (e (homOfLE h)), fun h => leOfHom (e.symm (homOfLE h))⟩

/-- The two adjoints to substitution with only the elementary topos axioms. -/
theorem quantifiers (g : X ⟶ Y) :
    ∃ E A : Subobject X ⥤ Subobject Y,
      Nonempty (E ⊣ Subobject.pullback g) ∧ Nonempty (Subobject.pullback g ⊣ A) := by
  obtain ⟨K⟩ := HasClassifier.exists_classifier (C := C)
  exact ⟨_, _, ⟨existsAdj g⟩, ⟨Quantifiers.forallAdj (pullbackAdj g K)⟩⟩

/-- The image reflector commutes with base change. Both composites are
left adjoint to taking the dependent product of an underlying mono. -/
def imagePullbackIso (g : Z ⟶ Y) :
    MonoOver.image ⋙ MonoOver.pullback g ≅ Over.pullback g ⋙ MonoOver.image := by
  let adj := pullbackAdj g (HasClassifier.exists_classifier (C := C)).some
  let restricted : MonoOver.pullback g ⊣ Quantifiers.allOver adj :=
    adj.restrictFullyFaithful (MonoOver.fullyFaithfulForget Y)
      (MonoOver.fullyFaithfulForget Z) (Iso.refl _) (Iso.refl _)
  exact (MonoOver.imageForgetAdj.comp restricted).leftAdjointUniq
    (adj.comp MonoOver.imageForgetAdj)

theorem image_pullback {f : X ⟶ Y} {g : Z ⟶ Y} {s : P ⟶ X} {q : P ⟶ Z}
    (sq : IsPullback s q f g) :
    (Subobject.pullback g).obj (Subobject.mk (image.ι f)) = Subobject.mk (image.ι q) := by
  let e : (Over.pullback g).obj (Over.mk f) ≅ Over.mk q :=
    Over.isoMk sq.isoPullback.symm sq.isoPullback_inv_snd
  let a := (imagePullbackIso g).app (Over.mk f) ≪≫ MonoOver.image.mapIso e
  exact (MonoOver.isIso_iff_subobjectMk_eq a.hom).mp inferInstance

/-- Substituting after quantification gives the same subobject as
quantifying the substituted predicate along the pulled-back map. -/
theorem beckChevalley {f : X ⟶ Y} {g : Z ⟶ Y} {s : P ⟶ X} {q : P ⟶ Z}
    (sq : IsPullback s q f g) (S : Subobject X) :
    (Subobject.pullback g).obj ((existsAlong f).obj S) =
      (existsAlong q).obj ((Subobject.pullback s).obj S) := by
  obtain ⟨A, i, hi, rfl⟩ := Subobject.mk_surjective S
  have top := IsPullback.of_hasPullback i s
  rw [Subobject.pullback_obj_mk top]
  exact image_pullback (top.paste_vert sq)

/-- Quantifying the entire domain gives the image of the map itself. -/
theorem exists_top (f : X ⟶ Y) :
    (existsAlong f).obj ⊤ = Subobject.mk (image.ι f) := by
  rw [← Subobject.mk_eq_top_of_isIso (𝟙 X)]
  change Subobject.mk (image.ι (𝟙 X ≫ f)) = _
  exact congrArg (fun k : X ⟶ Y => Subobject.mk (image.ι k)) (Category.id_comp f)

theorem exists_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Subobject X) :
    (existsAlong (f ≫ g)).obj S = (existsAlong g).obj ((existsAlong f).obj S) := by
  apply eq_of_forall_ge_iff
  intro T
  rw [exists_le, exists_le, exists_le, Subobject.pullback_comp]

/-- Restricting an existential to T amounts to requiring T of the
witness's image. This is Frobenius reciprocity. -/
theorem frobenius (f : X ⟶ Y) (S : Subobject X) (T : Subobject Y) :
    (existsAlong f).obj (S ⊓ (Subobject.pullback f).obj T) =
      (existsAlong f).obj S ⊓ T := by
  let s := pullback.fst f T.arrow
  let q := pullback.snd f T.arrow
  have sq : IsPullback s q f T.arrow := IsPullback.of_hasPullback _ _
  have h : (Subobject.pullback f).obj T ⊓ S =
      (existsAlong s).obj ((Subobject.pullback s).obj S) := by
    change _ = (Subobject.exists s).obj _
    rw [Subobject.exists_iso_map]
    have w : (Subobject.pullback f).obj T = Subobject.mk s := by
      simpa only [Subobject.mk_arrow] using Subobject.pullback_obj_mk sq.flip
    rw [w]
    exact Subobject.inf_eq_map_pullback (MonoOver.mk' s) S
  rw [inf_comm S, h, ← exists_comp, sq.w, exists_comp, ← beckChevalley sq]
  change (Subobject.exists T.arrow).obj _ = _
  rw [Subobject.exists_iso_map, Classification.restrict_inf, inf_comm]

/-- Use just the products provided by finite limits in the base. -/
theorem quantifiersOfFiniteLimits {D : Type u} [Category.{v} D] [HasFiniteLimits D]
    [HasClassifier D] (closed : @CartesianClosed D _ (ChosenFiniteProducts.ofFiniteProducts D))
    {A B : D} (g : A ⟶ B) :
    HasImages D ∧ ∃ E U : Subobject A ⥤ Subobject B,
      Nonempty (E ⊣ Subobject.pullback g) ∧ Nonempty (Subobject.pullback g ⊣ U) := by
  letI := ChosenFiniteProducts.ofFiniteProducts D
  letI : CartesianClosed D := closed
  exact ⟨hasImages D, quantifiers g⟩

end
end Guide.Topos
