import Mathlib.CategoryTheory.Sites.Sieves
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! II.6. A sieve on X is a subobject of the representable at X.
The inverse sends a mono to its pointwise image. -/
namespace Guide.Descent
open CategoryTheory Opposite Limits
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] {X : C}

/-- Inclusion of sieves agrees with factorization over the representable. -/
theorem inclusion_le (S T : Sieve X) :
    Subobject.mk S.functorInclusion ≤ Subobject.mk T.functorInclusion ↔ S ≤ T := by
  refine ⟨?_, fun h => Subobject.mk_le_mk_of_comm (Sieve.natTransOfLe h)
    (Sieve.natTransOfLe_comm h)⟩
  intro h Y f hf
  let k := Subobject.ofMkLEMk _ _ h
  let t := k.app (op Y) ⟨f, hf⟩
  have ht : t.val = f :=
    congrFun (NatTrans.congr_app (Subobject.ofMkLEMk_comp h) (op Y)) ⟨f, hf⟩
  exact ht ▸ t.property

/-- Each component of a mono is a bijection onto its range. These
bijections commute with restriction, so they recover the original mono. -/
theorem inclusion_range {P : Cᵒᵖ ⥤ Type v} (i : P ⟶ yoneda.obj X) [Mono i] :
    Subobject.mk (Sieve.sieveOfSubfunctor i).functorInclusion = Subobject.mk i := by
  let e : P ⟶ (Sieve.sieveOfSubfunctor i).functor := {
    app := fun Y t => ⟨i.app Y t, t, rfl⟩
    naturality := by
      intro Y Z g
      funext t
      exact Subtype.ext (congrFun (i.naturality g) t) }
  haveI : IsIso e := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Y
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro a b h
      exact (mono_iff_injective (i.app Y)).mp inferInstance (congrArg Subtype.val h)
    · rintro ⟨f, t, rfl⟩
      exact ⟨t, rfl⟩
  exact (Subobject.mk_eq_mk_of_comm _ _ (asIso e) rfl).symm

/-- The order of sieves is exactly the subobject order. -/
def sieveSubobjects (X : C) : Sieve X ≃o Subobject (yoneda.obj X) where
  toFun S := Subobject.mk S.functorInclusion
  invFun U := Sieve.sieveOfSubfunctor U.arrow
  left_inv S := by
    apply le_antisymm
    · rw [← inclusion_le, inclusion_range, Subobject.mk_arrow]
    · rw [← inclusion_le, inclusion_range, Subobject.mk_arrow]
  right_inv U := (inclusion_range U.arrow).trans (Subobject.mk_arrow U)
  map_rel_iff' := inclusion_le _ _

/-- Precomposition of sieves is substitution along the Yoneda image.
At each test object the inverse image consists of arrows h with h ≫ f in S. -/
theorem sieveSubobjects_pullback {Y : C} (f : Y ⟶ X) (S : Sieve X) :
    (Subobject.pullback (yoneda.map f)).obj (sieveSubobjects X S) =
      sieveSubobjects Y (S.pullback f) := by
  let T := S.pullback f
  let k : T.functor ⟶ S.functor := {
    app := fun _ h => ⟨h.val ≫ f, h.property⟩
    naturality := by
      intro A B g
      funext h
      exact Subtype.ext (Category.assoc _ _ _) }
  have w : k ≫ S.functorInclusion = T.functorInclusion ≫ yoneda.map f := rfl
  let lift (s : PullbackCone S.functorInclusion (yoneda.map f)) : s.pt ⟶ T.functor := {
    app := fun A a => ⟨s.snd.app A a, by
      have e : (s.fst.app A a).val = s.snd.app A a ≫ f :=
        congrFun (NatTrans.congr_app s.condition A) a
      change S (s.snd.app A a ≫ f)
      rw [← e]
      exact (s.fst.app A a).property⟩
    naturality := by
      intro A B g
      funext a
      exact Subtype.ext (congrFun (s.snd.naturality g) a) }
  have sq : IsPullback k T.functorInclusion S.functorInclusion (yoneda.map f) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift ?_ (fun _ => rfl) ?_)
    · intro s
      apply (cancel_mono S.functorInclusion).mp
      rw [Category.assoc, w, ← Category.assoc, s.condition]
      rfl
    · intro s m _ h
      exact (cancel_mono T.functorInclusion).mp h
  exact Subobject.pullback_obj_mk sq

end
end Guide.Descent
