import Guide.Gluing
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-! II.7. Use the original matching families as representatives for
Mathlib's plus construction on a small site. -/
namespace Guide.Bridge
open CategoryTheory Opposite GrothendieckTopology
attribute [local instance] asGuide Types.instFunLike Types.instConcreteCategory
noncomputable section
universe u
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {X : C} (P : Cᵒᵖ ⥤ Type u)

/-- Matching on a covering sieve is the overlap condition in the
multiequalizer used to construct the plus functor. -/
def matchingEquiv (S : J.Cover X) :
    CatTheory.Psh.Matching (restrict P) (sieveEquiv X S.1) ≃ Meq P S where
  toFun m := by
    let x : Presieve.FamilyOfElements P S.1.arrows := fun _ f hf => m.val f hf
    have h := (Presieve.compatible_iff_sieveCompatible x).mpr
      (fun _ _ f g hf => m.compat f hf g)
    exact ⟨fun I => x I.f I.hf, fun I => h I.r.g₁ I.r.g₂ I.fst.hf I.snd.hf I.r.w⟩
  invFun x := by
    let y : Presieve.FamilyOfElements P S.1.arrows := fun Y f hf => x ⟨Y, f, hf⟩
    have h : y.Compatible := by
      intro Y Z W g k f i hf hi w
      exact x.2 { fst := ⟨Y, f, hf⟩, snd := ⟨Z, i, hi⟩, r := ⟨W, g, k, w⟩ }
    exact ⟨fun f hf => y f hf, fun f hf g =>
      (Presieve.compatible_iff_sieveCompatible y).mp h f g hf⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every section of P⁺ is represented by one of the guide's families. -/
theorem plus_rep (x : (J.plusObj P).obj (op X)) :
    ∃ (S : J.Cover X) (m : CatTheory.Psh.Matching (restrict P) (sieveEquiv X S.1)),
      x = Plus.mk (matchingEquiv P S m) := by
  obtain ⟨S, y, rfl⟩ := Plus.exists_rep (J := J) (P := P) x
  exact ⟨S, (matchingEquiv P S).symm y, by rw [Equiv.apply_symm_apply]⟩

/-- Two representatives agree exactly when their values coincide on
every arrow of some common covering refinement. -/
theorem plus_eq {S T : J.Cover X}
    (m : CatTheory.Psh.Matching (restrict P) (sieveEquiv X S.1))
    (n : CatTheory.Psh.Matching (restrict P) (sieveEquiv X T.1)) :
    Plus.mk (matchingEquiv P S m) = Plus.mk (matchingEquiv P T n) ↔
      ∃ (W : J.Cover X) (a : W ⟶ S) (b : W ⟶ T), ∀ I : W.Arrow,
        m.val I.f (leOfHom a _ I.hf) = n.val I.f (leOfHom b _ I.hf) := by
  rw [Plus.eq_mk_iff_exists]
  refine exists_congr fun W => exists_congr fun a => exists_congr fun b => ?_
  exact ⟨fun e I => congrFun (congrArg Subtype.val e) I, fun h => Meq.ext _ _ h⟩

/-- After one plus, local equality implies equality. -/
theorem plus_separated (S : J.Cover X) (x y : (J.plusObj P).obj (op X))
    (h : ∀ {Y : C} (f : Y ⟶ X), S f → (J.plusObj P).map f.op x = (J.plusObj P).map f.op y) :
    x = y :=
  Plus.sep P S x y (fun I => h I.f I.hf)

/-- After two applications every matching family on a cover glues uniquely. -/
theorem doublePlus_glues (S : J.Cover X) :
    CatTheory.Psh.Glues (restrict (J.plusObj (J.plusObj P))) (sieveEquiv X S.1) :=
  (isSheaf_iff_glues J _).mp (Plus.isSheaf_plus_plus J P) _ S.2

end
end Guide.Bridge
