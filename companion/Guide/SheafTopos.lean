import Guide.SheafClassifier
import Guide.Sheafification
import Guide.Substitution
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Closed.Types

/-! II.7.11. Sheaves of types on a site form an elementary topos.
Use the universe containing both objects and arrows of the site.
The last section specializes to a small site so Yoneda is type-valued
in that same universe. -/
namespace Guide.SheafLogic
open CategoryTheory Limits Opposite
attribute [local instance] Types.instFunLike Types.instConcreteCategory
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Left exact sheafification makes sheaves an exponential ideal.
In particular the inclusion takes the sheaf exponential to the
presheaf exponential, up to the canonical isomorphism. -/
def exponentialIso (F G : Sheaf J (Type (max u v))) :
    (F ⟹ G).val ≅ (F.val ⟹ G.val) :=
  (exponentialIdealReflective (sheafToPresheaf J (Type (max u v))) F.val).app G

/-- Even the exponent A may be an arbitrary presheaf when the target is a sheaf. -/
theorem exponential_isSheaf (A : Cᵒᵖ ⥤ Type (max u v)) (G : Sheaf J (Type (max u v))) :
    Presheaf.IsSheaf J (A ⟹ G.val) := by
  let i := sheafToPresheaf J (Type (max u v))
  obtain ⟨H, ⟨e⟩⟩ := ExponentialIdeal.exp_closed (i.obj_mem_essImage G) A
  exact (Presheaf.isSheaf_of_iso_iff e).mp H.cond

/-- All three elementary topos axioms, with no assumptions on the site
beyond its category and Grothendieck topology. -/
theorem elementaryTopos :
    HasFiniteLimits (Sheaf J (Type (max u v))) ∧
    Nonempty (CartesianClosed (Sheaf J (Type (max u v)))) ∧
    HasClassifier (Sheaf J (Type (max u v))) :=
  ⟨inferInstance, ⟨inferInstance⟩, hasClassifier J⟩

/-- Apply the indexed logic of II.5 to the category of sheaves. -/
def subobjects : (Sheaf J (Type (max u v)))ᵒᵖ ⥤ HeytAlg.{max (u+1) (v+1)} := by
  letI := hasClassifier J
  exact Topos.Sub _

section SmallSite
variable {D : Type u} [SmallCategory D] (K : GrothendieckTopology D)

/-- A representable need not be a sheaf. First apply the reflector. -/
abbrev sheafifiedYoneda : D ⥤ Sheaf K (Type u) :=
  yoneda ⋙ presheafToSheaf K (Type u)

/-- A closed sieve on X is a section of Ω. Yoneda and the reflection
adjunction turn it into a map out of the sheafification of yX. -/
def closedSieveEquiv (X : D) :
    {S : Sieve X // K.IsClosed S} ≃ Subobject ((sheafifiedYoneda K).obj X) :=
  (yonedaEquiv (X := X) (F := (omega K).val)).symm.trans
    (((sheafificationAdjunction K (Type u)).homEquiv (yoneda.obj X) (omega K)).symm.trans
      (Classification.representation (classifier K)).homEquiv)

/-- The bijection intertwines restriction of closed sieves with
substitution of subobjects along the sheafified Yoneda map. -/
theorem closedSieveEquiv_pullback {X Y : D} (f : Y ⟶ X) (S : {S : Sieve X // K.IsClosed S}) :
    closedSieveEquiv K Y ⟨S.val.pullback f, K.isClosed_pullback _ _ S.property⟩ =
      (Subobject.pullback ((sheafifiedYoneda K).map f)).obj (closedSieveEquiv K X S) := by
  change closedSieveEquiv K Y ((omega K).val.map f.op S) = _
  unfold closedSieveEquiv
  simp only [Equiv.trans_apply]
  erw [yonedaEquiv_symm_map f.op (F := (omega K).val) S,
    Adjunction.homEquiv_naturality_left_symm]
  exact (Classification.representation (classifier K)).homEquiv_comp _ _

end SmallSite
end
end Guide.SheafLogic
