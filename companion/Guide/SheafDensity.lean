import Guide.Gluing
import Mathlib.CategoryTheory.Sites.Sheafification

/-! II.7. A sheaf is a colimit of sheafified representables. Only
the adjunction is needed here. Left exactness is a separate statement. -/
namespace Guide.Descent
open CategoryTheory Limits Opposite
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type v)] (F : Sheaf J (Type v))

/-- Index by sections of the underlying presheaf. At each (X, x) the
diagram has the sheafification of the representable at X. -/
abbrev probes := Presheaf.functorToRepresentables F.val ⋙ presheafToSheaf J (Type v)

/-- Map the density cocone through the left adjoint and evaluate the
counit at F to give the new cocone vertex F itself. -/
def presentation : Cocone (probes F) :=
  ((presheafToSheaf J (Type v)).mapCocone (Presheaf.coconeOfRepresentable F.val)).extend
    ((sheafificationAdjunction J (Type v)).counit.app F)

def density : IsColimit (presentation F) :=
  IsColimit.extendIso
    (s := (presheafToSheaf J (Type v)).mapCocone (Presheaf.coconeOfRepresentable F.val))
    ((sheafificationAdjunction J (Type v)).counit.app F)
    (isColimitOfPreserves (presheafToSheaf J (Type v)) (Presheaf.colimitOfRepresentable F.val))

/-- These probes detect equality even when the site is not subcanonical. -/
theorem probesDetermine {G : Sheaf J (Type v)} {a b : F ⟶ G}
    (h : ∀ (X : C) (s : (presheafToSheaf J (Type v)).obj (yoneda.obj X) ⟶ F),
      s ≫ a = s ≫ b) : a = b := by
  apply (density F).hom_ext
  intro j
  exact h j.unop.1.unop ((presentation F).ι.app j)

end
end Guide.Descent
