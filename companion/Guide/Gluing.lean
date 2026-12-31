import CatTheory.Sieves
import Guide.Bridge
import Mathlib.CategoryTheory.Sites.Sheaf

/-! II.6. Identify the guide's gluing test with the sheaf condition
for a sieve, then quantify over the covers of a site. -/
namespace Guide.Bridge
open CategoryTheory Opposite
attribute [local instance] asGuide
universe u v
variable {C : Type u} [Category.{v} C] {X Y : C}

/-- The two definitions impose the same closure under precomposition. -/
def sieveEquiv (X : C) : Sieve X ≃ CatTheory.Psh.Sieve X where
  toFun S := ⟨fun f => S f, fun h g => S.downward_closed h g⟩
  invFun S := ⟨fun _ f => S.mem f, fun h g => S.closed h g⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sieve_pull (S : Sieve X) (f : Y ⟶ X) :
    sieveEquiv Y (S.pullback f) = CatTheory.Psh.Sieve.pull f (sieveEquiv X S) := rfl

variable (J : GrothendieckTopology C)

/-- Translate the coverage axioms to the guide's sieves. No pullback
objects in C are required. -/
def covers (S : CatTheory.Psh.Sieve X) : Prop := (sieveEquiv X).symm S ∈ J X

theorem maximal_covers (X : C) : covers J (CatTheory.Psh.Sieve.maximal X) :=
  J.top_mem X

theorem pull_covers {S : CatTheory.Psh.Sieve X} (h : covers J S) (f : Y ⟶ X) :
    covers J (CatTheory.Psh.Sieve.pull f S) :=
  J.pullback_stable f h

theorem local_character {S R : CatTheory.Psh.Sieve X} (h : covers J S)
    (localCover : ∀ {Y : C} (f : Y ⟶ X), S.mem f → covers J (CatTheory.Psh.Sieve.pull f R)) :
    covers J R :=
  J.transitive h _ fun _ f hf => localCover f hf

variable (P : Cᵒᵖ ⥤ Type v) (S : Sieve X)

/-- On a sieve, compatibility on overlaps is equivalent to the single
restriction equation used by the guide's matching families. -/
theorem glues_iff :
    CatTheory.Psh.Glues (restrict P) (sieveEquiv X S) ↔ Presieve.IsSheafFor P S.arrows := by
  constructor
  · intro h x hx
    have w := (Presieve.compatible_iff_sieveCompatible x).mp hx
    exact h ⟨fun f hf => x f hf, fun f hf g => w f g hf⟩
  · intro h m
    let x : Presieve.FamilyOfElements P S.arrows := fun _ f hf => m.val f hf
    exact h x ((Presieve.compatible_iff_sieveCompatible x).mpr
      (fun _ _ f g hf => m.compat f hf g))

/-- The same test asks for a unique extension along the sieve inclusion. -/
theorem glues_iff_bijective :
    CatTheory.Psh.Glues (restrict P) (sieveEquiv X S) ↔
      Function.Bijective (fun a : yoneda.obj X ⟶ P => S.functorInclusion ≫ a) := by
  rw [glues_iff, Function.bijective_iff_existsUnique]
  exact Presieve.isSheafFor_iff_yonedaSheafCondition

theorem isSheaf_iff_glues :
    Presheaf.IsSheaf J P ↔ ∀ {X : C} (S : CatTheory.Psh.Sieve X),
      covers J S → CatTheory.Psh.Glues (restrict P) S := by
  rw [isSheaf_iff_isSheaf_of_type]
  exact ⟨fun h X R hR => (glues_iff P ((sieveEquiv X).symm R)).mpr (h _ hR),
    fun h X R hR => (glues_iff P R).mp (h _ hR)⟩

/-- Only the maximal sieve covers in the smallest topology. -/
theorem isSheaf_bot : Presheaf.IsSheaf ⊥ P := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X R hR
  rw [GrothendieckTopology.bot_covering] at hR
  subst R
  exact (glues_iff P ⊤).mp (CatTheory.Psh.glues_maximal _ _)

/-- If every sieve covers, the empty family forces a unique section. -/
theorem isSheaf_top_iff : Presheaf.IsSheaf ⊤ P ↔
    ∀ X : C, ∃ x : P.obj (op X), ∀ y, y = x := by
  rw [isSheaf_iff_glues]
  refine Iff.trans ?_ (CatTheory.Psh.all_sieves_iff (restrict P))
  exact ⟨fun h _ R => h R GrothendieckTopology.top_covering, fun h X R _ => h X R⟩

end Guide.Bridge
