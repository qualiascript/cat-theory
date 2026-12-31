import CatTheory.Basic

/-! II.2. Adjunctions as Kan extensions. In the notes' order of composition,
the left extension of H along F is G . H, with comparison H η. -/
namespace CatTheory

variable {C D E : Type _} [Category C] [Category D] [Category E]

def Functor.thenMap (F : Functor C D) (G : Functor D E) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

structure Transformation (F G : Functor C D) where
  app (X : C) : F.obj X ⟶ G.obj X
  natural {X Y : C} (f : X ⟶ Y) : F.map f ≫ app Y = app X ≫ G.map f

theorem Transformation.ext {F G : Functor C D} {a b : Transformation F G}
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a; cases b
  congr
  exact funext h

structure Adjunction (F : Functor C D) (G : Functor D C) where
  unit (X : C) : X ⟶ G.obj (F.obj X)
  counit (Y : D) : F.obj (G.obj Y) ⟶ Y
  unit_nat {X Y : C} (f : X ⟶ Y) : f ≫ unit Y = unit X ≫ G.map (F.map f)
  counit_nat {X Y : D} (f : X ⟶ Y) : F.map (G.map f) ≫ counit Y = counit X ≫ f
  left (X : C) : F.map (unit X) ≫ counit (F.obj X) = 𝟙 (F.obj X)
  right (Y : D) : unit (G.obj Y) ≫ G.map (counit Y) = 𝟙 (G.obj Y)

namespace Adjunction
variable {F : Functor C D} {G : Functor D C} (adj : Adjunction F G)
  (H : Functor C E) (K : Functor D E)

def comparison : Transformation H (F.thenMap (G.thenMap H)) where
  app X := H.map (adj.unit X)
  natural f := by
    simpa [Functor.thenMap, H.map_comp] using congrArg (fun t => H.map t) (adj.unit_nat f)

def factor (a : Transformation H (F.thenMap K)) : Transformation (G.thenMap H) K where
  app Y := a.app (G.obj Y) ≫ K.map (adj.counit Y)
  natural {X Y} f := by
    change H.map (G.map f) ≫ _ = _
    rw [← Category.assoc, a.natural, Category.assoc, Category.assoc]
    change a.app _ ≫ K.map (F.map (G.map f)) ≫ _ = _
    rw [← K.map_comp, adj.counit_nat, K.map_comp]

/-- For every K and every a : H → F . K there is exactly one b : G . H → K
whose restriction along F, after the comparison, gives a. Taking H = id
gives the formula G ≅ Lan F (id C) from the notes. -/
theorem leftKan (a : Transformation H (F.thenMap K)) :
    UniqueSolution (fun b : Transformation (G.thenMap H) K =>
      ∀ X, (adj.comparison H).app X ≫ b.app (F.obj X) = a.app X) := by
  refine ⟨adj.factor H K a, ?_, ?_⟩
  · intro X
    change H.map _ ≫ a.app _ ≫ K.map _ = _
    rw [← Category.assoc, a.natural, Category.assoc]
    simp only [Functor.thenMap]
    rw [← K.map_comp, adj.left, K.map_id, Category.comp_id]
  · intro b hb
    have eq (Y : D) : b.app Y = (adj.factor H K a).app Y := by
      change _ = a.app (G.obj Y) ≫ K.map (adj.counit Y)
      rw [← hb, Category.assoc, ← b.natural]
      simp only [comparison, Functor.thenMap]
      rw [← Category.assoc, ← H.map_comp, adj.right, H.map_id, Category.id_comp]
    exact Transformation.ext eq

end Adjunction
end CatTheory
