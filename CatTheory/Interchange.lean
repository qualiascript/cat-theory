/-! II.8. Eckmann–Hilton for two unital operations. -/
namespace CatTheory

/-- Even the units need not be assumed equal, nor either operation associative. -/
theorem eckmannHilton {A : Type _} (h v : A → A → A) (e u : A)
    (hl : ∀ x, h e x = x) (hr : ∀ x, h x e = x)
    (vl : ∀ x, v u x = x) (vr : ∀ x, v x u = x)
    (exchange : ∀ a b c d, v (h a b) (h c d) = h (v a c) (v b d)) :
    e = u ∧ h = v ∧ (∀ x y, h x y = h y x) ∧
      ∀ x y z, h (h x y) z = h x (h y z) := by
  have units : e = u := by
    simpa only [hl, hr, vl, vr] using (exchange u e e u).symm
  subst u
  have same : h = v := by
    funext x y
    simpa only [hl, hr, vl, vr] using (exchange x e e y).symm
  subst v
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x y
    simpa only [hl, hr] using exchange e x y e
  · intro x y z
    simpa only [hl, hr] using exchange x y e z

end CatTheory
