import Guide.LocalClosure

/-! The inclusion of a fiber product into the ordinary product is monic.
Its naturality squares are pullbacks, even after taking a further product. -/
namespace Guide.FiberInclusion
open CategoryTheory Limits MonoidalCategory ChosenFiniteProducts
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [ChosenFiniteProducts C]

theorem productMono (W : C) {U V : C} (m : U ⟶ V) [Mono m] : Mono (W ◁ m) := by
  constructor
  intro T f g e
  apply ChosenFiniteProducts.hom_ext
  · simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst W V) e
  · apply (cancel_mono m).mp
    simpa only [Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd W V) e

/-- The first coordinates of a compatible pair coincide. The second
coordinates have a unique lift by the original pullback property. -/
theorem productSquare (W : C) {P A B T : C} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ T} {g : B ⟶ T} (s : IsPullback a b f g) :
    IsPullback (W ◁ a) (W ◁ b) (W ◁ f) (W ◁ g) := by
  have comm : W ◁ a ≫ W ◁ f = W ◁ b ≫ W ◁ g := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, s.w]
  refine ⟨⟨comm⟩, ⟨PullbackCone.IsLimit.mk comm (fun c =>
    lift (c.fst ≫ fst _ _) (s.lift (c.fst ≫ snd _ _) (c.snd ≫ snd _ _) ?_)) ?_ ?_ ?_⟩⟩
  · simpa only [Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd W T) c.condition
  · intro c
    apply ChosenFiniteProducts.hom_ext <;> simp
  · intro c
    apply ChosenFiniteProducts.hom_ext
    · simpa using congrArg (· ≫ fst W T) c.condition
    · simp
  · intro c m ha hb
    apply ChosenFiniteProducts.hom_ext
    · simp [← ha]
    · rw [lift_snd]
      apply s.hom_ext <;> simp [← ha, ← hb]

variable [HasPullbacks C] {X Y : C} (g : X ⟶ Y)

abbrev fiber : Over Y ⥤ C := Over.pullback g ⋙ Over.forget X
abbrev ambient (_g : X ⟶ Y) : Over Y ⥤ C := Over.forget Y ⋙ tensorLeft X

def incl (Z : Over Y) : (fiber g).obj Z ⟶ (ambient g).obj Z :=
  lift (pullback.snd Z.hom g) (pullback.fst Z.hom g)

instance inclMono (Z : Over Y) : Mono (incl g Z) := by
  constructor
  intro T f h e
  apply pullback.hom_ext
  · simpa [incl] using congrArg (· ≫ snd X Z.left) e
  · simpa [incl] using congrArg (· ≫ fst X Z.left) e

theorem square {Z Z' : Over Y} (k : Z' ⟶ Z) :
    IsPullback ((fiber g).map k) (incl g Z') (incl g Z) ((ambient g).map k) := by
  have comm : (fiber g).map k ≫ incl g Z = incl g Z' ≫ (ambient g).map k := by
    apply ChosenFiniteProducts.hom_ext <;> simp [fiber, ambient, incl]
  have compat (c : PullbackCone (incl g Z) ((ambient g).map k)) :
      (c.snd ≫ snd X Z'.left) ≫ Z'.hom = (c.snd ≫ fst X Z'.left) ≫ g := by
    have h : c.snd ≫ snd X Z'.left ≫ k.left = c.fst ≫ pullback.fst Z.hom g := by
      simpa [incl, ambient] using congrArg (· ≫ snd X Z.left) c.condition.symm
    have h' : c.snd ≫ fst X Z'.left = c.fst ≫ pullback.snd Z.hom g := by
      simpa [incl, ambient] using congrArg (· ≫ fst X Z.left) c.condition.symm
    rw [h', Category.assoc c.fst, ← pullback.condition, ← Category.assoc, ← h]
    simp
  let l (c : PullbackCone (incl g Z) ((ambient g).map k)) :=
    pullback.lift _ _ (compat c)
  have fac (c : PullbackCone (incl g Z) ((ambient g).map k)) : l c ≫ incl g Z' = c.snd := by
    apply ChosenFiniteProducts.hom_ext
    · simp only [Category.assoc, incl, lift_fst]; exact pullback.lift_snd _ _ (compat c)
    · simp only [Category.assoc, incl, lift_snd]; exact pullback.lift_fst _ _ (compat c)
  refine ⟨⟨comm⟩, ⟨PullbackCone.IsLimit.mk comm l ?_ fac ?_⟩⟩
  · intro c
    apply (cancel_mono (incl g Z)).mp
    rw [Category.assoc, comm, ← Category.assoc, fac, c.condition]
  · exact fun c m _ hm => (cancel_mono (incl g Z')).mp (hm.trans (fac c).symm)

end
end Guide.FiberInclusion
