import Guide.Representability
import Guide.Classifier

/-! A predicate on a subobject extends canonically by composing its
representing mono with the inclusion. Pullback squares make extension
natural. This avoids any assumption of images or local closure. -/
namespace Guide.PredicateExtension
open CategoryTheory Limits MonoidalCategory ChosenFiniteProducts
open Guide.Representability
noncomputable section
universe u v w t
variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasPullbacks C] (K : Classifier C)
variable {A B : C}

/-- The characteristic map of the composite subobject. -/
def extend (m : A ⟶ B) [Mono m] (p : A ⟶ K.Ω) : B ⟶ K.Ω :=
  (Classification.representation K).homEquiv.symm
    ((Subobject.map m).obj ((Classification.representation K).homEquiv p))

theorem restrict_extend (m : A ⟶ B) [Mono m] (p : A ⟶ K.Ω) :
    m ≫ extend K m p = p := by
  let e := Classification.representation K
  apply e.homEquiv.injective
  rw [e.homEquiv_comp]
  change (Subobject.pullback m).obj (e.homEquiv (e.homEquiv.symm _)) = _
  rw [Equiv.apply_symm_apply, Subobject.pullback_map_self]

theorem extend_natural {A' B' : C} {m : A ⟶ B} {n : A' ⟶ B'} [Mono m] [Mono n]
    {a : A' ⟶ A} {b : B' ⟶ B} (sq : IsPullback a n m b) (p : A ⟶ K.Ω) :
    extend K n (a ≫ p) = b ≫ extend K m p := by
  let e := Classification.representation K
  apply e.homEquiv.injective
  rw [e.homEquiv_comp]
  unfold extend
  simp only [e, Equiv.apply_symm_apply, Functor.RepresentableBy.homEquiv_comp]
  exact Subobject.map_pullback sq.w sq.isLimit (e.homEquiv p)

variable {D : Type w} [Category.{t} D] [HasEqualizers D]
variable {F H : D ⥤ C} {R : C ⥤ D}

/-- Predicates on F form a retract of predicates on H. Encode them
using the ordinary adjunction for H, then split that retract. -/
theorem predicates (adj : H ⊣ R) (i : ∀ Z, F.obj Z ⟶ H.obj Z) [∀ Z, Mono (i Z)]
    (sq : ∀ {Z Z'} (f : Z' ⟶ Z), IsPullback (F.map f) (i Z') (i Z) (H.map f)) :
    (Maps F K.Ω).IsRepresentable := by
  refine byRetraction (R := R.obj K.Ω)
    (fun Z p => adj.homEquiv Z _ (extend K (i Z) p))
    (fun Z k => i Z ≫ (adj.homEquiv Z _).symm k) ?_ ?_ ?_
  · intro Z Z' f p
    dsimp only
    rw [extend_natural K (sq f), adj.homEquiv_naturality_left]
  · intro Z Z' f k
    dsimp only
    rw [adj.homEquiv_naturality_left_symm, ← Category.assoc, ← (sq f).w, Category.assoc]
  · intro Z p
    dsimp only
    rw [Equiv.symm_apply_apply, restrict_extend]

variable [ChosenFiniteProducts C] [CartesianClosed C]

omit [HasTerminal C] [HasPullbacks C] [HasEqualizers D] in
/-- Currying moves a parameter from the source to the target. -/
theorem curryMaps (W : C) (h : (Maps (F ⋙ tensorLeft W) B).IsRepresentable) :
    (Maps F (W ⟹ B)).IsRepresentable := by
  let e := (Maps (F ⋙ tensorLeft W) B).representableBy
  refine Functor.RepresentableBy.isRepresentable (Y := (Maps (F ⋙ tensorLeft W) B).reprX) {
    homEquiv := e.homEquiv.trans ((exp.adjunction W).homEquiv _ B)
    homEquiv_comp := ?_ }
  intro Z Z' f k
  rw [Equiv.trans_apply, e.homEquiv_comp]
  exact (exp.adjunction W).homEquiv_naturality_left (F.map f) (e.homEquiv k)

def diagonal (A : C) : A ⟶ A ⊗ A := lift (𝟙 A) (𝟙 A)

instance diagonalMono (A : C) : Mono (diagonal A) := by
  constructor
  intro Z f g h
  simpa [diagonal] using congrArg (· ≫ fst A A) h

/-- The transpose of the equality predicate sends each point to its
singleton. The proof tests arbitrary generalized points, of any domain. -/
def singleton (A : C) : A ⟶ A ⟹ K.Ω :=
  CartesianClosed.curry (K.χ (diagonal A))

omit [HasPullbacks C] [ChosenFiniteProducts C] [CartesianClosed C] in
theorem factors {U V Z : C} (m : U ⟶ V) [Mono m] (k : Z ⟶ V) :
    (∃ h, h ≫ m = k) ↔ k ≫ K.χ m = terminal.from Z ≫ K.truth := by
  constructor
  · rintro ⟨h, rfl⟩
    rw [Category.assoc, (K.isPullback m).w, ← Category.assoc]
    exact congrArg (· ≫ K.truth) (Subsingleton.elim _ _)
  · intro w
    exact ⟨_, (K.isPullback m).lift_fst k (terminal.from Z) w⟩

omit [HasPullbacks C] in
theorem singletonMono (A : C) : Mono (singleton K A) := by
  constructor
  intro Z f g e
  have h := congrArg CartesianClosed.uncurry e
  unfold singleton at h
  rw [CartesianClosed.uncurry_natural_left, CartesianClosed.uncurry_natural_left,
    CartesianClosed.uncurry_curry] at h
  have h' := congrArg (fun k => lift f (𝟙 Z) ≫ k) h
  simp only [← Category.assoc, lift_whiskerLeft, Category.id_comp] at h'
  have w : ∃ l, l ≫ diagonal A = lift f g := by
    rw [factors K, ← h', ← factors K]
    exact ⟨f, by simp [diagonal]⟩
  obtain ⟨l, hl⟩ := w
  have hf : l = f := by simpa [diagonal] using congrArg (· ≫ fst A A) hl
  have hg : l = g := by simpa [diagonal] using congrArg (· ≫ snd A A) hl
  exact hf.symm.trans hg

omit [HasPullbacks C] in
/-- Every object is a subobject of its power object. Classifying that
mono reduces maps into A to one equation between predicates. -/
theorem arbitraryTarget (A : C) (powers : (Maps F (A ⟹ K.Ω)).IsRepresentable)
    (pred : (Maps F K.Ω).IsRepresentable) : (Maps F A).IsRepresentable := by
  letI := singletonMono K A
  refine byRestriction powers pred (fun _ h => h ≫ singleton K A)
    (fun _ _ => Category.assoc _ _ _) (fun _ _ _ h => (cancel_mono _).mp h)
    (K.χ (singleton K A)) (fun Z => terminal.from (F.obj Z) ≫ K.truth) ?_ ?_
  · intro Z Z' f
    dsimp only
    rw [← Category.assoc]
    exact congrArg (· ≫ K.truth) (Subsingleton.elim _ _)
  · exact fun _ h => factors K _ h

end
end Guide.PredicateExtension
