import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.Monad.Adjunction

/-! Selected interfaces for Part I, with two finite counterexamples. -/
namespace Guide.Foundations
open CategoryTheory Limits

universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

/-- I.1. Transport both ends of a hom-set. The two maps p and q vary
the test objects. Taking either one to be an identity gives naturality
in just the other variable. -/
theorem transport {X X' Y Y' W Z : C} (a : X ≅ X') (b : Y ≅ Y')
    (p : W ⟶ X') (f : X ⟶ Y) (q : Y' ⟶ Z) :
    p ≫ (a.homCongr b) f ≫ q = (p ≫ a.inv) ≫ f ≫ (b.hom ≫ q) := by
  simp [Iso.homCongr]

/-- I.3. Two multiplication tables on the very same loops of one vertex.
Both have identity false. XOR has a nontrivial unit, OR is idempotent. -/
theorem twoLoopTables :
    (∀ op ∈ [Bool.xor, Bool.or],
      (∀ a, op false a = a ∧ op a false = a) ∧
      ∀ a b c, op (op a b) c = op a (op b c)) ∧
    ¬ ∃ e : Bool ≃ Bool, ∀ a b, e (Bool.xor a b) = Bool.or (e a) (e b) := by
  constructor
  · intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl <;> decide
  · rintro ⟨e, h⟩
    have bad : e false = e true := by simpa using h true true
    exact Bool.false_ne_true (e.injective bad)

/-- I.5. Both functors and transformations participate in currying. -/
def curryEquivalence : (C × D ⥤ E) ≌ (C ⥤ D ⥤ E) :=
  CategoryTheory.currying.symm

/-- I.6. A cone over parallel arrows only equalizes them after the leg.
Use the false point as a nonempty apex, so the equation is nonvacuous. -/
theorem coneDoesNotCancel :
    ∃ f g : Bool ⟶ Bool, f ≠ g ∧ ∃ c : Fork f g, Nonempty c.pt := by
  let f : Bool ⟶ Bool := 𝟙 Bool
  let g : Bool ⟶ Bool := fun _ => false
  let i : Unit ⟶ Bool := fun _ => false
  refine ⟨f, g, ?_, Fork.ofι i rfl, ⟨()⟩⟩
  exact fun h => Bool.false_ne_true (congrFun h true).symm

/-- I.10. Lambek's lemma on Mathlib's bundled algebra. -/
theorem initialStructure {F : C ⥤ C} {A : Endofunctor.Algebra F}
    (a : IsInitial A) : IsIso A.str :=
  Endofunctor.Algebra.Initial.str_isIso a

/-- I.10. The dual proof requires no initial algebra. -/
theorem terminalStructure {F : C ⥤ C} {B : Endofunctor.Coalgebra F}
    (b : IsTerminal B) : IsIso B.str :=
  Endofunctor.Coalgebra.Terminal.str_isIso b

/-- I.11. Multiplication uses the counit at F X, mapped back by G. -/
theorem joinOfAdjunction {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) (X : C) :
    h.toMonad.μ.app X = G.map (h.counit.app (F.obj X)) := rfl

end Guide.Foundations
