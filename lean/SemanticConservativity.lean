module

public section

/-! # The semantic conservativity implication of §16

This theorem is about a reduct of a class of expanded models. Its hypothesis
is the existence of an expansion for each nominal model. Verifying that
hypothesis for a specific axiomatization is a separate representation task.
-/

namespace Physics.SemanticConservativity

universe u v w

/-- C*: every expansion validates the sentence, so any nominal model can
use a witnessing expansion and then transfer truth back along the reduct. -/
theorem semantic_conservativity {Nominal : Type u} {Expanded : Type v} {Sentence : Type w}
    (N : Nominal → Prop) (extended : Expanded → Prop) (reduct : Expanded → Nominal)
    (satisfies : Nominal → Sentence → Prop)
    (expansion : ∀ n, N n → ∃ e, extended e ∧ reduct e = n)
    (φ : Sentence)
    (consequence : ∀ e, extended e → satisfies (reduct e) φ) :
    ∀ n, N n → satisfies n φ := by
  intro n hn
  obtain ⟨e, he, rfl⟩ := expansion n hn
  exact consequence e he

/-- If an expansion class is empty, all semantic conclusions about that
class hold vacuously. -/
theorem no_expanded_models {Expanded : Type v} {Sentence : Type w}
    (extended : Expanded → Prop) (satisfies : Expanded → Sentence → Prop)
    (empty : ∀ e, ¬extended e) :
    ∀ φ e, extended e → satisfies e φ :=
  fun _ e he => (empty e he).elim

/-- Failure to expand one model does not by itself imply failure of
semantic conservativity. The language may not distinguish that model
from one which does expand. -/
theorem missing_expansion_need_not_break_conservativity :
    let reduct : Unit → Bool := fun _ => true
    (∃ n : Bool, ¬∃ e : Unit, reduct e = n) ∧
      ∀ p : Prop, (∀ _ : Unit, p) → ∀ _ : Bool, p := by
  refine ⟨⟨false, ?_⟩, fun _ h _ => h ()⟩
  rintro ⟨_, h⟩
  cases h

#print axioms semantic_conservativity
#print axioms missing_expansion_need_not_break_conservativity

end Physics.SemanticConservativity
