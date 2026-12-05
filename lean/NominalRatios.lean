module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The ratio-comparison steps of §11.3

The finite split predicate stands for a decomposition into a fixed number
of pieces in the surface language. Finite tuples can be expanded into nested
first-order quantifiers. Quantification over a graph of a split is represented
separately, together with its semantics. The last two theorems identify the
real comparisons and tolerances that the proposed logical encoding must express.
-/

namespace Physics.NominalRatios

open Filter Set
open scoped BigOperators

variable {Surface : Type*}

theorem finite_tuple_quantifier {n : ℕ} (P : (Fin (n + 1) → Surface) → Prop) :
    (∃ xs, P xs) ↔ ∃ x xs, P (Fin.cons x xs) := by
  constructor
  · rintro ⟨xs, h⟩
    exact ⟨xs 0, Fin.tail xs, by simpa only [Fin.cons_self_tail] using h⟩
  · rintro ⟨x, xs, h⟩
    exact ⟨Fin.cons x xs, h⟩

def EqualSplit (split : ∀ n, Surface → (Fin (n + 1) → Surface) → Prop)
    (le : Surface → Surface → Prop) (n : ℕ) (S : Surface)
    (pieces : Fin (n + 1) → Surface) : Prop :=
  split n S pieces ∧ ∀ i, le (pieces i) (pieces 0) ∧ le (pieces 0) (pieces i)

def splitComparison (split : ∀ n, Surface → (Fin (n + 1) → Surface) → Prop)
    (le : Surface → Surface → Prop) (p q : ℕ) (A B : Surface) : Prop :=
  ∃ xs ys, EqualSplit split le p A xs ∧ EqualSplit split le q B ys ∧ le (ys 0) (xs 0)

private theorem equal_piece_value
    {split : ∀ n, Surface → (Fin (n + 1) → Surface) → Prop}
    {le : Surface → Surface → Prop} {value : Surface → ℝ}
    (order : ∀ A B, le A B ↔ value A ≤ value B)
    (additive : ∀ n S pieces, split n S pieces → value S = ∑ i, value (pieces i))
    {n : ℕ} {S : Surface} {xs : Fin (n + 1) → Surface}
    (h : EqualSplit split le n S xs) :
    value (xs 0) = value S / ((n : ℝ) + 1) := by
  have hsame (i : Fin (n + 1)) : value (xs i) = value (xs 0) :=
    le_antisymm ((order _ _).mp (h.2 i).1) ((order _ _).mp (h.2 i).2)
  rw [additive n S xs h.1]
  simp_rw [hsame]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_comm, mul_div_cancel_right₀ _ hn]

/-- N1 for the positive integer denominators p+1 and q+1. -/
theorem split_comparison_iff
    {split : ∀ n, Surface → (Fin (n + 1) → Surface) → Prop}
    {le : Surface → Surface → Prop} {value : Surface → ℝ}
    (order : ∀ A B, le A B ↔ value A ≤ value B)
    (additive : ∀ n S pieces, split n S pieces → value S = ∑ i, value (pieces i))
    (p q : ℕ) (A B : Surface)
    (hA : ∃ xs, EqualSplit split le p A xs) (hB : ∃ ys, EqualSplit split le q B ys) :
    splitComparison split le p q A B ↔ value B / ((q : ℝ) + 1) ≤ value A / ((p : ℝ) + 1) := by
  constructor
  · rintro ⟨xs, ys, hx, hy, h⟩
    simpa only [equal_piece_value order additive hx, equal_piece_value order additive hy] using
      (order _ _).mp h
  · intro h
    obtain ⟨xs, hx⟩ := hA
    obtain ⟨ys, hy⟩ := hB
    refine ⟨xs, ys, hx, hy, (order _ _).mpr ?_⟩
    simpa only [equal_piece_value order additive hx, equal_piece_value order additive hy] using h

/-- N2's ratio bound, with all denominators explicitly positive. -/
theorem rational_unit_bound {x unit p q : ℝ} (hunit : 0 < unit) (hp : 0 < p) (hq : 0 < q) :
    p / q ≤ x / unit ↔ unit / q ≤ x / p := by
  rw [div_le_div_iff₀ hq hunit, div_le_div_iff₀ hq hp, mul_comm p unit]

/-- Replacing a tuple by a function graph gives the same split witnesses.
The relation is a second-order variable in this encoding. -/
theorem split_relation_iff {n : ℕ} (P : (Fin n → Surface) → Prop) :
    (∃ pieces, P pieces) ↔
      ∃ R : Fin n → Surface → Prop,
        (∀ i, ∃! x, R i x) ∧ ∀ f : Fin n → Surface, (∀ i, R i (f i)) → P f := by
  classical
  constructor
  · rintro ⟨pieces, hp⟩
    refine ⟨fun i x => x = pieces i, fun i => ⟨pieces i, rfl, fun _ h => h⟩, ?_⟩
    intro f hf
    simpa only [funext hf] using hp
  · rintro ⟨R, hR, h⟩
    let pieces (i : Fin n) := Classical.choose (hR i).exists
    exact ⟨pieces, h pieces fun i => Classical.choose_spec ((hR i).exists)⟩

/-- Strict rational lower cuts compare real ratios without a rationality hypothesis. -/
theorem rational_cuts_compare (x y : ℝ) :
    x ≤ y ↔ ∀ q : ℚ, (q : ℝ) < x → (q : ℝ) < y := by
  constructor
  · exact fun h _ hq => hq.trans_le h
  · intro h
    by_contra hne
    obtain ⟨q, hy, hx⟩ := exists_rat_btwn (lt_of_not_ge hne)
    exact (not_lt_of_ge hy.le) (h q hx)

/-- The analytic part of N: positive rational tolerances suffice for
uniform convergence, including on the compact parameter sets of F6′. -/
theorem rational_uniform_tolerances {Step Parameter : Type*}
    (l : Filter Step) (s : Set Parameter) (signals : Step → Parameter → ℝ)
    (limit : Parameter → ℝ) :
    TendstoUniformlyOn signals limit l s ↔
      ∀ q : ℚ, 0 < (q : ℝ) →
        ∀ᶠ k in l, ∀ y ∈ s, dist (limit y) (signals k y) < (q : ℝ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  constructor
  · exact fun h q hq => h q hq
  · intro h ε hε
    obtain ⟨q, hq, hqε⟩ := exists_rat_btwn hε
    filter_upwards [h q hq] with k hk y hy
    exact (hk y hy).trans hqε

#print axioms split_comparison_iff
#print axioms rational_unit_bound
#print axioms split_relation_iff
#print axioms rational_cuts_compare
#print axioms rational_uniform_tolerances

end Physics.NominalRatios
