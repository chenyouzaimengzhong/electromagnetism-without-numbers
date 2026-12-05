module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Equal-spacing witnesses for variable positive integers

The line is normalized using the origin and one oriented unit segment.
`UnitChain` only uses order, the successor relation and quantification over
sets of points. Its equivalence theorem gives semantics to the encoded length.
-/

namespace Physics.NominalPointChains

open Set

/-- A chain starts at the reference origin and ends at `last`. The final
condition is induction over subsets of the chain. `y = x + 1` means that
the oriented segment from `x` to `y` agrees with the reference segment. -/
structure UnitChain (S : Set ℝ) (last : ℝ) : Prop where
  first_mem : 0 ∈ S
  last_mem : last ∈ S
  bounded : ∀ x ∈ S, 0 ≤ x ∧ x ≤ last
  successor : ∀ x ∈ S, x < last → x + 1 ∈ S
  induction_on_points : ∀ T : Set ℝ, T ⊆ S → 0 ∈ T →
    (∀ x ∈ T, x < last → x + 1 ∈ T) → S ⊆ T

/-- Every chain encodes a finite positive number of points, including its
endpoints. Every positive number occurs, with last point one step earlier. -/
theorem unitChain_iff (S : Set ℝ) (last : ℝ) : UnitChain S last ↔
    ∃ n : ℕ, last = (n : ℝ) ∧ S = {x | ∃ k : ℕ, k ≤ n ∧ x = (k : ℝ)} := by
  constructor
  · intro h
    let T : Set ℝ := {x | x ∈ S ∧ ∃ k : ℕ, x = (k : ℝ)}
    have hT : S ⊆ T := by
      refine h.induction_on_points T (fun _ hx => hx.1) ⟨h.first_mem, 0, Nat.cast_zero.symm⟩ ?_
      rintro x ⟨hx, k, rfl⟩ hlt
      exact ⟨h.successor _ hx hlt, k + 1, by simp⟩
    obtain ⟨n, hn⟩ := (hT h.last_mem).2
    refine ⟨n, hn, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := (hT hx).2
      have hk : (k : ℝ) ≤ n := hn ▸ (h.bounded _ hx).2
      exact ⟨k, Nat.cast_le.mp hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      induction k with
      | zero => simpa only [Nat.cast_zero] using h.first_mem
      | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        rw [Nat.cast_succ]
        apply h.successor _ (ih hklt.le)
        rw [hn]
        exact Nat.cast_lt.mpr hklt
  · rintro ⟨n, rfl, rfl⟩
    have hzero : (0 : ℝ) ∈ {x | ∃ k : ℕ, k ≤ n ∧ x = (k : ℝ)} :=
      ⟨0, Nat.zero_le n, Nat.cast_zero.symm⟩
    refine ⟨hzero, ⟨n, le_rfl, rfl⟩, ?_, ?_, ?_⟩
    · rintro x ⟨k, hk, rfl⟩
      exact ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk⟩
    · rintro x ⟨k, _, rfl⟩ hlt
      exact ⟨k + 1, Nat.succ_le_of_lt (Nat.cast_lt.mp hlt), by simp⟩
    · rintro T _ hT₀ hsucc x ⟨k, hk, rfl⟩
      induction k with
      | zero => simpa only [Nat.cast_zero] using hT₀
      | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        rw [Nat.cast_succ]
        exact hsucc _ (ih hklt.le) (Nat.cast_lt.mpr hklt)

/-- Universal quantification over point chains recovers universal
quantification over their number of unit steps. -/
theorem forall_point_chains_iff (P : ℝ → Prop) :
    (∀ S last, UnitChain S last → P last) ↔ ∀ n : ℕ, P (n : ℝ) := by
  constructor
  · intro h n
    exact h {x | ∃ k : ℕ, k ≤ n ∧ x = (k : ℝ)} n
       ((unitChain_iff _ _).mpr ⟨n, rfl, rfl⟩)
  · intro h S last hS
    obtain ⟨n, rfl, _⟩ := (unitChain_iff S last).mp hS
    exact h n

/-- The actual points can index a split graph through an equivalence to
the standard finite index type. -/
noncomputable def pointChainIndex (n : ℕ) :
    Fin (n + 1) ≃ {x : ℝ // ∃ k : ℕ, k ≤ n ∧ x = (k : ℝ)} :=
  Equiv.ofBijective (fun i => ⟨(i.val : ℝ), i.val, Nat.le_of_lt_succ i.isLt, rfl⟩)
    ⟨fun _ _ h => Fin.ext (Nat.cast_injective (congrArg Subtype.val h)), by
      rintro ⟨_, k, hk, rfl⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩⟩

/-- A strict error bound between two rates can be tested by comparing both
to rational endpoints of one short interval. -/
theorem common_rational_bracket_iff (a b tolerance : ℝ) :
    |a - b| < tolerance ↔ ∃ lower upper : ℚ,
      (lower : ℝ) < a ∧ (lower : ℝ) < b ∧ a < (upper : ℝ) ∧
        b < (upper : ℝ) ∧ (upper : ℝ) - (lower : ℝ) < tolerance := by
  constructor
  · intro h
    have hspan : max a b - min a b < tolerance := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab, min_eq_left hab]
        rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at h
      · rw [max_eq_left hba, min_eq_right hba]
        rwa [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    let slack := (tolerance - (max a b - min a b)) / 2
    have hp : 0 < slack := by dsimp [slack]; linarith
    obtain ⟨lower, hl₀, hl₁⟩ := exists_rat_btwn (show min a b - slack < min a b by linarith)
    obtain ⟨upper, hu₀, hu₁⟩ := exists_rat_btwn (show max a b < max a b + slack by linarith)
    refine ⟨lower, upper, hl₁.trans_le (min_le_left _ _), hl₁.trans_le (min_le_right _ _),
      (le_max_left _ _).trans_lt hu₀, (le_max_right _ _).trans_lt hu₀, ?_⟩
    dsimp [slack] at hl₀ hu₁
    linarith
  · rintro ⟨lower, upper, hla, hlb, hau, hbu, hwidth⟩
    apply abs_lt.mpr
    constructor <;> linarith

#print axioms unitChain_iff
#print axioms forall_point_chains_iff
#print axioms pointChainIndex
#print axioms common_rational_bracket_iff

end Physics.NominalPointChains
