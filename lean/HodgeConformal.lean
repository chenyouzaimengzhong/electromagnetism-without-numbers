module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lorentzian Hodge companions in dimension four

Use the ordered coordinates 01, 02, 03, 23, 31, 12 on bivectors and
the dual coordinates on two-forms, with signature (−,+,+,+).
-/

namespace Physics.HodgeConformal

noncomputable section

abbrev Vector := Fin 4 → ℝ
abbrev Bivector := Fin 6 → ℝ

def lorentz (u v : Vector) : ℝ :=
  -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def wedge (u v : Vector) : Bivector :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1]

def lorentzPair (B C : Bivector) : ℝ :=
  -(B 0 * C 0) - B 1 * C 1 - B 2 * C 2 +
    B 3 * C 3 + B 4 * C 4 + B 5 * C 5

/-- The coefficient of the positively oriented volume element in the exterior product. -/
def wedgePair (B C : Bivector) : ℝ :=
  B 0 * C 3 + B 1 * C 4 + B 2 * C 5 +
    B 3 * C 0 + B 4 * C 1 + B 5 * C 2

def sharpStar (B : Bivector) : Bivector :=
  ![B 3, B 4, B 5, -B 0, -B 1, -B 2]

/-- The coefficient formula satisfies the Hodge defining identity for the Lorentz metric. -/
theorem star_wedge_identity (A F : Bivector) :
    wedgePair A (sharpStar F) = lorentzPair A F := by
  simp [wedgePair, sharpStar, lorentzPair]
  ring

def pair (F B : Bivector) : ℝ :=
  F 0 * B 0 + F 1 * B 1 + F 2 * B 2 + F 3 * B 3 + F 4 * B 4 + F 5 * B 5

def planeSign (B : Bivector) : ℝ := if 0 < lorentzPair B B then 1 else -1

def companion (B : Bivector) : Bivector :=
  fun i => planeSign B * sharpStar B i

theorem gram_eq (u v : Vector) :
    lorentzPair (wedge u v) (wedge u v) =
      lorentz u u * lorentz v v - lorentz u v ^ 2 := by
  simp [lorentzPair, wedge, lorentz]
  ring

theorem star_pair (F B : Bivector) :
    pair (sharpStar F) (companion B) = planeSign B * pair F B := by
  simp [pair, sharpStar, companion]
  ring

theorem companion_oriented {B : Bivector} (hB : lorentzPair B B ≠ 0) :
    wedgePair B (companion B) = |lorentzPair B B| := by
  have h : wedgePair B (companion B) = planeSign B * lorentzPair B B := by
    simp [wedgePair, companion, sharpStar, lorentzPair]
    ring
  rw [h]
  rcases lt_or_gt_of_ne hB with hn | hp
  · simp [planeSign, not_lt_of_gt hn, abs_of_neg hn]
  · simp [planeSign, hp, abs_of_pos hp]

theorem companion_equal_gram_magnitude (B : Bivector) :
    |lorentzPair (companion B) (companion B)| = |lorentzPair B B| := by
  have h : lorentzPair (companion B) (companion B) =
      -(lorentzPair B B) * planeSign B ^ 2 := by
    simp [lorentzPair, companion, sharpStar]
    ring
  rw [h]
  by_cases hp : 0 < lorentzPair B B <;> simp [planeSign, hp]

theorem companion_orthogonal_left (u v w : Vector) :
    lorentzPair (companion (wedge u v)) (wedge u w) = 0 := by
  simp [lorentzPair, companion, sharpStar, wedge]
  ring

theorem companion_orthogonal_right (u v w : Vector) :
    lorentzPair (companion (wedge u v)) (wedge v w) = 0 := by
  simp [lorentzPair, companion, sharpStar, wedge]
  ring

/-- The exterior metric pairs simple bivectors by a mixed Gram determinant. -/
theorem mixed_gram (u v x y : Vector) :
    lorentzPair (wedge u v) (wedge x y) =
      lorentz u x * lorentz v y - lorentz u y * lorentz v x := by
  simp [lorentzPair, wedge, lorentz]
  ring

private def firstIndex : Fin 6 → Fin 4 := ![0, 0, 0, 2, 3, 1]
private def secondIndex : Fin 6 → Fin 4 := ![1, 2, 3, 3, 1, 2]

set_option maxHeartbeats 2000000 in
/-- A minor identity for an orthogonal pair of two-planes. -/
theorem orthogonal_minor (u v x y : Vector)
    (hux : lorentz u x = 0) (huy : lorentz u y = 0)
    (hvx : lorentz v x = 0) (hvy : lorentz v y = 0) (i : Fin 6) :
    lorentzPair (wedge u v) (wedge u v) * wedge x y i =
      wedgePair (wedge u v) (wedge x y) * sharpStar (wedge u v) i := by
  let a := firstIndex i
  let b := secondIndex i
  have h :
      lorentzPair (wedge u v) (wedge u v) * wedge x y i -
        wedgePair (wedge u v) (wedge x y) * sharpStar (wedge u v) i =
          lorentz u x * (-(lorentz u v * (v a * y b - y a * v b)) +
            lorentz v v * (u a * y b - y a * u b) -
            lorentz v y * (u a * v b - v a * u b)) +
          lorentz u y * (lorentz u v * (v a * x b - x a * v b) -
            lorentz v v * (u a * x b - x a * u b) +
            lorentz v x * (u a * v b - v a * u b)) +
          lorentz v x * (lorentz u u * (v a * y b - y a * v b) -
            lorentz u v * (u a * y b - y a * u b)) +
          lorentz v y * (-(lorentz u u * (v a * x b - x a * v b)) +
            lorentz u v * (u a * x b - x a * u b)) := by
    fin_cases i <;>
      simp [a, b, firstIndex, secondIndex, lorentzPair, wedgePair, sharpStar, wedge, lorentz] <;>
      ring
  simpa [hux, huy, hvx, hvy, sub_eq_zero] using h

def GeometricPartner (u v x y : Vector) : Prop :=
  lorentz u x = 0 ∧ lorentz u y = 0 ∧ lorentz v x = 0 ∧ lorentz v y = 0 ∧
    |lorentzPair (wedge x y) (wedge x y)| = |lorentzPair (wedge u v) (wedge u v)| ∧
    0 < wedgePair (wedge u v) (wedge x y)

/-- The geometric conditions determine the bivector, even though its factors are not unique. -/
theorem geometric_partner_unique (u v x y : Vector)
    (hB : lorentzPair (wedge u v) (wedge u v) ≠ 0)
    (h : GeometricPartner u v x y) : wedge x y = companion (wedge u v) := by
  obtain ⟨hux, huy, hvx, hvy, hgram, horient⟩ := h
  let B := wedge u v
  let C := wedge x y
  let q := lorentzPair B B
  let t := wedgePair B C / q
  have hq : q ≠ 0 := hB
  have ht (i : Fin 6) : C i = t * sharpStar B i := by
    change C i = (wedgePair B C / q) * sharpStar B i
    rw [div_mul_eq_mul_div, eq_div_iff hq, mul_comm (C i)]
    exact orthogonal_minor u v x y hux huy hvx hvy i
  have hnorm : lorentzPair C C = -q * t ^ 2 := by
    simp only [q, lorentzPair]
    simp [ht, sharpStar]
    ring
  have htsq : t ^ 2 = 1 := by
    change |lorentzPair C C| = |q| at hgram
    rw [hnorm, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t)] at hgram
    apply mul_left_cancel₀ (abs_ne_zero.mpr hq)
    simpa using hgram
  have hsign : t = planeSign B := by
    have hprod : (t - 1) * (t + 1) = 0 := by linear_combination htsq
    have htCases : t = 1 ∨ t = -1 := by
      rcases mul_eq_zero.mp hprod with he | he
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    change 0 < wedgePair B C at horient
    change t = (if 0 < q then 1 else -1)
    rcases lt_or_gt_of_ne hq with hqn | hqp
    · have htn : t < 0 := div_neg_of_pos_of_neg horient hqn
      have hneg : t = -1 := htCases.resolve_left (by linarith)
      simpa [not_lt_of_gt hqn] using hneg
    · have htp : 0 < t := div_pos horient hqp
      have hpos : t = 1 := htCases.resolve_right (by linarith)
      simpa [hqp] using hpos
  funext i
  exact (ht i).trans (by rw [hsign]; rfl)

private def skew (C : Bivector) : Fin 4 → Fin 4 → ℝ :=
  ![![0, C 0, C 1, C 2], ![-C 0, 0, C 5, -C 4],
    ![-C 1, -C 5, 0, C 3], ![-C 2, C 4, -C 3, 0]]

private theorem wedge_apply (u v : Vector) (i : Fin 6) :
    wedge u v i = u (firstIndex i) * v (secondIndex i) -
      u (secondIndex i) * v (firstIndex i) := by
  fin_cases i <;> rfl

private def plucker (C : Bivector) : ℝ :=
  C 0 * C 3 + C 1 * C 4 + C 2 * C 5

set_option maxHeartbeats 2000000 in
private theorem plucker_decomposable (C : Bivector) (i : Fin 6)
    (hi : C i ≠ 0) (hp : plucker C = 0) :
    ∃ x y : Vector, wedge x y = C := by
  refine ⟨fun k => skew C k (secondIndex i) / C i,
    fun k => skew C (firstIndex i) k, ?_⟩
  funext j
  rw [wedge_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hi]
  fin_cases i <;> fin_cases j <;>
    simp [skew, firstIndex, secondIndex, plucker] at hp ⊢ <;>
    first | (ring; done) | linear_combination -hp

private theorem companion_decomposable (u v : Vector)
    (hB : lorentzPair (wedge u v) (wedge u v) ≠ 0) :
    ∃ x y : Vector, wedge x y = companion (wedge u v) := by
  classical
  let C := companion (wedge u v)
  have hp : plucker C = 0 := by
    simp [C, plucker, companion, sharpStar, wedge]
    ring
  have hn : ∃ i, C i ≠ 0 := by
    by_contra! hall
    have hz : wedgePair (wedge u v) C = 0 := by simp [wedgePair, hall]
    rw [companion_oriented hB] at hz
    exact (abs_ne_zero.mpr hB) hz
  obtain ⟨i, hi⟩ := hn
  exact plucker_decomposable C i hi hp

private theorem orthogonal_from_mixed (u x y : Vector)
    (hgram : lorentzPair (wedge x y) (wedge x y) ≠ 0)
    (h : ∀ w, lorentzPair (wedge x y) (wedge u w) = 0) :
    lorentz u x = 0 ∧ lorentz u y = 0 := by
  have hx := h x
  have hy := h y
  rw [mixed_gram] at hx hy
  have hsym (a b : Vector) : lorentz a b = lorentz b a := by simp [lorentz, mul_comm]
  rw [hsym x u, hsym y u] at hx hy
  rw [hsym y x] at hx
  rw [gram_eq] at hgram
  constructor
  · apply (mul_eq_zero.mp (_ : (lorentz x x * lorentz y y - lorentz x y ^ 2) *
        lorentz u x = 0)).resolve_left hgram
    linear_combination lorentz x x * hy - lorentz x y * hx
  · apply (mul_eq_zero.mp (_ : (lorentz x x * lorentz y y - lorentz x y ^ 2) *
        lorentz u y = 0)).resolve_left hgram
    linear_combination lorentz x y * hy - lorentz y y * hx

/-- Every non-degenerate simple bivector has the geometric partner of Definition 8.1. -/
theorem geometric_partner_exists (u v : Vector)
    (hB : lorentzPair (wedge u v) (wedge u v) ≠ 0) :
    ∃ x y : Vector, GeometricPartner u v x y := by
  obtain ⟨x, y, hxy⟩ := companion_decomposable u v hB
  have hgram : |lorentzPair (wedge x y) (wedge x y)| = |lorentzPair (wedge u v) (wedge u v)| := by
    rw [hxy, companion_equal_gram_magnitude]
  have hC : lorentzPair (wedge x y) (wedge x y) ≠ 0 := by
    exact abs_ne_zero.mp (hgram ▸ abs_ne_zero.mpr hB)
  obtain ⟨hux, huy⟩ := orthogonal_from_mixed u x y hC fun w => by
    rw [hxy, companion_orthogonal_left]
  obtain ⟨hvx, hvy⟩ := orthogonal_from_mixed v x y hC fun w => by
    rw [hxy, companion_orthogonal_right]
  exact ⟨x, y, hux, huy, hvx, hvy, hgram, by
    rw [hxy, companion_oriented hB]
    exact abs_pos.mpr hB⟩

/-- H1. Evaluate the Hodge-starred form on the uniquely determined oriented companion. -/
theorem H1 (u v x y : Vector) (F : Bivector)
    (hB : lorentzPair (wedge u v) (wedge u v) ≠ 0) (h : GeometricPartner u v x y) :
    pair (sharpStar F) (wedge x y) = planeSign (wedge u v) * pair F (wedge u v) := by
  rw [geometric_partner_unique u v x y hB h, star_pair]

def scaledLorentz (k : ℝ) (u v : Vector) : ℝ := k * lorentz u v

def scaledGram (k : ℝ) (u v : Vector) : ℝ :=
  scaledLorentz k u u * scaledLorentz k v v - scaledLorentz k u v ^ 2

theorem scaled_gram (k : ℝ) (u v : Vector) :
    scaledGram k u v = k ^ 2 * lorentzPair (wedge u v) (wedge u v) := by
  rw [gram_eq]
  unfold scaledGram scaledLorentz
  ring

def ScaledGeometricPartner (k : ℝ) (u v x y : Vector) : Prop :=
  scaledLorentz k u x = 0 ∧ scaledLorentz k u y = 0 ∧
    scaledLorentz k v x = 0 ∧ scaledLorentz k v y = 0 ∧
    |scaledGram k x y| = |scaledGram k u v| ∧ 0 < wedgePair (wedge u v) (wedge x y)

/-- H2. Replacing the metric by a positive multiple leaves every geometric partner unchanged. -/
theorem H2 (k : ℝ) (hk : 0 < k) (u v x y : Vector) :
    ScaledGeometricPartner k u v x y ↔ GeometricPartner u v x y := by
  have hsq := pow_pos hk 2
  simp only [ScaledGeometricPartner, GeometricPartner, scaledLorentz, scaled_gram,
    mul_eq_zero, hk.ne', false_or, abs_mul, abs_of_pos hsq, mul_right_inj' hsq.ne']

private def axis (i : Fin 4) : Vector := fun j => if i = j then 1 else 0
private def basis (i : Fin 6) : Bivector := fun j => if i = j then 1 else 0
private def compIndex (i : Fin 6) : Fin 6 := ![3, 4, 5, 0, 1, 2] i

private theorem basis_as_companion (i : Fin 6) :
    ∃ u v : Vector, lorentzPair (wedge u v) (wedge u v) ≠ 0 ∧
      companion (wedge u v) = basis i := by
  refine ⟨axis (firstIndex (compIndex i)), axis (secondIndex (compIndex i)), ?_, ?_⟩
  · fin_cases i <;> norm_num [firstIndex, secondIndex, compIndex, axis, lorentzPair, wedge]
  · funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [firstIndex, secondIndex, compIndex, axis, basis, lorentzPair, wedge, companion,
        planeSign, sharpStar]

private theorem pair_basis (F : Bivector) (i : Fin 6) : pair F (basis i) = F i := by
  fin_cases i <;> norm_num [pair, basis]

private theorem pair_scale (F B : Bivector) (c : ℝ) :
    pair (fun i => c * F i) B = c * pair F B := by
  unfold pair
  ring

/-- The pointwise cross-multiplied constitutive condition, including planes where F vanishes. -/
def E3Pointwise (lam : ℝ) (F G : Bivector) : Prop :=
  ∀ u v x y : Vector, lorentzPair (wedge u v) (wedge u v) ≠ 0 →
    GeometricPartner u v x y →
    pair G (wedge x y) = lam * (planeSign (wedge u v) * pair F (wedge u v))

/-- H for the cross-multiplied pointwise condition. -/
theorem H (lam : ℝ) (F G : Bivector) :
    E3Pointwise lam F G ↔ G = fun i => lam * sharpStar F i := by
  constructor
  · intro h
    funext i
    obtain ⟨u, v, hB, hbasis⟩ := basis_as_companion i
    obtain ⟨x, y, hxy⟩ := geometric_partner_exists u v hB
    have hsame : pair G (wedge x y) = lam * pair (sharpStar F) (wedge x y) := by
      rw [H1 u v x y F hB hxy]
      exact h u v x y hB hxy
    rwa [geometric_partner_unique u v x y hB hxy, hbasis, pair_basis, pair_basis] at hsame
  · intro h u v x y hB hxy
    rw [h, pair_scale, H1 u v x y F hB hxy]

#print axioms geometric_partner_exists
#print axioms geometric_partner_unique
#print axioms star_wedge_identity
#print axioms H1
#print axioms H2
#print axioms H

end

end Physics.HodgeConformal
