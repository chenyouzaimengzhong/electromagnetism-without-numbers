module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Four-dimensional Lorentzian Hodge coefficients

The two triples of coefficients are (01, 02, 03) and (23, 31, 12).
They determine the action on any oriented orthonormal Lorentz frame.
-/

namespace Physics.HodgeAlgebra

open scoped BigOperators

noncomputable section

abbrev Triple := Fin 3 → ℝ
abbrev Coefficients := Triple × Triple

def lorentzStar : Coefficients →ₗ[ℝ] Coefficients where
  toFun F := (F.2, -F.1)
  map_add' F G := Prod.ext rfl (neg_add F.1 G.1)
  map_smul' c F := Prod.ext rfl (smul_neg c F.1).symm

theorem lorentzStar_square (F : Coefficients) : lorentzStar (lorentzStar F) = -F := rfl

def metricDiagonal (scale : ℝ) : Fin 4 → ℝ := ![-scale, scale, scale, scale]

def volumeDensity (scale : ℝ) : ℝ := Real.sqrt |∏ i, metricDiagonal scale i|

theorem volumeDensity_eq (scale : ℝ) : volumeDensity scale = scale ^ 2 := by
  have hdet : (∏ i, metricDiagonal scale i) = -(scale ^ 2)^2 := by
    norm_num [Fin.prod_univ_four, metricDiagonal]
    ring
  rw [volumeDensity, hdet, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

def spatialAxis (i : Fin 3) : Fin 4 := i.succ
def firstComplementary (i : Fin 3) : Fin 4 := ![2, 3, 1] i
def secondComplementary (i : Fin 3) : Fin 4 := ![3, 1, 2] i

/-- Evaluation of the Hodge formula with the inverse metric on both indices
and the volume density of the metric scale⋅diag(−1,1,1,1). -/
def starAtScale (scale : ℝ) (F : Coefficients) : Coefficients :=
  (fun i => volumeDensity scale *
      (metricDiagonal scale (firstComplementary i))⁻¹ *
      (metricDiagonal scale (secondComplementary i))⁻¹ * F.2 i,
    fun i => volumeDensity scale * (metricDiagonal scale 0)⁻¹ *
      (metricDiagonal scale (spatialAxis i))⁻¹ * F.1 i)

/-- H2 and the metric-dependent step of H′, with no constant-scale
hypothesis. -/
theorem hodge_conformal (scale : ℝ) (hs : 0 < scale) (F : Coefficients) :
    starAtScale scale F = lorentzStar F := by
  have time : metricDiagonal scale 0 = -scale := rfl
  have spatial (i : Fin 3) : metricDiagonal scale (spatialAxis i) = scale := by
    fin_cases i <;> rfl
  have first (i : Fin 3) : metricDiagonal scale (firstComplementary i) = scale := by
    fin_cases i <;> rfl
  have second (i : Fin 3) : metricDiagonal scale (secondComplementary i) = scale := by
    fin_cases i <;> rfl
  have hfactor : scale ^ 2 * scale⁻¹ * scale⁻¹ = 1 := by
    field_simp [hs.ne']
  apply Prod.ext <;> funext i
  · change volumeDensity scale * (metricDiagonal scale (firstComplementary i))⁻¹ *
      (metricDiagonal scale (secondComplementary i))⁻¹ * F.2 i = F.2 i
    rw [volumeDensity_eq, first, second, hfactor, one_mul]
  · change volumeDensity scale * (metricDiagonal scale 0)⁻¹ *
      (metricDiagonal scale (spatialAxis i))⁻¹ * F.1 i = -F.1 i
    rw [volumeDensity_eq, time, spatial, inv_neg, mul_neg, neg_mul, neg_mul, hfactor, one_mul]

theorem hodge_conformal_field {Point : Type*} (scale : Point → ℝ) (F : Point → Coefficients)
    (hs : ∀ x, 0 < scale x) :
    (fun x => starAtScale (scale x) (F x)) = fun x => lorentzStar (F x) :=
  funext fun x => hodge_conformal (scale x) (hs x) (F x)

def gram {V : Type*} (metric : V → V → ℝ) (u v : V) : ℝ :=
  metric u u * metric v v - metric u v * metric v u

def geometricPartner {V : Type*} (metric : V → V → ℝ)
    (orientation : V → V → V → V → ℝ) (u v p q : V) : Prop :=
  gram metric u v ≠ 0 ∧
    metric u p = 0 ∧ metric u q = 0 ∧ metric v p = 0 ∧ metric v q = 0 ∧
    |gram metric p q| = |gram metric u v| ∧ 0 < orientation u v p q

private theorem gram_scale {V : Type*} (metric : V → V → ℝ) (c : ℝ) (u v : V) :
    gram (fun x y => c * metric x y) u v = c ^ 2 * gram metric u v := by
  unfold gram
  ring

/-- H2 directly on the geometric partner relation, for arbitrary vectors. -/
theorem partner_relation_conformal {V : Type*} (metric : V → V → ℝ)
    (orientation : V → V → V → V → ℝ) {c : ℝ} (hc : 0 < c) (u v p q : V) :
    geometricPartner (fun x y => c * metric x y) orientation u v p q ↔
      geometricPartner metric orientation u v p q := by
  have hs : 0 < c ^ 2 := pow_pos hc 2
  simp only [geometricPartner, gram_scale, ne_eq, mul_eq_zero, hc.ne', hs.ne', false_or,
    abs_mul, abs_of_pos hs, mul_right_inj' hs.ne']

theorem partner_plane_type_conformal {V : Type*} (metric : V → V → ℝ)
    {c : ℝ} (hc : 0 < c) (u v : V) :
    0 < gram (fun x y => c * metric x y) u v ↔ 0 < gram metric u v := by
  rw [gram_scale]
  exact mul_pos_iff_of_pos_left (pow_pos hc 2)

/-- In an oriented basis adapted to a plane and its orthogonal complement,
the metric is block diagonal. The two indices of the alternating coefficient
are raised by the inverse of the first block. -/
def raisedBlockCoefficient (g₀₀ g₀₁ g₁₀ g₁₁ f : ℝ) : ℝ :=
  let d := g₀₀ * g₁₁ - g₀₁ * g₁₀
  (g₁₁ / d) * (g₀₀ / d) * f + (-g₀₁ / d) * (-g₁₀ / d) * (-f)

theorem raisedBlockCoefficient_eq (g₀₀ g₀₁ g₁₀ g₁₁ f : ℝ)
    (h : g₀₀ * g₁₁ - g₀₁ * g₁₀ ≠ 0) :
    raisedBlockCoefficient g₀₀ g₀₁ g₁₀ g₁₁ f = f / (g₀₀ * g₁₁ - g₀₁ * g₁₀) := by
  let d := g₀₀ * g₁₁ - g₀₁ * g₁₀
  have hd : d ≠ 0 := h
  change (g₁₁ / d) * (g₀₀ / d) * f + (-g₀₁ / d) * (-g₁₀ / d) * (-f) = f / d
  calc
    _ = (g₀₀ * g₁₁ - g₀₁ * g₁₀) * f / d ^ 2 := by
      field_simp [hd]
      ring
    _ = d * f / d ^ 2 := rfl
    _ = f / d := by
      field_simp [hd]

/-- H1's sign identity in an arbitrary oriented adapted basis, including
nonorthonormal choices within each plane. The second determinant is that of
the complementary block. An equal absolute Gram area yields the sign of the
first block, with no division by the flux itself. -/
theorem adapted_partner_sign (g₀₀ g₀₁ g₁₀ g₁₁ complement f : ℝ)
    (h : g₀₀ * g₁₁ - g₀₁ * g₁₀ ≠ 0)
    (area : |complement| = |g₀₀ * g₁₁ - g₀₁ * g₁₀|) :
    let d := g₀₀ * g₁₁ - g₀₁ * g₁₀
    Real.sqrt |d * complement| * raisedBlockCoefficient g₀₀ g₀₁ g₁₀ g₁₁ f =
      (if 0 < d then 1 else -1) * f := by
  let d := g₀₀ * g₁₁ - g₀₁ * g₁₀
  change Real.sqrt |d * complement| * raisedBlockCoefficient g₀₀ g₀₁ g₁₀ g₁₁ f =
    (if 0 < d then 1 else -1) * f
  have hm : Real.sqrt |d * complement| = |d| := by
    rw [abs_mul, show |complement| = |d| from area, ← pow_two, Real.sqrt_sq (abs_nonneg d)]
  rw [hm, raisedBlockCoefficient_eq _ _ _ _ _ h]
  change |d| * (f / d) = (if 0 < d then 1 else -1) * f
  rcases lt_or_gt_of_ne (show d ≠ 0 from h) with hneg | hpos
  · rw [abs_of_neg hneg, ite_eq_right (not_lt_of_ge hneg.le)]
    field_simp [show d ≠ 0 from h]
  · rw [abs_of_pos hpos, ite_eq_left hpos]
    field_simp [show d ≠ 0 from h]

theorem gram_rebase {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v : V) (a b c d : ℝ) :
    gram (fun x y => g x y) (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * gram (fun x y => g x y) u v := by
  simp only [gram, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Equal absolute Gram area and a positive change-of-basis determinant
determine a unique oriented bivector inside the complementary plane. -/
theorem companion_bivector_unique {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (alternating : ∀ x, ω x x = 0)
    (u v : V) (a b c d : ℝ) (detPos : 0 < a * d - b * c)
    (regular : gram (fun x y => g x y) u v ≠ 0)
    (area : |gram (fun x y => g x y) (a • u + b • v) (c • u + d • v)| =
      |gram (fun x y => g x y) u v|) :
    ω (a • u + b • v) (c • u + d • v) = ω u v := by
  rw [gram_rebase, abs_mul, abs_of_nonneg (sq_nonneg _)] at area
  have hdetSq : (a * d - b * c) ^ 2 = 1 := by
    apply mul_right_cancel₀ (abs_ne_zero.mpr regular)
    rwa [one_mul]
  have hdet : a * d - b * c = 1 := by
    have hfac : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by
      calc
        _ = (a * d - b * c) ^ 2 - 1 := by ring
        _ = 0 := by rw [hdetSq, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (add_pos detPos zero_lt_one).ne')
  have hswap : ω v u = -ω u v := by
    have h := alternating (u + v)
    simp only [map_add, LinearMap.add_apply, alternating, zero_add, add_zero] at h
    linarith
  calc
    _ = (a * d - b * c) * ω u v := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        alternating, hswap]
      ring
    _ = _ := by rw [hdet, one_mul]

def evaluate (F bivector : Coefficients) : ℝ :=
  ∑ i : Fin 3, (F.1 i * bivector.1 i + F.2 i * bivector.2 i)

/-- Once an oriented complementary bivector is identified by its
coefficients, H1's evaluation identity follows for every two-form. -/
theorem partner_evaluation (F p q : Coefficients) (sign : ℝ)
    (partner : q = sign • lorentzStar p) :
    evaluate (lorentzStar F) q = sign * evaluate F p := by
  rw [partner, evaluate, evaluate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change F.2 i * (sign * p.2 i) + (-F.1 i) * (sign * (-p.1 i)) =
    sign * (F.1 i * p.1 i + F.2 i * p.2 i)
  ring

/-- The six oriented coordinate partners already determine the two-form
identity in H. Equations use products so every coefficient can vanish. -/
theorem coordinate_partners_iff (F G : Coefficients) (coupling : ℝ) :
    (∀ i, G.1 i = coupling * F.2 i ∧ G.2 i = -coupling * F.1 i) ↔
      G = coupling • lorentzStar F := by
  constructor
  · intro h
    apply Prod.ext <;> funext i
    · exact (h i).1
    · change G.2 i = coupling * (-F.1 i)
      rw [(h i).2, neg_mul, mul_neg]
  · rintro rfl i
    refine ⟨rfl, ?_⟩
    change coupling * (-F.1 i) = -coupling * F.1 i
    rw [neg_mul, mul_neg]

theorem duality_reciprocal (F G : Coefficients) {coupling : ℝ}
    (hc : coupling ≠ 0) (relation : G = coupling • lorentzStar F) :
    -F = coupling⁻¹ • lorentzStar G := by
  rw [relation, map_smul, lorentzStar_square, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Even a nonzero F can vanish on one of the nondegenerate coordinate
planes. The corresponding quotient cannot express the constitutive law. -/
theorem unqualified_E3_quotient_fails :
    ∃ F : Coefficients, F ≠ 0 ∧ F.2 0 = 0 ∧ (lorentzStar F).1 0 = 0 ∧
      (lorentzStar F).1 0 / F.2 0 ≠ 1 := by
  let F : Coefficients := (![1, 0, 0], 0)
  refine ⟨F, ?_, rfl, rfl, by norm_num [F, lorentzStar]⟩
  intro hz
  have h := congrArg (fun A : Coefficients => A.1 0) hz
  norm_num [F] at h

#print axioms lorentzStar_square
#print axioms hodge_conformal
#print axioms hodge_conformal_field
#print axioms partner_relation_conformal
#print axioms partner_plane_type_conformal
#print axioms adapted_partner_sign
#print axioms companion_bivector_unique
#print axioms partner_evaluation
#print axioms coordinate_partners_iff
#print axioms duality_reciprocal
#print axioms unqualified_E3_quotient_fails

end

end Physics.HodgeAlgebra
