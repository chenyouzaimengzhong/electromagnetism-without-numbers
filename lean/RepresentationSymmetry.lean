module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Coordinate and unit transformations of the represented vacuum theory

The global Zeeman classification is used as a stated hypothesis, as in the
note. Preservation of the numerical causal order and transformation of the
constitutive constant are proved here.
-/

namespace Physics.RepresentationSymmetry

noncomputable section

abbrev Event := Fin 4 → ℝ

def lorentzSquare (v : Event) : ℝ := -(v 0)^2 + (v 1)^2 + (v 2)^2 + (v 3)^2

def Future (v : Event) : Prop := 0 ≤ v 0 ∧ lorentzSquare v ≤ 0

def after (x y : Event) : Prop := Future (x - y)

theorem future_smul_iff {s : ℝ} (hs : 0 < s) (v : Event) :
    Future (s • v) ↔ Future v := by
  have hq : lorentzSquare (s • v) = s ^ 2 * lorentzSquare v := by
    simp only [lorentzSquare, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have h0 : 0 ≤ s * v 0 := h.1
    have h1 := h.2
    rw [hq] at h1
    exact ⟨nonneg_of_mul_nonneg_right h0 hs,
      nonpos_of_mul_nonpos_right h1 (pow_pos hs 2)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨mul_nonneg hs.le h0, ?_⟩
    rw [hq]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hs.le _) h1

structure Similarity where
  translation : Event
  dilation : ℝ
  dilation_pos : 0 < dilation
  linear : Event ≃ₗ[ℝ] Event
  lorentz : ∀ v, lorentzSquare (linear v) = lorentzSquare v
  timeOrientation : ∀ v, Future (linear v) ↔ Future v

def Similarity.apply (a : Similarity) (x : Event) : Event :=
  a.translation + a.dilation • a.linear x

def Similarity.Proper (a : Similarity) : Prop :=
  0 < LinearMap.det a.linear.toLinearMap

theorem Similarity.preserves_causality (a : Similarity) (x y : Event) :
    after (a.apply x) (a.apply y) ↔ after x y := by
  unfold after Similarity.apply
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
    future_smul_iff a.dilation_pos, a.timeOrientation]

/-- An invertible linear map cannot reverse the sign of a Lorentz
quadratic form up to scale. A plane of purely spatial vectors contains a
nonzero vector whose image still has time coordinate zero. -/
theorem lorentz_scale_positive (L : Event ≃ₗ[ℝ] Event) {c : ℝ}
    (hscale : ∀ x, lorentzSquare (L x) = c * lorentzSquare x) : 0 < c := by
  let e₁ : Event := Pi.single 1 1
  let e₂ : Event := Pi.single 2 1
  have he₁ : lorentzSquare e₁ = 1 := by norm_num [lorentzSquare, e₁, Pi.single_apply]
  have hsign : 0 ≤ c := by
    let p : ℝ := L e₁ 0
    let q : ℝ := L e₂ 0
    have existsSpatial : ∃ x : Event, L x 0 = 0 ∧ 0 < lorentzSquare x := by
      by_cases hp : p = 0
      · exact ⟨e₁, hp, he₁ ▸ zero_lt_one⟩
      · let x := q • e₁ - p • e₂
        refine ⟨x, ?_, ?_⟩
        · simp only [x, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          change q * p - p * q = 0
          ring
        · have hx : lorentzSquare x = q ^ 2 + p ^ 2 := by
            norm_num [x, e₁, e₂, lorentzSquare, Pi.single_apply, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
          rw [hx]
          exact add_pos_of_nonneg_of_pos (sq_nonneg q) (sq_pos_of_ne_zero hp)
    obtain ⟨x, htime, hs⟩ := existsSpatial
    have hL : 0 ≤ lorentzSquare (L x) := by
      rw [lorentzSquare, htime]
      positivity
    rw [hscale] at hL
    exact nonneg_of_mul_nonneg_left hL hs
  have hnonzero : c ≠ 0 := by
    intro hzero
    obtain ⟨x, hx⟩ := L.surjective e₁
    have h := hscale x
    rw [hx, he₁, hzero, zero_mul] at h
    norm_num at h
  exact lt_of_le_of_ne hsign hnonzero.symm

/-- The scale factor found from the null cone can be peeled off, leaving
a linear Lorentz transformation. -/
theorem lorentz_normalize (L : Event ≃ₗ[ℝ] Event) {c : ℝ}
    (hscale : ∀ x, lorentzSquare (L x) = c * lorentzSquare x) :
    ∃ s : ℝ, ∃ R : Event →ₗ[ℝ] Event, 0 < s ∧ Function.Bijective R ∧
      (∀ x, L x = s • R x) ∧ ∀ x, lorentzSquare (R x) = lorentzSquare x := by
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.2 (lorentz_scale_positive L hscale)
  have hsq : s ^ 2 = c := Real.sq_sqrt (lorentz_scale_positive L hscale).le
  let R : Event →ₗ[ℝ] Event := s⁻¹ • L.toLinearMap
  have hR (x : Event) : L x = s • R x := by
    simp only [R, LinearMap.smul_apply, LinearEquiv.coe_coe, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]
  refine ⟨s, R, hs, ⟨?_, ?_⟩, hR, ?_⟩
  · intro x y he
    exact L.injective (by rw [hR x, hR y, he])
  · intro y
    obtain ⟨x, hx⟩ := L.surjective (s • y)
    exact ⟨x, smul_right_injective Event hs.ne' ((hR x).symm.trans hx)⟩
  · intro x
    have hq (y : Event) : lorentzSquare (s • y) = s ^ 2 * lorentzSquare y := by
      simp only [lorentzSquare, Pi.smul_apply, smul_eq_mul]
      ring
    apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
    rw [← hq, ← hR, hscale, hsq]

structure Chart (Point : Type*) (causal : Point → Point → Prop) where
  coordinate : Point ≃ Event
  causal_iff : ∀ p q, after (coordinate p) (coordinate q) ↔ causal p q

def ZeemanClassification : Prop :=
  ∀ f : Event ≃ Event, (∀ x y, after (f x) (f y) ↔ after x y) →
    ∃ a : Similarity, ∀ x, f x = a.apply x

/-- The coordinate part of Z, with Zeeman's global classification supplied.
The orientation premise is applied to the affine representative found by Zeeman. -/
theorem coordinate_uniqueness {Point : Type*} {causal : Point → Point → Prop}
    (a b : Chart Point causal) (zeeman : ZeemanClassification)
    (oriented : ∀ s : Similarity, (∀ p, b.coordinate p = s.apply (a.coordinate p)) → s.Proper) :
    ∃ s : Similarity, s.Proper ∧ ∀ p, b.coordinate p = s.apply (a.coordinate p) := by
  let transition := a.coordinate.symm.trans b.coordinate
  have htransition (x y : Event) : after (transition x) (transition y) ↔ after x y := by
    have h := (b.causal_iff (a.coordinate.symm x) (a.coordinate.symm y)).trans
      (a.causal_iff (a.coordinate.symm x) (a.coordinate.symm y)).symm
    simpa [transition] using h
  obtain ⟨s, hs⟩ := zeeman transition htransition
  have h (p : Point) : b.coordinate p = s.apply (a.coordinate p) := by
    simpa [transition] using hs (a.coordinate p)
  exact ⟨s, oriented s h, h⟩

/-- The two independently chosen positive flux scales act on the
constitutive constant by their quotient. -/
theorem constitutive_rescaling {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hodge : V →ₗ[ℝ] V) (F G : V) {unitF unitG coupling : ℝ}
    (hF : 0 < unitF) (relation : G = coupling • hodge F) :
    unitG • G = ((unitG / unitF) * coupling) • hodge (unitF • F) := by
  rw [relation, map_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hF.ne']

theorem flux_order_rescaling {Surface : Type*} (F : Surface → ℝ)
    {c : ℝ} (hc : 0 < c) (a b : Surface) :
    c * F a ≤ c * F b ↔ F a ≤ F b :=
  mul_le_mul_iff_of_pos_left hc

/-- The coordinate and flux comparisons in Z, given the two flux
representation uniqueness statements and the coordinate classification. -/
theorem theoremZ {Point Surface : Type*} {causal : Point → Point → Prop}
    (a b : Chart Point causal) (zeeman : ZeemanClassification)
    (oriented : ∀ s : Similarity, (∀ p, b.coordinate p = s.apply (a.coordinate p)) → s.Proper)
    (F F' G G' : Surface → ℝ)
    (uniqueF : ∃ c : ℝ, 0 < c ∧ ∀ S, F' S = c * F S)
    (uniqueG : ∃ c : ℝ, 0 < c ∧ ∀ S, G' S = c * G S) :
    ∃ s : Similarity, s.Proper ∧ (∀ p, b.coordinate p = s.apply (a.coordinate p)) ∧
      ∃ cF cG : ℝ, 0 < cF ∧ 0 < cG ∧
        ∀ S, F' S = cF * F S ∧ G' S = cG * G S := by
  obtain ⟨s, hs, hcoord⟩ := coordinate_uniqueness a b zeeman oriented
  obtain ⟨cF, hF, eF⟩ := uniqueF
  obtain ⟨cG, hG, eG⟩ := uniqueG
  exact ⟨s, hs, hcoord, cF, cG, hF, hG, fun S => ⟨eF S, eG S⟩⟩

/-- On a spatial coordinate axis a nontrivial special conformal map is
t ↦ t/(1−t). It cannot agree with an affine map even on its domain. -/
theorem special_conformal_axis_nonaffine :
    ¬∃ a b : ℝ, ∀ t : ℝ, t ≠ 1 → t / (1 - t) = a + b * t := by
  rintro ⟨a, b, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h (1 / 2) (by norm_num)
  have h2 := h (-1) (by norm_num)
  norm_num at h0 h1 h2
  linarith

#print axioms Similarity.preserves_causality
#print axioms lorentz_scale_positive
#print axioms lorentz_normalize
#print axioms coordinate_uniqueness
#print axioms constitutive_rescaling
#print axioms theoremZ
#print axioms special_conformal_axis_nonaffine

end

end Physics.RepresentationSymmetry
