module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Flux geometry for §§7.4–7.5

The integral of a two-form over the reference triangle has a factor of one half.
The tetrahedron relation determines a bilinear triangle density without a tiling
argument. The geometry needed to derive this relation is recorded explicitly.
-/

namespace Physics.FluxGeometry

open Filter MeasureTheory
open scoped Topology

noncomputable section

/-! ## The triangle normalization -/

/-- Integrate the constant pullback coefficient of a two-form over
`0 ≤ s ≤ 1`, `0 ≤ t ≤ 1 - s`, the oriented reference triangle. -/
def constantTriangleIntegral (coefficient : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - s), coefficient

theorem constantTriangleIntegral_eq (coefficient : ℝ) :
    constantTriangleIntegral coefficient = coefficient / 2 := by
  unfold constantTriangleIntegral
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h : (fun s : ℝ => (1 - s) * coefficient) =
      fun s => (1 : ℝ) * coefficient - s * coefficient := by
    funext s
    ring
  rw [h, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      integral_id]
    simp only [smul_eq_mul]
    ring
  · exact continuous_const.intervalIntegrable _ _
  · exact (continuous_id.mul continuous_const).intervalIntegrable _ _

/-- The constant form `dx ∧ dy` on the real coordinate plane. -/
def coordinateForm (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem coordinateForm_tetrahedron (u v w : ℝ × ℝ) :
    coordinateForm u v + coordinateForm v w + coordinateForm w u =
      coordinateForm (v - u) (w - u) := by
  simp only [coordinateForm, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Flux on the triangle with edges `ε(1,0)` and `ε(0,1)`. Translation of
the base point does not affect the constant form's pullback coefficient. -/
def scaledCoordinateFlux (ε : ℝ) : ℝ :=
  constantTriangleIntegral (coordinateForm (ε, 0) (0, ε))

theorem scaledCoordinateFlux_quotient {ε : ℝ} (hε : ε ≠ 0) :
    scaledCoordinateFlux ε / ε ^ 2 = 1 / 2 := by
  rw [scaledCoordinateFlux, constantTriangleIntegral_eq]
  unfold coordinateForm
  dsimp
  field_simp
  ring

/-- Even for the constant form, the small triangle limit and the integral
of that limit on the unit triangle differ by a factor of two. -/
theorem triangle_limit_normalization_counterexample :
    Tendsto (fun ε : ℝ => scaledCoordinateFlux ε / ε ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) ∧
    scaledCoordinateFlux 1 ≠ constantTriangleIntegral (1 / 2) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (scaledCoordinateFlux_quotient hε).symm
  · rw [scaledCoordinateFlux, constantTriangleIntegral_eq, constantTriangleIntegral_eq]
    norm_num [coordinateForm]

/-- For an oriented cross product w, the triangle area times the cube of
the third unit-normal component is w₃³ / (2 ‖w‖²). -/
def cubicNormalFlux (w : ℝ × ℝ × ℝ) : ℝ :=
  w.2.2 ^ 3 / (2 * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))

def cross (u v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- The cubic-normal model of §11.4 has a nonvanishing boundary density
on the tetrahedron with vertices 0 and the three unit coordinate vectors. -/
theorem cubic_normal_unit_boundary :
    let u : ℝ × ℝ × ℝ := (1, 0, 0)
    let v : ℝ × ℝ × ℝ := (0, 1, 0)
    let w : ℝ × ℝ × ℝ := (0, 0, 1)
    cubicNormalFlux (cross (v - u) (w - u)) - cubicNormalFlux (cross v w) +
      cubicNormalFlux (cross u w) - cubicNormalFlux (cross u v) = -(1 / 3) := by
  norm_num [cubicNormalFlux, cross]

#print axioms cubic_normal_unit_boundary

/-! ## Tetrahedron algebra -/

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Limiting identities from reversal, cyclic reanchoring, scaling, degenerate
triangles and the signed tetrahedron relation. -/
structure TriangleIdentities (f : E → E → ℝ) : Prop where
  swap : ∀ u v, f v u = -f u v
  rotate : ∀ u v, f u v = f (v - u) (-u)
  scale : ∀ (t : ℝ) u v, f (t • u) (t • v) = t ^ 2 * f u v
  degenerate : ∀ (t : ℝ) u, f u (t • u) = 0
  tetrahedron : ∀ u v w, f u v + f v w + f w u = f (v - u) (w - u)

omit [Module ℝ E] in
private theorem alternating_cocycle_add {P : E → E → ℝ}
    (hs : ∀ u v, P v u = -P u v)
    (hc : ∀ u v w, P u v + P (u + v) w = P v w + P u (v + w))
    (u v w : E) : P (u + v) w = P u w + P v w := by
  have h₁ := hc u v w
  have h₂ := hc w u v
  have h₃ := hc u w v
  rw [hs (u + v) w, hs u w] at h₂
  rw [hs v w, add_comm u w, add_comm w v] at h₃
  linarith

/-- A triangle density satisfying the limiting identities is alternating
and real bilinear, even without any continuity assumption on its directions. -/
theorem triangleDensity_bilinear {f : E → E → ℝ} (h : TriangleIdentities f) :
    (∀ u v w, f (u + v) w = f u w + f v w) ∧
    (∀ u v w, f u (v + w) = f u v + f u w) ∧
    (∀ (t : ℝ) u v, f (t • u) v = t * f u v) ∧
    (∀ (t : ℝ) u v, f u (t • v) = t * f u v) ∧
    (∀ u, f u u = 0) := by
  let P (u v : E) := f u (u + v)
  have heven (u v : E) : f (-u) (-v) = f u v := by
    simpa using h.scale (-1) u v
  have hs (u v : E) : P v u = -P u v := by
    have hrot : f u (u + v) = f (-(u + v)) (-v) := by
      calc
        f u (u + v) = f v (-u) := by simpa [add_sub_cancel_left] using h.rotate u (u + v)
        _ = f (-(u + v)) (-v) := by
          rw [h.rotate v (-u)]
          congr 1
          abel
    dsimp [P]
    rw [add_comm v u, hrot, heven, h.swap v (u + v)]
    ring
  have hc (u v w : E) : P u v + P (u + v) w = P v w + P u (v + w) := by
    have ht := h.tetrahedron u (u + v) (u + v + w)
    rw [h.swap u (u + v + w)] at ht
    simp only [add_sub_cancel_left, add_assoc] at ht
    simpa only [P, add_assoc] using (show
      f u (u + v) + f (u + v) (u + (v + w)) = f v (v + w) + f u (u + (v + w)) by
      linarith)
  have ha := alternating_cocycle_add hs hc
  have hb (u v w : E) : P u (v + w) = P u v + P u w := by
    rw [hs (v + w) u, ha v w u, hs u v, hs u w]
    ring
  have hf (u v : E) : f u v = P u v := by
    have hdiag : P u u = 0 := by linarith [hs u u]
    calc
      f u v = P u (v - u) := by simp [P, sub_eq_add_neg]
      _ = P u v := by
        have hh := hb u (v - u) u
        rw [sub_add_cancel, hdiag, add_zero] at hh
        exact hh.symm
  have hfa (u v w : E) : f (u + v) w = f u w + f v w := by
    simp only [hf, ha]
  have hfb (u v w : E) : f u (v + w) = f u v + f u w := by
    simp only [hf, hb]
  have hbalance (t : ℝ) (u v : E) : f (t • u) v = f u (t • v) := by
    have hh := h.degenerate t (u + v)
    rw [smul_add, hfa, hfb, hfb, h.degenerate, h.degenerate, h.swap (t • u) v] at hh
    linarith
  have hsmul (t : ℝ) (u v : E) : f (t • u) v = t * f u v := by
    have hh := h.scale (t + 1) u v
    rw [add_smul, add_smul, one_smul, one_smul, hfa, hfb, hfb, h.scale, hbalance] at hh
    rw [hbalance t u v]
    linarith only [hh, show (t + 1) ^ 2 * f u v =
      t ^ 2 * f u v + 2 * (t * f u v) + f u v by ring]
  exact ⟨hfa, hfb, hsmul, fun t u v => (hbalance t u v).symm.trans (hsmul t u v),
    fun u => by linarith [h.swap u u]⟩

end Algebra

end

end Physics.FluxGeometry
