module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Midpoint acceleration and the Lorentz force

The ratio statement uses cross products, which are defined even for tangent
directions at which one of the evaluations is zero.
-/

namespace Physics.LorentzForce

open Filter Set
open scoped Topology

noncomputable section

variable {V : Type*}

section Trajectories

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

def midpointDeviation (x : ℝ → V) (t h : ℝ) : V :=
  x t - (1 / 2 : ℝ) • (x (t - h) + x (t + h))

/-- Section 2 and §8.3. The normalized midpoint deviation converges to
the second derivative of the trajectory. -/
theorem midpoint_acceleration (x : ℝ → V) (hx : ContDiff ℝ 2 x) (t : ℝ) :
    Tendsto (fun h => (h ^ 2)⁻¹ • ((-2 : ℝ) • midpointDeviation x t h))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv x) t)) := by
  let R (y : ℝ) := x y - taylorWithinEval x 2 univ t y
  have hr : Tendsto (fun y => ((y - t) ^ 2)⁻¹ • R y) (𝓝 t) (𝓝 0) :=
    (taylor_isLittleO_univ (x₀ := t) (n := 2) hx).tendsto_inv_smul_nhds_zero
  have hp : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hm : Tendsto (fun h : ℝ => t - h) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  have hplus : Tendsto (fun h : ℝ => (h ^ 2)⁻¹ • R (t + h)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, add_sub_cancel_left] using hr.comp hp
  have hminus : Tendsto (fun h : ℝ => (h ^ 2)⁻¹ • R (t - h)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_sub_cancel_left, neg_sq] using hr.comp hm
  have htaylor (y : ℝ) : taylorWithinEval x 2 univ t y =
      x t + (y - t) • deriv x t + ((y - t) ^ 2 / 2) • deriv (deriv x) t := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    norm_num [iteratedDerivWithin_univ, iteratedDeriv_succ, div_eq_mul_inv, mul_comm]
  have hdeviation (h : ℝ) : (-2 : ℝ) • midpointDeviation x t h =
      h ^ 2 • deriv (deriv x) t + (R (t + h) + R (t - h)) := by
    simp only [midpointDeviation, R, htaylor, add_sub_cancel_left, sub_sub_cancel_left, neg_sq]
    module
  have hlimit : Tendsto
      (fun h : ℝ => deriv (deriv x) t + ((h ^ 2)⁻¹ • R (t + h) + (h ^ 2)⁻¹ • R (t - h)))
      (𝓝 0) (𝓝 (deriv (deriv x) t)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := deriv (deriv x) t)).add
      (hplus.add hminus)
  refine (hlimit.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  rw [hdeviation, smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hn), one_smul, smul_add]

end Trajectories

/-- The ratios of projected acceleration and field evaluation agree in all
directions exactly when there is a unique proportionality coefficient. -/
theorem theoremL (projection field : V → ℝ) (nonzero : ∃ w, field w ≠ 0) :
    (∀ v w, projection v * field w = projection w * field v) ↔
      ∃! κ : ℝ, ∀ v, projection v = κ * field v := by
  obtain ⟨w, hw⟩ := nonzero
  constructor
  · intro h
    refine ⟨projection w / field w, ?_, ?_⟩
    · intro v
      apply (eq_div_iff hw).mpr (h v w) |>.trans
      rw [div_mul_eq_mul_div]
    · intro c hc
      exact ((div_eq_iff hw).mpr (hc w)).symm
  · rintro ⟨κ, hκ, _⟩ v w
    rw [hκ v, hκ w]
    ring

/-- Literal equality of zero directions additionally requires nonzero κ. -/
theorem same_zero_directions {projection field : V → ℝ} {κ : ℝ}
    (nonzero : ∃ w, field w ≠ 0) (hscale : ∀ v, projection v = κ * field v) :
    (∀ v, projection v = 0 ↔ field v = 0) ↔ κ ≠ 0 := by
  obtain ⟨w, hw⟩ := nonzero
  constructor
  · intro hz hκ
    exact hw ((hz w).mp (by rw [hscale, hκ, zero_mul]))
  · intro hκ v
    rw [hscale, mul_eq_zero]
    simp [hκ]

/-- E4′ compares the same coefficient at different points of a worldline. -/
theorem lorentz_force_along_worldline {Time : Type*} (projection field : Time → V → ℝ)
    (nonzero : ∃ t v, field t v ≠ 0) :
    (∀ t s v w, projection t v * field s w = projection s w * field t v) ↔
      ∃! κ : ℝ, ∀ t v, projection t v = κ * field t v := by
  let A (p : Time × V) := projection p.1 p.2
  let B (p : Time × V) := field p.1 p.2
  have hn : ∃ p, B p ≠ 0 := by
    obtain ⟨t, v, h⟩ := nonzero
    exact ⟨(t, v), h⟩
  constructor
  · intro H
    obtain ⟨κ, hκ, hu⟩ := (theoremL A B hn).mp (fun p q => H p.1 q.1 p.2 q.2)
    exact ⟨κ, fun t v => hκ (t, v), fun c hc => hu c fun p => hc p.1 p.2⟩
  · rintro ⟨κ, hκ, _⟩ t s v w
    rw [hκ t v, hκ s w]
    ring

/-- Ratios of the normalized projection and flux can be compared by taking
the limit of their cross-product difference. -/
theorem normalized_e4_iff {Step : Type*} {l : Filter Step} [NeBot l]
    {p f : Step → V → ℝ} {projection field : V → ℝ}
    (hp : ∀ v, Tendsto (fun h => p h v) l (𝓝 (projection v)))
    (hf : ∀ v, Tendsto (fun h => f h v) l (𝓝 (field v)))
    (nonzero : ∃ w, field w ≠ 0) :
    (∀ v w, Tendsto (fun h => p h v * f h w - p h w * f h v) l (𝓝 0)) ↔
      ∃! κ : ℝ, ∀ v, projection v = κ * field v := by
  rw [← theoremL projection field nonzero]
  constructor
  · intro h v w
    exact sub_eq_zero.mp (tendsto_nhds_unique
      (((hp v).mul (hf w)).sub ((hp w).mul (hf v))) (h v w))
  · intro h v w
    simpa only [sub_eq_zero.mpr (h v w)] using
      ((hp v).mul (hf w)).sub ((hp w).mul (hf v))

/-- The coordinate statement of L with its actual midpoint measurements.
The field premise is the small-surface density supplied by a flux representation. -/
theorem normalized_lorentz_force [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : ℝ → V) (hx : ContDiff ℝ 2 x) (t : ℝ)
    (g F : V →L[ℝ] V →L[ℝ] ℝ)
    (flux : ℝ → V → ℝ)
    (hflux : ∀ v, Tendsto (fun h => flux h v) (𝓝[≠] (0 : ℝ))
      (𝓝 (F v (deriv x t))))
    (nonzero : ∃ w, F w (deriv x t) ≠ 0) :
    let a := deriv (deriv x) t
    let projection (h : ℝ) (v : V) := g ((h ^ 2)⁻¹ • ((-2 : ℝ) • midpointDeviation x t h)) v
    (∀ v w, Tendsto (fun h => projection h v * flux h w - projection h w * flux h v)
      (𝓝[≠] (0 : ℝ)) (𝓝 0)) ↔ ∃! κ : ℝ, ∀ v, g a v = κ * F v (deriv x t) := by
  dsimp
  apply normalized_e4_iff _ hflux nonzero
  intro v
  exact ((g.flip v).continuous.tendsto _).comp (midpoint_acceleration x hx t)

/-- For a proper-time parametrization, the tangent has constant metric norm,
so its derivative is orthogonal to it for any fixed symmetric metric. -/
theorem proper_time_orthogonality [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (symmetric : ∀ v w, g v w = g w v) {velocity : ℝ → V} {a : V} {t c : ℝ}
    (ht : HasDerivAt velocity a t) (hunit : ∀ s, g (velocity s) (velocity s) = c) :
    g a (velocity t) = 0 := by
  have h := (g.hasFDerivAt.comp_hasDerivAt t ht).clm_apply ht
  have hg : (fun s => g (velocity s) (velocity s)) = fun _ => c := funext hunit
  have hsum : g a (velocity t) + g (velocity t) a = 0 := by
    have hh : HasDerivAt (fun s => g (velocity s) (velocity s))
        (g a (velocity t) + g (velocity t) a) t := h
    rw [hg] at hh
    exact hh.unique (hasDerivAt_const t c)
  rw [symmetric (velocity t) a] at hsum
  linarith

#print axioms midpoint_acceleration
#print axioms theoremL
#print axioms same_zero_directions
#print axioms lorentz_force_along_worldline
#print axioms normalized_e4_iff
#print axioms normalized_lorentz_force
#print axioms proper_time_orthogonality

end

end Physics.LorentzForce
