module

public import FluxGeometry
public import TriangleSubdivision
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-! # From local flux limits to the triangle identities of R2 -/

namespace Physics.TriangleLimit

open Filter Set MeasureTheory Physics.FluxGeometry
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev TriangleFlux (E : Type*) := E → E → E → ℝ

abbrev smallStep : Filter ℝ := 𝓝[≠] 0


def rate (Φ : TriangleFlux E) (ε : ℝ) (x u v : E) : ℝ :=
  Φ x (ε • u) (ε • v) / ε ^ 2

def boundary (Φ : TriangleFlux E) (x u v w : E) : ℝ :=
  Φ (x + u) (v - u) (w - u) - Φ x v w + Φ x u w - Φ x u v

structure OrientationLaws (Φ : TriangleFlux E) : Prop where
  reverse : ∀ x u v, Φ x v u = -Φ x u v
  rotate : ∀ x u v, Φ x u v = Φ (x + u) (v - u) (-u)
  degenerate : ∀ x u (r : ℝ), Φ x u (r • u) = 0

/-- Uniform convergence on compact base-point sets yields the limit even
when the base point moves by a small displacement. -/
theorem moving_base_limit {Φ f : TriangleFlux E}
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K)
    (continuous : ∀ u v, Continuous (fun x => f x u v)) (x d u v : E) :
    Tendsto (fun ε => rate Φ ε (x + ε • d) u v) smallStep (𝓝 (f x u v)) := by
  let p (ε : ℝ) := x + ε • d
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  let K : Set E := p '' Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image hp
  have eventual : ∀ᶠ ε in smallStep, p ε ∈ K := by
    have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hIp : Icc (-1 : ℝ) 1 ∈ smallStep := nhdsWithin_le_nhds hI
    filter_upwards [hIp] with ε hε
    exact mem_image_of_mem p hε
  have hlimit : Tendsto (fun ε => f (p ε) u v) smallStep (𝓝 (f x u v)) := by
    have h := ((continuous u v).comp hp).tendsto (0 : ℝ)
    simpa only [Function.comp_def, p, zero_smul, add_zero] using h.mono_left nhdsWithin_le_nhds
  have err : Tendsto (fun ε => rate Φ ε (p ε) u v - f (p ε) u v) smallStep (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (uniform K hK u v)) δ hδ,
      eventual] with ε hε hmem
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    simpa only [Real.dist_eq] using hε (p ε) hmem
  simpa only [sub_add_cancel, zero_add, p] using err.add hlimit

private theorem rescaled_step {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun ε : ℝ => r * ε) smallStep smallStep := by
  have h : Tendsto (fun ε : ℝ => r * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r)).mul
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
  unfold smallStep
  refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact mul_ne_zero hr hε

/-- The revised F6′, orientation identities and small tetrahedron bound
give exactly the algebraic hypotheses of the alternating-bilinear lemma. -/
theorem identities_of_local_density {Φ f : TriangleFlux E}
    (orientation : OrientationLaws Φ)
    (localLimit : ∀ x d u v, Tendsto (fun ε => rate Φ ε (x + ε • d) u v)
      smallStep (𝓝 (f x u v)))
    (cauchy : ∀ x u v w, Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (𝓝 0))
    (x : E) : TriangleIdentities (f x) := by
  have fixed (u v : E) : Tendsto (fun ε => rate Φ ε x u v) smallStep (𝓝 (f x u v)) := by
    simpa only [smul_zero, add_zero] using localLimit x 0 u v
  have swap (u v : E) : f x v u = -f x u v := by
    apply tendsto_nhds_unique (fixed v u)
    refine (fixed u v).neg.congr ?_
    intro ε
    rw [rate, rate, orientation.reverse x (ε • u) (ε • v), neg_div]
  have degenerate (r : ℝ) (u : E) : f x u (r • u) = 0 := by
    apply tendsto_nhds_unique (fixed u (r • u))
    apply tendsto_const_nhds.congr
    intro ε
    change 0 = Φ x (ε • u) (ε • r • u) / ε ^ 2
    rw [smul_comm ε r, orientation.degenerate, zero_div]
  refine ⟨swap, ?_, ?_, degenerate, ?_⟩
  · intro u v
    apply tendsto_nhds_unique (fixed u v)
    refine (localLimit x u (v - u) (-u)).congr ?_
    intro ε
    rw [rate, rate, smul_sub, smul_neg, ← orientation.rotate]
  · intro r u v
    by_cases hr : r = 0
    · subst r
      have hz : f x 0 0 = 0 := by simpa only [smul_zero] using degenerate (0 : ℝ) (0 : E)
      simp [hz]
    · apply tendsto_nhds_unique (fixed (r • u) (r • v))
      refine (tendsto_const_nhds.mul ((fixed u v).comp (rescaled_step hr))).congr' ?_
      filter_upwards [show {0}ᶜ ∈ smallStep from self_mem_nhdsWithin] with ε hε
      have hε' : ε ≠ 0 := hε
      change r ^ 2 * rate Φ (r * ε) x u v = rate Φ ε x (r • u) (r • v)
      simp only [rate, smul_smul, mul_comm ε r, mul_pow]
      field_simp
  · intro u v w
    have h := (((localLimit x u (v - u) (w - u)).sub (fixed v w)).add
      (fixed u w)).sub (fixed u v)
    have h' : Tendsto
        (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2)
        smallStep (𝓝 (f x (v - u) (w - u) - f x v w + f x u w - f x u v)) := by
      simpa only [rate, boundary, smul_sub, sub_div, add_div] using h
    have hz := tendsto_nhds_unique h' (cauchy x u v w)
    rw [swap u w]
    linarith

/-- The asymptotic triangular density is half of the coefficient of the
continuous alternating map, as in the corrected R2. -/
def corrected_two_form {f : E → E → ℝ} (identities : TriangleIdentities f)
    (continuous : Continuous fun uv : E × E => f uv.1 uv.2) :
    E [⋀^Fin 2]→L[ℝ] ℝ := by
  obtain ⟨addLeft, addRight, smulLeft, smulRight, diag⟩ := triangleDensity_bilinear identities
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 := h10.symm
  refine ⟨{
    toFun := fun v => 2 * f (v 0) (v 1)
    map_update_add' := ?_
    map_update_smul' := ?_
    cont := ?_
  }, ?_⟩
  · intro _ v i a b
    fin_cases i
    · change 2 * f (Function.update v 0 (a + b) 0) (Function.update v 0 (a + b) 1) =
        2 * f (Function.update v 0 a 0) (Function.update v 0 a 1) +
          2 * f (Function.update v 0 b 0) (Function.update v 0 b 1)
      simp only [Function.update_self, Function.update_of_ne h10, addLeft, mul_add]
    · change 2 * f (Function.update v 1 (a + b) 0) (Function.update v 1 (a + b) 1) =
        2 * f (Function.update v 1 a 0) (Function.update v 1 a 1) +
          2 * f (Function.update v 1 b 0) (Function.update v 1 b 1)
      simp only [Function.update_self, Function.update_of_ne h01, addRight, mul_add]
  · intro _ v i c a
    fin_cases i
    · change 2 * f (Function.update v 0 (c • a) 0) (Function.update v 0 (c • a) 1) =
        c * (2 * f (Function.update v 0 a 0) (Function.update v 0 a 1))
      simp only [Function.update_self, Function.update_of_ne h10, smulLeft]
      ring
    · change 2 * f (Function.update v 1 (c • a) 0) (Function.update v 1 (c • a) 1) =
        c * (2 * f (Function.update v 1 a 0) (Function.update v 1 a 1))
      simp only [Function.update_self, Function.update_of_ne h01, smulRight]
      ring
  · have hp : Continuous (fun v : Fin 2 → E => (v 0, v 1)) :=
      (continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2))
    exact continuous_const.mul (continuous.comp hp)
  · intro v i j he hne
    change 2 * f (v 0) (v 1) = 0
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0 = v 1 at he
      rw [he, diag, mul_zero]
    · change v 1 = v 0 at he
      rw [he, diag, mul_zero]
    · exact (hne rfl).elim

theorem corrected_two_form_apply {f : E → E → ℝ} (identities : TriangleIdentities f)
    (continuous : Continuous fun uv : E × E => f uv.1 uv.2) (u v : E) :
    corrected_two_form identities continuous ![u, v] = 2 * f u v := rfl

/-- R2's local representation statement, including the normalization and
continuous dependence on the base point in each pair of fixed directions. -/
theorem corrected_density_representation {Φ f : TriangleFlux E}
    (orientation : OrientationLaws Φ)
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K)
    (jointContinuous : Continuous fun p : E × (E × E) => f p.1 p.2.1 p.2.2)
    (cauchy : ∀ x u v w, Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (𝓝 0)) :
    ∃ F : E → E [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x u v, F x ![u, v] = 2 * f x u v) ∧
      ∀ u v : E, Continuous fun x => F x ![u, v] := by
  have hc (u v : E) : Continuous (fun x => f x u v) := by
    have hpair : Continuous (fun x : E => (x, (u, v))) :=
      continuous_id.prodMk continuous_const
    exact jointContinuous.comp hpair
  have hcv (x : E) : Continuous (fun uv : E × E => f x uv.1 uv.2) := by
    have hpair : Continuous (fun uv : E × E => (x, uv)) :=
      continuous_const.prodMk continuous_id
    exact jointContinuous.comp hpair
  let F (x : E) := corrected_two_form
    (identities_of_local_density orientation (moving_base_limit uniform hc) cauchy x) (hcv x)
  refine ⟨F, fun x u v => corrected_two_form_apply _ _ u v, ?_⟩
  intro u v
  change Continuous (fun x => 2 * f x u v)
  exact continuous_const.mul (hc u v)

/-- The two positively oriented triangles of a parallelogram are
anchored at opposite corners. Their density is the full two-form. -/
theorem parallelogram_flux_limit {Φ f : TriangleFlux E}
    (orientation : OrientationLaws Φ)
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K)
    (continuous : ∀ u v, Continuous (fun x => f x u v))
    (cauchy : ∀ x u v w, Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (𝓝 0))
    (x u v : E) :
    Tendsto (fun ε => rate Φ ε x u v + rate Φ ε (x + ε • (u + v)) (-u) (-v))
      smallStep (𝓝 (2 * f x u v)) := by
  have limit := moving_base_limit uniform continuous
  have fixed : Tendsto (fun ε => rate Φ ε x u v) smallStep (𝓝 (f x u v)) := by
    simpa only [smul_zero, add_zero] using limit x 0 u v
  have scale := (identities_of_local_density orientation limit cauchy x).scale (-1) u v
  have hneg : f x (-u) (-v) = f x u v := by
    simpa only [neg_one_smul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] using scale
  have opposite := limit x (u + v) (-u) (-v)
  rw [hneg] at opposite
  simpa only [← two_mul] using fixed.add opposite

/-- The residual form of E3 compares the two normalized flux limits even
when the reference field vanishes on a particular plane. -/
theorem flux_residual_limit_iff {F G : ℝ → ℝ} {f g : ℝ}
    (hF : Tendsto F smallStep (𝓝 f)) (hG : Tendsto G smallStep (𝓝 g)) (c : ℝ) :
    Tendsto (fun ε => G ε - c * F ε) smallStep (𝓝 0) ↔ g = c * f := by
  have h := hG.sub ((tendsto_const_nhds (x := c)).mul hF)
  constructor
  · intro hzero
    exact sub_eq_zero.mp (tendsto_nhds_unique h hzero)
  · intro heq
    simpa only [heq, sub_self] using h

theorem uniformRate_of_uniform_convergence {Φ f : TriangleFlux E}
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K) :
    TriangleSubdivision.UniformRate Φ f := by
  intro K hK u v η hη
  have h := (Metric.tendstoUniformlyOn_iff.mp (uniform K hK u v)) η hη
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨δ, hδ, fun s hpos hsmall y hy => ?_⟩
  have hball : s ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hsmall
  have hmem : s ∈ ({0}ᶜ : Set ℝ) := hpos.ne'
  have hnear := hs hball hmem y hy
  rw [Real.dist_eq, abs_sub_comm] at hnear
  exact hnear.le

/-- Pullback integral with a fixed parameter domain. When the domain is
the reference triangle, its area is one half. -/
def parameterIntegral (D : Set (ℝ × ℝ)) (G : TriangleFlux E) : TriangleFlux E :=
  fun x u v => ∫ p in D, G (x + p.1 • u + p.2 • v) u v

def referenceTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem referenceTriangle_compact : IsCompact referenceTriangle := by
  have closed : IsClosed referenceTriangle :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  refine (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset closed ?_
  rintro ⟨s, t⟩ ⟨hs, ht, h⟩
  exact ⟨⟨hs, ht⟩, ⟨by linarith, by linarith⟩⟩

/-- The reference domain in the parameter integral really has area one half. -/
theorem referenceTriangle_area : volume.real referenceTriangle = 1 / 2 := by
  have hm := referenceTriangle_compact.measurableSet
  have hin : IntegrableOn (1 : (ℝ × ℝ) → ℝ) referenceTriangle :=
    continuous_const.continuousOn.integrableOn_compact referenceTriangle_compact
  have hproduct : (Integrable (referenceTriangle.indicator (1 : (ℝ × ℝ) → ℝ))
      ((volume : Measure ℝ).prod volume)) := by
    rw [← Measure.volume_eq_prod]
    exact hin.integrable_indicator hm
  have hfiber (s : ℝ) :
      (∫ t : ℝ, referenceTriangle.indicator (1 : (ℝ × ℝ) → ℝ) (s, t)) =
        (Icc (0 : ℝ) 1).indicator (fun r => ∫ t in Icc (0 : ℝ) (1 - r), (1 : ℝ)) s := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      have hfun :
          (fun t : ℝ => referenceTriangle.indicator (1 : (ℝ × ℝ) → ℝ) (s, t)) =
            (Icc (0 : ℝ) (1 - s)).indicator (1 : ℝ → ℝ) := by
        funext t
        have hmem : (s, t) ∈ referenceTriangle ↔ t ∈ Icc (0 : ℝ) (1 - s) := by
          constructor
          · rintro ⟨_, ht, h⟩
            exact ⟨ht, by linarith⟩
          · intro ht
            exact ⟨hs.1, ht.1, by linarith [ht.2]⟩
        by_cases ht : t ∈ Icc (0 : ℝ) (1 - s)
        · rw [indicator_of_mem ((hmem).mpr ht), indicator_of_mem ht]
          rfl
        · rw [indicator_of_notMem ((not_congr hmem).mpr ht), indicator_of_notMem ht]
      rw [hfun, integral_indicator measurableSet_Icc]
      rfl
    · rw [indicator_of_notMem hs]
      have hfun : (fun t : ℝ => referenceTriangle.indicator (1 : (ℝ × ℝ) → ℝ) (s, t)) = 0 := by
        funext t
        apply indicator_of_notMem
        rintro ⟨hs₀, ht, h⟩
        exact hs ⟨hs₀, by linarith⟩
      rw [hfun]
      change (∫ _ : ℝ, (0 : ℝ)) = 0
      exact integral_zero ℝ ℝ
  calc
    volume.real referenceTriangle = ∫ p in referenceTriangle, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ s : ℝ, ∫ t : ℝ, referenceTriangle.indicator (1 : (ℝ × ℝ) → ℝ) (s, t) := by
      rw [← integral_indicator hm, Measure.volume_eq_prod]
      exact integral_prod _ hproduct
    _ = ∫ s in Icc (0 : ℝ) 1, ∫ t in Icc (0 : ℝ) (1 - s), (1 : ℝ) := by
      simp_rw [hfiber]
      rw [integral_indicator measurableSet_Icc]
    _ = constantTriangleIntegral 1 := by
      rw [constantTriangleIntegral, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2), integral_Icc_eq_integral_Ioc]
    _ = 1 / 2 := constantTriangleIntegral_eq 1

/-- The uniform local rate of the integral is half the two-form
evaluation. Only compactness and the area of the parameter domain are
used in this step. -/
theorem parameterIntegral_uniformRate (D : Set (ℝ × ℝ)) (hD : IsCompact D)
    (area : volume.real D = 1 / 2) {G : TriangleFlux E}
    (continuity : ∀ u v, Continuous fun x => G x u v)
    (scale : ∀ x u v (s : ℝ), G x (s • u) (s • v) = s ^ 2 * G x u v) :
    TriangleSubdivision.UniformRate (parameterIntegral D G) (fun x u v => G x u v / 2) := by
  intro K hK u v η hη
  let H (p : E × ((ℝ × ℝ) × ℝ)) :=
    G (p.1 + (p.2.2 * p.2.1.1) • u + (p.2.2 * p.2.1.2) • v) u v
  have hH : Continuous H := by
    unfold H
    apply (continuity u v).comp
    fun_prop
  let S : Set (E × ((ℝ × ℝ) × ℝ)) := K ×ˢ (D ×ˢ Icc (0 : ℝ) 1)
  have hS : IsCompact S := hK.prod (hD.prod isCompact_Icc)
  obtain ⟨δ, hδ, near⟩ :=
    Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hH.continuousOn)
      η hη
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hsmall x hx => ?_⟩
  have hclose (p : ℝ × ℝ) (hp : p ∈ D) :
      |G (x + (s * p.1) • u + (s * p.2) • v) u v - G x u v| ≤ η := by
    have h₁ : (x, p, s) ∈ S := ⟨hx, hp, hs.le, (lt_of_lt_of_le hsmall (min_le_right _ _)).le⟩
    have h₂ : (x, p, (0 : ℝ)) ∈ S := ⟨hx, hp, le_rfl, zero_le_one⟩
    have hdist : dist (x, p, s) (x, p, (0 : ℝ)) < δ := by
      simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos hs, hδ] using
        (lt_of_lt_of_le hsmall (min_le_left _ _))
    have hp' := near (x, p, s) h₁ (x, p, 0) h₂ hdist
    simpa [H, Real.dist_eq] using hp'.le
  let g (p : ℝ × ℝ) := G (x + (s * p.1) • u + (s * p.2) • v) u v
  have hg : Continuous g := by
    unfold g
    apply (continuity u v).comp
    fun_prop
  have hi : parameterIntegral D G x (s • u) (s • v) / s ^ 2 = ∫ p in D, g p := by
    have hh : (fun p : ℝ × ℝ => G (x + p.1 • (s • u) + p.2 • (s • v)) (s • u) (s • v)) =
        fun p => s ^ 2 * g p := by
      funext p
      rw [scale]
      simp only [g, smul_smul, mul_comm p.1 s, mul_comm p.2 s]
    rw [parameterIntegral, hh, integral_const_mul, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs.ne')]
  rw [hi]
  have hconstant : (∫ _ : ℝ × ℝ in D, G x u v) = G x u v / 2 := by
    rw [setIntegral_const, smul_eq_mul, area]
    ring
  change |(∫ p in D, g p) - G x u v / 2| ≤ η
  rw [← hconstant, ← integral_sub (hg.continuousOn.integrableOn_compact hD)
    (continuous_const.continuousOn.integrableOn_compact hD)]
  have bound := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun p => g p - G x u v) (lt_top_iff_ne_top.mpr hD.measure_ne_top)
    (fun p hp => by simpa only [Real.norm_eq_abs, g] using hclose p hp)
  rw [Real.norm_eq_abs, area] at bound
  linarith

/-- R2 for each triangle once the surface integral has been certified
to obey the midpoint identity and the normalized local-density formula. -/
theorem theoremR2_triangles {Φ f integral : TriangleFlux E}
    (orientation : OrientationLaws Φ)
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K)
    (jointContinuous : Continuous fun p : E × (E × E) => f p.1 p.2.1 p.2.2)
    (cauchy : ∀ x u v w, Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (𝓝 0))
    (cutFlux : TriangleSubdivision.MidpointSplit Φ)
    (cutIntegral : TriangleSubdivision.MidpointSplit integral)
    (integralRate : TriangleSubdivision.UniformRate integral f) :
    (∃ F : E → E [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x u v, F x ![u, v] = 2 * f x u v) ∧
      ∀ u v : E, Continuous fun x => F x ![u, v]) ∧ Φ = integral := by
  exact ⟨corrected_density_representation orientation uniform jointContinuous cauchy,
    TriangleSubdivision.eq_of_midpoint_of_same_rate cutFlux cutIntegral
      (uniformRate_of_uniform_convergence uniform) integralRate⟩

/-- The parameter integral represents the triangle flux once its
reference domain has the midpoint change-of-variables identity. -/
theorem theoremR2_parameter_integral {Φ f : TriangleFlux E}
    (orientation : OrientationLaws Φ)
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K)
    (jointContinuous : Continuous fun p : E × (E × E) => f p.1 p.2.1 p.2.2)
    (cauchy : ∀ x u v w, Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (𝓝 0))
    (cutFlux : TriangleSubdivision.MidpointSplit Φ)
    (D : Set (ℝ × ℝ)) (hD : IsCompact D) (area : volume.real D = 1 / 2)
    (cutIntegral : TriangleSubdivision.MidpointSplit (parameterIntegral D (fun x u v => 2 * f x u v))) :
    Φ = parameterIntegral D (fun x u v => 2 * f x u v) := by
  have hbase (u v : E) : Continuous (fun x => f x u v) := by
    have hpair : Continuous (fun x : E => (x, (u, v))) :=
      continuous_id.prodMk continuous_const
    exact jointContinuous.comp hpair
  have hG (u v : E) : Continuous (fun x => 2 * f x u v) :=
    continuous_const.mul (hbase u v)
  have hscale (x u v : E) (s : ℝ) :
      2 * f x (s • u) (s • v) = s ^ 2 * (2 * f x u v) := by
    obtain ⟨_, _, hL, hR, _⟩ := triangleDensity_bilinear
      (identities_of_local_density orientation (moving_base_limit uniform hbase) cauchy x)
    rw [hL, hR]
    ring
  have hi := parameterIntegral_uniformRate D hD area hG hscale
  have hhalf (x u v : E) : (2 * f x u v) / 2 = f x u v := by ring
  have hi' : TriangleSubdivision.UniformRate (parameterIntegral D (fun x u v => 2 * f x u v)) f := by
    simpa only [hhalf] using hi
  exact TriangleSubdivision.eq_of_midpoint_of_same_rate cutFlux cutIntegral
    (uniformRate_of_uniform_convergence uniform) hi'

#print axioms moving_base_limit
#print axioms identities_of_local_density
#print axioms corrected_two_form_apply
#print axioms corrected_density_representation
#print axioms parallelogram_flux_limit
#print axioms flux_residual_limit_iff
#print axioms parameterIntegral_uniformRate
#print axioms referenceTriangle_area
#print axioms theoremR2_triangles
#print axioms theoremR2_parameter_integral

end

end Physics.TriangleLimit
