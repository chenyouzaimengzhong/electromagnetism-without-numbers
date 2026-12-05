module

public import TriangleLimit
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! # Exact subdivision of the reference triangle -/

namespace Physics.TriangleMidpoint

open Set MeasureTheory Physics.TriangleLimit
open scoped BigOperators Pointwise Topology

noncomputable section

abbrev Param := ℝ × ℝ

private def shift : Fin 4 → Param :=
  ![(0, 0), (1 / 2, 0), (0, 1 / 2), (1 / 2, 1 / 2)]

private def ratio : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, -(1 / 2)]

private def child : Fin 4 → Set Param := ![
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 / 2},
  {p | 1 / 2 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
  {p | 0 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
  {p | p.1 ≤ 1 / 2 ∧ p.2 ≤ 1 / 2 ∧ 1 / 2 ≤ p.1 + p.2}]

private theorem child_closed (i : Fin 4) : IsClosed (child i) := by
  have c₁ : Continuous (fun p : Param => p.1) := continuous_fst
  have c₂ : Continuous (fun p : Param => p.2) := continuous_snd
  have cs : Continuous (fun p : Param => p.1 + p.2) := c₁.add c₂
  fin_cases i
  · exact (isClosed_le continuous_const c₁).inter
      ((isClosed_le continuous_const c₂).inter (isClosed_le cs continuous_const))
  · exact (isClosed_le continuous_const c₁).inter
      ((isClosed_le continuous_const c₂).inter (isClosed_le cs continuous_const))
  · exact (isClosed_le continuous_const c₁).inter
      ((isClosed_le continuous_const c₂).inter (isClosed_le cs continuous_const))
  · exact (isClosed_le c₁ continuous_const).inter
      ((isClosed_le c₂ continuous_const).inter (isClosed_le continuous_const cs))

private theorem child_subset (i : Fin 4) : child i ⊆ referenceTriangle := by
  fin_cases i <;> rintro ⟨s, t⟩ ⟨h₁, h₂, h₃⟩ <;>
    change 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 <;>
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem child_union : (⋃ i : Fin 4, child i) = referenceTriangle := by
  apply Subset.antisymm (iUnion_subset child_subset)
  rintro ⟨s, t⟩ ⟨hs, ht, hst⟩
  apply mem_iUnion.mpr
  by_cases h₁ : 1 / 2 ≤ s
  · exact ⟨1, h₁, ht, hst⟩
  by_cases h₂ : 1 / 2 ≤ t
  · exact ⟨2, hs, h₂, hst⟩
  by_cases h₃ : s + t ≤ 1 / 2
  · exact ⟨0, hs, ht, h₃⟩
  · exact ⟨3, le_of_not_ge h₁, le_of_not_ge h₂, le_of_not_ge h₃⟩

private def offCuts : Set Param :=
  {p | p.1 ≠ 1 / 2 ∧ p.2 ≠ 1 / 2 ∧ p.1 + p.2 ≠ 1 / 2}

private theorem offCuts_measurable : MeasurableSet offCuts :=
  (isClosed_eq continuous_fst continuous_const).measurableSet.compl.inter
    ((isClosed_eq continuous_snd continuous_const).measurableSet.compl.inter
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet.compl)

private theorem ae_offCuts : ∀ᵐ p : Param ∂volume, p ∈ offCuts := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_mem_iff_ae_ae_mem offCuts_measurable]
  have hfirst : ∀ᵐ s : ℝ ∂volume, s ≠ 1 / 2 :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [hfirst] with s hs
  have hsecond : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 := hfirst
  have hsum : ∀ᵐ t : ℝ ∂volume, t ≠ 1 / 2 - s :=
    compl_mem_ae_iff.mpr (measure_singleton _)
  filter_upwards [hsecond, hsum] with t ht hst
  exact ⟨hs, ht, fun h => hst (by linarith)⟩

private theorem pieces_disjoint (i j : Fin 4) (hne : i ≠ j) :
    Disjoint (child i ∩ offCuts) (child j ∩ offCuts) := by
  rw [Set.disjoint_left]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hne rfl).elim
    | rintro ⟨s, t⟩ ⟨⟨a₁, a₂, a₃⟩, good⟩ ⟨⟨b₁, b₂, b₃⟩, _⟩
      rcases good with ⟨hs, ht, hst⟩
      first
      | exact hs (by linarith)
      | exact ht (by linarith)
      | exact hst (by linarith)

private theorem child_image (i : Fin 4) :
    child i = (fun p : Param => shift i + ratio i • p) '' referenceTriangle := by
  let inverse (p : Param) := (ratio i)⁻¹ • (p - shift i)
  have hr : ratio i ≠ 0 := by fin_cases i <;> norm_num [ratio]
  have round (p : Param) : shift i + ratio i • inverse p = p := by
    rw [show inverse p = (ratio i)⁻¹ • (p - shift i) from rfl, smul_smul,
      mul_inv_cancel₀ hr, one_smul, add_comm, sub_add_cancel]
  have geom (p : Param) : shift i + ratio i • p ∈ child i ↔ p ∈ referenceTriangle := by
    rcases p with ⟨s, t⟩
    fin_cases i <;>
      norm_num [shift, ratio, child, referenceTriangle, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    all_goals intro _ _; constructor <;> intro h <;> linarith
  ext p
  constructor
  · intro hp
    have hi : shift i + ratio i • inverse p ∈ child i := by rw [round]; exact hp
    exact ⟨inverse p, (geom _).mp hi, round p⟩
  · rintro ⟨q, hq, rfl⟩
    exact (geom q).mpr hq

private theorem reference_divides (f : Param → ℝ) (hf : Continuous f) :
    (∫ x in referenceTriangle, f x) = ∑ i : Fin 4, ∫ x in child i, f x := by
  have hcover : (⋃ i : Fin 4, child i ∩ offCuts) = referenceTriangle ∩ offCuts := by
    rw [← child_union]
    exact (iUnion_inter _ _).symm
  have hset (s : Set Param) : s ∩ offCuts =ᵐ[volume] s := by
    filter_upwards [ae_offCuts] with p hp
    simp [hp]
  calc
    _ = ∫ x in referenceTriangle ∩ offCuts, f x := (setIntegral_congr_set (hset _)).symm
    _ = ∫ x in ⋃ i : Fin 4, child i ∩ offCuts, f x := by rw [hcover]
    _ = ∑ i : Fin 4, ∫ x in child i ∩ offCuts, f x := by
      have hsum := integral_biUnion_finset (f := f) (μ := volume)
        (s := fun i : Fin 4 => child i ∩ offCuts) Finset.univ
        (fun i _ => (child_closed i).measurableSet.inter offCuts_measurable)
        (fun i _ j _ h => pieces_disjoint i j h)
        (fun i _ => (hf.continuousOn.integrableOn_compact referenceTriangle_compact).mono_set
          (Set.inter_subset_left.trans (child_subset i)))
      simpa using hsum
    _ = _ := Finset.sum_congr rfl fun i _ => setIntegral_congr_set (hset _)

private theorem child_change_variables (f : Param → ℝ) (i : Fin 4) :
    (∫ x in child i, f x) =
      (ratio i) ^ 2 * ∫ p in referenceTriangle, f (shift i + ratio i • p) := by
  have hr : ratio i ≠ 0 := by fin_cases i <;> norm_num [ratio]
  let _ : (volume : Measure Param).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let e := Homeomorph.addLeft (shift i)
  have ht : MeasurePreserving (fun p : Param => shift i + p) volume volume :=
    measurePreserving_add_left volume (shift i)
  have hmeas : MeasurableEmbedding (fun p : Param => shift i + p) :=
    e.toMeasurableEquiv.measurableEmbedding
  rw [child_image]
  have hEq :
      (fun p : Param => shift i + ratio i • p) '' referenceTriangle =
        (fun p : Param => shift i + p) '' (ratio i • referenceTriangle) := by
    change _ = (fun p : Param => shift i + p) '' ((fun p : Param => ratio i • p) '' referenceTriangle)
    rw [← Set.image_comp]
    rfl
  rw [hEq, ht.setIntegral_image_emb hmeas]
  have hchange := Measure.setIntegral_comp_smul (volume : Measure Param)
    (fun p : Param => f (shift i + p)) referenceTriangle hr
  have hdim : Module.finrank ℝ Param = 2 := by simp [Param, Module.finrank_prod]
  rw [hdim, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), smul_eq_mul] at hchange
  change _ = (ratio i) ^ 2 * ∫ p in referenceTriangle, (fun q : Param => f (shift i + q)) (ratio i • p)
  rw [hchange, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr), one_mul]

/-- The exact four-triangle midpoint rule for the parameter integral of a
continuous coefficient field with quadratic joint scaling in its two edges. -/
theorem reference_parameter_integral_midpoint {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : TriangleFlux E}
    (continuous : ∀ u v, Continuous fun x => G x u v)
    (scales : ∀ x u v (r : ℝ), G x (r • u) (r • v) = r ^ 2 * G x u v) :
    TriangleSubdivision.MidpointSplit (parameterIntegral referenceTriangle G) := by
  intro x u v
  let f (p : Param) := G (x + p.1 • u + p.2 • v) u v
  have hf : Continuous f := by
    unfold f
    apply (continuous u v).comp
    fun_prop
  have piece (i : Fin 4) :
      (∫ p in child i, f p) =
        parameterIntegral referenceTriangle G (x + (shift i).1 • u + (shift i).2 • v)
          (ratio i • u) (ratio i • v) := by
    rw [child_change_variables, parameterIntegral, ← integral_const_mul]
    apply setIntegral_congr_fun referenceTriangle_compact.measurableSet
    intro p _
    change (ratio i) ^ 2 * f (shift i + ratio i • p) =
      G (x + (shift i).1 • u + (shift i).2 • v + p.1 • (ratio i • u) + p.2 • (ratio i • v))
        (ratio i • u) (ratio i • v)
    rw [scales]
    congr 1
    unfold f
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    module
  change (∫ p in referenceTriangle, f p) = _
  rw [reference_divides f hf, Fin.sum_univ_four, piece, piece, piece, piece]
  simp [shift, ratio, neg_smul, add_assoc]

/-- The corrected R2 integral formula for the standard reference triangle.
The nominal flux still supplies the orientation, additive subdivision,
uniform density and small-tetrahedron premises. -/
theorem theoremR2_reference_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ f : TriangleFlux E} (orientation : OrientationLaws Φ)
    (uniform : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K)
    (jointContinuous : Continuous fun p : E × (E × E) => f p.1 p.2.1 p.2.2)
    (cauchy : ∀ x u v w, Filter.Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (nhds 0))
    (cutFlux : TriangleSubdivision.MidpointSplit Φ) :
    Φ = parameterIntegral referenceTriangle (fun x u v => 2 * f x u v) := by
  have hbase (u v : E) : Continuous (fun x => f x u v) := by
    have hpair : Continuous (fun x : E => (x, (u, v))) :=
      continuous_id.prodMk continuous_const
    exact jointContinuous.comp hpair
  have hG (u v : E) : Continuous (fun x => 2 * f x u v) :=
    continuous_const.mul (hbase u v)
  have hscale (x u v : E) (s : ℝ) :
      2 * f x (s • u) (s • v) = s ^ 2 * (2 * f x u v) := by
    obtain ⟨_, _, hL, hR, _⟩ := Physics.FluxGeometry.triangleDensity_bilinear
      (identities_of_local_density orientation (moving_base_limit uniform hbase) cauchy x)
    rw [hL, hR]
    ring
  exact theoremR2_parameter_integral orientation uniform jointContinuous cauchy cutFlux
    referenceTriangle referenceTriangle_compact referenceTriangle_area
    (reference_parameter_integral_midpoint hG hscale)

/-- R2 under the bounded-direction uniform convergence of the revised F6′. -/
theorem theoremR2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ f : TriangleFlux E} (orientation : OrientationLaws Φ)
    (uniform : ∀ (K : Set E), IsCompact K → ∀ (R : ℝ), 0 ≤ R →
      TendstoUniformlyOn (fun ε (p : E × (E × E)) => rate Φ ε p.1 p.2.1 p.2.2)
        (fun p => f p.1 p.2.1 p.2.2) smallStep
        (K ×ˢ (Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : E) R)))
    (jointContinuous : Continuous fun p : E × (E × E) => f p.1 p.2.1 p.2.2)
    (cauchy : ∀ x u v w, Filter.Tendsto
      (fun ε : ℝ => boundary Φ x (ε • u) (ε • v) (ε • w) / ε ^ 2) smallStep (nhds 0))
    (cutFlux : TriangleSubdivision.MidpointSplit Φ) :
    ∃ F : E → E [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x u v, F x ![u, v] = 2 * f x u v) ∧
      (Continuous fun p : E × (E × E) => F p.1 ![p.2.1, p.2.2]) ∧
      Φ = parameterIntegral referenceTriangle (fun x u v => F x ![u, v]) := by
  have fixed : ∀ K : Set E, IsCompact K → ∀ u v,
      TendstoUniformlyOn (fun ε x => rate Φ ε x u v) (fun x => f x u v) smallStep K := by
    intro K hK u v
    let R := max ‖u‖ ‖v‖
    have hR : 0 ≤ R := (norm_nonneg u).trans (le_max_left _ _)
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (uniform K hK R hR)) δ hδ]
      with ε hε x hx
    have hu : u ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_max_left _ _
    have hv : v ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_max_right _ _
    exact hε (x, (u, v)) ⟨hx, hu, hv⟩
  obtain ⟨F, hF, _⟩ := corrected_density_representation orientation fixed jointContinuous cauchy
  refine ⟨F, hF, ?_, ?_⟩
  · simp_rw [hF]
    exact continuous_const.mul jointContinuous
  · simp_rw [hF]
    exact theoremR2_reference_integral orientation fixed jointContinuous cauchy cutFlux

/-- Once a piecewise planar surface is decomposed into oriented triangles,
finite additivity transfers the triangle representation to the surface. -/
theorem finite_surface_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ G : TriangleFlux E} {n : ℕ} (base edge₁ edge₂ : Fin n → E)
    {flux integral : ℝ}
    (splitFlux : flux = ∑ i, Φ (base i) (edge₁ i) (edge₂ i))
    (splitIntegral : integral = ∑ i,
      parameterIntegral referenceTriangle G (base i) (edge₁ i) (edge₂ i))
    (onTriangles : Φ = parameterIntegral referenceTriangle G) :
    flux = integral := by
  rw [splitFlux, splitIntegral, onTriangles]

#print axioms reference_parameter_integral_midpoint
#print axioms theoremR2_reference_integral
#print axioms theoremR2
#print axioms finite_surface_integral

end

end Physics.TriangleMidpoint
