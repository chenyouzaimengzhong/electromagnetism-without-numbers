module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Electromagnetism in the flux representation

For C and D, an oriented 3-dimensional parameter box has three signed
coefficients of the pulled-back 2-form. Its boundary flux is the sum of the
six face integrals, and its exterior derivative is the divergence of those
coefficients. E checks the cancellation on a 4-box explicitly. F assumes the
positive common scale of the real-valued flux representations.
-/

namespace Physics.Electromagnetism

noncomputable section

open MeasureTheory Set
open scoped BigOperators

abbrev Coord (n : ℕ) := Fin n → ℝ

private theorem positive_box_integral {n : ℕ} {f : Coord n → ℝ} (hf : Continuous f)
    {x : Coord n} (hx : 0 < f x) :
    ∃ a b : Coord n, a ≤ b ∧ 0 < ∫ y in Icc a b, f y := by
  have hx' : x ∈ {y | f x / 2 < f y} := by
    change f x / 2 < f x
    linarith
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hf) x hx'
  let a : Coord n := fun i => x i - r / 2
  let b : Coord n := fun i => x i + r / 2
  have hab (i : Fin n) : a i < b i := by
    dsimp [a, b]
    linarith
  have hmem : Icc a b ⊆ Metric.ball x r := by
    rw [ball_pi _ hr]
    intro y hy
    refine Set.mem_pi.mpr fun i _ => ?_
    rw [Real.ball_eq_Ioo]
    have hlo := hy.1 i
    have hhi := hy.2 i
    change x i - r / 2 ≤ y i at hlo
    change y i ≤ x i + r / 2 at hhi
    exact ⟨by linarith, by linarith⟩
  have hvol : 0 < (volume (Icc a b)).toReal := by
    rw [Real.volume_Icc_pi_toReal fun i => (hab i).le]
    exact Finset.prod_pos fun i _ => sub_pos.mpr (hab i)
  refine ⟨a, b, fun i => (hab i).le, ?_⟩
  have hmono : (∫ _ in Icc a b, f x / 2) ≤ ∫ y in Icc a b, f y := by
    refine setIntegral_mono_on ?_ hf.integrableOn_Icc measurableSet_Icc ?_
    · exact continuous_const.integrableOn_Icc
    · intro y hy
      exact (show f x / 2 < f y from hball (hmem hy)).le
  rw [setIntegral_const, smul_eq_mul] at hmono
  exact (mul_pos hvol (half_pos hx)).trans_le hmono

/-- A continuous density is determined by the integrals over all boxes. -/
theorem box_integrals_injective {n : ℕ} {f g : Coord n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b : Coord n, a ≤ b → (∫ y in Icc a b, f y) = ∫ y in Icc a b, g y) :
    f = g := by
  ext x
  by_contra hne
  have hz (a b : Coord n) (hab : a ≤ b) : (∫ y in Icc a b, (f y - g y)) = 0 := by
    rw [integral_sub hf.integrableOn_Icc hg.integrableOn_Icc, h a b hab, sub_self]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨a, b, hab, hpos⟩ := positive_box_integral (hf.sub hg).neg
      (x := x) (neg_pos.mpr (sub_neg.mpr hlt))
    change 0 < ∫ y in Icc a b, -(f y - g y) at hpos
    rw [integral_neg, hz a b hab, neg_zero] at hpos
    exact (lt_irrefl _ hpos)
  · obtain ⟨a, b, hab, hpos⟩ := positive_box_integral (hf.sub hg)
      (x := x) (sub_pos.mpr hgt)
    change 0 < ∫ y in Icc a b, (f y - g y) at hpos
    rw [hz a b hab] at hpos
    exact (lt_irrefl _ hpos)

/-- Write a pulled-back 2-form as f₀ dy∧dz − f₁ dx∧dz + f₂ dx∧dy. -/
def exteriorDensity (f : Fin 3 → Coord 3 → ℝ) (x : Coord 3) : ℝ :=
  ∑ i, fderiv ℝ (f i) x (Pi.single i 1)

def boundaryFlux (f : Fin 3 → Coord 3 → ℝ) (a b : Coord 3) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) y)) -
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) y))

private theorem continuous_exteriorDensity {f : Fin 3 → Coord 3 → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) : Continuous (exteriorDensity f) := by
  exact continuous_finsetSum _ fun i _ =>
    ((hf i).continuous_fderiv (by simp)).clm_apply continuous_const

/-- Stokes for 2-forms on 3-dimensional parameter boxes, via the divergence theorem. -/
theorem box_stokes {f : Fin 3 → Coord 3 → ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i))
    {a b : Coord 3} (hab : a ≤ b) :
    boundaryFlux f a b = ∫ x in Icc a b, exteriorDensity f x := by
  symm
  exact integral_divergence_of_hasFDerivAt_off_countable' a b hab f
    (fun i x => fderiv ℝ (f i) x) ∅ countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by simp) x).hasFDerivAt)
    (continuous_exteriorDensity hf).integrableOn_Icc

/-- Theorem D with the current pulled back to the same parameter box. -/
theorem theoremD {g : Fin 3 → Coord 3 → ℝ} {j : Coord 3 → ℝ}
    (hg : ∀ i, ContDiff ℝ 1 (g i)) (hj : Continuous j) :
    (∀ a b : Coord 3, a ≤ b → boundaryFlux g a b = ∫ x in Icc a b, j x) ↔
      exteriorDensity g = j := by
  constructor
  · intro h
    exact box_integrals_injective (continuous_exteriorDensity hg) hj
      (fun a b hab => (box_stokes hg hab).symm.trans (h a b hab))
  · intro h a b hab
    rw [box_stokes hg hab, h]

/-- Theorem C with zero source. -/
theorem theoremC {f : Fin 3 → Coord 3 → ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    (∀ a b : Coord 3, a ≤ b → boundaryFlux f a b = 0) ↔
      exteriorDensity f = 0 := by
  simpa using (theoremD (j := (0 : Coord 3 → ℝ)) hf continuous_zero)

/-- Without pointwise regularity of the current, the integral equation cannot
detect a change at a single point. -/
theorem discontinuous_current_counterexample :
    ∃ j : Coord 3 → ℝ,
      (∀ a b : Coord 3, a ≤ b → (∫ x in Icc a b, j x) = 0) ∧ j 0 = 1 := by
  refine ⟨({0} : Set (Coord 3)).indicator (1 : Coord 3 → ℝ), ?_, by simp⟩
  intro a b _
  rw [integral_indicator_one (measurableSet_singleton _), measureReal_def,
    Measure.restrict_apply (measurableSet_singleton _)]
  rw [measure_mono_null Set.inter_subset_left (measure_singleton _), ENNReal.toReal_zero]

section Cube

/-- The two Boolean labels pick the upper and lower faces along each axis.
The order of fixing two distinct axes does not change the integral in the
remaining ordered coordinates. -/
abbrev FaceFlux := Fin 4 → Bool → Fin 4 → Bool → ℝ

def outerDifference (q : Fin 4 → Bool → ℝ) (i : Fin 4) : ℝ :=
  q i true - q i false

def orientedBoundary (q : Fin 4 → Bool → ℝ) : ℝ :=
  outerDifference q 0 - outerDifference q 1 + outerDifference q 2 - outerDifference q 3

def facetBoundaryFlux (g : FaceFlux) (i : Fin 4) (b : Bool) : ℝ :=
  let d := outerDifference (g i b)
  ![d 1 - d 2 + d 3, d 0 - d 2 + d 3, d 0 - d 1 + d 3, d 0 - d 1 + d 2] i

/-- Corollary E on a 4-box. Each two-dimensional face occurs twice with
opposite incidence signs.  The premise E2 holds on its eight facets. -/
theorem theoremE (g : FaceFlux) (charge : Fin 4 → Bool → ℝ)
    (commute : ∀ i j, i ≠ j → ∀ b c, g i b j c = g j c i b)
    (E2 : ∀ i b, charge i b = facetBoundaryFlux g i b) :
    orientedBoundary charge = 0 := by
  have hcharge : charge = facetBoundaryFlux g := funext fun i => funext (E2 i)
  rw [hcharge]
  norm_num [orientedBoundary, outerDifference, facetBoundaryFlux]
  have swap (i j : Fin 4) (h : i ≠ j) (b c : Bool) :
      g j c i b = g i b j c := (commute i j h b c).symm
  simp only [swap 0 1 (by decide), swap 0 2 (by decide), swap 0 3 (by decide),
    swap 1 2 (by decide), swap 1 3 (by decide), swap 2 3 (by decide)]
  ring

/-- Corollary E on any additive chains carrying a consecutive pair of
boundary operators whose composite is zero. -/
theorem charge_conservation_of_boundary_squared_zero
    {C₂ C₃ C₄ : Type*} [AddCommGroup C₂] [AddCommGroup C₃] [AddCommGroup C₄]
    (boundary3 : C₃ →+ C₂) (boundary4 : C₄ →+ C₃)
    (boundarySquared : boundary3.comp boundary4 = 0)
    (g : C₂ →+ ℝ) (j : C₃ →+ ℝ) (E2 : j = g.comp boundary3) (w : C₄) :
    j (boundary4 w) = 0 := by
  have hb : boundary3 (boundary4 w) = 0 :=
    DFunLike.congr_fun boundarySquared w
  rw [E2, AddMonoidHom.comp_apply, hb, map_zero]

/-- E1 forces the small-boundary Cauchy condition C for the same flux.
In a theory retaining E1, C therefore cannot be independent of all the
remaining axioms as the C row of Proposition I claims. -/
theorem E1_implies_small_boundary_condition {Scale : Type*} (l : Filter Scale)
    (closedFlux diamSquared : Scale → ℝ) (E1 : ∀ s, closedFlux s = 0) :
    Asymptotics.IsLittleO l closedFlux diamSquared := by
  have h : closedFlux = 0 := funext E1
  rw [h]
  exact Asymptotics.isLittleO_zero _ _

end Cube

abbrev Spacetime := Coord 4

/-- The evaluations of a 2-form on tangent pairs at a base point. -/
abbrev Evaluation := Spacetime → Spacetime → Spacetime → ℝ

section AffinePatches

/-- The evaluations of a current 3-form on tangent triples. -/
abbrev Current := Spacetime → Spacetime → Spacetime → Spacetime → ℝ

def tangentMap (u v w : Spacetime) : Coord 3 →L[ℝ] Spacetime :=
  (ContinuousLinearMap.proj 0).smulRight u +
    (ContinuousLinearMap.proj 1).smulRight v + (ContinuousLinearMap.proj 2).smulRight w

def affinePatch (x u v w : Spacetime) (s : Coord 3) : Spacetime :=
  x + tangentMap u v w s

def pullbackCoefficients (F : Evaluation) (x u v w : Spacetime) : Fin 3 → Coord 3 → ℝ :=
  ![fun s => F (affinePatch x u v w s) v w,
    fun s => F (affinePatch x u v w s) w u,
    fun s => F (affinePatch x u v w s) u v]

def exteriorEvaluation (F : Evaluation) (x u v w : Spacetime) : ℝ :=
  fderiv ℝ (fun y => F y v w) x u +
    fderiv ℝ (fun y => F y w u) x v + fderiv ℝ (fun y => F y u v) x w

private theorem patch_contDiff (x u v w : Spacetime) :
    ContDiff ℝ 1 (affinePatch x u v w) :=
  contDiff_const.add (tangentMap u v w).contDiff

private theorem pullback_contDiff {F : Evaluation}
    (hF : ∀ u v, ContDiff ℝ 1 fun x => F x u v) (x u v w : Spacetime) :
    ∀ i, ContDiff ℝ 1 (pullbackCoefficients F x u v w i) := by
  intro i
  fin_cases i
  · exact (hF v w).comp (patch_contDiff x u v w)
  · exact (hF w u).comp (patch_contDiff x u v w)
  · exact (hF u v).comp (patch_contDiff x u v w)

theorem exteriorDensity_pullback {F : Evaluation}
    (hF : ∀ u v, ContDiff ℝ 1 fun x => F x u v) (x u v w : Spacetime) (s : Coord 3) :
    exteriorDensity (pullbackCoefficients F x u v w) s =
      exteriorEvaluation F (affinePatch x u v w s) u v w := by
  have hpatch : HasFDerivAt (affinePatch x u v w) (tangentMap u v w) s :=
    (tangentMap u v w).hasFDerivAt.const_add x
  have hchain (p q : Spacetime) (i : Fin 3) :
      fderiv ℝ (fun z => F (affinePatch x u v w z) p q) s (Pi.single i 1) =
        fderiv ℝ (fun y => F y p q) (affinePatch x u v w s) (tangentMap u v w (Pi.single i 1)) :=
    congrArg (fun L : Coord 3 →L[ℝ] ℝ => L (Pi.single i 1))
      ((((hF p q).differentiable (by simp) _).hasFDerivAt).comp s hpatch).fderiv
  rw [exteriorDensity, Fin.sum_univ_three]
  change
    fderiv ℝ (fun z => F (affinePatch x u v w z) v w) s (Pi.single 0 1) +
      fderiv ℝ (fun z => F (affinePatch x u v w z) w u) s (Pi.single 1 1) +
      fderiv ℝ (fun z => F (affinePatch x u v w z) u v) s (Pi.single 2 1) = _
  rw [hchain, hchain, hchain]
  norm_num [exteriorEvaluation, tangentMap, Pi.single_apply]

/-- C in four-dimensional coordinates, testing every affine parameter box.
The directional equation is the vanishing of the exterior derivative. -/
theorem spacetime_C {F : Evaluation} (hF : ∀ u v, ContDiff ℝ 1 fun x => F x u v) :
    (∀ x u v w a b, a ≤ b → boundaryFlux (pullbackCoefficients F x u v w) a b = 0) ↔
      ∀ x u v w, exteriorEvaluation F x u v w = 0 := by
  constructor
  · intro H x u v w
    have h := (theoremC (pullback_contDiff hF x u v w)).mp (H x u v w)
    have h0 := congrFun h 0
    rw [exteriorDensity_pullback hF] at h0
    simpa [affinePatch] using h0
  · intro H x u v w
    apply (theoremC (pullback_contDiff hF x u v w)).mpr
    funext s
    exact (exteriorDensity_pullback hF x u v w s).trans (H _ u v w)

/-- D in four-dimensional coordinates, with a continuous current. -/
theorem spacetime_D {G : Evaluation} {J : Current}
    (hG : ∀ u v, ContDiff ℝ 1 fun x => G x u v)
    (hJ : ∀ u v w, Continuous fun x => J x u v w) :
    (∀ x u v w a b, a ≤ b →
      boundaryFlux (pullbackCoefficients G x u v w) a b =
        ∫ s in Icc a b, J (affinePatch x u v w s) u v w) ↔
      ∀ x u v w, exteriorEvaluation G x u v w = J x u v w := by
  have hj (x u v w : Spacetime) : Continuous (fun s => J (affinePatch x u v w s) u v w) :=
    (hJ u v w).comp (patch_contDiff x u v w).continuous
  constructor
  · intro H x u v w
    have h := (theoremD (pullback_contDiff hG x u v w) (hj x u v w)).mp (H x u v w)
    have h0 := congrFun h 0
    rw [exteriorDensity_pullback hG] at h0
    simpa [affinePatch] using h0
  · intro H x u v w
    apply (theoremD (pullback_contDiff hG x u v w) (hj x u v w)).mpr
    funext s
    exact (exteriorDensity_pullback hG x u v w s).trans (H _ u v w)

end AffinePatches

section DifferentialForms

abbrev Form (k : ℕ) := Spacetime → Spacetime [⋀^Fin k]→L[ℝ] ℝ

def evalTwo (F : Form 2) : Evaluation := fun x u v => F x ![u, v]

def evalThree (J : Form 3) : Current := fun x u v w => J x ![u, v, w]

private theorem evalTwo_contDiff {F : Form 2} (hF : ContDiff ℝ 1 F) (u v : Spacetime) :
    ContDiff ℝ 1 fun x => evalTwo F x u v :=
  (ContinuousAlternatingMap.apply ℝ Spacetime ℝ ![u, v]).contDiff.comp hF

private theorem evalTwo_swap (F : Form 2) (x u v : Spacetime) :
    evalTwo F x v u = -evalTwo F x u v := by
  have hswap : (![u, v] : Fin 2 → Spacetime) ∘ Equiv.swap 0 1 = ![v, u] := by
    funext i
    fin_cases i <;> rfl
  change F x ![v, u] = -F x ![u, v]
  rw [← hswap]
  exact (F x).toAlternatingMap.map_swap ![u, v] (i := 0) (j := 1) (by decide)

theorem extDeriv_eval {F : Form 2} (hF : Differentiable ℝ F) (x u v w : Spacetime) :
    extDeriv F x ![u, v, w] = exteriorEvaluation (evalTwo F) x u v w := by
  rw [extDeriv_apply (hF x), Fin.sum_univ_three]
  have h₀ : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [h₀, h₁, h₂]
  have hswap : (fun y => evalTwo F y u w) = -(fun y => evalTwo F y w u) :=
    funext fun y => evalTwo_swap F y w u
  change
    (-(1 : ℤ)) ^ (0 : ℕ) • fderiv ℝ (fun y => evalTwo F y v w) x u +
      (-(1 : ℤ)) ^ (1 : ℕ) • fderiv ℝ (fun y => evalTwo F y u w) x v +
      (-(1 : ℤ)) ^ (2 : ℕ) • fderiv ℝ (fun y => evalTwo F y u v) x w = _
  rw [hswap, fderiv_neg]
  norm_num [exteriorEvaluation]

private theorem triple_eta (v : Fin 3 → Spacetime) : ![v 0, v 1, v 2] = v := by
  funext i
  fin_cases i <;> rfl

/-- Theorem C for Mathlib differential forms and affine boxes in spacetime. -/
theorem differential_form_C {F : Form 2} (hF : ContDiff ℝ 1 F) :
    (∀ x u v w a b, a ≤ b →
      boundaryFlux (pullbackCoefficients (evalTwo F) x u v w) a b = 0) ↔
      extDeriv F = 0 := by
  rw [spacetime_C (evalTwo_contDiff hF)]
  have hd := hF.differentiable (by simp)
  constructor
  · intro h
    funext x
    ext v
    have h0 := (extDeriv_eval hd x (v 0) (v 1) (v 2)).trans (h x (v 0) (v 1) (v 2))
    change extDeriv F x v = 0
    simpa only [triple_eta] using h0
  · intro h x u v w
    rw [← extDeriv_eval hd, h]
    rfl

/-- Theorem D for a C¹ excitation 2-form and a continuous current 3-form. -/
theorem differential_form_D {G : Form 2} {J : Form 3}
    (hG : ContDiff ℝ 1 G) (hJ : Continuous J) :
    (∀ x u v w a b, a ≤ b →
      boundaryFlux (pullbackCoefficients (evalTwo G) x u v w) a b =
        ∫ s in Icc a b, evalThree J (affinePatch x u v w s) u v w) ↔
      extDeriv G = J := by
  have hc (u v w : Spacetime) : Continuous fun x => evalThree J x u v w :=
    (ContinuousAlternatingMap.apply ℝ Spacetime ℝ ![u, v, w]).continuous.comp hJ
  rw [spacetime_D (evalTwo_contDiff hG) hc]
  have hd := hG.differentiable (by simp)
  constructor
  · intro h
    funext x
    ext v
    have he := (extDeriv_eval hd x (v 0) (v 1) (v 2)).trans (h x (v 0) (v 1) (v 2))
    simpa only [evalThree, triple_eta] using he
  · intro h x u v w
    rw [← extDeriv_eval hd, h]
    rfl

/-- A region model extends the affine boxes and supplies its own Stokes
theorem. These fields state precisely what is needed to extend C and D to
the model's other regions. -/
structure RegionIntegrals (Region : Type*) where
  boundary : Form 2 → Region → ℝ
  interior : Form 3 → Region → ℝ
  box : Spacetime → Spacetime → Spacetime → Spacetime →
    (a b : Coord 3) → a ≤ b → Region
  boundary_box : ∀ F x u v w a b hab,
    boundary F (box x u v w a b hab) =
      boundaryFlux (pullbackCoefficients (evalTwo F) x u v w) a b
  interior_box : ∀ J x u v w a b hab,
    interior J (box x u v w a b hab) =
      ∫ s in Icc a b, evalThree J (affinePatch x u v w s) u v w
  interior_zero : ∀ r, interior 0 r = 0
  stokes : ∀ F, ContDiff ℝ 1 F → ∀ r, boundary F r = interior (extDeriv F) r

theorem region_C {Region : Type*} (R : RegionIntegrals Region)
    {F : Form 2} (hF : ContDiff ℝ 1 F) :
    (∀ r, R.boundary F r = 0) ↔ extDeriv F = 0 := by
  constructor
  · intro h
    apply (differential_form_C hF).mp
    intro x u v w a b hab
    rw [← R.boundary_box F x u v w a b hab, h]
  · intro h r
    rw [R.stokes F hF, h, R.interior_zero]

theorem region_D {Region : Type*} (R : RegionIntegrals Region)
    {G : Form 2} {J : Form 3} (hG : ContDiff ℝ 1 G) (hJ : Continuous J) :
    (∀ r, R.boundary G r = R.interior J r) ↔ extDeriv G = J := by
  constructor
  · intro h
    apply (differential_form_D hG hJ).mp
    intro x u v w a b hab
    rw [← R.boundary_box G x u v w a b hab, h, R.interior_box]
  · intro h r
    rw [R.stokes G hG, h]

/-- Differential charge conservation accompanying the topological statement E. -/
theorem current_is_closed {G : Form 2} {J : Form 3}
    (hG : ContDiff ℝ 2 G) (maxwell : extDeriv G = J) : extDeriv J = 0 := by
  rw [← maxwell]
  exact extDeriv_extDeriv hG (by simp)

/-- D* at the differential-form level. The Lorentzian Hodge-square identity
is an explicit input, and a nonzero coupling allows the reciprocal scale. -/
theorem vacuum_duality (hodge : Form 2 →ₗ[ℝ] Form 2)
    (square : ∀ F, hodge (hodge F) = -F) {F G : Form 2} {coupling : ℝ}
    (nonzero : coupling ≠ 0) (hF : extDeriv F = 0) (hG : extDeriv G = 0)
    (constitutive : G = coupling • hodge F) :
    extDeriv G = 0 ∧ extDeriv (-F) = 0 ∧ -F = coupling⁻¹ • hodge G := by
  refine ⟨hG, ?_, ?_⟩
  · have hneg : extDeriv (-F) = -(extDeriv F) := by
      funext x
      simpa only [neg_one_smul, Pi.neg_apply] using extDeriv_smul (x := x) (-1 : ℝ) F
    rw [hneg, hF, neg_zero]
  · rw [constitutive, map_smul, square, smul_smul, inv_mul_cancel₀ nonzero, one_smul]

theorem swapped_field_closed_iff_source_zero {G : Form 2} {J : Form 3}
    (sourced : extDeriv G = J) : extDeriv G = 0 ↔ J = 0 := by
  rw [sourced]

section MaxwellComponents

def axis (i : Fin 4) : Spacetime := Pi.single i 1

def coordinateDerivative (i : Fin 4) (f : Spacetime → ℝ) (x : Spacetime) : ℝ :=
  fderiv ℝ f x (axis i)

/-- Spatial components of F or G, in the order yz, zx, xy. -/
def spatialField (F : Form 2) : Fin 3 → Spacetime → ℝ :=
  ![fun x => evalTwo F x (axis 2) (axis 3),
    fun x => evalTwo F x (axis 3) (axis 1),
    fun x => evalTwo F x (axis 1) (axis 2)]

/-- Time-space components. With this orientation these are −E for F and H for G. -/
def timeSpaceField (F : Form 2) : Fin 3 → Spacetime → ℝ :=
  ![fun x => evalTwo F x (axis 0) (axis 1),
    fun x => evalTwo F x (axis 0) (axis 2),
    fun x => evalTwo F x (axis 0) (axis 3)]

def spatialDiv (A : Fin 3 → Spacetime → ℝ) (x : Spacetime) : ℝ :=
  coordinateDerivative 1 (A 0) x + coordinateDerivative 2 (A 1) x + coordinateDerivative 3 (A 2) x

def spatialCurl (A : Fin 3 → Spacetime → ℝ) (x : Spacetime) : Coord 3 :=
  ![coordinateDerivative 2 (A 2) x - coordinateDerivative 3 (A 1) x,
    coordinateDerivative 3 (A 0) x - coordinateDerivative 1 (A 2) x,
    coordinateDerivative 1 (A 1) x - coordinateDerivative 2 (A 0) x]

def timeSpaceTriples : Fin 3 → Fin 3 → Spacetime :=
  ![![axis 0, axis 2, axis 3], ![axis 0, axis 3, axis 1], ![axis 0, axis 1, axis 2]]

/-- The four coefficients of dF or dG in the indicated spatial orientation. -/
theorem maxwell_components {F : Form 2} (hF : Differentiable ℝ F) (x : Spacetime) :
    extDeriv F x ![axis 1, axis 2, axis 3] = spatialDiv (spatialField F) x ∧
    ∀ i, extDeriv F x (timeSpaceTriples i) =
      coordinateDerivative 0 (spatialField F i) x - spatialCurl (timeSpaceField F) x i := by
  constructor
  · rw [extDeriv_eval hF]
    rfl
  · have mixed (j k : Fin 4) :
        extDeriv F x ![axis 0, axis j, axis k] =
          coordinateDerivative 0 (fun y => evalTwo F y (axis j) (axis k)) x -
            (coordinateDerivative j (fun y => evalTwo F y (axis 0) (axis k)) x -
              coordinateDerivative k (fun y => evalTwo F y (axis 0) (axis j)) x) := by
      rw [extDeriv_eval hF]
      have hswap :
          (fun y => evalTwo F y (axis k) (axis 0)) =
            -(fun y => evalTwo F y (axis 0) (axis k)) :=
        funext fun y => evalTwo_swap F y (axis 0) (axis k)
      rw [exteriorEvaluation, hswap, fderiv_neg]
      simp only [coordinateDerivative, neg_apply]
      ring
    intro i
    fin_cases i
    · exact mixed 2 3
    · exact mixed 3 1
    · exact mixed 1 2

end MaxwellComponents

end DifferentialForms

section Representation

def plane (x u v : Spacetime) (s : Coord 2) : Spacetime := x + s 0 • u + s 1 • v

def surfaceFlux (F : Evaluation) (x u v : Spacetime) (a b : Coord 2) : ℝ :=
  ∫ s in Icc a b, F (plane x u v s) u v

/-- Proposition F. The Hölder representation gives a common positive scale
for all fluxes. This theorem proves that every pointwise evaluation then has
that very same scale. -/
theorem theoremF {F F' : Evaluation}
    (hF : ∀ u v, Continuous fun x => F x u v)
    (hF' : ∀ u v, Continuous fun x => F' x u v)
    (hscale : ∃ α : ℝ, 0 < α ∧ ∀ x u v (a b : Coord 2), a ≤ b →
      surfaceFlux F' x u v a b = α * surfaceFlux F x u v a b) :
    ∃ α : ℝ, 0 < α ∧ ∀ x u v, F' x u v = α * F x u v := by
  obtain ⟨α, hα, hflux⟩ := hscale
  refine ⟨α, hα, fun x u v => ?_⟩
  have hp : Continuous (plane x u v) :=
    (continuous_const.add ((continuous_apply 0).smul continuous_const)).add
      ((continuous_apply 1).smul continuous_const)
  have heq := box_integrals_injective ((hF' u v).comp hp)
    ((continuous_const (y := α)).mul ((hF u v).comp hp)) (fun a b hab => by
      change surfaceFlux F' x u v a b = ∫ s in Icc a b, α * F (plane x u v s) u v
      rw [integral_const_mul]
      exact hflux x u v a b hab)
  simpa [plane] using congrFun heq 0

/-- The common scale acts on the entire continuous 2-form. -/
theorem differential_form_F {F F' : Form 2} (hF : Continuous F) (hF' : Continuous F')
    (hscale : ∃ α : ℝ, 0 < α ∧ ∀ x u v (a b : Coord 2), a ≤ b →
      surfaceFlux (evalTwo F') x u v a b = α * surfaceFlux (evalTwo F) x u v a b) :
    ∃ α : ℝ, 0 < α ∧ F' = α • F := by
  have continuous_eval {G : Form 2} (hG : Continuous G) (u v : Spacetime) :
      Continuous fun x => evalTwo G x u v :=
    (ContinuousAlternatingMap.apply ℝ Spacetime ℝ ![u, v]).continuous.comp hG
  obtain ⟨α, hα, heq⟩ := theoremF (continuous_eval hF) (continuous_eval hF') hscale
  refine ⟨α, hα, ?_⟩
  funext x
  ext v
  have heta : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  change F' x v = α * F x v
  simpa only [evalTwo, heta] using heq x (v 0) (v 1)

end Representation

#print axioms box_stokes
#print axioms theoremC
#print axioms theoremD
#print axioms discontinuous_current_counterexample
#print axioms spacetime_C
#print axioms spacetime_D
#print axioms differential_form_C
#print axioms differential_form_D
#print axioms region_C
#print axioms region_D
#print axioms current_is_closed
#print axioms vacuum_duality
#print axioms swapped_field_closed_iff_source_zero
#print axioms maxwell_components
#print axioms theoremE
#print axioms charge_conservation_of_boundary_squared_zero
#print axioms E1_implies_small_boundary_condition
#print axioms theoremF
#print axioms differential_form_F

end

end Physics.Electromagnetism
