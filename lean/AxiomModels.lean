module

public import Electromagnetism

@[expose] public section

/-! # The electromagnetic countermodels of Proposition I

These examples use Mathlib forms on the standard affine coordinate space
`ℝ⁴`. The constitutive law uses a fixed linear map on each fibre, as does
the Minkowski Hodge star in inertial coordinates. The examples work for
every such map. `RegionIntegrals` provides the transfer to flux through
boundaries for any region model with affine boxes and Stokes' theorem.
-/

namespace Physics.AxiomModels

noncomputable section

open Physics.Electromagnetism
open ContinuousAlternatingMap

abbrev TwoFiber := Spacetime [⋀^Fin 2]→L[ℝ] ℝ

private def coordinate (i : Fin 4) : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def coordinateOne (i : Fin 4) : Spacetime [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ Spacetime ℝ (0 : Fin 1) (coordinate i)

private def coordinateTwo (i j : Fin 4) : TwoFiber :=
  alternatizeUncurryFin ((coordinate i).smulRight (coordinateOne j))

private theorem coordinateTwo_apply (i j : Fin 4) (u v : Spacetime) :
    coordinateTwo i j ![u, v] = u i * v j - v i * u j := by
  rw [coordinateTwo, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  change (-(1 : ℤ)) ^ (0 : ℕ) • (u i * v j) +
    (-(1 : ℤ)) ^ (1 : ℕ) • (v i * u j) = _
  simp [sub_eq_add_neg]

private def coordinateField (i : Fin 4) (ω : TwoFiber) : Spacetime →L[ℝ] TwoFiber :=
  (coordinate i).smulRight ω

private theorem coordinateField_apply (i : Fin 4) (ω : TwoFiber) (x : Spacetime)
    (v : Fin 2 → Spacetime) : coordinateField i ω x v = x i * ω v := by
  simp [coordinateField, coordinate, smul_eq_mul]

private theorem coordinateField_deriv (i : Fin 4) (ω : TwoFiber) (x : Spacetime) :
    extDeriv (coordinateField i ω) x = alternatizeUncurryFin (coordinateField i ω) := by
  rw [extDeriv, (coordinateField i ω).hasFDerivAt.fderiv]

private theorem d_spatial_form : extDeriv (coordinateField 1 (coordinateTwo 2 3)) ≠ 0 := by
  intro closed
  have deriv : extDeriv (coordinateField 1 (coordinateTwo 2 3)) 0 ![axis 1, axis 2, axis 3] = 1 := by
    rw [coordinateField_deriv, alternatizeUncurryFin_apply, Fin.sum_univ_three]
    have remove_first : Fin.removeNth (0 : Fin 3) ![axis 1, axis 2, axis 3] = ![axis 2, axis 3] := by
      funext i
      fin_cases i <;> rfl
    have remove_middle : Fin.removeNth (1 : Fin 3) ![axis 1, axis 2, axis 3] = ![axis 1, axis 3] := by
      funext i
      fin_cases i <;> rfl
    have remove_last : Fin.removeNth (2 : Fin 3) ![axis 1, axis 2, axis 3] = ![axis 1, axis 2] := by
      funext i
      fin_cases i <;> rfl
    rw [remove_first, remove_middle, remove_last]
    norm_num [coordinateField_apply, coordinateTwo_apply, axis, Pi.single_apply]
  rw [closed] at deriv
  norm_num at deriv

private theorem exterior_constant (ω : TwoFiber) : extDeriv (fun _ : Spacetime => ω) = 0 := by
  funext x
  have hzero : alternatizeUncurryFin (0 : Spacetime →L[ℝ] TwoFiber) = 0 :=
    (alternatizeUncurryFinCLM ℝ Spacetime ℝ).map_zero
  simpa [extDeriv] using hzero

/-- `F = x₁ dx₂ ∧ dx₃`, `G = λ ⋆ F`, and the smooth, closed current `J = dG`.
The coefficient `λ` can in particular be chosen positive. -/
theorem E1_independent_E2_E3 (star : TwoFiber →ₗ[ℝ] TwoFiber) (scale : ℝ) :
    ∃ (F G : Form 2) (J : Form 3),
      ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧ Continuous J ∧
      extDeriv G = J ∧ (∀ x, G x = scale • star (F x)) ∧ extDeriv J = 0 ∧ extDeriv F ≠ 0 := by
  let β := coordinateTwo 2 3
  let F := coordinateField 1 β
  let G := coordinateField 1 (scale • star β)
  have smooth : ContDiff ℝ 2 G := G.contDiff
  refine ⟨F, G, extDeriv G, F.contDiff, smooth, ?_, rfl, ?_,
    current_is_closed smooth rfl, d_spatial_form⟩
  · have constant : extDeriv G = fun _ => alternatizeUncurryFin G :=
      funext (coordinateField_deriv 1 _)
    rw [constant]
    exact continuous_const
  · intro x
    change x 1 • (scale • star β) = scale • star (x 1 • β)
    rw [map_smul, smul_comm]

/-- `F = 0` is exact, and a nonzero constant `G` has zero current.
The constitutive identity fails for every positive choice of scale. -/
theorem E3_independent_E1_E2 (star : TwoFiber →ₗ[ℝ] TwoFiber) :
    ∃ F G : Form 2, ContDiff ℝ 1 F ∧ ContDiff ℝ 1 G ∧ extDeriv F = 0 ∧ extDeriv G = 0 ∧
      ¬ ∃ scale : ℝ, 0 < scale ∧ ∀ x, G x = scale • star (F x) := by
  refine ⟨0, fun _ => coordinateTwo 2 3, contDiff_const, contDiff_const,
    exterior_constant 0, exterior_constant _, ?_⟩
  rintro ⟨scale, _, law⟩
  have h0 : coordinateTwo 2 3 = scale • star 0 := law 0
  have hz : coordinateTwo 2 3 ![axis 2, axis 3] = 0 := by simp [h0]
  norm_num [coordinateTwo_apply, axis, Pi.single_apply] at hz

/-- In any region model covered by C and D, the E1 countermodel has a
nonzero closed-surface flux and satisfies the sourced law on every region. -/
theorem E1_region_countermodel {Region : Type*} (R : RegionIntegrals Region)
    (star : TwoFiber →ₗ[ℝ] TwoFiber) (scale : ℝ) :
    ∃ (F G : Form 2) (J : Form 3),
      (∃ r, R.boundary F r ≠ 0) ∧ (∀ r, R.boundary G r = R.interior J r) ∧
      (∀ x, G x = scale • star (F x)) := by
  obtain ⟨F, G, J, hF, hG, hJ, eq, constitutive, _, not_closed⟩ :=
    E1_independent_E2_E3 star scale
  refine ⟨F, G, J, ?_, (region_D R (hG.of_le (by decide)) hJ).mpr eq, constitutive⟩
  by_contra! all_zero
  exact not_closed ((region_C R (hF.of_le (by decide))).mp all_zero)

/-- In the same region models, the E3 countermodel satisfies the two flux
laws with zero current. -/
theorem E3_region_countermodel {Region : Type*} (R : RegionIntegrals Region)
    (star : TwoFiber →ₗ[ℝ] TwoFiber) :
    ∃ F G : Form 2, (∀ r, R.boundary F r = 0) ∧ (∀ r, R.boundary G r = R.interior 0 r) ∧
      ¬ ∃ scale : ℝ, 0 < scale ∧ ∀ x, G x = scale • star (F x) := by
  obtain ⟨F, G, hF, hG, cf, cg, violates⟩ := E3_independent_E1_E2 star
  exact ⟨F, G, (region_C R hF).mpr cf, (region_D R hG continuous_const).mpr cg, violates⟩

#print axioms E1_independent_E2_E3
#print axioms E3_independent_E1_E2
#print axioms E1_region_countermodel
#print axioms E3_region_countermodel

end

end Physics.AxiomModels
