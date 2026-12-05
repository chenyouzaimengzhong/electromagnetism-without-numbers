module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Field momentum

The stress tensor below has one index lowered. The signs on the derivative
and on the current are the conventions used in §10 of the note.
-/

namespace Physics.FieldMomentum

open Set MeasureTheory
open scoped BigOperators

noncomputable section

abbrev Index := Fin 4
abbrev Point := Index → ℝ
abbrev Tensor := Index → Index → ℝ
abbrev Differential := Index → Tensor

def lorentzSign : Index → ℝ := ![-1, 1, 1, 1]

def stress (σ : Index → ℝ) (coupling : ℝ) (F : Tensor) (i k : Index) : ℝ :=
  coupling * ((∑ j, σ i * σ j * (F i j * F k j)) -
    (if i = k then (1 / 4 : ℝ) * ∑ a, ∑ b, σ a * σ b * (F a b * F a b) else 0))

def stressDerivative (σ : Index → ℝ) (coupling : ℝ) (F : Tensor) (D : Differential)
    (l i k : Index) : ℝ :=
  coupling * ((∑ j, σ i * σ j * (D l i j * F k j + F i j * D l k j)) -
    (if i = k then (1 / 4 : ℝ) * ∑ a, ∑ b, σ a * σ b *
      (D l a b * F a b + F a b * D l a b) else 0))

def contract (F : Tensor) (J : Point) (k : Index) : ℝ := ∑ j, F k j * J j

def Bianchi (D : Differential) : Prop :=
  ∀ i k j, D i k j + D k j i + D j i k = 0

private theorem bianchi_cancellation (σ : Index → ℝ) (F : Tensor) (D : Differential)
    (hF : ∀ i j, F j i = -F i j) (hD : ∀ l i j, D l j i = -D l i j)
    (closed : Bianchi D) (k : Index) :
    (∑ i, ∑ j, σ i * σ j * (F i j * D i k j)) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, σ i * σ j * (F i j * D k i j) := by
  let Q (i j : Index) := σ i * σ j * F i j
  have swap : (∑ i, ∑ j, Q i j * D j k i) = -(∑ i, ∑ j, Q i j * D i k j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Q, hF i j]
    ring
  have pair (i j : Index) : D i k j - D j k i = D k i j := by
    have h := closed i k j
    rw [hD k i j, hD j k i] at h
    linarith
  have total :
      (∑ i, ∑ j, Q i j * (D i k j - D j k i)) = ∑ i, ∑ j, Q i j * D k i j := by
    simp_rw [pair]
  simp_rw [mul_sub, Finset.sum_sub_distrib] at total
  rw [swap] at total
  calc
    (∑ i, ∑ j, σ i * σ j * (F i j * D i k j)) = ∑ i, ∑ j, Q i j * D i k j := by
      simp only [Q, mul_assoc]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, Q i j * D k i j := by linarith
    _ = _ := by simp only [Q, mul_assoc]

/-- The finite tensor identity in Theorem M. -/
theorem momentum_tensor_identity (σ : Index → ℝ) (coupling : ℝ) (F : Tensor)
    (D : Differential) (J : Point)
    (hF : ∀ i j, F j i = -F i j) (hD : ∀ l i j, D l j i = -D l i j)
    (closed : Bianchi D)
    (sourced : ∀ j, coupling * ∑ i, σ i * σ j * D i i j = -J j) (k : Index) :
    (∑ i, stressDerivative σ coupling F D i i k) = -contract F J k := by
  have htrace :
      (∑ i : Index, if i = k then (1 / 4 : ℝ) * ∑ a, ∑ b, σ a * σ b *
        (D i a b * F a b + F a b * D i a b) else 0) =
        (1 / 2 : ℝ) * ∑ a, ∑ b, σ a * σ b * (F a b * D k a b) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hfactors :
        (∑ a, ∑ b, σ a * σ b * (D k a b * F a b + F a b * D k a b)) =
          2 * ∑ a, ∑ b, σ a * σ b * (F a b * D k a b) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hfactors]
    ring
  calc
    (∑ i, stressDerivative σ coupling F D i i k) =
        coupling * (∑ i, ∑ j, σ i * σ j * (D i i j * F k j)) := by
      simp only [stressDerivative, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, htrace]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [bianchi_cancellation σ F D hF hD closed k, add_sub_cancel_right]
    _ = ∑ j, (coupling * ∑ i, σ i * σ j * D i i j) * F k j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = -contract F J k := by
      simp_rw [sourced, neg_mul, mul_comm (J _), Finset.sum_neg_distrib, contract]

def coordinateDerivative (i : Index) (f : Point → ℝ) (x : Point) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def fieldDifferential (F : Point → Tensor) (x : Point) : Differential :=
  fun i j k => coordinateDerivative i (fun y => F y j k) x

private theorem coordinateDerivative_sum {A : Type*} {s : Finset A} {f : A → Point → ℝ}
    (hf : ∀ a ∈ s, Differentiable ℝ (f a)) (l : Index) (x : Point) :
    coordinateDerivative l (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, coordinateDerivative l (f a) x := by
  simp only [coordinateDerivative, fderiv_fun_sum (fun a ha => hf a ha x), sum_apply]

private theorem coordinateDerivative_const_mul {f : Point → ℝ}
    (hf : Differentiable ℝ f) (c : ℝ) (l : Index) (x : Point) :
    coordinateDerivative l (fun y => c * f y) x = c * coordinateDerivative l f x := by
  simp only [coordinateDerivative, fderiv_const_mul (hf x), smul_apply, smul_eq_mul]

private theorem coordinateDerivative_sub {f g : Point → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (l : Index) (x : Point) :
    coordinateDerivative l (fun y => f y - g y) x =
      coordinateDerivative l f x - coordinateDerivative l g x := by
  simp only [coordinateDerivative, fderiv_fun_sub (hf x) (hg x), sub_apply]

theorem stress_differentiates {F : Point → Tensor} (σ : Index → ℝ) (coupling : ℝ)
    (hF : ∀ i j, Differentiable ℝ fun x => F x i j) (x : Point) (l i k : Index) :
    coordinateDerivative l (fun y => stress σ coupling (F y) i k) x =
      stressDerivative σ coupling (F x) (fieldDifferential F x) l i k := by
  classical
  have hdiff (a b c d : Index) : Differentiable ℝ fun x => F x a b * F x c d :=
    (hF a b).mul (hF c d)
  have hmixed : Differentiable ℝ (fun y => ∑ j, σ i * σ j * (F y i j * F y k j)) :=
    Differentiable.fun_sum fun j _ => (hdiff i j k j).const_mul _
  have htrace : Differentiable ℝ (fun y => ∑ a, ∑ b, σ a * σ b * (F y a b * F y a b)) :=
    Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun b _ => (hdiff a b a b).const_mul _
  have hprod (a b c d : Index) :
      coordinateDerivative l (fun y => σ a * σ b * (F y a b * F y c d)) x =
        σ a * σ b * (fieldDifferential F x l a b * F x c d +
          F x a b * fieldDifferential F x l c d) := by
    rw [coordinateDerivative, fderiv_const_mul (hdiff a b c d x), fderiv_fun_mul (hF a b x) (hF c d x)]
    simp [fieldDifferential, coordinateDerivative, smul_eq_mul, mul_comm]
    ring
  have htrace_derivative :
      coordinateDerivative l (fun y => ∑ a, ∑ b, σ a * σ b * (F y a b * F y a b)) x =
        ∑ a, ∑ b, σ a * σ b * (fieldDifferential F x l a b * F x a b +
          F x a b * fieldDifferential F x l a b) := by
    rw [coordinateDerivative_sum (fun a _ =>
      Differentiable.fun_sum fun b _ => (hdiff a b a b).const_mul _)]
    apply Finset.sum_congr rfl
    intro a _
    rw [coordinateDerivative_sum (fun b _ => (hdiff a b a b).const_mul _)]
    exact Finset.sum_congr rfl (fun b _ => hprod a b a b)
  have hmix_derivative :
      coordinateDerivative l (fun y => ∑ j, σ i * σ j * (F y i j * F y k j)) x =
        ∑ j, σ i * σ j * (fieldDifferential F x l i j * F x k j +
          F x i j * fieldDifferential F x l k j) := by
    rw [coordinateDerivative_sum (fun j _ => (hdiff i j k j).const_mul _)]
    exact Finset.sum_congr rfl (fun j _ => hprod i j k j)
  by_cases hik : i = k
  · subst k
    simp only [stress, stressDerivative, ite_true]
    have hd : Differentiable ℝ (fun y => (∑ j, σ i * σ j * (F y i j * F y i j)) -
        (1 / 4 : ℝ) * ∑ a, ∑ b, σ a * σ b * (F y a b * F y a b)) :=
      hmixed.sub (htrace.const_mul _)
    rw [coordinateDerivative_const_mul hd, coordinateDerivative_sub hmixed (htrace.const_mul _),
      coordinateDerivative_const_mul htrace, hmix_derivative, htrace_derivative]
  · simp only [stress, stressDerivative, ite_eq_right hik, sub_zero]
    rw [coordinateDerivative_const_mul hmixed, hmix_derivative]

/-- The pointwise version of Theorem M for differentiable covariant components. -/
theorem theoremM (coupling : ℝ) {F : Point → Tensor} {J : Point → Point}
    (regular : ∀ i j, Differentiable ℝ fun x => F x i j)
    (alternating : ∀ x i j, F x j i = -F x i j)
    (closed : ∀ x, Bianchi (fieldDifferential F x))
    (sourced : ∀ x j, coupling * ∑ i, lorentzSign i * lorentzSign j *
      fieldDifferential F x i i j = -J x j) (x : Point) (k : Index) :
    (∑ i, coordinateDerivative i (fun y => stress lorentzSign coupling (F y) i k) x) =
      -contract (F x) (J x) k := by
  have hD (l i j : Index) : fieldDifferential F x l j i = -fieldDifferential F x l i j := by
    unfold fieldDifferential coordinateDerivative
    rw [show (fun y => F y j i) = -(fun y => F y i j) from funext (fun y => alternating y i j),
      fderiv_neg, neg_apply]
  simp_rw [stress_differentiates lorentzSign coupling regular]
  exact momentum_tensor_identity lorentzSign coupling (F x) _ (J x) (alternating x) hD
    (closed x) (sourced x) k

def boundaryMomentum (f : Index → Point → ℝ) (a b : Point) : ℝ :=
  ∑ i : Index,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) y)) -
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) y))

private theorem stress_contDiff (σ : Index → ℝ) (coupling : ℝ) {F : Point → Tensor}
    (regular : ∀ i j, ContDiff ℝ 1 fun x => F x i j) (i k : Index) :
    ContDiff ℝ 1 (fun y => stress σ coupling (F y) i k) := by
  have hmix : ContDiff ℝ 1 (fun y => ∑ j, σ i * σ j * (F y i j * F y k j)) :=
    ContDiff.sum fun j _ => contDiff_const.mul ((regular i j).mul (regular k j))
  have htrace :
      ContDiff ℝ 1 (fun y => (1 / 4 : ℝ) * ∑ a, ∑ b, σ a * σ b * (F y a b * F y a b)) :=
    contDiff_const.mul (ContDiff.sum fun a _ =>
      ContDiff.sum fun b _ => contDiff_const.mul ((regular a b).mul (regular a b)))
  by_cases hik : i = k
  · simpa only [stress, hik, ite_true] using
      (contDiff_const (c := coupling)).mul
        ((show ContDiff ℝ 1 (fun y => ∑ j, σ k * σ j * (F y k j * F y k j)) from
          by simpa only [hik] using hmix).sub htrace)
  · simpa only [stress, ite_eq_right hik, sub_zero] using (contDiff_const (c := coupling)).mul hmix

/-- The integral conclusion of M on coordinate 4-boxes. -/
theorem theoremM_box (coupling : ℝ) {F : Point → Tensor} {J : Point → Point}
    (regular : ∀ i j, ContDiff ℝ 1 fun x => F x i j)
    (alternating : ∀ x i j, F x j i = -F x i j)
    (closed : ∀ x, Bianchi (fieldDifferential F x))
    (sourced : ∀ x j, coupling * ∑ i, lorentzSign i * lorentzSign j *
      fieldDifferential F x i i j = -J x j) (k : Index)
    {a b : Point} (hab : a ≤ b) :
    boundaryMomentum (fun i x => stress lorentzSign coupling (F x) i k) a b =
      -(∫ x in Icc a b, contract (F x) (J x) k) := by
  let f (i : Index) (x : Point) := stress lorentzSign coupling (F x) i k
  have hreg (i : Index) : ContDiff ℝ 1 (f i) := stress_contDiff lorentzSign coupling regular i k
  have hdiv : Continuous (fun x => ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) :=
    continuous_finsetSum _ fun i _ =>
      ((hreg i).continuous_fderiv (by simp)).clm_apply continuous_const
  change boundaryMomentum f a b = _
  have hstokes :
      (∫ x in Icc a b, ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) = boundaryMomentum f a b :=
    integral_divergence_of_hasFDerivAt_off_countable' a b hab f
      (fun i x => fderiv ℝ (f i) x) ∅ countable_empty
      (fun i => (hreg i).continuous.continuousOn)
      (fun x _ i => ((hreg i).differentiable (by simp) x).hasFDerivAt)
      hdiv.integrableOn_Icc
  rw [← hstokes, ← integral_neg]
  congr 1
  funext x
  exact theoremM coupling (fun i j => (regular i j).differentiable (by simp))
    alternating closed sourced x k

theorem total_momentum_kernel (F : Tensor) (active passive : Point) (scale : ℝ) :
    (∀ k, contract F passive k + scale * (-contract F active k) = 0) ↔
      ∀ k, contract F (fun j => passive j - scale * active j) k = 0 := by
  have h (k : Index) : contract F (fun j => passive j - scale * active j) k =
      contract F passive k + scale * (-contract F active k) := by
    simp only [contract, mul_sub, Finset.sum_sub_distrib, mul_neg]
    rw [sub_eq_add_neg]
    simp only [mul_left_comm (F k _) scale, ← Finset.mul_sum]
  simp_rw [h]

/-- The converse in M′ follows when the field contractions detect all
current differences under consideration. -/
theorem total_momentum_iff_proportional_of_injective (F : Tensor) (active passive : Point)
    (scale : ℝ) (detects : Function.Injective (contract F)) :
    (∀ k, contract F passive k + scale * (-contract F active k) = 0) ↔
      ∀ i, passive i = scale * active i := by
  rw [total_momentum_kernel]
  constructor
  · intro h
    have h' : (fun i => passive i - scale * active i) = 0 := by
      apply detects
      funext k
      simpa only [contract, Pi.zero_apply, mul_zero, Finset.sum_const_zero] using h k
    intro i
    exact sub_eq_zero.mp (congrFun h' i)
  · intro h k
    simp [contract, h]

/-- A nonzero constant magnetic field has time directions in its kernel.
A nonzero passive current can be invisible to the momentum equation even
with zero active current. -/
theorem original_M_prime_counterexample :
    ∃ F : Tensor, ∃ active passive : Point,
      (∃ i j, F i j ≠ 0) ∧ (∀ i j, F j i = -F i j) ∧ active = 0 ∧
      (∀ k, contract F passive k - contract F active k = 0) ∧
      ¬∃ c : ℝ, ∀ j, passive j = c * active j := by
  let F : Tensor := ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]
  let passive : Point := ![1, 0, 0, 0]
  refine ⟨F, 0, passive, ⟨1, 2, ?_⟩, ?_, rfl, ?_, ?_⟩
  · norm_num [F]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [F]
  · intro i
    fin_cases i <;> norm_num [contract, F, passive, Fin.sum_univ_four]
  · rintro ⟨c, h⟩
    have h0 := h 0
    norm_num [passive] at h0

#print axioms momentum_tensor_identity
#print axioms theoremM
#print axioms theoremM_box
#print axioms total_momentum_kernel
#print axioms total_momentum_iff_proportional_of_injective
#print axioms original_M_prime_counterexample

end

end Physics.FieldMomentum
