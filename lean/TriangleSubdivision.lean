module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-! # Midpoint subdivision and the integral formula for one triangle

The triangle is specified by a base point and two oriented edge vectors.
The integral participates through its exact midpoint split and its local
rate. The proof follows both translated and reflected descendants, with
all base points in a compact affine image of a square.
-/

namespace Physics.TriangleSubdivision

open Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev TriangleValue (E : Type*) := E → E → E → ℝ

/-- Three translated triangles and the point reflection at the centre. -/
def MidpointSplit (P : TriangleValue E) : Prop :=
  ∀ x u v,
    let a := (1 / 2 : ℝ) • u
    let b := (1 / 2 : ℝ) • v
    P x u v = P x a b + P (x + a) a b + P (x + b) a b + P (x + a + b) (-a) (-b)

/-- The normalized rates of two triangle values approach one another
uniformly in the base point on every compact set, for fixed directions. -/
def UniformRateAgreement (P Q : TriangleValue E) : Prop :=
  ∀ (K : Set E), IsCompact K → ∀ (u v : E) (η : ℝ), 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ), 0 < s → s < δ → ∀ y ∈ K,
      |P y (s • u) (s • v) / s ^ 2 - Q y (s • u) (s • v) / s ^ 2| ≤ η

/-- Uniform approximation of a local rate as the scale decreases to zero. -/
def UniformRate (P f : TriangleValue E) : Prop :=
  ∀ (K : Set E), IsCompact K → ∀ (u v : E) (η : ℝ), 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : ℝ), 0 < s → s < δ → ∀ y ∈ K,
      |P y (s • u) (s • v) / s ^ 2 - f y u v| ≤ η

theorem UniformRate.agree {P Q f : TriangleValue E} (hP : UniformRate P f) (hQ : UniformRate Q f) :
    UniformRateAgreement P Q := by
  intro K hK u v η hη
  obtain ⟨dP, hPpos, localP⟩ := hP K hK u v (η / 2) (by positivity)
  obtain ⟨dQ, hQpos, localQ⟩ := hQ K hK u v (η / 2) (by positivity)
  refine ⟨min dP dQ, lt_min hPpos hQpos, ?_⟩
  intro s hs hd y hy
  have p := localP s hs (hd.trans_le (min_le_left _ _)) y hy
  have q := localQ s hs (hd.trans_le (min_le_right _ _)) y hy
  linarith [abs_sub_le (P y (s • u) (s • v) / s ^ 2) (f y u v) (Q y (s • u) (s • v) / s ^ 2),
    abs_sub_comm (f y u v) (Q y (s • u) (s • v) / s ^ 2)]

private theorem midpoint_sub {P Q : TriangleValue E} (hP : MidpointSplit P) (hQ : MidpointSplit Q) :
    MidpointSplit (fun x u v => P x u v - Q x u v) := by
  intro x u v
  dsimp only
  rw [hP x u v, hQ x u v]
  ring

private def basePoint (x u v : E) (a b : ℝ) : E := x + a • u + b • v

private def tile (D : TriangleValue E) (x u v : E) (a b sign s : ℝ) : ℝ :=
  D (basePoint x u v a b) ((s * sign) • u) ((s * sign) • v)

private theorem base_shift_first (x u v : E) (a b c : ℝ) :
    basePoint x u v a b + c • u = basePoint x u v (a + c) b := by
  unfold basePoint
  rw [add_smul]
  abel

private theorem base_shift_second (x u v : E) (a b c : ℝ) :
    basePoint x u v a b + c • v = basePoint x u v a (b + c) := by
  unfold basePoint
  rw [add_smul, add_assoc]

private theorem tile_split {D : TriangleValue E} (split : MidpointSplit D) (x u v : E)
    (a b sign s : ℝ) :
    let t := s / 2
    tile D x u v a b sign s = tile D x u v a b sign t +
      tile D x u v (a + t * sign) b sign t + tile D x u v a (b + t * sign) sign t +
      tile D x u v (a + t * sign) (b + t * sign) (-sign) t := by
  let t := s / 2
  change tile D x u v a b sign s = tile D x u v a b sign t +
    tile D x u v (a + t * sign) b sign t + tile D x u v a (b + t * sign) sign t +
    tile D x u v (a + t * sign) (b + t * sign) (-sign) t
  have half (w : E) : (1 / 2 : ℝ) • ((s * sign) • w) = (t * sign) • w := by
    rw [smul_smul]
    congr 1
    dsimp [t]
    ring
  have reflect (w : E) : -((t * sign) • w) = (t * -sign) • w := by
    rw [mul_neg, neg_smul]
  unfold tile
  rw [split, half, half, base_shift_first, base_shift_second, base_shift_second, reflect, reflect]

private theorem shift_budget {a s sign : ℝ} (ha : |a| + s ≤ 1) (hs : 0 < s) (hsgn : |sign| = 1) :
    |a + (s / 2) * sign| + s / 2 ≤ 1 := by
  calc
    _ ≤ |a| + |(s / 2) * sign| + s / 2 := by
      linarith [abs_add_le a ((s / 2) * sign)]
    _ ≤ 1 := by
      rw [abs_mul, hsgn, mul_one, abs_of_pos (by positivity : 0 < s / 2)]
      linarith

/-- Each level preserves the base-point budget. The four squared child
scales sum to the squared parent scale, so the leaf error propagates
without growth to the starting triangle. -/
private theorem subdivision_bound {D : TriangleValue E} (split : MidpointSplit D) (x u v : E)
    {η δ : ℝ}
    (localBound : ∀ a b sign s : ℝ, |a| ≤ 1 → |b| ≤ 1 → |sign| = 1 →
      0 < s → s < δ → |tile D x u v a b sign s| ≤ η * s ^ 2)
    (n : ℕ) (a b sign s : ℝ) (ha : |a| + s ≤ 1) (hb : |b| + s ≤ 1)
    (hsgn : |sign| = 1) (hs : 0 < s) (small : s / (2 : ℝ) ^ n < δ) :
    |tile D x u v a b sign s| ≤ η * s ^ 2 := by
  induction n generalizing a b sign s with
  | zero =>
    exact localBound a b sign s (by linarith) (by linarith) hsgn hs (by simpa using small)
  | succ n ih =>
    let t := s / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have ht_small : t / (2 : ℝ) ^ n < δ := by
      dsimp [t]
      rwa [div_div, mul_comm (2 : ℝ), ← pow_succ]
    have ha' : |a| + t ≤ 1 := by dsimp [t]; linarith
    have hb' : |b| + t ≤ 1 := by dsimp [t]; linarith
    have ha_shift : |a + t * sign| + t ≤ 1 := shift_budget ha hs hsgn
    have hb_shift : |b + t * sign| + t ≤ 1 := shift_budget hb hs hsgn
    let p := tile D x u v a b sign t
    let q := tile D x u v (a + t * sign) b sign t
    let r := tile D x u v a (b + t * sign) sign t
    let w := tile D x u v (a + t * sign) (b + t * sign) (-sign) t
    have hp : |p| ≤ η * t ^ 2 := ih a b sign t ha' hb' hsgn ht ht_small
    have hq : |q| ≤ η * t ^ 2 := ih (a + t * sign) b sign t ha_shift hb' hsgn ht ht_small
    have hr : |r| ≤ η * t ^ 2 := ih a (b + t * sign) sign t ha' hb_shift hsgn ht ht_small
    have hw : |w| ≤ η * t ^ 2 := ih (a + t * sign) (b + t * sign) (-sign) t
      ha_shift hb_shift (by simpa only [abs_neg] using hsgn) ht ht_small
    have exactSplit : tile D x u v a b sign s = p + q + r + w := tile_split split x u v a b sign s
    rw [exactSplit]
    have weight : 4 * (η * t ^ 2) = η * s ^ 2 := by dsimp [t]; ring
    linarith [abs_add_le p q, abs_add_le (p + q) r, abs_add_le (p + q + r) w]

private theorem dyadic_small {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, 1 / (2 : ℝ) ^ n < δ := by
  have power_lower (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show (0 : ℝ) ≤ n by positivity]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  refine ⟨n, (div_lt_iff₀ (by positivity)).mpr ?_⟩
  have hmul := (div_lt_iff₀ hδ).mp hn
  calc
    1 < (n : ℝ) * δ := hmul
    _ ≤ δ * (2 : ℝ) ^ n := by
      rw [mul_comm (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith [power_lower n]) hδ.le

/-- Exact midpoint subdivision and uniform agreement of the normalized
rates imply equality of the two values on every fixed triangle. -/
theorem eq_of_midpoint_of_uniform_agreement {P Q : TriangleValue E}
    (hP : MidpointSplit P) (hQ : MidpointSplit Q) (agreement : UniformRateAgreement P Q) : P = Q := by
  funext x u v
  let D : TriangleValue E := fun x u v => P x u v - Q x u v
  let K : Set E := (fun p : ℝ × ℝ => basePoint x u v p.1 p.2) ''
    (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by unfold basePoint; fun_prop)
  have base_mem {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : basePoint x u v a b ∈ K :=
    ⟨(a, b), ⟨abs_le.mp ha, abs_le.mp hb⟩, rfl⟩
  by_contra unequal
  have magnitude : 0 < |D x u v| := abs_pos.mpr (sub_ne_zero.mpr unequal)
  let η := |D x u v| / 2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δP, hδP, plus⟩ := agreement K hK u v η hη
  obtain ⟨δM, hδM, minus⟩ := agreement K hK (-u) (-v) η hη
  let δ := min δP δM
  obtain ⟨n, hn⟩ := dyadic_small (lt_min hδP hδM)
  have hlocal (a b sign s : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hsgn : |sign| = 1)
      (hs : 0 < s) (hd : s < δ) : |tile D x u v a b sign s| ≤ η * s ^ 2 := by
    have sg : sign = 1 ∨ sign = -1 := by
      by_cases hn : 0 ≤ sign
      · exact Or.inl (by simpa only [abs_of_nonneg hn] using hsgn)
      · right
        rw [abs_of_neg (lt_of_not_ge hn)] at hsgn
        linarith
    have y_mem := base_mem ha hb
    have norm_bound : |tile D x u v a b sign s / s ^ 2| ≤ η := by
      rcases sg with sg | sg
      · simpa only [tile, D, sg, mul_one, sub_div] using
          plus s hs (hd.trans_le (min_le_left _ _)) (basePoint x u v a b) y_mem
      · simpa only [tile, D, sg, mul_neg, mul_one, neg_smul, smul_neg, sub_div] using
          minus s hs (hd.trans_le (min_le_right _ _)) (basePoint x u v a b) y_mem
    rw [abs_div, abs_of_nonneg (sq_nonneg s)] at norm_bound
    exact (div_le_iff₀ (by positivity)).mp norm_bound
  have zeroBudget : |(0 : ℝ)| + 1 ≤ 1 := by norm_num
  have rootBound := subdivision_bound (midpoint_sub hP hQ) x u v hlocal n 0 0 1 1
    zeroBudget zeroBudget (by norm_num) (by norm_num) hn
  have contradict : |D x u v| ≤ η := by
    simpa only [tile, basePoint, zero_smul, add_zero, mul_one, one_smul, one_pow] using rootBound
  dsimp [η] at contradict
  linarith

/-- The triangle integral formula when the candidate value and integral
satisfy exact midpoint subdivision and have the same uniform local rate. -/
theorem eq_of_midpoint_of_same_rate {flux integral density : TriangleValue E}
    (splitFlux : MidpointSplit flux) (splitIntegral : MidpointSplit integral)
    (rateFlux : UniformRate flux density) (rateIntegral : UniformRate integral density) :
    flux = integral :=
  eq_of_midpoint_of_uniform_agreement splitFlux splitIntegral (rateFlux.agree rateIntegral)

#print axioms eq_of_midpoint_of_uniform_agreement
#print axioms eq_of_midpoint_of_same_rate

end

end Physics.TriangleSubdivision
