module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Newtonian mechanics in the coordinate representation

The interaction sample records a simultaneous observation in an isolated pair.
The ordered ratio used as a path weight is the inverse of the note's ρ, so it
propagates mass from the source to the destination.
-/

namespace Physics.Mechanics

noncomputable section

universe u v
variable {Body : Type u} (Sample : Body → Body → Type v)

inductive Walk : Body → Body → Type (max u v)
  | nil (b : Body) : Walk b b
  | step {a b c : Body} (p : Walk a b) (edge : Nonempty (Sample b c)) : Walk a c

def Connected : Prop := ∀ b c, Nonempty (Walk Sample b c)

namespace Walk

variable {Sample} {a b c : Body}

def append (p : Walk Sample a b) : {c : Body} → Walk Sample b c → Walk Sample a c
  | _, .nil _ => p
  | _, .step q h => .step (append p q) h

def weight (w : Body → Body → ℝ) : {b : Body} → Walk Sample a b → ℝ
  | _, .nil _ => 1
  | _, @step _ _ _ d e p _ => w d e * weight w p

theorem weight_append (w : Body → Body → ℝ) (p : Walk Sample a b) (q : Walk Sample b c) :
    (p.append q).weight w = q.weight w * p.weight w := by
  induction q with
  | nil => simp [append, weight]
  | step q edge ih => simp [append, weight, ih, mul_assoc]

theorem weight_pos (w : Body → Body → ℝ)
    (h : ∀ i j, Nonempty (Sample i j) → 0 < w i j) (p : Walk Sample a b) :
    0 < p.weight w := by
  induction p with
  | nil => simp [weight]
  | step p edge ih => exact mul_pos (h _ _ edge) ih

def mapSample {Other : Body → Body → Type*}
    (f : ∀ i j, Sample i j → Other i j) (p : Walk Sample a b) : Walk Other a b := by
  induction p with
  | nil => exact .nil a
  | step _ edge ih => exact .step ih (Nonempty.map (f _ _) edge)

end Walk

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Sample}
variable (left right : ∀ i j : Body, Sample i j → V)

def Nondegenerate : Prop :=
  ∀ i j (s : Sample i j), left i j s ≠ 0 ∧ right i j s ≠ 0

def Balances (m : Body → ℝ) : Prop :=
  ∀ i j (s : Sample i j), m i • left i j s + m j • right i j s = 0

def PositiveMass (m : Body → ℝ) : Prop :=
  (∀ i, 0 < m i) ∧ Balances left right m

def Cycles (w : Body → Body → ℝ) : Prop :=
  ∀ i (p : Walk Sample i i), p.weight w = 1

/-- In coordinates, M1 and M2 are equivalent to a fixed positive factor per
ordered pair and the displayed vector equation. -/
def Mach : Prop :=
  ∃ w : Body → Body → ℝ,
    (∀ i j, Nonempty (Sample i j) → 0 < w i j) ∧
    (∀ i j (s : Sample i j), left i j s = -(w i j • right i j s)) ∧
      Cycles (Sample := Sample) w

theorem factor_is_inverse_ratio {x y : V} {w : ℝ} (hw : 0 < w) (hy : y ≠ 0)
    (h : x = -(w • y)) : ‖x‖ / ‖y‖ = w := by
  rw [h, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hy)

private theorem balances_factor {x y : V} {m n : ℝ} (hm : 0 < m)
    (h : m • x + n • y = 0) : x = -((n / m) • y) := by
  have hx : m • x = -(n • y) := eq_neg_of_add_eq_zero_left h
  have hx' := congrArg (fun z : V => m⁻¹ • z) hx
  simpa [smul_neg, smul_smul, hm.ne', div_eq_mul_inv, mul_comm] using hx'

private theorem ratio_weight (m : Body → ℝ) (hm : ∀ i, 0 < m i)
    {a b : Body} (p : Walk Sample a b) :
    p.weight (fun i j => m j / m i) = m b / m a := by
  induction p with
  | nil => simp [Walk.weight, (hm _).ne']
  | @step i j p _ ih =>
    rw [Walk.weight, ih]
    field_simp [(hm a).ne', (hm i).ne']

/-- Theorem A with M0 stated on both sides. -/
theorem theoremA (connected : Connected Sample) :
    Nondegenerate left right ∧ Mach left right ↔
      Nondegenerate left right ∧ ∃ m, PositiveMass left right m := by
  constructor
  · rintro ⟨h0, w, hw, hfactor, hcycles⟩
    refine ⟨h0, ?_⟩
    classical
    by_cases hBody : Nonempty Body
    · let root := Classical.choice hBody
      let path (b : Body) : Walk Sample root b := Classical.choice (connected root b)
      let m (b : Body) := (path b).weight w
      have independent (b : Body) (p q : Walk Sample root b) : p.weight w = q.weight w := by
        let back := Classical.choice (connected b root)
        have hp := hcycles root (p.append back)
        have hq := hcycles root (q.append back)
        rw [Walk.weight_append] at hp hq
        exact mul_left_cancel₀ ((back.weight_pos w hw).ne') (hp.trans hq.symm)
      refine ⟨m, fun b => (path b).weight_pos w hw, ?_⟩
      intro i j s
      have hmass : m j = w i j * m i :=
        independent j (path j) (.step (path i) ⟨s⟩)
      rw [hfactor i j s, smul_neg, smul_smul, hmass, mul_comm (m i), neg_add_cancel]
    · exact ⟨fun _ => 1, fun i => (hBody ⟨i⟩).elim, fun i => (hBody ⟨i⟩).elim⟩
  · rintro ⟨h0, m, hm, hb⟩
    refine ⟨h0, fun i j => m j / m i, fun i j _ => div_pos (hm j) (hm i), ?_, ?_⟩
    · intro i j s
      exact balances_factor (hm i) (hb i j s)
    · intro i p
      rw [ratio_weight m hm p, div_self (hm i).ne']

theorem mass_unique_up_to_scale (connected : Connected Sample) (h0 : Nondegenerate left right)
    {m n : Body → ℝ} (hm : PositiveMass left right m) (hn : PositiveMass left right n) :
    ∃ α : ℝ, 0 < α ∧ ∀ b, n b = α * m b := by
  classical
  by_cases hBody : Nonempty Body
  · let root := Classical.choice hBody
    refine ⟨n root / m root, div_pos (hn.1 root) (hm.1 root), ?_⟩
    intro b
    obtain ⟨p⟩ := connected root b
    induction p with
    | nil => exact (div_mul_cancel₀ _ (hm.1 root).ne').symm
    | @step i j p hedge ih =>
      obtain ⟨s⟩ := hedge
      have hratio : m j / m i = n j / n i :=
        (factor_is_inverse_ratio (div_pos (hm.1 j) (hm.1 i)) (h0 i j s).2
            (balances_factor (hm.1 i) (hm.2 i j s))).symm.trans
          (factor_is_inverse_ratio (div_pos (hn.1 j) (hn.1 i)) (h0 i j s).2
            (balances_factor (hn.1 i) (hn.2 i j s)))
      calc
        n j = (n j / n i) * n i := (div_mul_cancel₀ _ (hn.1 i).ne').symm
        _ = (n root / m root) * m j := by
          rw [← hratio, ih, mul_left_comm, div_mul_cancel₀ _ (hm.1 i).ne']
  · exact ⟨1, zero_lt_one, fun b => (hBody ⟨b⟩).elim⟩

/-- The cyclic consistency of a union of two connected interaction graphs
is equivalent to agreement of their separately measured mass scales. -/
theorem mixed_mach_iff_same_mass_scale
    {Other : Body → Body → Type*} (otherLeft otherRight : ∀ i j, Other i j → V)
    (connected₁ : Connected Sample) (connected₂ : Connected Other)
    (nondegenerate₁ : Nondegenerate left right) (nondegenerate₂ : Nondegenerate otherLeft otherRight)
    {m₁ m₂ : Body → ℝ} (hm₁ : PositiveMass left right m₁)
    (hm₂ : PositiveMass otherLeft otherRight m₂) :
    Mach (fun i j => Sum.elim (left i j) (otherLeft i j))
      (fun i j => Sum.elim (right i j) (otherRight i j)) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ i, m₂ i = c * m₁ i := by
  let Combined (i j : Body) := Sum (Sample i j) (Other i j)
  let a (i j : Body) : Combined i j → V := Sum.elim (left i j) (otherLeft i j)
  let b (i j : Body) : Combined i j → V := Sum.elim (right i j) (otherRight i j)
  change Mach a b ↔ _
  have hc : Connected Combined := by
    intro i j
    obtain ⟨p⟩ := connected₁ i j
    exact ⟨p.mapSample (fun _ _ s => Sum.inl s)⟩
  have h0 : Nondegenerate a b := by
    intro i j s
    cases s with
    | inl s => exact nondegenerate₁ i j s
    | inr s => exact nondegenerate₂ i j s
  constructor
  · intro h
    obtain ⟨_, m, hm⟩ := (theoremA a b hc).mp ⟨h0, h⟩
    have hm_left : PositiveMass left right m :=
      ⟨hm.1, fun i j s => hm.2 i j (.inl s)⟩
    have hm_right : PositiveMass otherLeft otherRight m :=
      ⟨hm.1, fun i j s => hm.2 i j (.inr s)⟩
    obtain ⟨α, hα, hleft⟩ :=
      mass_unique_up_to_scale left right connected₁ nondegenerate₁ hm₁ hm_left
    obtain ⟨β, hβ, hright⟩ :=
      mass_unique_up_to_scale otherLeft otherRight connected₂ nondegenerate₂ hm_right hm₂
    refine ⟨β * α, mul_pos hβ hα, fun i => ?_⟩
    rw [hright, hleft, mul_assoc]
  · rintro ⟨c, hcpos, hscale⟩
    refine ((theoremA a b hc).mpr ⟨h0, m₁, hm₁.1, ?_⟩).2
    intro i j s
    cases s with
    | inl s => exact hm₁.2 i j s
    | inr s =>
      have h := hm₂.2 i j s
      rw [hscale i, hscale j, ← smul_smul, ← smul_smul, ← smul_add] at h
      exact (smul_eq_zero.mp h).resolve_left hcpos.ne'

abbrev TwoBodySample (i j : Bool) := PLift (i ≠ j)
def zeroAccel (i j : Bool) (_ : TwoBodySample i j) : ℝ := 0

/-- The balance equation in the original converse allows zero acceleration,
even on an observed edge of a connected graph. -/
theorem original_A_counterexample :
    Connected TwoBodySample ∧
    (∃ m, PositiveMass zeroAccel zeroAccel m) ∧ ¬Nondegenerate zeroAccel zeroAccel := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      exact ⟨.nil i⟩
    · exact ⟨.step (.nil i) ⟨⟨h⟩⟩⟩
  · exact ⟨⟨fun _ => 1, fun _ => zero_lt_one, by simp [Balances, zeroAccel]⟩,
      fun h => (h false true ⟨by decide⟩).1 rfl⟩

open scoped BigOperators

section CenterOfMass

variable [Fintype Body]

/-- Antisymmetric weighted internal accelerations cancel in a finite system. -/
theorem total_internal_acceleration_zero (m : Body → ℝ) (a : Body → Body → V)
    (opposite : ∀ i j, m i • a i j + m j • a j i = 0) :
    ∑ i, m i • ∑ j, a i j = 0 := by
  have sum_swap :
      (∑ i, ∑ j, m j • a j i) = ∑ i, ∑ j, m i • a i j :=
    Finset.sum_comm
  have pair_sum :
      (∑ i, ∑ j, (m i • a i j + m j • a j i)) = 0 := by simp [opposite]
  simp only [Finset.sum_add_distrib, sum_swap] at pair_sum
  simp only [Finset.smul_sum]
  have twice := (two_smul ℝ (∑ i, ∑ j, m i • a i j)).trans pair_sum
  exact (smul_eq_zero.mp twice).resolve_left (by norm_num)

def center (m : Body → ℝ) (x : Body → ℝ → V) (t : ℝ) : V :=
  (∑ i, m i)⁻¹ • ∑ i, m i • x i t

/-- Corollary B for twice differentiable trajectories on the real time axis.
Include the self-term as zero in the superposition of partial accelerations. -/
theorem theoremB (m : Body → ℝ) (x velocity : Body → ℝ → V)
    (partialAccel : ℝ → Body → Body → V)
    (hx : ∀ t i, HasDerivAt (x i) (velocity i t) t)
    (hv : ∀ t i, HasDerivAt (velocity i) (∑ j, partialAccel t i j) t)
    (opposite : ∀ t i j, m i • partialAccel t i j + m j • partialAccel t j i = 0) :
    ∃ v : V, ∀ t : ℝ, center m x t = center m x 0 + t • v := by
  have hcv (t : ℝ) : HasDerivAt (center m velocity) 0 t := by
    unfold center
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hv t i).const_smul (m i))).const_smul (∑ i, m i)⁻¹
    change HasDerivAt ((∑ i, m i)⁻¹ • fun s => ∑ i, m i • velocity i s) 0 t
    simpa [total_internal_acceleration_zero m (partialAccel t) (opposite t)] using hsum
  have hcd (t : ℝ) : HasDerivAt (center m x) (center m velocity t) t := by
    unfold center
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hx t i).const_smul (m i))).const_smul (∑ i, m i)⁻¹
  have hconstant : ∀ t s, center m velocity t = center m velocity s :=
    is_const_of_deriv_eq_zero (fun t => (hcv t).differentiableAt) (fun t => (hcv t).deriv)
  refine ⟨center m velocity 0, ?_⟩
  let g (t : ℝ) := center m x t - t • center m velocity 0
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    change HasDerivAt (center m x - fun y => y • center m velocity 0) 0 t
    simpa [hconstant t 0] using
      (hcd t).sub ((hasDerivAt_id t).smul_const (center m velocity 0))
  have heq : ∀ t s, g t = g s :=
    is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv)
  intro t
  apply sub_eq_iff_eq_add.mp
  simpa [g] using heq t 0

/-- B with the same observed edge factors as A. A pair with nonzero partial
acceleration must have a ratio supplied by the interaction graph. -/
theorem theoremB_from_mach [Nonempty Body] (connected : Connected Sample)
    (h0 : Nondegenerate left right) (w : Body → Body → ℝ)
    (hw : ∀ i j, Nonempty (Sample i j) → 0 < w i j)
    (factor : ∀ i j (s : Sample i j), left i j s = -(w i j • right i j s))
    (cycles : Cycles (Sample := Sample) w)
    (x velocity : Body → ℝ → V) (partialAccel : ℝ → Body → Body → V)
    (hx : ∀ t i, HasDerivAt (x i) (velocity i t) t)
    (hv : ∀ t i, HasDerivAt (velocity i) (∑ j, partialAccel t i j) t)
    (superposition : ∀ t i j,
      (Nonempty (Sample i j) ∧ partialAccel t i j = -(w i j • partialAccel t j i)) ∨
      (partialAccel t i j = 0 ∧ partialAccel t j i = 0)) :
    ∃ m : Body → ℝ, PositiveMass left right m ∧ 0 < ∑ i, m i ∧
      ∃ v : V, ∀ t : ℝ, center m x t = center m x 0 + t • v := by
  obtain ⟨_, m, hm⟩ := (theoremA left right connected).mp ⟨h0, w, hw, factor, cycles⟩
  refine ⟨m, hm, Finset.sum_pos (fun i _ => hm.1 i) Finset.univ_nonempty, ?_⟩
  apply theoremB m x velocity partialAccel hx hv
  intro t i j
  rcases superposition t i j with ⟨⟨s⟩, hpart⟩ | ⟨hi, hj⟩
  · have hratio : w i j = m j / m i :=
      (factor_is_inverse_ratio (hw i j ⟨s⟩) (h0 i j s).2 (factor i j s)).symm.trans
        (factor_is_inverse_ratio (div_pos (hm.1 j) (hm.1 i)) (h0 i j s).2
          (balances_factor (hm.1 i) (hm.2 i j s)))
    rw [hpart, smul_neg, smul_smul, hratio, mul_comm (m i),
      div_mul_cancel₀ _ (hm.1 i).ne', neg_add_cancel]
  · simp [hi, hj]

end CenterOfMass

/-- The affine conclusion of B yields the coordinate betweenness
relation for the spacetime events (t, x(t)). -/
theorem affine_worldline_betweenness (x : ℝ → V) (x₀ v : V)
    (h : ∀ t : ℝ, x t = x₀ + t • v) {a t b : ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      (t, x t) = (1 - θ) • (a, x a) + θ • (b, x b) := by
  let θ : ℝ := (t - a) / (b - a)
  have hden : 0 < b - a := sub_pos.mpr hab
  have htime : (1 - θ) * a + θ * b = t := by
    calc
      (1 - θ) * a + θ * b = a + θ * (b - a) := by ring
      _ = t := by rw [show θ * (b - a) = t - a from div_mul_cancel₀ _ hden.ne']; ring
  refine ⟨θ, div_nonneg (sub_nonneg.mpr hat) hden.le, (div_le_one hden).2 ?_, ?_⟩
  · exact sub_le_sub_right htb a
  · apply Prod.ext
    · exact htime.symm
    · change x t = (1 - θ) • x a + θ • x b
      rw [h t, h a, h b, ← htime]
      module

section Electrostatics

/-- Coulomb model at one simultaneous observation. The common vector
incorporates the direction, the inverse-square distance and the Coulomb constant. -/
def staticLeft (mass active passive : Body → ℝ) (i j : Body) (geometry : V) : V :=
  (passive i * active j / mass i) • geometry

def staticRight (mass active passive : Body → ℝ) (i j : Body) (geometry : V) : V :=
  -(staticLeft mass active passive j i geometry)

def staticMass (mass active passive : Body → ℝ) (i : Body) : ℝ :=
  mass i * (active i / passive i)

/-- Equality of the two charge ratios, in cross-multiplied form. -/
def E5 (active passive : Body → ℝ) : Prop :=
  ∀ i j, active i * passive j = active j * passive i

private theorem static_left_weighted {mass active passive : Body → ℝ}
    {i j : Body} (hi : mass i ≠ 0) (hp : passive i ≠ 0) (geometry : V) :
    staticMass mass active passive i • staticLeft mass active passive i j geometry =
      (active i * active j) • geometry := by
  rw [staticMass, staticLeft, smul_smul]
  congr 1
  field_simp [hi, hp]

private theorem static_mass_balance_of_nonzero {mass active passive : Body → ℝ}
    (hm : ∀ i, 0 < mass i) (hp : ∀ i, passive i ≠ 0)
    {i j : Body} (geometry : V) :
    staticMass mass active passive i • staticLeft mass active passive i j geometry +
      staticMass mass active passive j • staticRight mass active passive i j geometry = 0 := by
  rw [staticRight, smul_neg, static_left_weighted (hm i).ne' (hp i),
    static_left_weighted (hm j).ne' (hp j), mul_comm (active j), add_neg_cancel]

theorem static_mass_balance {mass active passive : Body → ℝ}
    (hm : ∀ i, 0 < mass i) (hr : ∀ i, 0 < active i / passive i)
    {i j : Body} (geometry : V) :
    staticMass mass active passive i • staticLeft mass active passive i j geometry +
      staticMass mass active passive j • staticRight mass active passive i j geometry = 0 :=
  static_mass_balance_of_nonzero hm (fun b hz => by simpa [hz] using hr b) geometry

/-- Proposition P(a). The positive ratio is a property of the actual
Coulomb vectors, including the sign of the active and passive charges. -/
theorem electrostatic_opposite_iff {mass active passive : Body → ℝ}
    (hm : ∀ i, 0 < mass i) (hp : ∀ i, passive i ≠ 0)
    (ha₀ : ∀ i, active i ≠ 0) (i j : Body)
    {geometry : V} (hg : geometry ≠ 0) :
    (∃ w : ℝ, 0 < w ∧ staticLeft mass active passive i j geometry =
      -(w • staticRight mass active passive i j geometry)) ↔
      0 < (active i / passive i) * (active j / passive j) := by
  let a := passive i * active j / mass i
  let b := passive j * active i / mass j
  let factor := (passive i * passive j) ^ 2 / (mass i * mass j)
  have hfactor : 0 < factor :=
    div_pos (sq_pos_of_ne_zero (mul_ne_zero (hp i) (hp j))) (mul_pos (hm i) (hm j))
  have hproduct : a * b = factor * ((active i / passive i) * (active j / passive j)) := by
    dsimp [a, b, factor]
    field_simp [(hp i), (hp j), (hm i).ne', (hm j).ne']
  have hsign : 0 < a * b ↔ 0 < (active i / passive i) * (active j / passive j) := by
    rw [hproduct]
    exact mul_pos_iff_of_pos_left hfactor
  rw [← hsign]
  constructor
  · rintro ⟨w, hw, h⟩
    have hv : a • geometry = (w * b) • geometry := by
      simpa only [staticLeft, staticRight, smul_neg, neg_neg, smul_smul] using h
    have he := smul_left_injective ℝ hg hv
    have hb : b ≠ 0 := div_ne_zero (mul_ne_zero (hp j) (ha₀ i)) (hm j).ne'
    rw [he, mul_assoc, ← pow_two]
    exact mul_pos hw (sq_pos_of_ne_zero hb)
  · intro h
    have hb : b ≠ 0 := by
      intro hz
      simp [hz] at h
    have hdiv : 0 < a / b := by
      rcases mul_pos_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_pos ha hb
      · exact div_pos_of_neg_of_neg ha hb
    refine ⟨a / b, hdiv, ?_⟩
    simp only [staticLeft, staticRight, smul_neg, neg_neg, smul_smul]
    change a • geometry = (a / b * b) • geometry
    rw [div_mul_cancel₀ _ hb]

/-- In the same-sign regime of Proposition P, the static interaction
satisfies M0–M3 and its effective mass is a positive solution of A. -/
theorem electrostatic_mass_representation {mass active passive : Body → ℝ}
    (connected : Connected Sample) (hm : ∀ i, 0 < mass i)
    (hr : ∀ i, 0 < active i / passive i)
    (geometry : ∀ i j, Sample i j → V) (hg : ∀ i j s, geometry i j s ≠ 0) :
    let a := fun i j s => staticLeft mass active passive i j (geometry i j s)
    let b := fun i j s => staticRight mass active passive i j (geometry i j s)
    Nondegenerate a b ∧ Mach a b ∧ PositiveMass a b (staticMass mass active passive) := by
  dsimp
  have ha (i : Body) : active i ≠ 0 := fun hz => by simpa [hz] using hr i
  have hp (i : Body) : passive i ≠ 0 := fun hz => by simpa [hz] using hr i
  have h0 : Nondegenerate (fun i j s => staticLeft mass active passive i j (geometry i j s))
      (fun i j s => staticRight mass active passive i j (geometry i j s)) := by
    intro i j s
    exact ⟨smul_ne_zero (div_ne_zero (mul_ne_zero (hp i) (ha j)) (hm i).ne') (hg i j s),
      neg_ne_zero.mpr
        (smul_ne_zero (div_ne_zero (mul_ne_zero (hp j) (ha i)) (hm j).ne') (hg i j s))⟩
  have hmass : PositiveMass (fun i j s => staticLeft mass active passive i j (geometry i j s))
      (fun i j s => staticRight mass active passive i j (geometry i j s))
      (staticMass mass active passive) :=
    ⟨fun i => mul_pos (hm i) (hr i), fun i j s => static_mass_balance hm hr (geometry i j s)⟩
  exact ⟨h0, ((theoremA _ _ connected).mpr ⟨h0, _, hmass⟩).2, hmass⟩

/-- Proposition P's comparison of the two independently reconstructed mass scales. -/
theorem electrostatic_mass_agreement [Nonempty Body] {mass active passive : Body → ℝ}
    (hm : ∀ i, 0 < mass i) (hr : ∀ i, 0 < active i / passive i) :
    (∃ c : ℝ, 0 < c ∧ ∀ i, staticMass mass active passive i = c * mass i) ↔
      E5 active passive := by
  have hp (i : Body) : passive i ≠ 0 := fun hz => by simpa [hz] using hr i
  have heq (i j : Body) :
      active i / passive i = active j / passive j ↔
        active i * passive j = active j * passive i :=
    div_eq_div_iff (hp i) (hp j)
  constructor
  · rintro ⟨c, _, hc⟩
    have hid (i : Body) : active i / passive i = c :=
      mul_left_cancel₀ (hm i).ne' (by rw [← staticMass, hc, mul_comm])
    exact fun i j => (heq i j).mp ((hid i).trans (hid j).symm)
  · intro he
    let root : Body := Classical.choice ‹Nonempty Body›
    refine ⟨active root / passive root, hr root, fun i => ?_⟩
    rw [staticMass, (heq i root).mpr (he i root), mul_comm]

/-- Mixed electrostatic and mechanical observations are jointly consistent
exactly when E5 holds, provided both interaction graphs are connected. -/
theorem electrostatic_mixed_cycles_iff_E5 [Nonempty Body]
    {Static : Body → Body → Type*} (connectedMechanical : Connected Sample)
    (connectedStatic : Connected Static) (h0 : Nondegenerate left right)
    {mass active passive : Body → ℝ} (hm : PositiveMass left right mass)
    (hr : ∀ i, 0 < active i / passive i)
    (geometry : ∀ i j, Static i j → V) (hg : ∀ i j s, geometry i j s ≠ 0) :
    Mach
      (fun i j => Sum.elim (left i j)
        (fun s => staticLeft mass active passive i j (geometry i j s)))
      (fun i j => Sum.elim (right i j)
        (fun s => staticRight mass active passive i j (geometry i j s))) ↔
      E5 active passive := by
  obtain ⟨hs0, _, hs⟩ := electrostatic_mass_representation connectedStatic hm.1 hr geometry hg
  exact (mixed_mach_iff_same_mass_scale left right _ _ connectedMechanical connectedStatic
    h0 hs0 hm hs).trans (electrostatic_mass_agreement hm.1 hr)

/-- Proposition P(b), including the case where all charge ratios are negative. -/
theorem electrostatic_common_sign [Nonempty Body] {mass active passive : Body → ℝ}
    (connected : Connected Sample) (hm : ∀ i, 0 < mass i) (hp : ∀ i, passive i ≠ 0)
    (sameSign : ∀ i j, 0 < (active i / passive i) * (active j / passive j))
    (geometry : ∀ i j, Sample i j → V) (hg : ∀ i j s, geometry i j s ≠ 0) :
    let a := fun i j s => staticLeft mass active passive i j (geometry i j s)
    let b := fun i j s => staticRight mass active passive i j (geometry i j s)
    let m := fun i => mass i * |active i / passive i|
    Nondegenerate a b ∧ Mach a b ∧ PositiveMass a b m ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ i, m i = c * mass i) ↔ E5 active passive) := by
  let X (i : Body) := active i / passive i
  let m (i : Body) := mass i * |X i|
  let a (i j : Body) (s : Sample i j) := staticLeft mass active passive i j (geometry i j s)
  let b (i j : Body) (s : Sample i j) := staticRight mass active passive i j (geometry i j s)
  change Nondegenerate a b ∧ Mach a b ∧ PositiveMass a b m ∧
    ((∃ c : ℝ, 0 < c ∧ ∀ i, m i = c * mass i) ↔ E5 active passive)
  have hX (i : Body) : X i ≠ 0 := by
    intro hz
    have h := sameSign i i
    change 0 < X i * X i at h
    simp [hz] at h
  have ha (i : Body) : active i ≠ 0 := fun hz => hX i (by simp [X, hz])
  have h0 : Nondegenerate a b := by
    intro i j s
    exact ⟨smul_ne_zero (div_ne_zero (mul_ne_zero (hp i) (ha j)) (hm i).ne') (hg i j s),
      neg_ne_zero.mpr
        (smul_ne_zero (div_ne_zero (mul_ne_zero (hp j) (ha i)) (hm j).ne') (hg i j s))⟩
  have hb : Balances a b m := by
    intro i j s
    have pair := static_mass_balance_of_nonzero (active := active) hm hp
      (i := i) (j := j) (geometry i j s)
    change staticMass mass active passive i • a i j s +
      staticMass mass active passive j • b i j s = 0 at pair
    change (mass i * |X i|) • a i j s + (mass j * |X j|) • b i j s = 0
    rcases mul_pos_iff.mp (show 0 < X i * X j from sameSign i j) with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [abs_of_pos hi, abs_of_pos hj]
      exact pair
    · rw [abs_of_neg hi, abs_of_neg hj, mul_neg, mul_neg, neg_smul, neg_smul, ← neg_add]
      change -(staticMass mass active passive i • a i j s +
        staticMass mass active passive j • b i j s) = 0
      rw [pair, neg_zero]
  have hmass : PositiveMass a b m := ⟨fun i => mul_pos (hm i) (abs_pos.mpr (hX i)), hb⟩
  refine ⟨h0, ((theoremA a b connected).mpr ⟨h0, m, hmass⟩).2, hmass, ?_⟩
  have habs (i j : Body) : |X i| = |X j| ↔ X i = X j := by
    rcases mul_pos_iff.mp (show 0 < X i * X j from sameSign i j) with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [abs_of_pos hi, abs_of_pos hj]
    · rw [abs_of_neg hi, abs_of_neg hj, neg_inj]
  have he5 (i j : Body) : X i = X j ↔ active i * passive j = active j * passive i :=
    div_eq_div_iff (hp i) (hp j)
  constructor
  · rintro ⟨c, _, hc⟩
    have hid (i : Body) : |X i| = c :=
      mul_left_cancel₀ (hm i).ne' (by rw [← show m i = mass i * |X i| from rfl, hc, mul_comm])
    exact fun i j => (he5 i j).mp ((habs i j).mp ((hid i).trans (hid j).symm))
  · intro he
    let root : Body := Classical.choice ‹Nonempty Body›
    refine ⟨|X root|, abs_pos.mpr (hX root), fun i => ?_⟩
    change mass i * |X i| = |X root| * mass i
    rw [(habs i root).mpr ((he5 i root).mpr (he i root)), mul_comm]

def unlikeActive (i : Bool) : ℝ := if i then -1 else 1

/-- Without a sign hypothesis the two accelerations can point the same way,
even though all four charge coefficients are nonzero. -/
theorem original_P_counterexample :
    (∀ i, unlikeActive i ≠ 0) ∧
    ¬Mach
      (fun i j (_ : TwoBodySample i j) =>
        staticLeft (fun _ => 1) unlikeActive (fun _ => 1) i j (1 : ℝ))
      (fun i j (_ : TwoBodySample i j) =>
        staticRight (fun _ => 1) unlikeActive (fun _ => 1) i j (1 : ℝ)) := by
  refine ⟨fun i => by cases i <;> norm_num [unlikeActive], ?_⟩
  rintro ⟨w, hw, hf, _⟩
  let sample : TwoBodySample false true := ⟨by decide⟩
  have hw' := hw false true ⟨sample⟩
  have he := hf false true sample
  norm_num [staticLeft, staticRight, unlikeActive, smul_eq_mul] at he
  linarith

end Electrostatics

section CompositeAndGravity

/-- A⁺. The pair's internal terms have already canceled in the total
balance. The acceleration of its center of mass inherits the sum of the two
mass coefficients, in the same mass unit as the third body. -/
theorem composite_mass {mb mc md : ℝ} (hb : 0 < mb) (hc : 0 < mc) (hd : 0 < md)
    {ab ac ad ae : V} (centerAcceleration : ae = (mb + mc)⁻¹ • (mb • ab + mc • ac))
    (totalBalance : mb • ab + mc • ac + md • ad = 0) (nonzero : ae ≠ 0) :
    (mb + mc) • ae + md • ad = 0 ∧
      ad = -(((mb + mc) / md) • ae) ∧ ‖ad‖ / ‖ae‖ = (mb + mc) / md := by
  have hsum := add_pos hb hc
  have hbalance : (mb + mc) • ae + md • ad = 0 := by
    rw [centerAcceleration, smul_smul, mul_inv_cancel₀ hsum.ne', one_smul]
    exact totalBalance
  have hrev : md • ad + (mb + mc) • ae = 0 := by rw [add_comm, hbalance]
  have hfactor := balances_factor hd hrev
  exact ⟨hbalance, hfactor, factor_is_inverse_ratio (div_pos hsum hd) nonzero hfactor⟩

def ratioConstant (numerator denominator : Body → ℝ) : Prop :=
  ∀ i j, numerator i / denominator i = numerator j / denominator j

/-- G(i). A common nonzero gravitational field detects equality of
passive-to-inertial mass ratios. -/
theorem equivalence_principle_iff (mass passive : Body → ℝ) {gravity : V}
    (nonzero : gravity ≠ 0) :
    (∀ i j, (passive i / mass i) • gravity = (passive j / mass j) • gravity) ↔
      ratioConstant passive mass := by
  constructor
  · exact fun h i j => smul_left_injective ℝ nonzero (h i j)
  · exact fun h i j => congrArg (fun a : ℝ => a • gravity) (h i j)

/-- G(ii). For a common Newtonian inverse-square vector, the two force
coefficients have the same algebra as in the positive Coulomb model. -/
theorem gravitational_mach_mass [Nonempty Body] {mass active passive : Body → ℝ}
    (connected : Connected Sample)
    (hm : ∀ i, 0 < mass i) (ha : ∀ i, 0 < active i) (hp : ∀ i, 0 < passive i)
    (geometry : ∀ i j, Sample i j → V) (hg : ∀ i j s, geometry i j s ≠ 0) :
    let a := fun i j s => staticLeft mass active passive i j (geometry i j s)
    let b := fun i j s => staticRight mass active passive i j (geometry i j s)
    Nondegenerate a b ∧ Mach a b ∧ PositiveMass a b (staticMass mass active passive) ∧
      ((∃ c : ℝ, 0 < c ∧ ∀ i, staticMass mass active passive i = c * mass i) ↔
        ratioConstant active passive) := by
  have hr (i : Body) := div_pos (ha i) (hp i)
  obtain ⟨h0, hMach, hMass⟩ := electrostatic_mass_representation connected hm hr geometry hg
  refine ⟨h0, hMach, hMass, (electrostatic_mass_agreement hm hr).trans ?_⟩
  exact ⟨fun h i j => (div_eq_div_iff (hp i).ne' (hp j).ne').mpr (h i j),
    fun h i j => (div_eq_div_iff (hp i).ne' (hp j).ne').mp (h i j)⟩

/-- G(iii). Two constant ratios are exactly two positive scale choices for
the three masses. -/
theorem gravity_mass_proportionality [Nonempty Body] {mass active passive : Body → ℝ}
    (hm : ∀ i, 0 < mass i) (ha : ∀ i, 0 < active i) (hp : ∀ i, 0 < passive i) :
    ratioConstant passive mass ∧ ratioConstant active passive ↔
      ∃ p a : ℝ, 0 < p ∧ 0 < a ∧ ∀ i, passive i = p * mass i ∧ active i = a * passive i := by
  let root : Body := Classical.choice ‹Nonempty Body›
  constructor
  · rintro ⟨hEP, hMG⟩
    refine ⟨passive root / mass root, active root / passive root,
      div_pos (hp root) (hm root), div_pos (ha root) (hp root), fun i => ?_⟩
    exact ⟨(div_eq_iff (hm i).ne').mp (hEP i root), (div_eq_iff (hp i).ne').mp (hMG i root)⟩
  · rintro ⟨p, a, _, _, h⟩
    exact ⟨fun i j => ((div_eq_iff (hm i).ne').mpr (h i).1).trans
        ((div_eq_iff (hm j).ne').mpr (h j).1).symm,
      fun i j => ((div_eq_iff (hp i).ne').mpr (h i).2).trans
        ((div_eq_iff (hp j).ne').mpr (h j).2).symm⟩

/-- The Mach mass agrees with active gravitational mass up to one unit when
the passive-to-inertial mass ratio is fixed. -/
theorem gravity_EP_mach_mass {mass active passive : Body → ℝ} {p : ℝ}
    (hm : ∀ i, 0 < mass i) (hp : 0 < p) (hEP : ∀ i, passive i = p * mass i) (i : Body) :
    staticMass mass active passive i = active i / p := by
  rw [staticMass, hEP]
  field_simp [(hm i).ne', hp.ne']

theorem gravity_EP_MG_independent :
    (∃ mass passive active : Bool → ℝ,
      (∀ i, 0 < mass i ∧ 0 < passive i ∧ 0 < active i) ∧
      ratioConstant passive mass ∧ ¬ratioConstant active passive) ∧
    (∃ mass passive active : Bool → ℝ,
      (∀ i, 0 < mass i ∧ 0 < passive i ∧ 0 < active i) ∧
      ¬ratioConstant passive mass ∧ ratioConstant active passive) := by
  let q : Bool → ℝ := fun i => if i then 2 else 1
  have hq (i : Bool) : 0 < q i := by cases i <;> norm_num [q]
  have hbad : ¬ratioConstant q (fun _ => 1) := by
    intro h
    have h' := h false true
    norm_num [q] at h'
  refine ⟨⟨fun _ => 1, fun _ => 1, q, fun i => ⟨zero_lt_one, zero_lt_one, hq i⟩, ?_, hbad⟩,
    ⟨fun _ => 1, q, q, fun i => ⟨zero_lt_one, hq i, hq i⟩, hbad, ?_⟩⟩
  · intro i j
    rfl
  · intro i j
    rw [div_self (hq i).ne', div_self (hq j).ne']

end CompositeAndGravity

section Independence

abbrev ThreeBodySample (i j : Fin 3) := PLift (i ≠ j)

def inconsistentLeft (i j : Fin 3) (_ : ThreeBodySample i j) : ℝ :=
  ![![0, -1, -(1 / 2)], ![1, 0, -1], ![1, 1, 0]] i j

def inconsistentRight (i j : Fin 3) (s : ThreeBodySample i j) : ℝ :=
  inconsistentLeft j i ⟨s.down.symm⟩

def inconsistentFactor : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 1 / 2], ![1, 1, 1], ![2, 1, 1]]

/-- The M3 row of Proposition I: the two-body data satisfy M0–M2 and give
reciprocal factors, yet the 0–1–2–0 cycle has weight two. -/
theorem M3_independent_of_M0_M1_M2 :
    Connected ThreeBodySample ∧ Nondegenerate inconsistentLeft inconsistentRight ∧
    (∀ i j, 0 < inconsistentFactor i j) ∧
    (∀ i j (s : ThreeBodySample i j),
      inconsistentLeft i j s = -(inconsistentFactor i j • inconsistentRight i j s)) ∧
    ¬Mach inconsistentLeft inconsistentRight := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      exact ⟨.nil i⟩
    · exact ⟨.step (.nil i) ⟨⟨hij⟩⟩⟩
  · intro i j s
    fin_cases i <;> fin_cases j <;>
      first | exact (s.down rfl).elim | norm_num [inconsistentLeft, inconsistentRight]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [inconsistentFactor]
  · intro i j s
    fin_cases i <;> fin_cases j <;>
      norm_num [inconsistentLeft, inconsistentRight, inconsistentFactor, smul_eq_mul]
  · rintro ⟨w, _, hw, hcycle⟩
    have h01 := hw 0 1 ⟨by decide⟩
    have h12 := hw 1 2 ⟨by decide⟩
    have h20 := hw 2 0 ⟨by decide⟩
    have h :=
      hcycle 0 (.step (.step (.step (.nil 0) ⟨⟨show (0 : Fin 3) ≠ 1 by decide⟩⟩)
        ⟨⟨show (1 : Fin 3) ≠ 2 by decide⟩⟩) ⟨⟨show (2 : Fin 3) ≠ 0 by decide⟩⟩)
    norm_num [inconsistentLeft, inconsistentRight, smul_eq_mul] at h01 h12 h20
    have h01' : w 0 1 = 1 := by linarith
    have h12' : w 1 2 = 1 := by linarith
    have h20' : w 2 0 = 2 := by linarith
    norm_num [Walk.weight, h01', h12', h20'] at h

/-- Two positive active-to-passive ratios can disagree, so the electrostatic
sign requirements alone do not imply E5. -/
theorem positive_ratios_do_not_imply_E5 :
    ∃ active passive : Bool → ℝ, (∀ i, 0 < active i / passive i) ∧ ¬E5 active passive := by
  refine ⟨fun i => if i then 2 else 1, fun _ => 1, ?_, ?_⟩
  · intro i
    cases i <;> norm_num
  · intro h
    have h' := h false true
    norm_num at h'

end Independence

#print axioms theoremA
#print axioms mass_unique_up_to_scale
#print axioms mixed_mach_iff_same_mass_scale
#print axioms original_A_counterexample
#print axioms theoremB
#print axioms theoremB_from_mach
#print axioms affine_worldline_betweenness
#print axioms electrostatic_mass_representation
#print axioms electrostatic_opposite_iff
#print axioms electrostatic_mass_agreement
#print axioms electrostatic_mixed_cycles_iff_E5
#print axioms electrostatic_common_sign
#print axioms original_P_counterexample
#print axioms M3_independent_of_M0_M1_M2
#print axioms positive_ratios_do_not_imply_E5
#print axioms composite_mass
#print axioms equivalence_principle_iff
#print axioms gravitational_mach_mass
#print axioms gravity_mass_proportionality
#print axioms gravity_EP_MG_independent
#print axioms gravity_EP_mach_mass

end

end Physics.Mechanics
