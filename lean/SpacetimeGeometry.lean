module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Represented Galilean and Minkowski geometry

These results work after affine coordinatization. In particular the
light-cone calculations distinguish determination by the entire cone from
knowledge of a single affine section.
-/

namespace Physics.SpacetimeGeometry

noncomputable section

section Galilean

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

abbrev Event (Space : Type*) := ℝ × Space

def simultaneous (p q : Event Space) : Prop := p.1 = q.1

def samePlace (p q : Event Space) : Prop := p.2 = q.2

def spatialCongruence (p q r s : Event Space) : Prop :=
  simultaneous p q ∧ simultaneous r s ∧ ‖q.2 - p.2‖ = ‖s.2 - r.2‖

def between (p q r : Event Space) : Prop :=
  ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ q = (1 - θ) • p + θ • r

def galilean (a b c : ℝ) (rotation : Space →ₗ[ℝ] Space)
    (boost translation : Space) (p : Event Space) : Event Space :=
  (a * p.1 + b, c • rotation p.2 + p.1 • boost + translation)

/-- T1 after choosing the direction of the common affine hyperplanes. -/
theorem time_fibers {Point Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (p : Point → Space) (plane : Submodule ℝ Space)
    (time : Space →ₗ[ℝ] ℝ) (hk : LinearMap.ker time = plane)
    (simul : Point → Point → Prop) (fiber : ∀ x y, simul x y ↔ p y - p x ∈ plane) :
    ∀ x y, simul x y ↔ time (p x) = time (p y) := by
  intro x y
  rw [fiber, ← hk, LinearMap.mem_ker, map_sub, sub_eq_zero, eq_comm]

/-- T2, using the translated end point of the affine parallelogram. -/
theorem time_interval_via_simultaneity {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : V →ₗ[ℝ] ℝ) (x y z w : V) :
    τ y - τ x = τ w - τ z ↔ τ (z + (y - x)) = τ w := by
  rw [map_add, map_sub]
  constructor <;> intro h <;> linarith

/-- Once the affine chart and simultaneity functional have been obtained,
the choice of one unit time vector gives the split in Theorem T. -/
def timeSpaceCoordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : V →ₗ[ℝ] ℝ) (e : V) (he : τ e = 1) :
    V ≃ ℝ × LinearMap.ker τ where
  toFun x := (τ x, ⟨x - τ x • e, by simp [LinearMap.mem_ker, he]⟩)
  invFun p := p.1 • e + p.2.1
  left_inv x := by
    change τ x • e + (x - τ x • e) = x
    rw [add_comm, sub_add_cancel]
  right_inv p := by
    have hτ : τ p.2.1 = 0 := p.2.2
    have htime : τ (p.1 • e + p.2.1) = p.1 := by simp [he, hτ]
    apply Prod.ext htime
    apply Subtype.ext
    change p.1 • e + p.2.1 - τ (p.1 • e + p.2.1) • e = p.2.1
    rw [htime]
    abel

theorem timeSpaceCoordinates_first {V : Type*} [AddCommGroup V] [Module ℝ V]
    (τ : V →ₗ[ℝ] ℝ) (e : V) (he : τ e = 1) (x : V) :
    (timeSpaceCoordinates τ e he x).1 = τ x := rfl

/-- If the equivalence of spatial lengths is transported along equal
displacements (G4), the result on a reference slice is valid on every slice. -/
theorem spatial_congruence_transport {Segment Displacement : Type*}
    (relation : Segment → Segment → Prop) (hEq : Equivalence relation)
    (d : Segment → Displacement) (referenceSegment : Displacement → Segment)
    (section_displacement : ∀ v, d (referenceSegment v) = v)
    (transport : ∀ p q, d p = d q → relation p q)
    (length : Displacement → ℝ)
    (reference : ∀ v w, relation (referenceSegment v) (referenceSegment w) ↔ length v = length w) :
    ∀ p q, relation p q ↔ length (d p) = length (d q) := by
  intro p q
  have hp := transport p (referenceSegment (d p)) (section_displacement (d p)).symm
  have hq := transport q (referenceSegment (d q)) (section_displacement (d q)).symm
  constructor
  · intro h
    exact (reference _ _).mp (hEq.trans (hEq.symm hp) (hEq.trans h hq))
  · intro h
    exact hEq.trans hp (hEq.trans ((reference _ _).mpr h) (hEq.symm hq))

theorem galilean_simultaneous {a b c : ℝ} (ha : a ≠ 0)
    (R : Space →ₗ[ℝ] Space) (v d : Space) (p q : Event Space) :
    simultaneous (galilean a b c R v d p) (galilean a b c R v d q) ↔ simultaneous p q := by
  simp only [simultaneous, galilean, add_left_inj]
  exact mul_right_inj' ha

theorem galilean_spatial_congruence {a b c : ℝ} (ha : a ≠ 0) (hc : 0 < c)
    (R : Space →ₗ[ℝ] Space) (hR : ∀ x, ‖R x‖ = ‖x‖) (v d : Space)
    (p q r s : Event Space) :
    spatialCongruence (galilean a b c R v d p) (galilean a b c R v d q)
      (galilean a b c R v d r) (galilean a b c R v d s) ↔ spatialCongruence p q r s := by
  have hlength (x y : Event Space) (h : simultaneous x y) :
      ‖(galilean a b c R v d y).2 - (galilean a b c R v d x).2‖ = c * ‖y.2 - x.2‖ := by
    have htime : x.1 = y.1 := h
    change ‖c • R y.2 + y.1 • v + d - (c • R x.2 + x.1 • v + d)‖ = _
    rw [htime, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub,
      norm_smul, hR, Real.norm_eq_abs, abs_of_pos hc]
  unfold spatialCongruence
  rw [galilean_simultaneous ha, galilean_simultaneous ha]
  constructor
  · rintro ⟨hpq, hrs, h⟩
    rw [hlength p q hpq, hlength r s hrs] at h
    exact ⟨hpq, hrs, mul_left_cancel₀ hc.ne' h⟩
  · rintro ⟨hpq, hrs, h⟩
    exact ⟨hpq, hrs, by rw [hlength p q hpq, hlength r s hrs, h]⟩

private theorem galilean_affine (a b c : ℝ) (R : Space →ₗ[ℝ] Space) (v d : Space)
    (p r : Event Space) (θ : ℝ) :
    galilean a b c R v d ((1 - θ) • p + θ • r) =
      (1 - θ) • galilean a b c R v d p + θ • galilean a b c R v d r := by
  apply Prod.ext
  · change a * ((1 - θ) * p.1 + θ * r.1) + b =
      (1 - θ) * (a * p.1 + b) + θ * (a * r.1 + b)
    ring
  · change c • R ((1 - θ) • p.2 + θ • r.2) + ((1 - θ) * p.1 + θ * r.1) • v + d =
      (1 - θ) • (c • R p.2 + p.1 • v + d) + θ • (c • R r.2 + r.1 • v + d)
    rw [map_add, map_smul, map_smul]
    module

theorem galilean_between (a b c : ℝ) (R : Space →ₗ[ℝ] Space) (v d : Space)
    (hinj : Function.Injective (galilean a b c R v d)) (p q r : Event Space) :
    between (galilean a b c R v d p) (galilean a b c R v d q)
      (galilean a b c R v d r) ↔ between p q r := by
  constructor
  · rintro ⟨θ, h0, h1, h⟩
    exact ⟨θ, h0, h1, hinj (h.trans (galilean_affine a b c R v d p r θ).symm)⟩
  · rintro ⟨θ, h0, h1, rfl⟩
    exact ⟨θ, h0, h1, galilean_affine a b c R v d p r θ⟩

theorem galilean_injective {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (R : Space →ₗ[ℝ] Space) (hR : Function.Injective R) (v d : Space) :
    Function.Injective (galilean a b c R v d) := by
  intro p q hpq
  have ht : p.1 = q.1 := (galilean_simultaneous ha R v d p q).mp (congrArg Prod.fst hpq)
  apply Prod.ext ht
  have hs := congrArg Prod.snd hpq
  change c • R p.2 + p.1 • v + d = c • R q.2 + q.1 • v + d at hs
  rw [ht, add_left_inj, add_left_inj] at hs
  exact hR (smul_right_injective Space hc hs)

/-- T′. A boost preserves the three represented primitives but can change
the truth of "same place" for the same pair of events. -/
theorem boost_changes_same_place {v : Space} (hv : v ≠ 0) :
    let f := galilean 1 0 1 (LinearMap.id : Space →ₗ[ℝ] Space) v 0
    let p : Event Space := (0, 0)
    let q : Event Space := (1, 0)
    (∀ x y z, between (f x) (f y) (f z) ↔ between x y z) ∧
    (∀ x y, simultaneous (f x) (f y) ↔ simultaneous x y) ∧
    (∀ x y z w, spatialCongruence (f x) (f y) (f z) (f w) ↔ spatialCongruence x y z w) ∧
    (samePlace p q ∧ ¬samePlace (f p) (f q)) := by
  dsimp
  refine ⟨galilean_between _ _ _ _ _ _ (galilean_injective (by norm_num) (by norm_num) _
      (fun _ _ h => h) _ _),
    galilean_simultaneous (by norm_num) _ _ _,
    galilean_spatial_congruence (by norm_num) (by norm_num) _ (fun _ => rfl) _ _, rfl, ?_⟩
  simpa only [samePlace, galilean, LinearMap.id_apply, smul_zero, zero_smul, one_smul, zero_add,
    add_zero] using hv.symm

/-- First-order formulas in the relational vocabulary of T. Other Boolean
connectives and universal quantification are definable from these constructors. -/
inductive Formula : ℕ → Type
  | equality {n} (x y : Fin n) : Formula n
  | between {n} (x y z : Fin n) : Formula n
  | simultaneity {n} (x y : Fin n) : Formula n
  | congruence {n} (x y z w : Fin n) : Formula n
  | negation {n} (p : Formula n) : Formula n
  | conjunction {n} (p q : Formula n) : Formula n
  | existential {n} (p : Formula (n + 1)) : Formula n

def Formula.holds {n : ℕ} (p : Formula n) (assignment : Fin n → Event Space) : Prop :=
  match p with
  | .equality x y => assignment x = assignment y
  | .between x y z => Physics.SpacetimeGeometry.between (assignment x) (assignment y) (assignment z)
  | .simultaneity x y => simultaneous (assignment x) (assignment y)
  | .congruence x y z w => spatialCongruence (assignment x) (assignment y) (assignment z) (assignment w)
  | .negation p => ¬p.holds assignment
  | .conjunction p q => p.holds assignment ∧ q.holds assignment
  | .existential p => ∃ x : Event Space, p.holds (Fin.cons x assignment)

private theorem formula_preserved (f : Event Space ≃ Event Space)
    (hbet : ∀ x y z, between (f x) (f y) (f z) ↔ between x y z)
    (hsim : ∀ x y, simultaneous (f x) (f y) ↔ simultaneous x y)
    (hcong : ∀ x y z w, spatialCongruence (f x) (f y) (f z) (f w) ↔ spatialCongruence x y z w)
    {n : ℕ} (p : Formula n) (a : Fin n → Event Space) :
    p.holds (f ∘ a) ↔ p.holds a := by
  induction p with
  | equality x y => exact f.injective.eq_iff
  | between x y z => exact hbet (a x) (a y) (a z)
  | simultaneity x y => exact hsim (a x) (a y)
  | congruence x y z w => exact hcong (a x) (a y) (a z) (a w)
  | negation p ih => exact not_congr (ih a)
  | conjunction p q ihp ihq => exact and_congr (ihp a) (ihq a)
  | existential p ih =>
    have hcons (x : Event Space) : Fin.cons (f x) (f ∘ a) = f ∘ Fin.cons x a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    change (∃ x, p.holds (Fin.cons x (f ∘ a))) ↔ ∃ x, p.holds (Fin.cons x a)
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := f.surjective x
      exact ⟨y, (ih _).mp (hcons y ▸ hx)⟩
    · rintro ⟨y, hy⟩
      exact ⟨f y, (hcons y).symm ▸ (ih _).mpr hy⟩

/-- The first-order, parameter-free nondefinability conclusion in T′. -/
theorem same_place_not_definable {v : Space} (hv : v ≠ 0) :
    ¬∃ p : Formula 2, ∀ x y : Event Space, p.holds ![x, y] ↔ samePlace x y := by
  rintro ⟨p, hp⟩
  let f : Event Space ≃ Event Space :=
    { toFun := fun x => (x.1, x.2 + x.1 • v)
      invFun := fun x => (x.1, x.2 - x.1 • v)
      left_inv := fun x => Prod.ext rfl (add_sub_cancel_right x.2 (x.1 • v))
      right_inv := fun x => Prod.ext rfl (sub_add_cancel x.2 (x.1 • v)) }
  have hf : ⇑f = galilean 1 0 1 LinearMap.id v 0 := by
    funext x
    simp [f, galilean]
  have hboost := boost_changes_same_place hv
  rw [← hf] at hboost
  let x : Event Space := (0, 0)
  let y : Event Space := (1, 0)
  have h := formula_preserved f hboost.1 hboost.2.1 hboost.2.2.1 p ![x, y]
  have ha : f ∘ (![x, y] : Fin 2 → Event Space) = ![f x, f y] := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [ha, hp, hp] at h
  exact hboost.2.2.2.2 (h.mpr hboost.2.2.2.1)

/-- A linear change preserving spatial congruence has one norm scale. -/
theorem spatial_similarity_scale [Nontrivial Space] (A : Space →ₗ[ℝ] Space)
    (injective : Function.Injective A)
    (congruence : ∀ x y, ‖x‖ = ‖y‖ → ‖A x‖ = ‖A y‖) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖A x‖ = c * ‖x‖ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : Space)
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hAu : A u ≠ 0 := by
    intro hz
    have hu0 := injective (hz.trans A.map_zero.symm)
    simp [hu0] at hu
  refine ⟨‖A u‖, norm_pos_iff.mpr hAu, fun x => ?_⟩
  have hlen : ‖‖x‖ • u‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), hu, mul_one]
  rw [congruence x _ hlen.symm, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), mul_comm]

private theorem linear_galilean_block (A : Event Space ≃ₗ[ℝ] Event Space)
    (sim : ∀ p q, simultaneous (A p) (A q) ↔ simultaneous p q) :
    ∃ a : ℝ, ∃ v : Space, ∃ L : Space →ₗ[ℝ] Space,
      a ≠ 0 ∧ Function.Bijective L ∧ ∀ (t : ℝ) (x : Space), A (t, x) = (a * t, L x + t • v) := by
  let a := (A (1, 0)).1
  let v := (A (1, 0)).2
  let L := (LinearMap.snd ℝ ℝ Space).comp (A.toLinearMap.comp (LinearMap.inr ℝ ℝ Space))
  have hspace (x : Space) : A (0, x) = (0, L x) := by
    have h := (sim (0, x) 0).mpr rfl
    rw [map_zero] at h
    exact Prod.ext h rfl
  have ha : a ≠ 0 := by
    intro hz
    have h : simultaneous (A (1, 0)) (A 0) := by
      rw [map_zero]
      exact hz
    exact one_ne_zero ((sim (1, 0) 0).mp h)
  refine ⟨a, v, L, ha, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    have hp := A.injective ((hspace x).trans (by rw [h, hspace y]))
    exact congrArg Prod.snd hp
  · intro y
    obtain ⟨p, hp⟩ := A.surjective (0, y)
    have hsim : simultaneous (A p) (A 0) := by rw [hp, map_zero]; rfl
    have ht : p.1 = 0 := (sim p 0).mp hsim
    have h : p = (0, p.2) := Prod.ext ht rfl
    rw [h, hspace] at hp
    exact ⟨p.2, congrArg Prod.snd hp⟩
  · intro t x
    have h : (t, x) = ((0, x) : Event Space) + t • (1, 0) := by
      apply Prod.ext <;> simp
    calc
      A (t, x) = A (((0, x) : Event Space) + t • (1, 0)) := congrArg A h
      _ = _ := by
        rw [map_add, map_smul, hspace]
        apply Prod.ext
        · change (0 : ℝ) + t * a = a * t
          rw [zero_add, mul_comm]
        · rfl

/-- Affine uniqueness in T once the fundamental theorem of affine geometry
has supplied the affine form of the transition map. -/
theorem theoremT_affine_uniqueness [Nontrivial Space]
    (A : Event Space ≃ₗ[ℝ] Event Space) (offset : Event Space)
    (sim : ∀ p q, simultaneous (A p + offset) (A q + offset) ↔ simultaneous p q)
    (cong : ∀ p q r s, spatialCongruence (A p + offset) (A q + offset)
      (A r + offset) (A s + offset) ↔ spatialCongruence p q r s) :
    ∃ a b c : ℝ, ∃ R : Space →ₗ[ℝ] Space, ∃ v d : Space,
      a ≠ 0 ∧ 0 < c ∧ Function.Bijective R ∧ (∀ x, ‖R x‖ = ‖x‖) ∧
        ∀ p, A p + offset = galilean a b c R v d p := by
  have hsim (p q : Event Space) : simultaneous (A p) (A q) ↔ simultaneous p q := by
    simpa only [simultaneous, Prod.fst_add, add_left_inj] using sim p q
  obtain ⟨a, v, L, ha, hL, block⟩ := linear_galilean_block A hsim
  have hcong (x y : Space) (h : ‖x‖ = ‖y‖) : ‖L x‖ = ‖L y‖ := by
    have h' := ((cong (0, 0) (0, x) (0, 0) (0, y)).mpr
      ⟨rfl, rfl, by simpa only [sub_zero] using h⟩).2.2
    simp only [block, zero_smul, add_zero, Prod.snd_add, map_zero, zero_add,
      add_sub_cancel_right] at h'
    exact h'
  obtain ⟨c, hc, hnorm⟩ := spatial_similarity_scale L hL.1 hcong
  let R : Space →ₗ[ℝ] Space := c⁻¹ • L
  have hR (x : Space) : c • R x = L x := by
    simp only [R, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  refine ⟨a, offset.1, c, R, v, offset.2, ha, hc, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y h
    exact hL.1 (by rw [← hR x, h, hR y])
  · intro y
    obtain ⟨x, hx⟩ := hL.2 (c • y)
    exact ⟨x, smul_right_injective Space hc.ne' ((hR x).trans hx)⟩
  · intro x
    rw [show R x = c⁻¹ • L x from rfl, norm_smul, hnorm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · rintro ⟨t, x⟩
    rw [block]
    exact Prod.ext rfl (by simp only [galilean, Prod.snd_add, hR])

end Galilean

section Minkowski

variable {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]

def standardSquare (t : ℝ) (x : Space) : ℝ := -t ^ 2 + ‖x‖ ^ 2

def quadratic (a : ℝ) (b : Space →ₗ[ℝ] ℝ) (B : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ)
    (t : ℝ) (x : Space) : ℝ := a * t ^ 2 + 2 * t * b x + B x x

/-- M2. Vanishing on the standard light cone determines every quadratic
coefficient, including the mixed time-space terms. -/
theorem quadratic_determined_by_lightcone (a : ℝ) (b : Space →ₗ[ℝ] ℝ)
    (B : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ)
    (vanishes : ∀ t x, standardSquare t x = 0 → quadratic a b B t x = 0) :
    ∀ t x, quadratic a b B t x = (-a) * standardSquare t x := by
  have unit (e : Space) (he : ‖e‖ = 1) : b e = 0 ∧ B e e = -a := by
    have hplus := vanishes 1 e (by norm_num [standardSquare, he])
    have hminus := vanishes (-1) e (by norm_num [standardSquare, he])
    norm_num [quadratic] at hplus hminus
    exact ⟨by linarith, by linarith⟩
  intro t x
  by_cases hx : x = 0
  · subst x
    simp [quadratic, standardSquare]
  · let s := ‖x‖
    have hs : 0 < s := norm_pos_iff.mpr hx
    let e := s⁻¹ • x
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      exact inv_mul_cancel₀ hs.ne'
    have heq : s • e = x := by simp [e, smul_smul, mul_inv_cancel₀ hs.ne']
    have hb : b x = 0 := by rw [← heq, map_smul, (unit e he).1, smul_zero]
    have hB : B x x = -a * s ^ 2 := by
      conv_lhs => rw [← heq]
      simp only [map_smul, LinearMap.smul_apply, (unit e he).2, smul_eq_mul]
      ring
    rw [quadratic, hb, hB]
    change a * t ^ 2 + 2 * t * 0 + -a * s ^ 2 = -a * (-t ^ 2 + s ^ 2)
    ring

/-- The standard null cone plus extra directions parallel to the chosen
section. Its section at t=1 is still exactly the unit sphere. -/
def enlargedLightCone (t : ℝ) (x : Space) : Prop :=
  (t ≠ 0 ∨ x ≠ 0) ∧ (standardSquare t x = 0 ∨ t = 0)

omit [NormedSpace ℝ Space] in
theorem enlarged_cone_same_unit_section (x : Space) :
    enlargedLightCone 1 x ↔ ‖x‖ = 1 := by
  simp only [enlargedLightCone, one_ne_zero, standardSquare, one_pow, or_false]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    norm_num [h]

theorem enlarged_cone_is_scale_invariant {r : ℝ} (hr : r ≠ 0) (t : ℝ) (x : Space) :
    enlargedLightCone (r * t) (r • x) ↔ enlargedLightCone t x := by
  have hq : standardSquare (r * t) (r • x) = r ^ 2 * standardSquare t x := by
    simp only [standardSquare, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have ht : r * t ≠ 0 ↔ t ≠ 0 := by simp [mul_eq_zero, hr]
  have hx : r • x ≠ 0 ↔ x ≠ 0 := by simp [hr]
  simp only [enlargedLightCone, ht, hx, hq, mul_eq_zero, pow_ne_zero _ hr, hr, false_or]

/-- R′ needs every light ray to meet the slice, or an equivalent premise.
With extra rays parallel to it, the same spherical section does not
determine a nonzero quadratic cone. -/
theorem enlarged_cone_not_quadratic [Nontrivial Space] (a : ℝ) (b : Space →ₗ[ℝ] ℝ)
    (B : Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ)
    (vanishes : ∀ t x, enlargedLightCone t x → quadratic a b B t x = 0) :
    ∀ t x, quadratic a b B t x = 0 := by
  have hstd (t : ℝ) (x : Space) (hq : standardSquare t x = 0) :
      quadratic a b B t x = 0 := by
    by_cases ht : t = 0
    · by_cases hx : x = 0
      · simp [ht, hx, quadratic]
      · exact vanishes t x ⟨Or.inr hx, Or.inl hq⟩
    · exact vanishes t x ⟨Or.inl ht, Or.inl hq⟩
  have h := quadratic_determined_by_lightcone a b B hstd
  obtain ⟨x, hx⟩ := exists_ne (0 : Space)
  have h0 := vanishes 0 x ⟨Or.inr hx, Or.inr rfl⟩
  rw [h, standardSquare] at h0
  have ha : a = 0 := by
    norm_num at h0
    exact h0.resolve_right hx
  intro t y
  rw [h t y, ha, neg_zero, zero_mul]

/-- With the missing ray-coverage premise supplied, the normalized
spherical section really does determine the null cone. -/
theorem cone_from_unit_section (C : ℝ → Space → Prop)
    (scale : ∀ r : ℝ, r ≠ 0 → ∀ t x, C (r * t) (r • x) ↔ C t x)
    (meetsSection : ∀ t x, C t x → t ≠ 0)
    (section_eq : ∀ x, C 1 x ↔ ‖x‖ = 1) :
    ∀ t x, C t x ↔ t ≠ 0 ∧ standardSquare t x = 0 := by
  intro t x
  by_cases ht : t = 0
  · exact ⟨fun h => ((meetsSection t x h) ht).elim, fun h => (h.1 ht).elim⟩
  · have hr : t⁻¹ ≠ 0 := inv_ne_zero ht
    have hn : ‖t⁻¹ • x‖ = |t|⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
    have habs : 0 < |t| := abs_pos.mpr ht
    have hnormalized : C 1 (t⁻¹ • x) ↔ C t x := by
      simpa only [inv_mul_cancel₀ ht] using scale t⁻¹ hr t x
    rw [← hnormalized, section_eq, hn]
    constructor
    · intro h
      have hx : ‖x‖ = |t| := by
        apply (inv_mul_eq_iff_eq_mul₀ habs.ne').mp at h
        simpa only [mul_one] using h
      exact ⟨ht, by rw [standardSquare, hx, sq_abs]; ring⟩
    · rintro ⟨_, h⟩
      have hx : ‖x‖ = |t| := by
        rw [standardSquare, ← sq_abs t] at h
        nlinarith [norm_nonneg x, abs_nonneg t]
      rw [hx, inv_mul_cancel₀ habs.ne']

end Minkowski

#print axioms time_fibers
#print axioms time_interval_via_simultaneity
#print axioms timeSpaceCoordinates
#print axioms spatial_congruence_transport
#print axioms galilean_spatial_congruence
#print axioms boost_changes_same_place
#print axioms same_place_not_definable
#print axioms spatial_similarity_scale
#print axioms theoremT_affine_uniqueness
#print axioms quadratic_determined_by_lightcone
#print axioms enlarged_cone_same_unit_section
#print axioms enlarged_cone_is_scale_invariant
#print axioms enlarged_cone_not_quadratic
#print axioms cone_from_unit_section

end

end Physics.SpacetimeGeometry
