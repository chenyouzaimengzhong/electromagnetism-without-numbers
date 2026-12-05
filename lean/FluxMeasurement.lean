module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-! # R1: representation of a comparative surface flux

The relation `join a b c` means that the disjoint concatenation of `a` and
`b` is defined and equals `c`. All comparisons use a total preorder, so
equality of flux need not imply equality of surfaces.

`Geometry` encodes S0. `Laws` encodes F1 through F5 and the equal-division
scheme F5*. `Pieces g unit n x r` records the decomposition used in F4:
`x` consists of `n` pieces tied to `unit` and a residual surface `r`.
The nonnegative measurement is the supremum of the lower counts divided
by their denominators. Common refinement provides the error bound from R1.
-/

namespace Physics.FluxMeasurement

noncomputable section

universe u
variable {Surface : Type u} [Preorder Surface]

def Tied (a b : Surface) : Prop := a ≤ b ∧ b ≤ a

structure Geometry (Surface : Type u) where
  empty : Surface
  reverse : Surface → Surface
  join : Surface → Surface → Surface → Prop
  join_empty : ∀ a, join a empty a
  join_comm : ∀ {a b c}, join a b c → join b a c
  join_assoc : ∀ {a b x c z}, join a b x → join x c z → ∃ y, join b c y ∧ join a y z
  join_unique : ∀ {a b c d}, join a b c → join a b d → c = d
  reverse_empty : reverse empty = empty
  reverse_twice : ∀ a, reverse (reverse a) = a
  reverse_join : ∀ {a b c}, join a b c → join (reverse a) (reverse b) (reverse c)

inductive Pieces (g : Geometry Surface) (unit : Surface) : ℕ → Surface → Surface → Prop
  | zero (r) : Pieces g unit 0 r r
  | succ {n piece tail r result} : Tied piece unit → g.join piece tail result →
      Pieces g unit n tail r → Pieces g unit (n + 1) result r

structure Laws (g : Geometry Surface) : Prop where
  total : ∀ a b : Surface, a ≤ b ∨ b ≤ a
  mono : ∀ {a b c a' b' c'}, g.join a b c → g.join a' b' c' → a ≤ a' → b ≤ b' → c ≤ c'
  strict : ∀ {a b c a' b' c'}, g.join a b c → g.join a' b' c' → a < a' → b ≤ b' → c < c'
  reverse_order : ∀ a b, a ≤ b ↔ g.reverse b ≤ g.reverse a
  cancel_reverse : ∀ {a b c}, g.join a b c → (Tied c g.empty ↔ Tied a (g.reverse b))
  bounded : ∀ x unit, g.empty < unit → ∃ n, ∀ r, g.empty ≤ r → ¬ Pieces g unit n x r
  cut : ∀ {x target}, g.empty ≤ target → target ≤ x →
    ∃ part r, g.join part r x ∧ Tied part target
  divide : ∀ n, 2 ≤ n → ∀ x, g.empty ≤ x → ∃ unit, Pieces g unit n x g.empty

variable {g : Geometry Surface} (h : Laws g)

private theorem tied_refl (a : Surface) : Tied a a := ⟨le_rfl, le_rfl⟩

private theorem tied_trans {a b c : Surface} (ab : Tied a b) (bc : Tied b c) : Tied a c :=
  ⟨ab.1.trans bc.1, bc.2.trans ab.2⟩

private theorem tied_symm {a b : Surface} (ab : Tied a b) : Tied b a := ⟨ab.2, ab.1⟩

include h in
private theorem lt_of_not_ge {a b : Surface} (hn : ¬ b ≤ a) : a < b :=
  lt_of_le_not_ge ((h.total a b).resolve_right hn) hn

include h in
private theorem strict_right {a b c a' b' c'} (left : g.join a b c) (right : g.join a' b' c')
    (ha : a ≤ a') (hb : b < b') : c < c' :=
  h.strict (g.join_comm left) (g.join_comm right) hb ha

include h in
private theorem cut_remainder {x target part r : Surface} (x_ge : target ≤ x)
    (split : g.join part r x) (same : Tied part target) : g.empty ≤ r := by
  by_contra hn
  have hx := strict_right h split (g.join_empty part) le_rfl (lt_of_not_ge h hn)
  exact (not_lt_of_ge (same.1.trans x_ge)) hx

omit [Preorder Surface] in
private theorem reassociate_left {a b c y z : Surface} (bc : g.join b c y) (az : g.join a y z) :
    ∃ x, g.join a b x ∧ g.join x c z := by
  obtain ⟨x, ba, cx⟩ := g.join_assoc (g.join_comm bc) (g.join_comm az)
  exact ⟨x, g.join_comm ba, g.join_comm cx⟩

private theorem pieces_merge {unit x y z r s : Surface} {m n : ℕ}
    (xs : Pieces g unit m x r) (ys : Pieces g unit n y s) (xy : g.join x y z) :
    ∃ t, g.join r s t ∧ Pieces g unit (m + n) z t := by
  induction xs generalizing z with
  | zero r =>
      induction ys generalizing z with
      | zero s => exact ⟨z, xy, by simpa using Pieces.zero (g := g) (unit := unit) z⟩
      | succ same join rest ih =>
        obtain ⟨w, tail_r, piece_w⟩ := g.join_assoc join (g.join_comm xy)
        obtain ⟨t, rs, ws⟩ := ih (g.join_comm tail_r)
        exact ⟨t, rs, by simpa using Pieces.succ same piece_w ws⟩
  | succ same join rest ih =>
    obtain ⟨w, tail_y, piece_w⟩ := g.join_assoc join xy
    obtain ⟨t, rs, ws⟩ := ih tail_y
    exact ⟨t, rs, by simpa [Nat.succ_add] using Pieces.succ same piece_w ws⟩

private theorem pieces_chain {unit x y r : Surface} {m n : ℕ}
    (xs : Pieces g unit m x y) (ys : Pieces g unit n y r) : Pieces g unit (m + n) x r := by
  induction xs with
  | zero => simpa using ys
  | succ same join rest ih => simpa [Nat.succ_add] using Pieces.succ same join (ih ys)

include h in
private theorem pieces_le {unit v x y r s : Surface} {n : ℕ}
    (xs : Pieces g unit n x r) (ys : Pieces g v n y s) (uv : unit ≤ v) (rs : r ≤ s) : x ≤ y := by
  induction xs generalizing y with
  | zero => cases ys; exact rs
  | succ same join rest ih =>
    cases ys with
    | succ same' join' rest' => exact h.mono join join' (same.1.trans (uv.trans same'.2)) (ih rest' rs)

include h in
private theorem pieces_lt {unit v x y r s : Surface} {n : ℕ}
    (xs : Pieces g unit n x r) (ys : Pieces g v n y s) (uv : unit ≤ v) (rs : r < s) : x < y := by
  induction xs generalizing y with
  | zero => cases ys; exact rs
  | succ same join rest ih =>
    cases ys with
    | succ same' join' rest' =>
      exact strict_right h join join' (same.1.trans (uv.trans same'.2)) (ih rest' rs)

include h in
private theorem pieces_unit_le {unit v x y r s : Surface} {n : ℕ}
    (xs : Pieces g unit (n + 1) x r) (ys : Pieces g v (n + 1) y s)
    (xy : x ≤ y) (sr : s ≤ r) : unit ≤ v := by
  by_contra hn
  have vu := lt_of_not_ge h hn
  cases xs with
  | succ same join rest =>
    cases ys with
    | succ same' join' rest' =>
      exact (not_lt_of_ge xy) (h.strict join' join
        (lt_of_le_of_lt (same'.1) (lt_of_lt_of_le vu same.2)) (pieces_le h rest' rest vu.le sr))

include h in
private theorem pieces_nonneg {unit x r : Surface} {n : ℕ}
    (xs : Pieces g unit n x r) (unit_nonneg : g.empty ≤ unit) (r_nonneg : g.empty ≤ r) :
    g.empty ≤ x := by
  induction xs with
  | zero => exact r_nonneg
  | succ same join rest ih =>
    exact h.mono (g.join_empty g.empty) join (unit_nonneg.trans same.2) (ih r_nonneg)

include h in
private theorem pieces_unit_le_result {unit x r : Surface} {n : ℕ}
    (xs : Pieces g unit (n+1) x r) (unit_nonneg : g.empty ≤ unit) (r_nonneg : g.empty ≤ r) :
    unit ≤ x := by
  cases xs with
  | succ same join rest => exact same.2.trans (h.mono (g.join_empty _) join le_rfl
      (pieces_nonneg h rest unit_nonneg r_nonneg))

include h in
private theorem relatively_fine {unit x : Surface} (hu : g.empty < unit) (hx : g.empty ≤ x) :
    ∃ n r, Pieces g unit n x r ∧ g.empty ≤ r ∧ r < unit := by
  obtain ⟨bound, hbound⟩ := h.bounded x unit hu
  induction bound generalizing x with
  | zero => exact False.elim (hbound x hx (Pieces.zero x))
  | succ n ih =>
    by_cases ux : unit ≤ x
    · obtain ⟨piece, tail, join, same⟩ := h.cut hu.le ux
      obtain ⟨k, r, rest, hr, ru⟩ := ih (cut_remainder h ux join same) (fun r hr p =>
        hbound r hr (Pieces.succ same join p))
      exact ⟨k+1, r, Pieces.succ same join rest, hr, ru⟩
    · exact ⟨0, x, Pieces.zero x, hx, lt_of_not_ge h ux⟩

private theorem pieces_refine {unit v x r : Surface} {m n : ℕ} (xs : Pieces g unit n x r)
    (divide : ∀ a, Tied a unit → Pieces g v m a g.empty) :
    Pieces g v (n * m) x r := by
  induction xs with
  | zero => simpa using Pieces.zero (g := g) (unit := v) _
  | succ same join rest ih =>
    obtain ⟨t, er, zs⟩ := pieces_merge (divide _ same) ih join
    have te := g.join_unique er (g.join_comm (g.join_empty _))
    simpa [Nat.succ_mul, Nat.add_comm, te] using zs

private theorem pieces_split {unit x r : Surface} {m n : ℕ}
    (xs : Pieces g unit (m + n) x r) :
    ∃ y, Pieces g unit m x y ∧ Pieces g unit n y r := by
  induction m generalizing x with
  | zero => exact ⟨x, Pieces.zero x, by simpa using xs⟩
  | succ m ih =>
    rw [Nat.succ_add] at xs
    cases xs with
    | succ same join rest =>
      obtain ⟨y, front, back⟩ := ih rest
      exact ⟨y, Pieces.succ same join front, back⟩

include h in
private theorem count_le_of_le {unit x y r s : Surface} {m n : ℕ}
    (hx : Pieces g unit m x r) (hy : Pieces g unit n y s) (hr : g.empty ≤ r)
    (hs : s < unit) (hu : g.empty ≤ unit) (xy : x ≤ y) : m ≤ n := by
  by_contra hn
  have hm : m = n + (m - n) := by omega
  have hp : m - n = (m - n - 1) + 1 := by omega
  obtain ⟨t, front, back⟩ := pieces_split (m := n) (n := m - n) (hm ▸ hx)
  have ut := pieces_unit_le_result h (hp ▸ back) hu hr
  exact (not_lt_of_ge xy) (pieces_lt h hy front le_rfl (hs.trans_le ut))

include h in
private theorem pieces_cut_all {unit v x r : Surface} {n : ℕ}
    (xs : Pieces g unit n x r) (hr : g.empty ≤ r) (hv : g.empty ≤ v) (vu : v ≤ unit) :
    ∃ t, Pieces g v n x t ∧ g.empty ≤ t := by
  induction xs with
  | zero => exact ⟨_, Pieces.zero _, hr⟩
  | succ same join rest ih =>
    have vp := vu.trans same.2
    obtain ⟨part, remainder, cut, same'⟩ := h.cut hv vp
    have hr' := cut_remainder h vp cut same'
    obtain ⟨s, tail, hs⟩ := ih hr
    obtain ⟨t, rs, whole⟩ := pieces_merge (Pieces.succ same' cut (Pieces.zero remainder)) tail join
    exact ⟨t, by simpa [Nat.add_comm] using whole, h.mono (g.join_empty g.empty) rs hr' hs⟩

include h in
private theorem divide_positive (n : ℕ) {x : Surface} (hx : g.empty ≤ x) :
    ∃ v, Pieces g v (n + 1) x g.empty := by
  cases n with
  | zero => exact ⟨x, Pieces.succ (tied_refl x) (g.join_empty x) (Pieces.zero _)⟩
  | succ n => exact h.divide _ (by omega) x hx

private def unitAt (U : Surface) (hU : g.empty < U) (n : ℕ) : Surface :=
  Classical.choose (divide_positive h n hU.le)

private theorem unitAt_spec {U : Surface} (hU : g.empty < U) (n : ℕ) :
    Pieces g (unitAt h U hU n) (n + 1) U g.empty :=
  Classical.choose_spec (divide_positive h n hU.le)

private theorem unitAt_pos {U : Surface} (hU : g.empty < U) (n : ℕ) :
    g.empty < unitAt h U hU n := by
  have empty_pieces : ∀ n : ℕ, Pieces g g.empty n g.empty g.empty := by
    intro n
    induction n with
    | zero => exact Pieces.zero _
    | succ n ih => exact Pieces.succ (tied_refl _) (g.join_empty _) ih
  apply lt_of_not_ge h
  intro hbad
  exact (not_lt_of_ge (pieces_le h (unitAt_spec h hU n) (empty_pieces _) hbad le_rfl)) hU

private abbrev Nonnegative (g : Geometry Surface) := { x : Surface // g.empty ≤ x }

private def count (x : Nonnegative g) {v : Surface} (hv : g.empty < v) : ℕ :=
  Classical.choose (relatively_fine h hv x.2)

private theorem count_spec (x : Nonnegative g) {v : Surface} (hv : g.empty < v) :
    ∃ r, Pieces g v (count h x hv) x.1 r ∧ g.empty ≤ r ∧ r < v :=
  Classical.choose_spec (relatively_fine h hv x.2)

private theorem count_of_cut {x : Nonnegative g} {v r : Surface} {n : ℕ} (hv : g.empty < v)
    (xs : Pieces g v n x.1 r) (hr : g.empty ≤ r) (ru : r < v) : n = count h x hv := by
  obtain ⟨s, ys, hs, sv⟩ := count_spec h x hv
  exact le_antisymm (count_le_of_le h xs ys hr sv hv.le le_rfl)
    (count_le_of_le h ys xs hs ru hv.le le_rfl)

private theorem count_mono {x y : Nonnegative g} {v : Surface} (hv : g.empty < v)
    (xy : x.1 ≤ y.1) : count h x hv ≤ count h y hv := by
  obtain ⟨r, xs, hr, _⟩ := count_spec h x hv
  obtain ⟨s, ys, _, sv⟩ := count_spec h y hv
  exact count_le_of_le h xs ys hr sv hv.le xy

private theorem count_add {x y z : Nonnegative g} {v : Surface} (hv : g.empty < v)
    (xy : g.join x.1 y.1 z.1) :
    count h x hv + count h y hv ≤ count h z hv ∧
      count h z hv ≤ count h x hv + count h y hv + 1 := by
  obtain ⟨r, xs, hr, rv⟩ := count_spec h x hv
  obtain ⟨s, ys, hs, sv⟩ := count_spec h y hv
  obtain ⟨t, rs, zs⟩ := pieces_merge xs ys xy
  let tail : Nonnegative g := ⟨t, h.mono (g.join_empty _) rs hr hs⟩
  obtain ⟨a, rest, ha, av⟩ := count_spec h tail hv
  have total_count := count_of_cut h hv (pieces_chain zs rest) ha av
  suffices tail_count : count h tail hv ≤ 1 by omega
  by_contra too_many
  have count_eq : count h tail hv = 2 + (count h tail hv - 2) := by omega
  obtain ⟨w, front, back⟩ := pieces_split (m := 2) (n := count h tail hv - 2) (count_eq ▸ rest)
  cases front with
  | succ same join rem =>
    cases rem with
    | succ same' join' zero =>
      cases zero
      obtain ⟨pair, pieces, remainder⟩ := reassociate_left join' join
      have pair_le := h.mono (g.join_empty pair) remainder le_rfl (pieces_nonneg h back hv.le ha)
      have tail_lt := h.strict rs pieces (rv.trans_le same.2) (sv.le.trans same'.2)
      exact (not_lt_of_ge pair_le) tail_lt

private theorem unitAt_small {U x : Surface} (hU : g.empty < U) (hx : g.empty < x) :
    ∃ n, unitAt h U hU n ≤ x := by
  by_contra! all_large
  obtain ⟨n, hn⟩ := h.bounded U x hx
  cases n with
  | zero => exact hn U hU.le (Pieces.zero U)
  | succ n =>
    have le_unit : x ≤ unitAt h U hU n := ((h.total x _).resolve_right (all_large n))
    obtain ⟨t, ts, ht⟩ := pieces_cut_all h (unitAt_spec h hU n) le_rfl hx.le le_unit
    exact hn t ht ts

private theorem pieces_change_unit {a r v w : Surface} {k : ℕ} (same : Tied v w)
    (p : Pieces g v k a r) : Pieces g w k a r := by
  induction p with
  | zero => exact Pieces.zero _
  | succ eqv join rest ih => exact Pieces.succ (tied_trans eqv same) join ih

private theorem common_index (n m : ℕ) : (n + 1) * (m + 1) - 1 + 1 = (n + 1) * (m + 1) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

private theorem count_refine {U : Surface} (hU : g.empty < U) (x : Nonnegative g)
    (n m : ℕ) :
    let j := (n + 1) * (m + 1) - 1
    count h x (unitAt_pos h hU n) * (m + 1) ≤ count h x (unitAt_pos h hU j) ∧
      count h x (unitAt_pos h hU j) < (count h x (unitAt_pos h hU n) + 1) * (m + 1) := by
  dsimp only
  let j := (n + 1) * (m + 1) - 1
  have j_spec : j + 1 = (n + 1) * (m + 1) := common_index n m
  let v := unitAt h U hU n
  obtain ⟨w, ws⟩ := divide_positive h m (unitAt_pos h hU n).le
  have ws' (a : Surface) (av : Tied a v) : Pieces g w (m + 1) a g.empty := by
    obtain ⟨wa, was⟩ := divide_positive h m ((unitAt_pos h hU n).le.trans av.2)
    have same : Tied wa w := ⟨pieces_unit_le h was ws av.1 le_rfl,
      pieces_unit_le h ws was av.2 le_rfl⟩
    exact pieces_change_unit same was
  have U_refined := pieces_refine (unitAt_spec h hU n) ws'
  rw [← j_spec] at U_refined
  let fine := unitAt h U hU j
  have fine_eq : Tied w fine := ⟨pieces_unit_le h U_refined (unitAt_spec h hU j) le_rfl le_rfl,
    pieces_unit_le h (unitAt_spec h hU j) U_refined le_rfl le_rfl⟩
  obtain ⟨r, xs, hr, rv⟩ := count_spec h x (unitAt_pos h hU n)
  obtain ⟨s, ys, hs, sf⟩ := count_spec h (⟨r, hr⟩ : Nonnegative g) (unitAt_pos h hU j)
  have complete := pieces_chain (pieces_change_unit fine_eq (pieces_refine xs ws')) ys
  have hc := count_of_cut h (unitAt_pos h hU j) complete hs sf
  have small : count h (⟨r, hr⟩ : Nonnegative g) (unitAt_pos h hU j) < m + 1 := by
    by_contra! ht
    have count_eq : count h (⟨r, hr⟩ : Nonnegative g) (unitAt_pos h hU j) =
        (m + 1) + (count h (⟨r, hr⟩ : Nonnegative g) (unitAt_pos h hU j) - (m + 1)) := by omega
    obtain ⟨t, front, back⟩ := pieces_split (count_eq ▸ ys)
    have vle : v ≤ r := pieces_le h (pieces_change_unit fine_eq ws) front le_rfl
      (pieces_nonneg h back (unitAt_pos h hU j).le hs)
    exact (not_lt_of_ge vle) rv
  change _ ≤ count h x (unitAt_pos h hU j) ∧ count h x (unitAt_pos h hU j) < _
  rw [← hc, Nat.succ_mul]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩

private def approx {U : Surface} (hU : g.empty < U) (x : Nonnegative g) (n : ℕ) : ℝ :=
  (count h x (unitAt_pos h hU n) : ℝ) / ((n : ℝ) + 1)

private theorem approx_refine {U : Surface} (hU : g.empty < U) (x : Nonnegative g) (n m : ℕ) :
    let j := (n + 1) * (m + 1) - 1
    approx h hU x n ≤ approx h hU x j ∧
      approx h hU x j ≤ approx h hU x n + 1 / ((n : ℝ) + 1) := by
  dsimp only
  let j := (n + 1) * (m + 1) - 1
  obtain ⟨lo, hi⟩ := count_refine h hU x n m
  have hnat : j + 1 = (n + 1) * (m + 1) := common_index n m
  have hreal : (j : ℝ) + 1 = ((n : ℝ) + 1) * ((m : ℝ) + 1) := by exact_mod_cast hnat
  let k : ℝ := count h x (unitAt_pos h hU n)
  let K : ℝ := count h x (unitAt_pos h hU j)
  have hlow : k * ((m : ℝ) + 1) ≤ K := by
    dsimp only [k, K]
    exact_mod_cast lo
  have hhigh : K ≤ (k + 1) * ((m : ℝ) + 1) := by
    dsimp only [k, K]
    exact_mod_cast hi.le
  change k / ((n : ℝ) + 1) ≤ K / ((j : ℝ) + 1) ∧
    K / ((j : ℝ) + 1) ≤ k / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1)
  rw [hreal, ← add_div]
  constructor
  · calc
      _ = k * ((m : ℝ) + 1) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hlow (by positivity)
  · calc
      _ ≤ (k + 1) * ((m : ℝ) + 1) / (((n : ℝ) + 1) * ((m : ℝ) + 1)) :=
        div_le_div_of_nonneg_right hhigh (by positivity)
      _ = _ := by field_simp

private theorem approx_cross {U : Surface} (hU : g.empty < U) (x : Nonnegative g) (n m : ℕ) :
    approx h hU x n ≤ approx h hU x m + 1 / ((m : ℝ) + 1) := by
  have lo := (approx_refine h hU x n m).1
  have hi := (approx_refine h hU x m n).2
  rw [Nat.mul_comm (m + 1) (n + 1)] at hi
  exact lo.trans hi

private def measurePos {U : Surface} (hU : g.empty < U) (x : Nonnegative g) : ℝ :=
  sSup (Set.range (approx h hU x))

private theorem approx_bounds {U : Surface} (hU : g.empty < U) (x : Nonnegative g) (n : ℕ) :
    approx h hU x n ≤ measurePos h hU x ∧
      measurePos h hU x ≤ approx h hU x n + 1 / ((n : ℝ) + 1) := by
  have upper : ∀ z ∈ Set.range (approx h hU x), z ≤ approx h hU x n + 1 / ((n : ℝ) + 1) := by
    rintro _ ⟨m, rfl⟩
    exact approx_cross h hU x m n
  exact ⟨le_csSup ⟨_, upper⟩ ⟨n, rfl⟩, csSup_le ⟨_, ⟨n, rfl⟩⟩ upper⟩

private theorem le_of_approx {a b C : ℝ}
    (bounds : ∀ n : ℕ, a ≤ b + C / ((n : ℝ) + 1)) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  have hgap : 0 < a - b := sub_pos.mpr hab
  have hlarge : C < ((n : ℝ) + 1) * (a - b) := by
    have hh := (div_lt_iff₀ hgap).mp hn
    linarith
  have hsmall : C / ((n : ℝ) + 1) < a - b := by
    apply (div_lt_iff₀ (by positivity)).mpr
    rwa [mul_comm]
  linarith [bounds n]

private theorem measurePos_nonneg {U : Surface} (hU : g.empty < U) (x : Nonnegative g) :
    0 ≤ measurePos h hU x :=
  le_trans (by unfold approx; positivity) (approx_bounds h hU x 0).1

private theorem measurePos_pos {U x : Surface} (hU : g.empty < U) (hx : g.empty < x) :
    0 < measurePos h hU (⟨x, hx.le⟩ : Nonnegative g) := by
  obtain ⟨n, vn⟩ := unitAt_small h hU hx
  let v := unitAt h U hU n
  have hv := unitAt_pos h hU n
  let x' : Nonnegative g := ⟨x, hx.le⟩
  obtain ⟨r, parts, hr, rv⟩ := count_spec h x' hv
  have one : Pieces g v 1 v g.empty := Pieces.succ (tied_refl v) (g.join_empty v) (Pieces.zero _)
  have hc := count_le_of_le h one parts le_rfl rv hv.le vn
  have hp : 0 < approx h hU x' n := by
    unfold approx
    apply div_pos _ (by positivity)
    exact_mod_cast (show 0 < count h x' hv by omega)
  exact hp.trans_le (approx_bounds h hU x' n).1

private theorem measurePos_mono {U : Surface} (hU : g.empty < U) {x y : Nonnegative g}
    (xy : x.1 ≤ y.1) : measurePos h hU x ≤ measurePos h hU y := by
  apply le_of_approx (C := 1)
  intro n
  have hm : approx h hU x n ≤ approx h hU y n := by
    unfold approx
    exact div_le_div_of_nonneg_right (by exact_mod_cast count_mono h (unitAt_pos h hU n) xy)
      (by positivity)
  linarith [(approx_bounds h hU x n).2, (approx_bounds h hU y n).1]

private theorem measurePos_add {U : Surface} (hU : g.empty < U) {x y z : Nonnegative g}
    (xy : g.join x.1 y.1 z.1) : measurePos h hU z = measurePos h hU x + measurePos h hU y := by
  have per_scale (n : ℕ) :
      approx h hU x n + approx h hU y n ≤ approx h hU z n ∧
      approx h hU z n ≤ approx h hU x n + approx h hU y n + 1 / ((n : ℝ) + 1) := by
    obtain ⟨lo, hi⟩ := count_add h (unitAt_pos h hU n) xy
    unfold approx
    rw [← add_div, ← add_div]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast lo) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)⟩
  apply le_antisymm
  · apply le_of_approx (C := 2)
    intro n
    have aux : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    rw [aux]
    linarith [(per_scale n).2, (approx_bounds h hU z n).2,
      (approx_bounds h hU x n).1, (approx_bounds h hU y n).1]
  · apply le_of_approx (C := 2)
    intro n
    have aux : (2 : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
    rw [aux]
    linarith [(per_scale n).1, (approx_bounds h hU z n).1,
      (approx_bounds h hU x n).2, (approx_bounds h hU y n).2]

private theorem measurePos_strict {U : Surface} (hU : g.empty < U) {x y : Nonnegative g}
    (xy : x.1 < y.1) : measurePos h hU x < measurePos h hU y := by
  obtain ⟨a, r, split, eqv⟩ := h.cut x.2 xy.le
  have hr := cut_remainder h xy.le split eqv
  have hr' : g.empty < r := by
    apply lt_of_le_not_ge hr
    intro r0
    exact (not_lt_of_ge (h.mono split (g.join_empty x.1) eqv.1 r0)) xy
  let a' : Nonnegative g := ⟨a, x.2.trans eqv.2⟩
  have same := le_antisymm (measurePos_mono h hU (x := a') (y := x) eqv.1)
    (measurePos_mono h hU (x := x) (y := a') eqv.2)
  have sum := measurePos_add h hU (x := a') (y := ⟨r, hr⟩) (z := y) split
  linarith [measurePos_pos h hU hr']

private theorem measurePos_empty {U : Surface} (hU : g.empty < U) :
    measurePos h hU (⟨g.empty, le_rfl⟩ : Nonnegative g) = 0 := by
  let e : Nonnegative g := ⟨g.empty, le_rfl⟩
  linarith [measurePos_add h hU (x := e) (y := e) (z := e) (g.join_empty g.empty)]

include h in
private theorem reverse_nonnegative {x : Surface} (hx : x ≤ g.empty) : g.empty ≤ g.reverse x := by
  simpa only [g.reverse_empty] using (h.reverse_order x g.empty).mp hx

include h in
private theorem reverse_nonpositive {x : Surface} (hx : g.empty ≤ x) : g.reverse x ≤ g.empty := by
  simpa only [g.reverse_empty] using (h.reverse_order g.empty x).mp hx

private def signed {U : Surface} (hU : g.empty < U) (x : Surface) : ℝ :=
  letI := Classical.propDecidable
  if hx : g.empty ≤ x then measurePos h hU ⟨x, hx⟩
  else -measurePos h hU ⟨g.reverse x, reverse_nonnegative h ((h.total _ _).resolve_left hx)⟩

private theorem signed_nonnegative {U x : Surface} (hU : g.empty < U) (hx : g.empty ≤ x) :
    signed h hU x = measurePos h hU ⟨x, hx⟩ := by
  unfold signed
  rw [dite_eq_left hx]

private theorem measurePos_of_tied_empty {U x : Surface} (hU : g.empty < U) (hx : Tied x g.empty) :
    measurePos h hU (⟨x, hx.2⟩ : Nonnegative g) = 0 := by
  rw [← measurePos_empty h hU]
  exact le_antisymm (measurePos_mono h hU hx.1) (measurePos_mono h hU hx.2)

private theorem signed_nonpositive {U x : Surface} (hU : g.empty < U) (hx : x ≤ g.empty) :
    signed h hU x = -measurePos h hU ⟨g.reverse x, reverse_nonnegative h hx⟩ := by
  by_cases hn : g.empty ≤ x
  · rw [signed_nonnegative h hU hn, measurePos_of_tied_empty h hU ⟨hx, hn⟩,
      measurePos_of_tied_empty h hU ⟨reverse_nonpositive h hn, reverse_nonnegative h hx⟩, neg_zero]
  · unfold signed
    rw [dite_eq_right hn]

private theorem signed_odd {U : Surface} (hU : g.empty < U) (x : Surface) :
    signed h hU (g.reverse x) = -signed h hU x := by
  rcases h.total g.empty x with hx | hx
  · rw [signed_nonnegative h hU hx, signed_nonpositive h hU (reverse_nonpositive h hx)]
    have same : (⟨g.reverse (g.reverse x), reverse_nonnegative h (reverse_nonpositive h hx)⟩ :
        Nonnegative g) = ⟨x, hx⟩ := Subtype.ext (g.reverse_twice x)
    rw [same]
  · rw [signed_nonnegative h hU (reverse_nonnegative h hx), signed_nonpositive h hU hx, neg_neg]

private theorem signed_mono {U : Surface} (hU : g.empty < U) : Monotone (signed h hU) := by
  intro x y xy
  rcases h.total g.empty x with hx | hx
  · rw [signed_nonnegative h hU hx, signed_nonnegative h hU (hx.trans xy)]
    exact measurePos_mono h hU xy
  · rcases h.total g.empty y with hy | hy
    · rw [signed_nonpositive h hU hx, signed_nonnegative h hU hy]
      exact (neg_nonpos.mpr (measurePos_nonneg h hU _)).trans (measurePos_nonneg h hU _)
    · rw [signed_nonpositive h hU hx, signed_nonpositive h hU hy]
      exact neg_le_neg (measurePos_mono h hU ((h.reverse_order x y).mp xy))

private theorem signed_strict {U : Surface} (hU : g.empty < U) : StrictMono (signed h hU) := by
  intro x y xy
  by_cases hx : g.empty ≤ x
  · rw [signed_nonnegative h hU hx, signed_nonnegative h hU (hx.trans xy.le)]
    exact measurePos_strict h hU xy
  · have xneg := lt_of_not_ge h hx
    by_cases hy : g.empty ≤ y
    · have rxpos : g.empty < g.reverse x := by
        apply lt_of_le_not_ge (reverse_nonnegative h xneg.le)
        intro bad
        exact hx ((h.reverse_order g.empty x).mpr (by simpa only [g.reverse_empty] using bad))
      rw [signed_nonpositive h hU xneg.le, signed_nonnegative h hU hy]
      exact (neg_neg_of_pos (measurePos_pos h hU rxpos)).trans_le (measurePos_nonneg h hU _)
    · have yneg := lt_of_not_ge h hy
      have reverse_lt := lt_of_le_not_ge ((h.reverse_order x y).mp xy.le)
        (fun bad => (not_le_of_gt xy) ((h.reverse_order y x).mpr bad))
      rw [signed_nonpositive h hU xneg.le, signed_nonpositive h hU yneg.le]
      exact neg_lt_neg (measurePos_strict h hU reverse_lt)

private theorem signed_order {U : Surface} (hU : g.empty < U) (x y : Surface) :
    x ≤ y ↔ signed h hU x ≤ signed h hU y := by
  refine ⟨fun hxy => signed_mono h hU hxy, fun hs => ?_⟩
  by_contra hn
  exact (not_lt_of_ge hs) (signed_strict h hU (lt_of_not_ge h hn))

private theorem signed_add_nonnegative {U a b c : Surface} (hU : g.empty < U)
    (ha : g.empty ≤ a) (hb : g.empty ≤ b) (join : g.join a b c) :
    signed h hU c = signed h hU a + signed h hU b := by
  have hc := h.mono (g.join_empty g.empty) join ha hb
  rw [signed_nonnegative h hU hc, signed_nonnegative h hU ha, signed_nonnegative h hU hb]
  exact measurePos_add h hU join

private theorem signed_add_mixed {U a b c : Surface} (hU : g.empty < U)
    (hb : b ≤ g.empty) (ab : g.reverse b ≤ a) (join : g.join a b c) :
    signed h hU c = signed h hU a + signed h hU b := by
  have hb' := reverse_nonnegative h hb
  obtain ⟨piece, remainder, cut, same⟩ := h.cut hb' ab
  have hr := cut_remainder h ab cut same
  obtain ⟨part, pb, rp⟩ := g.join_assoc (g.join_comm cut) join
  have hz := (h.cancel_reverse pb).mpr same
  have result_le : c ≤ remainder := h.mono rp (g.join_empty _) le_rfl hz.1
  have le_result : remainder ≤ c := h.mono (g.join_empty _) rp le_rfl hz.2
  have result_eq := le_antisymm (signed_mono h hU result_le) (signed_mono h hU le_result)
  have piece_eq := le_antisymm (signed_mono h hU same.1) (signed_mono h hU same.2)
  have sum := signed_add_nonnegative h hU (hb'.trans same.2) hr cut
  have odd := signed_odd h hU b
  linarith

private theorem signed_add_mixed_all {U a b c : Surface} (hU : g.empty < U)
    (ha : g.empty ≤ a) (hb : b ≤ g.empty) (join : g.join a b c) :
    signed h hU c = signed h hU a + signed h hU b := by
  rcases h.total (g.reverse b) a with ab | ab
  · exact signed_add_mixed h hU hb ab join
  · have ab' : g.reverse (g.reverse a) ≤ g.reverse b := by rwa [g.reverse_twice]
    have sum := signed_add_mixed h hU (reverse_nonpositive h ha) ab'
      (g.join_comm (g.reverse_join join))
    rw [signed_odd h hU, signed_odd h hU, signed_odd h hU] at sum
    linarith

private theorem signed_add {U a b c : Surface} (hU : g.empty < U) (join : g.join a b c) :
    signed h hU c = signed h hU a + signed h hU b := by
  rcases h.total g.empty a with ha | ha <;> rcases h.total g.empty b with hb | hb
  · exact signed_add_nonnegative h hU ha hb join
  · exact signed_add_mixed_all h hU ha hb join
  · rw [add_comm]
    exact signed_add_mixed_all h hU hb ha (g.join_comm join)
  · have sum := signed_add_nonnegative h hU (reverse_nonnegative h ha) (reverse_nonnegative h hb)
      (g.reverse_join join)
    rw [signed_odd h hU, signed_odd h hU, signed_odd h hU] at sum
    linarith

/-- The three properties of the representation in R1. -/
structure Represents (g : Geometry Surface) (value : Surface → ℝ) : Prop where
  order : ∀ a b, a ≤ b ↔ value a ≤ value b
  add : ∀ {a b c}, g.join a b c → value c = value a + value b
  odd : ∀ a, value (g.reverse a) = -value a
  empty : value g.empty = 0

private theorem signed_represents {U : Surface} (hU : g.empty < U) : Represents g (signed h hU) :=
  ⟨signed_order h hU, signed_add h hU, signed_odd h hU,
    (signed_nonnegative h hU le_rfl).trans (measurePos_empty h hU)⟩

private theorem signed_normalized {U : Surface} (hU : g.empty < U) : signed h hU U = 1 := by
  let x : Nonnegative g := ⟨U, hU.le⟩
  have each (n : ℕ) : approx h hU x n = 1 := by
    have count_eq := count_of_cut h (x := x) (unitAt_pos h hU n) (unitAt_spec h hU n) le_rfl
      (unitAt_pos h hU n)
    unfold approx
    rw [← count_eq, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  rw [signed_nonnegative h hU hU.le]
  apply le_antisymm
  · apply le_of_approx (C := 1)
    intro n
    simpa only [each n] using (approx_bounds h hU x n).2
  · simpa only [each 0] using (approx_bounds h hU x 0).1

private theorem pieces_value {value : Surface → ℝ} (hv : Represents g value)
    {unit x r : Surface} {n : ℕ} (parts : Pieces g unit n x r) :
    value x = (n : ℝ) * value unit + value r := by
  induction parts with
  | zero => simp
  | succ same join rest ih =>
    have equiv := le_antisymm ((hv.order _ _).mp same.1) ((hv.order _ _).mp same.2)
    rw [hv.add join, equiv, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem normalized_unique {U : Surface} (hU : g.empty < U) {value : Surface → ℝ}
    (hv : Represents g value) (normal : value U = 1) : value = signed h hU := by
  have nonneg_agree (x : Nonnegative g) : value x.1 = signed h hU x.1 := by
    have per_scale (n : ℕ) : approx h hU x n ≤ value x.1 ∧
        value x.1 ≤ approx h hU x n + 1 / ((n : ℝ) + 1) := by
      let v := unitAt h U hU n
      have v_value : value v = 1 / ((n : ℝ) + 1) := by
        have sum := pieces_value hv (unitAt_spec h hU n)
        rw [normal, hv.empty, add_zero, Nat.cast_add, Nat.cast_one] at sum
        exact (eq_div_iff (by positivity)).mpr (by simpa [mul_comm] using sum.symm)
      obtain ⟨r, parts, hr, rv⟩ := count_spec h x (unitAt_pos h hU n)
      have hrv := (hv.order r v).mp rv.le
      have hr0 := (hv.order g.empty r).mp hr
      have sum := pieces_value hv parts
      rw [hv.empty] at hr0
      rw [v_value] at sum hrv
      unfold approx
      rw [div_eq_mul_one_div]
      constructor <;> linarith
    rw [signed_nonnegative h hU x.2]
    apply le_antisymm <;> apply le_of_approx (C := 1) <;> intro n
    · linarith [(per_scale n).2, (approx_bounds h hU x n).1]
    · linarith [(per_scale n).1, (approx_bounds h hU x n).2]
  funext x
  rcases h.total g.empty x with hx | hx
  · exact nonneg_agree ⟨x, hx⟩
  · have agree := nonneg_agree ⟨g.reverse x, reverse_nonnegative h hx⟩
    change value (g.reverse x) = signed h hU (g.reverse x) at agree
    rw [hv.odd, signed_odd h hU] at agree
    exact neg_injective agree

include h in
/-- R1 with the unit surface normalized to one. Every other representation
is multiplication by its strictly positive value on that surface. -/
theorem representation {U : Surface} (hU : g.empty < U) :
    ∃ value : Surface → ℝ, Represents g value ∧ value U = 1 ∧
      ∀ other : Surface → ℝ, Represents g other →
        0 < other U ∧ ∀ x, other x = other U * value x := by
  refine ⟨signed h hU, signed_represents h hU, signed_normalized h hU, ?_⟩
  intro other ho
  have positive : 0 < other U := by
    rw [← ho.empty]
    exact _root_.lt_of_not_ge (fun bad => (not_le_of_gt hU) ((ho.order _ _).mpr bad))
  let normal : Surface → ℝ := fun x => other x / other U
  have hn : Represents g normal := by
    refine ⟨fun a b => (ho.order a b).trans (div_le_div_iff_of_pos_right positive).symm,
      fun join => ?_, fun a => ?_, ?_⟩
    · unfold normal
      rw [ho.add join, add_div]
    · unfold normal
      rw [ho.odd, neg_div]
    · unfold normal
      rw [ho.empty, zero_div]
  have eq := normalized_unique h hU hn (div_self positive.ne')
  refine ⟨positive, fun x => ?_⟩
  have hx : other x / other U = signed h hU x := congrFun eq x
  simpa only [mul_comm (other U) (signed h hU x)] using ((eq_div_iff positive.ne').mp hx.symm).symm

include h in
/-- If no surface is positive, all surfaces have the same flux as the empty surface. -/
theorem representation_without_positive (none_pos : ∀ x : Surface, ¬ g.empty < x) :
    Represents g (fun _ => 0) := by
  have nonpos (x : Surface) : x ≤ g.empty := by
    by_contra hn
    exact none_pos x (lt_of_not_ge h hn)
  have nonneg (x : Surface) : g.empty ≤ x := by
    have rev := reverse_nonnegative h (nonpos (g.reverse x))
    rwa [g.reverse_twice] at rev
  refine ⟨fun a b => ⟨fun _ => le_rfl, fun _ => (nonpos a).trans (nonneg b)⟩, ?_, ?_, rfl⟩
  · intros
    norm_num
  · intro
    norm_num

/-- The geometric slicing input to S. It says a sweep from empty to the
whole surface has continuous flux, and both sides of each cut belong to the
chosen geometry. For polyhedral surfaces the proposed sweep is by parallel
planes meeting each two-dimensional face in area zero. -/
def ContinuousSweep {g : Geometry Surface} (value : Surface → ℝ) : Prop :=
  ∀ x, 0 ≤ value x →
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = value x ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ part r, g.join part r x ∧ value part = f t

open MeasureTheory Filter Set in
/-- A slicing height with measure-zero level sets yields a continuous
signed flux sweep. This is the analytic slicing step of S. -/
theorem continuous_flux_sweep_by_height {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {density : X → ℝ} (integrable : Integrable density μ)
    {height : X → ℝ} (measurable : Measurable height)
    (zero_levels : ∀ t, μ {x | height x = t} = 0) :
    Continuous fun t : ℝ => ∫ x in {x | height x ≤ t}, density x ∂μ := by
  have hset (t : ℝ) : MeasurableSet {x | height x ≤ t} := measurable measurableSet_Iic
  simp_rw [← integral_indicator (hset _)]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖density x‖)
  · exact Eventually.of_forall fun n => integrable.aestronglyMeasurable.indicator (hset n)
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    by_cases hx : height x ≤ n
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  · exact integrable.norm
  · have off : ∀ᵐ x ∂μ, height x ≠ t := compl_mem_ae_iff.mpr (zero_levels t)
    filter_upwards [off] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [indicator_of_mem h.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds h] with n hn
      exact (indicator_of_mem hn.le _).symm
    · rw [indicator_of_notMem (not_le_of_gt h)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds h] with n hn
      exact (indicator_of_notMem (not_le_of_gt hn) _).symm

/-- Proposition S's model verification once the actual cuts of the
surface class have been supplied. All order, boundedness and equal
division laws here follow from the real flux and the continuous sweep. -/
theorem laws_of_continuous_sweep {g : Geometry Surface} {value : Surface → ℝ}
    (hv : Represents g value) (sweep : ContinuousSweep (g := g) value) : Laws g := by
  have htied (a b : Surface) : Tied a b ↔ value a = value b := by
    unfold Tied
    rw [hv.order, hv.order, le_antisymm_iff]
  have hlt (a b : Surface) : a < b ↔ value a < value b := by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hv.order, hv.order]
  have hcut (x : Surface) (r : ℝ) (hr : 0 ≤ r) (hx : r ≤ value x) :
      ∃ a b, g.join a b x ∧ value a = r := by
    obtain ⟨f, hf, h0, h1, hparts⟩ := sweep x (hr.trans hx)
    have hm : r ∈ Set.Icc (f 0) (f 1) := by rw [h0, h1]; exact ⟨hr, hx⟩
    obtain ⟨t, ht, htval⟩ := intermediate_value_Icc (by norm_num) hf hm
    obtain ⟨a, b, hab, hval⟩ := hparts t ht
    exact ⟨a, b, hab, hval.trans htval⟩
  have pack (unit : Surface) (hu : 0 ≤ value unit) (k : ℕ) (x : Surface)
      (hx : value x = ((k : ℝ) + 1) * value unit) : Pieces g unit (k + 1) x g.empty := by
    induction k generalizing x with
    | zero =>
      refine Pieces.succ ((htied x unit).mpr ?_) (g.join_empty x) (.zero g.empty)
      simpa using hx
    | succ k ih =>
      have hx' : value unit ≤ value x := by
        rw [hx]
        exact le_mul_of_one_le_left hu (le_add_of_nonneg_left (Nat.cast_nonneg _))
      obtain ⟨a, b, hab, hav⟩ := hcut x (value unit) hu hx'
      refine Pieces.succ ((htied a unit).mpr hav) hab (ih b ?_)
      have hxsum := hv.add hab
      rw [hav, hx, Nat.cast_succ] at hxsum
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simpa only [hv.order] using (le_total (value a) (value b))
  · intro a b c a' b' c' hab hab' ha hb
    rw [hv.order, hv.add hab, hv.add hab']
    exact add_le_add ((hv.order _ _).mp ha) ((hv.order _ _).mp hb)
  · intro a b c a' b' c' hab hab' ha hb
    rw [hlt, hv.add hab, hv.add hab']
    exact add_lt_add_of_lt_of_le ((hlt _ _).mp ha) ((hv.order _ _).mp hb)
  · intro a b
    rw [hv.order, hv.order, hv.odd, hv.odd, neg_le_neg_iff]
  · intro a b c hjoin
    rw [htied, htied, hv.add hjoin, hv.empty, hv.odd]
    exact ⟨eq_neg_of_add_eq_zero_left, fun h => by rw [h, neg_add_cancel]⟩
  · intro x unit hu
    have hpos := (hlt _ _).mp hu
    rw [hv.empty] at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (value x / value unit)
    refine ⟨n, fun r hnonneg hp => ?_⟩
    have hr := (hv.order _ _).mp hnonneg
    rw [hv.empty] at hr
    have hs := pieces_value hv hp
    have hn' := (div_lt_iff₀ hpos).mp hn
    linarith
  · intro x target ht hx
    have htarget := (hv.order _ _).mp ht
    rw [hv.empty] at htarget
    obtain ⟨a, b, hab, hval⟩ := hcut x (value target) htarget ((hv.order _ _).mp hx)
    exact ⟨a, b, hab, (htied _ _).mpr hval⟩
  · intro n hn x hx
    have hvx := (hv.order _ _).mp hx
    rw [hv.empty] at hvx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hn' : 0 < (k : ℝ) + 1 := by positivity
    have hun : 0 ≤ value x / ((k : ℝ) + 1) := div_nonneg hvx hn'.le
    have hub : value x / ((k : ℝ) + 1) ≤ value x := by
      apply (div_le_iff₀ hn').mpr
      exact le_mul_of_one_le_right hvx (le_add_of_nonneg_left (Nat.cast_nonneg _))
    obtain ⟨unit, _, _, huval⟩ := hcut x _ hun hub
    refine ⟨unit, pack unit (huval ▸ hun) k x ?_⟩
    rw [huval, mul_comm, div_mul_cancel₀ _ hn'.ne']

/-- The error aggregation in the final step of R2. A triangulation family
supplies the two additivity identities, a bound for the sum of the triangle
areas, and a uniform error per unit area. -/
theorem flux_eq_integral_of_refinements {Patch : Type*} (flux integral : Patch → ℝ)
    (patch : Patch) (areaBound : ℝ) (areaNonneg : 0 ≤ areaBound)
    (refinePatch : ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, ∃ pieces : Fin n → Patch, ∃ area : Fin n → ℝ,
        flux patch = ∑ i, flux (pieces i) ∧
        integral patch = ∑ i, integral (pieces i) ∧
        (∑ i, area i) ≤ areaBound ∧
        ∀ i, |flux (pieces i) - integral (pieces i)| ≤ ε * area i) :
    flux patch = integral patch := by
  by_contra hne
  let error := |flux patch - integral patch|
  have herror : 0 < error := abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := error / (areaBound + 1)
  have hden : 0 < areaBound + 1 := by linarith
  have hε : 0 < ε := div_pos herror hden
  have hsmall : ε * areaBound < error := calc
    ε * areaBound < ε * (areaBound + 1) := by
      exact mul_lt_mul_of_pos_left (lt_add_one _) hε
    _ = error := div_mul_cancel₀ _ hden.ne'
  obtain ⟨n, pieces, area, hflux, hint, harea, hlocal⟩ := refinePatch ε hε
  have hbound : error ≤ ε * areaBound := calc
    error = |∑ i, (flux (pieces i) - integral (pieces i))| := by
      rw [Finset.sum_sub_distrib]
      change |flux patch - integral patch| = _
      rw [hflux, hint]
    _ ≤ ∑ i, |flux (pieces i) - integral (pieces i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ε * area i := Finset.sum_le_sum fun i _ => hlocal i
    _ = ε * ∑ i, area i := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * areaBound := mul_le_mul_of_nonneg_left harea hε.le
  exact (not_lt_of_ge hbound) hsmall

#print axioms representation
#print axioms representation_without_positive
#print axioms laws_of_continuous_sweep
#print axioms continuous_flux_sweep_by_height
#print axioms flux_eq_integral_of_refinements

end

end Physics.FluxMeasurement
