module

public import Erdos699.EightFourFloorGain

/-!
# Rank on short intervals for three positive multiplicities

Write the interval variable as r/q. On a segment where the four quotients
are fixed, each of the two expressions defining the rank is affine in
r and q. Two endpoint tests suffice even when the next quotient jumps at
the right endpoint.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
open Finset Floor

set_option Elab.async false
set_option maxHeartbeats 2600000

def weights : Fin 4 → ℕ := ![1224, 4033, 4743, 0]
def mult (r : ℕ) (i : Fin 4) := weights i * r
abbrev scale : ℕ := 100000000000

private theorem affine {a b c d r q A B C D : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hl : a*q ≤ b*r) (hu : d*r ≤ c*q)
    (h₁ : A*a+B*b ≤ C*a+D*b) (h₂ : A*c+B*d ≤ C*c+D*d) :
    A*r+B*q ≤ C*r+D*q := by
  rcases le_total A C with h | h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [Nat.mul_le_mul_right q h₁, Nat.mul_le_mul_left s hl]
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [Nat.mul_le_mul_right q h₂, Nat.mul_le_mul_left s hu]

structure Piece where
  c : ℕ
  d : ℕ
  t : Fin 4 → ℕ
  J : Finset (Fin 4)

def Piece.sumW (p : Piece) := ∑ i ∈ p.J, weights i
def Piece.sumT (p : Piece) := ∑ i ∈ p.J, p.t i
def Piece.cost (p : Piece) := (∑ i, (p.t i + if i ∈ p.J then 0 else 1)) - 1

def Piece.ends (p : Piece) (z a b : ℕ) : Prop :=
  (123*z + scale*p.sumW)*a + 0*b ≤ (scale*123)*a + (scale*p.sumT)*b ∧
  (123*z + scale*(123+p.sumW))*a + (scale*p.cost)*b ≤
    (scale*10000)*a + (scale*p.sumT)*b

instance (p : Piece) (z a b : ℕ) : Decidable (p.ends z a b) := by
  unfold Piece.ends
  infer_instance

def Piece.good (p : Piece) (z a b : ℕ) : Prop :=
  0 < b ∧ 0 < p.d ∧ p.ends z a b ∧ p.ends z p.c p.d ∧
    ∀ i, p.t i * b ≤ weights i * a ∧ weights i * p.c ≤ (p.t i + 1) * p.d

instance (p : Piece) (z a b : ℕ) : Decidable (p.good z a b) := by
  unfold Piece.good
  infer_instance

private theorem quotients {z a b r q : ℕ} {p : Piece} (hp : p.good z a b)
    (hq : 0 < q) (hl : a*q ≤ b*r) (hu : p.d*r < p.c*q) (i : Fin 4) :
    mult r i / q = p.t i := by
  obtain ⟨hb,hd,_,_,hf⟩ := hp
  obtain ⟨h₁,h₂⟩ := hf i
  by_cases hi : weights i = 0
  · rw [hi, zero_mul] at h₁
    have ht : p.t i = 0 := by
      by_contra hn
      exact (Nat.not_lt_of_ge h₁) (Nat.mul_pos (by omega) hb)
    simp [mult, hi, ht]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hq]
    apply Nat.lt_of_mul_lt_mul_left
    calc
      p.d * mult r i = weights i * (p.d*r) := by unfold mult; ac_rfl
      _ < weights i * (p.c*q) := Nat.mul_lt_mul_of_pos_left hu (Nat.pos_of_ne_zero hi)
      _ = (weights i*p.c)*q := by ac_rfl
      _ ≤ ((p.t i+1)*p.d)*q := Nat.mul_le_mul_right _ h₂
      _ = p.d * ((p.t i+1)*q) := by ac_rfl
  · apply (Nat.le_div_iff_mul_le hq).mpr
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      b * (p.t i*q) = (p.t i*b)*q := by ac_rfl
      _ ≤ (weights i*a)*q := Nat.mul_le_mul_right _ h₁
      _ = weights i*(a*q) := by ac_rfl
      _ ≤ weights i*(b*r) := Nat.mul_le_mul_left _ hl
      _ = b * mult r i := by unfold mult; ac_rfl

theorem Piece.sound {z a b r q : ℕ} {p : Piece} (hp : p.good z a b)
    (hq : 0 < q) (hl : a*q ≤ b*r) (hu : p.d*r < p.c*q) :
    (123*r)*z ≤ scale * best (mult r) q (123*r) := by
  have hdiv := quotients hp hq hl hu
  let x := ∑ i ∈ p.J, mult r i % q
  have hx : x + p.sumT*q = p.sumW*r := by
    simp only [x, Piece.sumT, Piece.sumW, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← hdiv i, mul_comm (_ / q), Nat.mod_add_div]
    rfl
  have hm : (∑ i, mult r i) = 10000*r := by
    unfold mult
    rw [← sum_mul, show (∑ i, weights i) = 10000 by decide]
  have h₁ := affine hp.1 hp.2.1 hl hu.le hp.2.2.1.1 hp.2.2.2.1.1
  have h₂ := affine hp.1 hp.2.1 hl hu.le hp.2.2.1.2 hp.2.2.2.1.2
  refine le_trans ?_ (Nat.mul_le_mul_left scale
    (Finset.le_sup (f:=raw (mult r) q (123*r)) (mem_univ p.J)))
  simp only [raw, hdiv, hm]
  change _ ≤ scale * min (123*r-x) (10000*r-(x+q*p.cost+123*r))
  rw [mul_min_of_nonneg _ _ (Nat.zero_le scale)]
  apply le_min
  · rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    unfold scale at *
    linarith only [hx,h₁]
  · rw [Nat.mul_sub]
    apply Nat.le_sub_of_add_le
    unfold scale at *
    linarith only [hx,h₂]

def pieces (z i a b : ℕ) : List Piece → Bool
  | [] => decide (a = i+1 ∧ b = 3600000)
  | p :: ps => decide (p.good z a b) && pieces z i p.c p.d ps

private theorem pieces_sound {z i r q : ℕ} (hq : 0 < q) (ht : 3600000*r < (i+1)*q)
    (ps : List Piece) (a b : ℕ) (h : pieces z i a b ps = true) (hl : a*q ≤ b*r) :
    (123*r)*z ≤ scale * best (mult r) q (123*r) := by
  induction ps generalizing a b with
  | nil =>
    simp only [pieces, decide_eq_true_eq] at h
    rw [h.1,h.2] at hl
    exact (not_le.mpr ht hl).elim
  | cons p ps ih =>
    simp only [pieces, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lt_or_ge (p.d*r) (p.c*q) with hu | hu
    · exact p.sound h.1 hq hl hu
    · exact ih p.c p.d h.2 hu

structure Cell where
  z : ℕ
  ps : List Piece

def Cell.check (i : ℕ) (e : Cell) : Bool :=
  (e.z == 0) || (decide (360 ≤ i ∧ i < 29268 ∧ e.z ≤ scale) && pieces e.z i i 3600000 e.ps)

def table (i : ℕ) : List Cell → Bool
  | [] => true
  | e :: es => e.check i && table (i+1) es

def amount : List Cell → ℕ → ℕ
  | [], _ => 0
  | e :: _, 0 => e.z
  | _ :: es, j+1 => amount es j

theorem amount_le {E : List Cell} {i : ℕ} (he : table i E = true) (j : ℕ) :
    amount E j ≤ scale := by
  induction E generalizing i j with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    simp only [table, Cell.check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at he
    cases j with
    | zero =>
      change e.z ≤ scale
      rcases he.1 with h | h
      · rw [h]; exact Nat.zero_le _
      · exact h.1.2.2
    | succ j => exact ih he.2 j

private theorem table_shift {E : List Cell} {i j q r : ℕ} (he : table i E = true)
    (hq : 0 < q) (hj : 3600000*r/q = i+j) :
    (123*r)*amount E j ≤ scale * hit (mult r) (10000*r) (123*r) q := by
  induction E generalizing i j with
  | nil => simp [amount]
  | cons e es ih =>
    simp only [table, Bool.and_eq_true] at he
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hj
      change (123*r)*e.z ≤ _
      have hh := he.1
      simp only [Cell.check, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
        decide_eq_true_eq] at hh
      rcases hh with hz | ⟨⟨hmin,hmax,_⟩,hs⟩
      · simp [hz]
      have hlo : i*q ≤ 3600000*r := (Nat.le_div_iff_mul_le hq).mp hj.ge
      have hhi : 3600000*r < (i+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
      have hlow := (Nat.mul_le_mul_right q hmin).trans hlo
      have hhigh := hhi.trans_le (Nat.mul_le_mul_right q (show i+1 ≤ 29268 by omega))
      rw [hit, ite_eq_left (by omega)]
      exact pieces_sound hq hhi _ _ _ hs hlo
    | succ j =>
      exact ih he.2 (j:=j) (by omega)

theorem table_sound {E : List Cell} {r q : ℕ} (he : table 0 E = true) (hq : 0 < q) :
    (123*r)*amount E (3600000*r/q) ≤ scale * hit (mult r) (10000*r) (123*r) q :=
  table_shift he hq (by omega)

end Erdos699.Peaks.Eight.FourPoint.Ord0162Rank25s48Floor
