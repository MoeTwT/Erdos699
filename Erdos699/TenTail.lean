module

public import Erdos699.TenBound
public import Erdos699.TenTree
public import Erdos699.SlotPeak

/-!
# Asymmetric prime-power caps above the finite intervals

The exponent unit is 1/2400. For each prime, the local cost is the
ceiling of the base-n logarithm of the 2400th power of its peak.
-/

@[expose] public section
namespace Erdos699.Peaks.Ten
open Finset CapTree Slots

set_option exponentiation.threshold 3000000

def level (n i p : ℕ) := Nat.clog n (top n i p ^ 2400)

theorem level_max {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (p : ℕ) : level n i p ≤ 2400 := by
  obtain ⟨t,ht,hd⟩ := locate hi n p
  have hl : top n i p ≤ n := (Nat.le_of_dvd (by omega : 0 < n-t) hd).trans (by omega)
  exact Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hl _)

private theorem level_bound {H R n i p a b u v : ℕ} (hn : 2^524288 ≤ n)
    (hR : R^(2400*u) ≤ H^a) (hc : R^(2400*(2*u+v)) ≤ (2^524288)^b)
    (h : top n i p ≤ R^(u*(Nat.log H n+2)+v)) : level n i p ≤ a+b := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (R^(u*(Nat.log H n+2)+v))^2400 := Nat.pow_le_pow_left h _
    _ = (R^(2400*u))^(Nat.log H n) * R^(2400*(2*u+v)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (H^a)^(Nat.log H n) * (2^524288)^b := Nat.mul_le_mul (Nat.pow_le_pow_left hR _) hc
    _ = (H^(Nat.log H n))^a * (2^524288)^b := by
      rw [← pow_mul H a, Nat.mul_comm a, pow_mul H (Nat.log H n) a]
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_log_le_self H hn0.ne') _)
        (Nat.pow_le_pow_left hn _)

structure Row where
  p : ℕ
  q : ℕ
  u : ℕ
  v : ℕ
  A : ℕ
  B : ℕ
  D : ℕ
  P : ℕ
  Q : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  M : ℕ
  N : ℕ
  E : ℕ
  G : ℕ
  H : ℕ
  t : ℕ
  gain : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def edge (r : Row) : Edge := (r.p, r.a+r.b, r.q, r.c+r.d)

def numericOK (r : Row) : Bool :=
  decide (Pade.Ten.numericSeed r.A r.B r.D r.P r.Q r.x r.y r.z r.M r.N r.E r.G r.H r.t r.gain ∧
    r.H^r.t ≤ 2^524288 ∧ 0 < r.p ∧ 0 < r.q ∧ r.p^r.u = r.P ∧ r.q^r.v = r.Q ∧
    r.P^(2400*(r.x+r.z)) ≤ r.H^r.a ∧
    r.P^(2400*(2*(r.x+r.z)+1)) ≤ (2^524288)^r.b ∧
    r.Q^(2400*(r.x+r.y)) ≤ r.H^r.c ∧
    r.Q^(2400*(2*(r.x+r.y)+2)) ≤ (2^524288)^r.d)

def ok (r : Row) : Bool :=
  decide (Pade.Ten.boost r.x r.y r.z r.gain r.t) && numericOK r

theorem edge_sound_of_common {n i : ℕ} (hi : i ≤ 34) (hn : 2^524288 ≤ n)
    (r : Row) (h : numericOK r = true)
    (hcom : ∀ k s : ℕ, r.t ≤ k → s ≤ 1 →
      Pade.Slot.common (r.x*k) (r.y*k+s) (r.z*k) (r.gain^k) (r.A : ℤ) r.B r.D) :
    holds (level n i) (edge r) := by
  simp only [numericOK, decide_eq_true_eq] at h
  obtain ⟨hseed,hH,hp,hq,hP,hQ,hpa,hpb,hqc,hqd⟩ := h
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  change level n i r.p ≤ r.a+r.b ∨ level n i r.q ≤ r.c+r.d
  by_contra! he
  let U := (r.x+r.z)*(Nat.log r.H n+2)+1
  let V := (r.x+r.y)*(Nat.log r.H n+2)+2
  have hpx : r.P^U < peak n r.p := lt_of_not_ge (fun h' =>
    (not_lt_of_ge (level_bound hn hpa hpb ((top_le hi hp).trans h'))) he.1)
  have hqy : r.Q^V < peak n r.q := lt_of_not_ge (fun h' =>
    (not_lt_of_ge (level_bound hn hqc hqd ((top_le hi hq).trans h'))) he.2)
  have hd1 : r.P^U ∣ peak n r.p := by
    rw [← hP, ← pow_mul]
    exact forced hp (by rw [pow_mul, hP]; exact Nat.le_mul_of_pos_right _ hp) hpx
  have hd2 : r.Q^V ∣ peak n r.q := by
    rw [← hQ, ← pow_mul]
    exact forced hq (by rw [pow_mul, hQ]; exact Nat.le_mul_of_pos_right _ hq) hqy
  obtain ⟨j,hj,h1⟩ := witness n r.p
  obtain ⟨s,hs,h2⟩ := witness n r.q
  exact Pade.Ten.not_both_of_common hseed hcom (hH.trans hn) (by omega : 0 < n-s) (Nat.sub_le n s)
    (by omega : n-j ≤ n-s+33) (by omega) (hd1.trans h1) (hd2.trans h2)

theorem edge_sound {n i : ℕ} (hi : i ≤ 34) (hn : 2^524288 ≤ n) (r : Row) (h : ok r = true) :
    holds (level n i) (edge r) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact edge_sound_of_common hi hn r h.2 (fun _ _ hr hs => Pade.Ten.common h.1 hr hs _ _ _)

def valid (L : List Row) (c : Tree) : Bool :=
  L.all ok && Ten.walk (L.map edge) 64 (fun _ => 2400) c

theorem tail {n : ℕ} {L : List Row} {c : Tree} (hn : 2^524288 ≤ n)
    (h : valid L c = true) :
    safe (level n 10 2) (level n 10 3) (level n 10 5) (level n 10 7) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  have hall : ∀ e ∈ L.map edge, holds (level n 10) e := by
    intro e hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact edge_sound (by decide) hn r (h.1 r hr)
  exact Ten.walk_sound hall 64 _ _ (level_max (by decide)
    (le_trans (by decide +kernel : 10 ≤ 2^524288) hn)) h.2

private theorem recover {n i p : ℕ} (hn : 1 < n) (hp : p.Prime) :
    n ^ level n i p ≤ n * top n i p ^ 2400 := by
  by_cases h : level n i p = 0
  · have ht : 0 < top n i p := pow_pos hp.pos _
    rw [h, pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : n^(level n i p-1) < top n i p ^ 2400 :=
    Nat.pow_lt_of_lt_clog (Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide))
  calc
    _ = n * n^(level n i p-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    _ ≤ _ := Nat.mul_le_mul_left _ he.le

theorem overlap {n i p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (h : top n i p * top n i q ≤ n) : level n i p + level n i q ≤ 2402 := by
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    _ = n ^ level n i p * n ^ level n i q := pow_add _ _ _
    _ ≤ (n * top n i p ^ 2400) * (n * top n i q ^ 2400) :=
      Nat.mul_le_mul (recover hn hp) (recover hn hq)
    _ = (top n i p * top n i q)^2400 * n^2 := by rw [mul_pow, sq]; ac_rfl
    _ ≤ n^2400 * n^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_add]

end Erdos699.Peaks.Ten
