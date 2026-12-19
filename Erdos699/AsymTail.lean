module

public import Erdos699.AsymBound
public import Erdos699.CapTree

/-!
# Asymmetric prime-power caps above the finite intervals

The exponent unit is 1/1200. For each prime, the local cost is the
ceiling of the base-n logarithm of the 1200th power of its peak.
-/

@[expose] public section
namespace Erdos699.Peaks.Asym
open Finset CapTree

set_option exponentiation.threshold 100000

def level (n p : ℕ) := Nat.clog n (peak n p ^ 1200)

theorem level_max {n : ℕ} (hn : 34 ≤ n) (p : ℕ) : level n p ≤ 1200 :=
  Nat.clog_le_of_le_pow (Nat.pow_le_pow_left (peak_le hn p) _)

private theorem level_bound {H R n p a b u v : ℕ} (hn : 2^32768 ≤ n)
    (hR : R^(1200*u) ≤ H^a) (hc : R^(1200*(2*u+v)) ≤ (2^32768)^b)
    (h : peak n p ≤ R^(u*(Nat.log H n+2)+v)) : level n p ≤ a+b := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (R^(u*(Nat.log H n+2)+v))^1200 := Nat.pow_le_pow_left h _
    _ = (R^(1200*u))^(Nat.log H n) * R^(1200*(2*u+v)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (H^a)^(Nat.log H n) * (2^32768)^b := Nat.mul_le_mul (Nat.pow_le_pow_left hR _) hc
    _ = (H^(Nat.log H n))^a * (2^32768)^b := by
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
  R : ℕ
  T : ℕ
  H : ℕ
  t : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def edge (r : Row) : Edge := (r.p, r.a+r.b, r.q, r.c+r.d)

def ok (r : Row) : Bool :=
  decide (Pade.Asym.seed r.A r.B r.D r.P r.Q r.x r.y r.z r.R r.T r.H r.t ∧
    r.H^r.t ≤ 2^32768 ∧ 0 < r.p ∧ 0 < r.q ∧ r.p^r.u = r.P ∧ r.q^r.v = r.Q ∧
    r.P^(1200*(r.x+r.z)) ≤ r.H^r.a ∧
    r.P^(1200*(2*(r.x+r.z)+1)) ≤ (2^32768)^r.b ∧
    r.Q^(1200*(r.x+r.y)) ≤ r.H^r.c ∧
    r.Q^(1200*(2*(r.x+r.y)+2)) ≤ (2^32768)^r.d)

theorem edge_sound {n : ℕ} (hn : 2^32768 ≤ n) (r : Row) (h : ok r = true) :
    holds (level n) (edge r) := by
  simp only [ok, decide_eq_true_eq] at h
  obtain ⟨hseed,hH,hp,hq,hP,hQ,hpa,hpb,hqc,hqd⟩ := h
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  change level n r.p ≤ r.a+r.b ∨ level n r.q ≤ r.c+r.d
  by_contra! he
  let U := (r.x+r.z)*(Nat.log r.H n+2)+1
  let V := (r.x+r.y)*(Nat.log r.H n+2)+2
  have hpx : r.P^U < peak n r.p := lt_of_not_ge (fun h' =>
    (not_lt_of_ge (level_bound hn hpa hpb h')) he.1)
  have hqy : r.Q^V < peak n r.q := lt_of_not_ge (fun h' =>
    (not_lt_of_ge (level_bound hn hqc hqd h')) he.2)
  have hd1 : r.P^U ∣ peak n r.p := by
    rw [← hP, ← pow_mul]
    exact forced hp (by rw [pow_mul, hP]; exact Nat.le_mul_of_pos_right _ hp) hpx
  have hd2 : r.Q^V ∣ peak n r.q := by
    rw [← hQ, ← pow_mul]
    exact forced hq (by rw [pow_mul, hQ]; exact Nat.le_mul_of_pos_right _ hq) hqy
  obtain ⟨j,hj,h1⟩ := witness n r.p
  obtain ⟨s,hs,h2⟩ := witness n r.q
  exact Pade.Asym.not_both hseed (hH.trans hn) (by omega : 0 < n-s) (Nat.sub_le n s)
    (by omega : n-j ≤ n-s+33) (by omega) (hd1.trans h1) (hd2.trans h2)

def valid (i d T : ℕ) (ps : List ℕ) (L : List Row) (c : Tree) : Bool :=
  decide (ps.Nodup ∧ ps.toFinset = indices i ∧ T+1+400*d ≤ 1200*(indices i).card) &&
  L.all ok && check (L.map edge) T (initial ps 1200) c

theorem tail {n i j d T : ℕ} {ps : List ℕ} {L : List Row} {c : Tree} (hi : j ≤ i)
    (hn : 2^32768 ≤ n) (h : valid j d T ps L c = true) :
    (512 * total n i)^3 ≤ n ^ (3*(indices i).card - d) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp,he,hT⟩,hok⟩,hc⟩ := h
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  have hall : ∀ e ∈ L.map edge, holds (level n) e := by
    intro e hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    exact edge_sound hn r (hok r hr)
  have hj := sum_bound (i := j) (ps := ps) ⟨hp,he⟩ (level_max hn') hall hc
  have hs : indices j ⊆ indices i := Finset.filter_subset_filter _ (Finset.range_mono hi)
  have hcard := card_le_card hs
  have hu : (∑ p ∈ indices i, level n p) + 1 ≤ (3*(indices i).card - d)*400 := by
    have h' := sum_le_sum (s := indices i \ indices j) (fun p _ => level_max hn' p)
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset hs] at h'
    rw [← sum_sdiff hs]
    omega
  have hw : total n i ^ 1200 ≤ n ^ ∑ p ∈ indices i, level n p := by
    unfold total
    rw [← prod_pow, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun p _ => Nat.le_pow_clog (by omega : 1 < n) _)
  have hconst : 512^1200 ≤ n^1 := by rw [pow_one]; exact le_trans (by decide +kernel) hn
  apply (Nat.pow_le_pow_iff_left (by decide : (400 : ℕ) ≠ 0)).mp
  rw [← pow_mul, show 3*400=1200 by decide, mul_pow, ← pow_mul]
  exact (Nat.mul_le_mul hconst hw).trans (by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

end Erdos699.Peaks.Asym
