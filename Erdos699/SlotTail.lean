module

public import Erdos699.SlotBound
public import Erdos699.SlotTree
public import Erdos699.SlotPeak

/-!
# Asymmetric prime-power caps above the finite intervals

The exponent unit is 1/1200. For each prime, the local cost is the
ceiling of the base-n logarithm of the 1200th power of its peak.
-/

@[expose] public section
namespace Erdos699.Peaks.Slots
open Finset CapTree

set_option exponentiation.threshold 1000000

def level (n i p : ℕ) := Nat.clog n (top n i p ^ 1200)

theorem level_max {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (p : ℕ) : level n i p ≤ 1200 := by
  obtain ⟨t,ht,hd⟩ := locate hi n p
  have hl : top n i p ≤ n := (Nat.le_of_dvd (by omega : 0 < n-t) hd).trans (by omega)
  exact Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hl _)

private theorem level_bound {H R n i p a b u v : ℕ} (hn : 2^147456 ≤ n)
    (hR : R^(1200*u) ≤ H^a) (hc : R^(1200*(2*u+v)) ≤ (2^147456)^b)
    (h : top n i p ≤ R^(u*(Nat.log H n+2)+v)) : level n i p ≤ a+b := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (R^(u*(Nat.log H n+2)+v))^1200 := Nat.pow_le_pow_left h _
    _ = (R^(1200*u))^(Nat.log H n) * R^(1200*(2*u+v)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ (H^a)^(Nat.log H n) * (2^147456)^b := Nat.mul_le_mul (Nat.pow_le_pow_left hR _) hc
    _ = (H^(Nat.log H n))^a * (2^147456)^b := by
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
  gain : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def edge (r : Row) : Edge := (r.p, r.a+r.b, r.q, r.c+r.d)

def ok (r : Row) : Bool :=
  decide (Pade.Slot.seed r.A r.B r.D r.P r.Q r.x r.y r.z r.R r.T r.H r.t r.gain ∧
    r.H^r.t ≤ 2^147456 ∧ 0 < r.p ∧ 0 < r.q ∧ r.p^r.u = r.P ∧ r.q^r.v = r.Q ∧
    r.P^(1200*(r.x+r.z)) ≤ r.H^r.a ∧
    r.P^(1200*(2*(r.x+r.z)+1)) ≤ (2^147456)^r.b ∧
    r.Q^(1200*(r.x+r.y)) ≤ r.H^r.c ∧
    r.Q^(1200*(2*(r.x+r.y)+2)) ≤ (2^147456)^r.d)

theorem edge_sound {n i : ℕ} (hi : i ≤ 34) (hn : 2^147456 ≤ n) (r : Row) (h : ok r = true) :
    holds (level n i) (edge r) := by
  simp only [ok, decide_eq_true_eq] at h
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
  exact Pade.Slot.not_both hseed (hH.trans hn) (by omega : 0 < n-s) (Nat.sub_le n s)
    (by omega : n-j ≤ n-s+33) (by omega) (hd1.trans h1) (hd2.trans h2)

def valid (i m D : ℕ) (ps : List ℕ) (L : List Row) (c : Tree) : Bool :=
  decide (ps.Nodup ∧ ps.toFinset = indices i ∧ 1 ≤ m ∧ 1 ≤ i ∧ i ≤ 34) &&
  L.all ok && SlotTree.walk (L.map edge) m (D*1200) 64 (initial ps 1200) c

def budget (n i m D : ℕ) : Prop :=
  ∀ p ∈ indices i,
    m*(∑ r ∈ indices i, level n i r) + 20 ≤ D*1200 + level n i p ∧
    ∀ q ∈ indices i, p ≠ q → level n i p + level n i q ≤ 1202 →
      m*(∑ r ∈ indices i, level n i r) + 20 ≤ D*1200

theorem tail {n i m D : ℕ} {ps : List ℕ} {L : List Row} {c : Tree}
    (hn : 2^147456 ≤ n) (h : valid i m D ps L c = true) : budget n i m D := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hp,he,hm,hi,hi'⟩,hok⟩,hc⟩ := h
  have hn' : 34 ≤ n := le_trans (by decide +kernel) hn
  have hall : ∀ e ∈ L.map edge, holds (level n i) e := by
    intro e hu
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    exact edge_sound hi' hn r (hok r hr)
  have hb : ∀ w ∈ initial ps 1200, level n i w.1 ≤ w.2 := by
    intro w hw
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hw
    exact level_max hi (by omega) p
  have ht := SlotTree.walk_sound hm hall 64 _ _ hb hc
  have hs : SlotTree.safe m (D*1200) (level n i) ps := by
    simpa [initial, Function.comp_def] using ht
  unfold budget
  rw [← he, List.sum_toFinset (level n i) hp]
  simpa only [SlotTree.safe, List.mem_toFinset] using hs

end Erdos699.Peaks.Slots
