module

public import Erdos699.NineJoint
import all Erdos699.NineJoint

/-!
# Truncated exponent sums for three positions in arithmetic progression

A row records the three blocks retained in a four-point comparison.
The first position is the middle one. The second uses the sum of the
two forms and the third uses their difference.
-/

@[expose] public section

namespace Erdos699.Peaks.Eight.AP
open Slots Nine Erdos699.Seven Erdos699.Seven.JointPade
set_option exponentiation.threshold 1000000000

structure CostRow where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  capA : ℕ
  capB : ℕ
  capC : ℕ
  H : ℕ
  J : ℕ
  t : ℕ
  s : ℕ
  C : ℕ

namespace CostRow

def valid (u : CostRow) : Prop :=
  1 < u.H ∧ 0 < u.J ∧
  Nat.Coprime u.a u.b ∧ Nat.Coprime u.a u.c ∧ Nat.Coprime u.b u.c ∧
  (Cost.mk u.a 1 u.capA).ok u.H u.x 1000000 ∧
  (Cost.mk u.b 1 u.capB).ok u.H u.y 1000000 ∧
  (Cost.mk u.c 1 u.capC).ok u.H u.z 1000000 ∧
  Bits.test u.H u.t 2 100000000 ∧
  Bits.product u.J 1000000 2 u.s u.H u.C 1 0 ∧
  Bits.test (2^40*u.J) 1000000 2 (u.s*u.t)

instance (u : CostRow) : Decidable u.valid := by unfold valid; infer_instance

def value (u : CostRow) (L : ℕ → ℕ) :=
  min (L u.a) u.capA + min (L u.b) u.capB + min (L u.c) u.capC

def ready (u : CostRow) : Prop :=
  ∀ r n : ℕ, 0 < r → n < u.H^r → ∀ c d : ℤ,
    c.natAbs ≤ n → d.natAbs ≤ 7 → d ≠ 0 →
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      (d*q-c*p).natAbs < 2^40*u.J^r

private theorem take {n H k p e A : ℕ}
    (hn : 0 < n) (hH : 0 < H) (hk : H^k ≤ n) (hc : (Cost.mk p 1 A).ok H e 1000000) :
    ∃ R : ℕ, Supply H 1 k 1000000 (min (low 8 1000000 n p) A) A R ∧
      R ∣ p^(e*(k+1)+1) ∧ R ∣ top n 8 p := by
  simpa only [Nat.mul_one, one_mul, pow_one, Cost.base] using
    Side.contributes (i:=8) (w:=1) (d:=1000000) (g:=1) hn hH (by decide : 0 < 1)
      (show H^k ≤ 1*n^1 by simpa using hk) (show (Cost.mk p 1 A).ok H e (1000000*1) by simpa using hc)

private theorem lower {u : CostRow} {k v R caps : ℕ}
    (hH : 1 < u.H) (ht : u.t ≤ k)
    (hj : Bits.product u.J 1000000 2 u.s u.H u.C 1 0)
    (hs : Bits.test (2^40*u.J) 1000000 2 (u.s*u.t))
    (hv : Supply u.H 1 k 1000000 v caps R) (hlarge : u.C ≤ v) :
    2^40*u.J^(k+1) ≤ R := by
  have hj' : u.J^1000000 * 2^u.s ≤ u.H^u.C := by
    simpa only [pow_zero, mul_one] using Bits.le_of_product hj
  have hs' : (2^40*u.J)^1000000 ≤ (2^u.s)^k :=
    (Bits.le_of_test hs).trans (by rw [pow_mul]; exact Nat.pow_le_pow_right (by positivity) ht)
  simp only [Supply,one_pow,mul_one] at hv
  apply (Nat.pow_le_pow_iff_left (by decide : 1000000 ≠ 0)).mp
  calc
    _ = (u.J^1000000)^k * (2^40*u.J)^1000000 := by
      rw [pow_succ u.J k,← pow_mul u.J, Nat.mul_comm 1000000 k,pow_mul u.J,← mul_pow]
      congr 1
      ring
    _ ≤ (u.J^1000000)^k * (2^u.s)^k := Nat.mul_le_mul_left _ hs'
    _ = (u.J^1000000 * 2^u.s)^k := (mul_pow ..).symm
    _ ≤ (u.H^u.C)^k := Nat.pow_le_pow_left hj' _
    _ = (u.H^k)^u.C := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (u.H^k)^v := Nat.pow_le_pow_right (pow_pos (by omega : 0 < u.H) _) hlarge
    _ ≤ _ := hv

private theorem linear {a b c : ℕ} {p q d f : ℤ}
    (ha : (a:ℤ) ∣ q) (hb : (b:ℤ) ∣ p+q) (hc : (c:ℤ) ∣ p-q)
    (ta : (a:ℤ) ∣ f) (tb : (b:ℤ) ∣ f+d) (tc : (c:ℤ) ∣ f-d)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    a*b*c ∣ (d*q-f*p).natAbs := by
  have e2 : (a:ℤ) ∣ d*q-f*p :=
    dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_left ta _)
  have e3 : (b:ℤ) ∣ d*q-f*p := by
    rw [show d*q-f*p = d*(p+q)-(f+d)*p by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_left tb _)
  have e7 : (c:ℤ) ∣ d*q-f*p := by
    rw [show d*q-f*p = (-d)*(p-q)-(f-d)*p by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_left tc _)
  exact (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd
    (hab.mul_dvd_of_dvd_of_dvd (by simpa using Int.natAbs_dvd_natAbs.mpr e2)
      (by simpa using Int.natAbs_dvd_natAbs.mpr e3)) (by simpa using Int.natAbs_dvd_natAbs.mpr e7)

private theorem from_log {u : CostRow} {n i j l : ℕ} (hv : u.valid) (hready : u.ready)
    (hn : 8 ≤ n) (hlt : u.t ≤ Nat.log u.H n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 u.a ∣ n-i) (dj : top n 8 u.b ∣ n-j) (dl : top n 8 u.c ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    u.value (low 8 1000000 n) < u.C := by
  obtain ⟨hH,_,hab,hac,hbc,ca,cb,cc,_,hJ,hS⟩ := hv
  let k := Nat.log u.H n
  have hn0 : 0 < n := by omega
  have hH0 : 0 < u.H := by omega
  have hk : u.H^k ≤ n := Nat.pow_log_le_self _ hn0.ne'
  obtain ⟨a,va,ha,ta⟩ := take hn0 hH0 hk ca
  obtain ⟨b,vb,hb,tb⟩ := take hn0 hH0 hk cb
  obtain ⟨c,vc,hc,tc⟩ := take hn0 hH0 hk cc
  let f : ℤ := (n:ℤ)-i
  let d : ℤ := (l:ℤ)-i
  obtain ⟨p,q,hpq,h2,h3,h7,hz⟩ := hready (k+1) n (by omega)
    (Nat.lt_pow_succ_log_self hH _) f d (by unfold f; omega)
      (by unfold d; omega) (by unfold d; omega)
  have hd : a*b*c ∣ (d*q-f*p).natAbs := by
    refine linear ((show (a:ℤ) ∣ (u.a:ℤ)^(u.x*(k+1)+1) by exact_mod_cast ha).trans h2)
      ((show (b:ℤ) ∣ (u.b:ℤ)^(u.y*(k+1)+1) by exact_mod_cast hb).trans h3)
      ((show (c:ℤ) ∣ (u.c:ℤ)^(u.z*(k+1)+1) by exact_mod_cast hc).trans h7)
      ?_ ?_ ?_ (Nat.Coprime.of_dvd ha hb (hab.pow _ _))
      (Nat.Coprime.of_dvd ha hc (hac.pow _ _)) (Nat.Coprime.of_dvd hb hc (hbc.pow _ _))
    · rw [show f = ((n-i:ℕ):ℤ) by unfold f; omega]
      exact_mod_cast ta.trans di
    · rw [show f+d = ((n-j:ℕ):ℤ) by unfold f d; omega]
      exact_mod_cast tb.trans dj
    · rw [show f-d = ((n-l:ℕ):ℤ) by unfold f d; omega]
      exact_mod_cast tc.trans dl
  by_contra! hh
  have h := lower hH hlt hJ hS ((va.mul vb).mul vc) hh
  exact (not_lt_of_ge (h.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hpq) hd))) hz

private theorem start {H t n L : ℕ} (hH : 1 < H) (hL : 3 ≤ L)
    (ht : Bits.test H t 2 L) (hn : 2^L ≤ n) :
    8 ≤ n ∧ t ≤ Nat.log H n :=
  ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) hL).trans hn,
    Nat.le_log_of_pow_le hH ((Bits.le_of_test ht).trans hn)⟩

theorem sound {u : CostRow} {n i j l : ℕ} (hv : u.valid) (hready : u.ready)
    (hn : 2^100000000 ≤ n)
    (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 u.a ∣ n-i) (dj : top n 8 u.b ∣ n-j) (dl : top n 8 u.c ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    u.value (low 8 1000000 n) < u.C := by
  have ht := start hv.1 (L:=100000000) (by decide) hv.2.2.2.2.2.2.2.2.1 hn
  exact from_log hv hready ht.1 ht.2 hi hj hl di dj dl hap hne

end CostRow
end Erdos699.Peaks.Eight.AP
