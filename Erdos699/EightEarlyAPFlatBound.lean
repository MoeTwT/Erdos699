module

public import Erdos699.EightEarlyAPFlat
public import Erdos699.EightEarlyAPDivide
import all Erdos699.EightAPCost

/-!
# The truncated bound after extracting the shared factor
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval
open Erdos699.Seven.Four Slots Nine
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private def Result (u : CostRow) (r : ℕ) (c d : ℤ) : Prop :=
  ∃ p q : ℤ, (u.a:ℤ)^(u.x*r+1) ∣ q ∧
    (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
    ∀ a : ℕ, a ∣ (d*q-c*p).natAbs → (∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) →
      a < 2^40*u.J^r

private theorem forms {s : OddSeed} {u : CostRow} {Y i j r : ℕ} {c d : ℤ}
    (hu : flatCheck s u Y) (hv : u.valid)
    (hr : u.t ≤ r) (hi : 60*r ≤ i) (hi' : i ≤ 60*r+1) (he : i+j=180*r)
    (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*(180*r+1-j)+1) *
      (F (-half 1) (half (180*r+1)) j).eval (s.t:ℚ)) -
      c * (F (half (180*r+1)) (-half 1) i).eval (s.t:ℚ) ≠ 0) :
    Result u r c d := by
  obtain ⟨hp0,hq0⟩ := upper_constants hu
  obtain ⟨ht,hs,_,hy,hY,hB,_,_,_,_,h2,h3,h7,hx,hy',hz,_⟩ := hu
  obtain ⟨p,q,hp,hq,ha,hb,hc'⟩ := odd_forms (A:=180*r+1) (D:=1) (m:=i) (k:=j)
    hs le_rfl (by omega)
  have hne : d*q-c*p ≠ 0 := by
    intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  have hj : j ≤ 120*r := by omega
  have ht' : (s.t:ℚ) = ((Y:ℚ)-1)/4 := by
    have hs' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    have hy' : (Y:ℚ) = (s.y:ℚ)^2 := by exact_mod_cast hy
    linarith
  rw [ht'] at hp hq
  refine ⟨p,q,?_,?_,?_,?_⟩
  · rw [h2,hx,mul_assoc]
    refine (pow_dvd_pow _ ?_).trans ha
    have := Nat.mul_le_mul_left s.e (show 120*r ≤ 2*(180*r+1-j) by omega)
    omega
  · rwa [h3,hy',mul_assoc,← he]
  · rw [h7,hz,mul_assoc,← he]
    exact hc'
  intro a hdiv hsmall
  have hmul := lower (Y:=(Y:ℤ)) (y:=s.y^(2*(180*r+1-j)+1)) (ht.trans hr) hi hi' he
    (by simpa only [Int.cast_natCast] using hp)
    (by simpa only [Int.cast_natCast,Int.cast_pow] using hq) hne hdiv hsmall
  have hY' : (2:ℚ) ≤ Y := by exact_mod_cast (by omega : 2 ≤ Y)
  have hB' : (Y:ℚ) ≤ 2401 := by exact_mod_cast hB
  have hY0 : (1:ℚ) < Y := by linarith
  have hy0 : (0:ℚ) < Y-1 := by linarith
  have hp' := ph hY0 hB' he hi'
  have hq' := qh hY' hB' (by exact_mod_cast hy : (Y:ℚ) = (s.y:ℚ)^2) he hi hi'
  rw [← hp] at hp'
  rw [← hq] at hq'
  let J : ℚ := u.J*800000
  have hJ : 0 < J := by have ht := hv.2.1; unfold J; positivity
  have hcp : (c.natAbs:ℚ)*p.natAbs ≤ 2^36*J^r := by
    rw [show (p.natAbs:ℚ)=|(p:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine (mul_le_mul (show (c.natAbs:ℚ) ≤ (u.H:ℚ)^r by exact_mod_cast hc)
      hp' (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold pc;positivity) hp0 _) (by positivity)
  have hdq : (d.natAbs:ℚ)*q.natAbs ≤ 7*(2^36*J^r) := by
    rw [show (q.natAbs:ℚ)=|(q:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    exact mul_le_mul (by exact_mod_cast hd) (hq'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold qc;positivity) hq0 _) (by positivity))) (abs_nonneg _) (by norm_num)
  have hlt : (d.natAbs:ℚ)*q.natAbs + (c.natAbs:ℚ)*p.natAbs < 2^40*J^r := by
    have := pow_pos hJ r
    linarith
  have hu' : (d*q-c*p).natAbs < (2^40*u.J^r)*800000^r := by
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le _ _).trans_lt ?_
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,mul_assoc,← mul_pow]
    unfold J at hlt
    exact_mod_cast hlt
  exact Nat.lt_of_mul_lt_mul_right (hmul.trans_lt hu')

private theorem choose_forms {s : OddSeed} {u : CostRow} {Y r : ℕ} {c d : ℤ}
    (hu : flatCheck s u Y) (hv : u.valid)
    (hr : u.t ≤ r) (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7) (hd0 : d ≠ 0) :
    Result u r c d := by
  have hr' := hu.1.trans hr
  have ht : (0:ℚ) < s.t := by exact_mod_cast hu.2.2.1
  have hy : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hu.2.1.1
  have hz := nonzero_odd (A:=180*r+1) (D:=1) (m:=60*r) (k:=120*r-1) (c:=c)
    ht hy le_rfl (by omega) hd0
  rcases hz with hz|hz
  · exact forms (i:=60*r) (j:=120*r-1+1) hu hv hr le_rfl (by omega) (by omega) hc hd hz
  · exact forms (i:=60*r+1) (j:=120*r-1) hu hv hr (by omega) le_rfl (by omega) hc hd hz

private theorem avoid {p a t N : ℕ} (hp : 0 < p) (hp' : p ≤ 7) (ha : a ∣ p^N)
    (ht : t.Prime) (h : 180 < t) : ¬ t ∣ a :=
  fun hd => Nat.not_dvd_of_pos_of_lt hp (by omega : p < t) (ht.dvd_of_dvd_pow (hd.trans ha))

theorem flat_sound {s : OddSeed} {u : CostRow} {Y n i j l : ℕ}
    (hu : flatCheck s u Y) (hv : u.valid)
    (hn : 2^100000000 ≤ n) (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di : top n 8 u.a ∣ n-i) (dj : top n 8 u.b ∣ n-j) (dl : top n 8 u.c ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    u.value (low 8 1000000 n) < u.C := by
  obtain ⟨hn8,hlt⟩ := CostRow.start hv.1 (L:=100000000) (by decide) hv.2.2.2.2.2.2.2.2.1 hn
  clear hn
  have hv0 := hv
  obtain ⟨hH,_,hab,hac,hbc,ca,cb,cc,_,hJ,hS⟩ := hv0
  let k := Nat.log u.H n
  have hn0 : 0 < n := by omega
  have hH0 : 0 < u.H := by omega
  have hk : u.H^k ≤ n := Nat.pow_log_le_self _ hn0.ne'
  obtain ⟨a,va,ha,ta⟩ := CostRow.take hn0 hH0 hk ca
  obtain ⟨b,vb,hb,tb⟩ := CostRow.take hn0 hH0 hk cb
  obtain ⟨c,vc,hc,tc⟩ := CostRow.take hn0 hH0 hk cc
  let f : ℤ := (n:ℤ)-i
  let d : ℤ := (l:ℤ)-i
  have hf : f.natAbs ≤ u.H^(k+1) := by
    have h : f.natAbs ≤ n := by unfold f;omega
    exact h.trans (Nat.lt_pow_succ_log_self hH _).le
  obtain ⟨p,q,h2,h3,h7,hz⟩ := choose_forms (r:=k+1) (c:=f) (d:=d) hu hv
    (by unfold k; omega) hf (by unfold d; omega) (by unfold d; omega)
  have hd : a*b*c ∣ (d*q-f*p).natAbs := by
    refine CostRow.linear ((show (a:ℤ) ∣ (u.a:ℤ)^(u.x*(k+1)+1) by exact_mod_cast ha).trans h2)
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
  have h := CostRow.lower hH hlt hJ hS ((va.mul vb).mul vc) hh
  refine (not_lt_of_ge h) (hz _ hd ?_)
  obtain ⟨_,_,_,_,_,_,hpa,hpa',hpb,hpb',h1,h2,h3,_⟩ := hu
  intro t ht hht
  rw [ht.dvd_mul,ht.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨avoid (h1.symm ▸ hpa) (h1.symm ▸ hpa') ha ht hht,
    avoid (h2.symm ▸ hpb) (h2.symm ▸ hpb') hb ht hht⟩,avoid (by omega) (by omega) hc ht hht⟩

end Erdos699.Peaks.Eight.AP.Interval
