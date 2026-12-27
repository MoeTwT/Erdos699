module

public import Erdos699.EightEarlyAPOddHeight
public import Erdos699.EightEarlyAPOddDivide
import all Erdos699.EightAPCost

/-!
# Four truncated powers with the primes 3 and 5 at the midpoint

The seed y = -15 realizes y² = 1 + 4 · 56.  Taking both midpoint
powers retains separate caps at 3 and 5 while using the same forms.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Fifteen
open Erdos699.Seven.Four Slots Nine Erdos699.Seven.JointPade
open Shift (Check ph qh pc qc upper_constants Bound lower)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000000000

private def Result (u : CostRow) (r : ℕ) (c d : ℤ) : Prop :=
  ∃ p q : ℤ, (15:ℤ)^(u.x*r+1) ∣ q ∧
    (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
    ∀ a : ℕ, a ∣ (d*q-c*p).natAbs → (∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) →
      a < 2^40*u.J^r

private theorem forms {s : OddSeed} {u : CostRow} {Y x y z G W i j r : ℕ} {c d : ℤ}
    (hs15 : ({ s with a := 15 } : OddSeed).good)
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) (hv : u.valid)
    (hr : u.t ≤ r) (hi : x*r ≤ i) (hi' : i ≤ x*r+1) (he : i+j=(x+y)*r)
    (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*((x+y+z)*r-j)+1) *
      (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (s.t:ℚ)) -
      c * (F (half ((x+y+z)*r)) (-half (z*r)) i).eval (s.t:ℚ) ≠ 0) :
    Result u r c d := by
  obtain ⟨hp0,hq0⟩ := upper_constants hu
  obtain ⟨ht,hs,_,hy,hY,hB,_,_,_,_,_,h3,h7,hx,hy',hz,_,_,hW⟩ := hu
  have hzr := Nat.mul_pos hbnd.2.2.1 (by omega : 0 < r)
  have hw : (0:ℚ) < W := by exact_mod_cast hW
  obtain ⟨p,q,hp,hq,ha,hb,hc'⟩ := odd_forms (A:=(x+y+z)*r) (D:=z*r) (m:=i) (k:=j)
    hs15 hzr (by rw [add_mul,he])
  change (15:ℤ)^(s.e*(2*((x+y+z)*r-j))+1) ∣ q at ha
  change (s.b:ℤ)^(s.f*(i+j)+1) ∣ p+q at hb
  change (2:ℤ)^(s.g*(i+j)+1) ∣ p-q at hc'
  change (p:ℚ) = (F (half ((x+y+z)*r)) (-half (z*r)) i).eval (s.t:ℚ) at hp
  change (q:ℚ) = (s.y:ℚ)^(2*((x+y+z)*r-j)+1) *
      (F (-half (z*r)) (half ((x+y+z)*r)) j).eval (s.t:ℚ) at hq
  have hne : d*q-c*p ≠ 0 := by
    intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  have he' := he
  rw [add_mul] at he'
  have hj : j ≤ y*r := by omega
  have ht' : (s.t:ℚ) = ((Y:ℚ)-1)/4 := by
    have hs' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    have hy' : (Y:ℚ) = (s.y:ℚ)^2 := by exact_mod_cast hy
    linarith
  rw [ht'] at hp hq
  refine ⟨p,q,?_,?_,?_,?_⟩
  · rw [hx,mul_assoc]
    refine (pow_dvd_pow _ ?_).trans ha
    have := Nat.mul_le_mul_left s.e (show 2*(x+z)*r ≤ 2*((x+y+z)*r-j) by
      rw [Nat.mul_assoc 2,add_mul,add_mul (x+y),add_mul x y];omega)
    omega
  · rwa [h3,hy',mul_assoc,← he]
  · rw [h7,hz,mul_assoc,← he]
    exact hc'
  intro a hdiv hsmall
  have hmul := lower (M:=(Y:ℤ)) (N:=s.y^(2*((x+y+z)*r-j)+1)) hbnd (ht.trans hr) hi hi' he
    (by simpa only [Int.cast_natCast] using hp)
    (by simpa only [Int.cast_natCast,Int.cast_pow] using hq) hne hdiv hsmall
  have hY' : (2:ℚ) ≤ Y := by exact_mod_cast (by omega : 2 ≤ Y)
  have hB' : (Y:ℚ) ≤ 2401 := by exact_mod_cast hB
  have hY0 : (1:ℚ) < Y := by linarith
  have hy0 : (0:ℚ) < Y-1 := by linarith
  have hp' := ph (z:=z) hY0 hB' he hi'
  have hq' := qh hY' hB' (by exact_mod_cast hy : (Y:ℚ) = (s.y:ℚ)^2) he hi hi' hw hzr
  rw [← hp] at hp'
  rw [← hq] at hq'
  let J : ℚ := u.J*G
  have hJ : 0 < J := by
    have ht := hv.2.1
    have hG := hbnd.2.2.2.2.1
    unfold J
    positivity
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
  have hu' : (d*q-c*p).natAbs < (2^40*u.J^r)*G^r := by
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le _ _).trans_lt ?_
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,mul_assoc,← mul_pow]
    unfold J at hlt
    exact_mod_cast hlt
  exact Nat.lt_of_mul_lt_mul_right (hmul.trans_lt hu')

private theorem choose_forms {s : OddSeed} {u : CostRow} {Y x y z G W r : ℕ} {c d : ℤ}
    (hs15 : ({ s with a := 15 } : OddSeed).good)
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) (hv : u.valid)
    (hr : u.t ≤ r) (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7) (hd0 : d ≠ 0) :
    Result u r c d := by
  have hr' := hu.1.trans hr
  have ht : (0:ℚ) < s.t := by exact_mod_cast hu.2.2.1
  have hy : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hu.2.1.1
  have hzr := Nat.mul_pos hbnd.2.2.1 (by omega : 0 < r)
  have hyr := Nat.mul_pos hbnd.2.1 (by omega : 0 < r)
  have hz := nonzero_odd (A:=(x+y+z)*r) (D:=z*r) (m:=x*r) (k:=y*r-1) (c:=c)
    ht hy hzr (by rw [add_mul,add_mul];omega) hd0
  rcases hz with hz|hz
  · exact forms (i:=x*r) (j:=y*r-1+1) hs15 hbnd hu hv hr le_rfl (by omega) (by rw [add_mul];omega) hc hd hz
  · exact forms (i:=x*r+1) (j:=y*r-1) hs15 hbnd hu hv hr (by omega) le_rfl (by rw [add_mul];omega) hc hd hz

private theorem avoid {p a t N : ℕ} (hp : 0 < p) (hp' : p ≤ 15) (ha : a ∣ p^N)
    (ht : t.Prime) (h : 180 < t) : ¬ t ∣ a :=
  fun hd => Nat.not_dvd_of_pos_of_lt hp (by omega : p < t) (ht.dvd_of_dvd_pow (hd.trans ha))

theorem sound {s : OddSeed} {u : CostRow} {Y x y z G W n i j l cap5 : ℕ}
    (ha3 : u.a = 3) (hb7 : u.b = 7) (hc2 : u.c = 2)
    (ca5 : (Cost.mk 5 1 cap5).ok u.H u.x 1000000)
    (hs15 : ({ s with a := 15 } : OddSeed).good)
    (hbnd : Bound x y z G) (hu : Check s u Y x y z G W) (hv : u.valid)
    (hn : 2^100000000 ≤ n) (hi : i < 8) (hj : j < 8) (hl : l < 8)
    (di3 : top n 8 3 ∣ n-i) (di5 : top n 8 5 ∣ n-i)
    (dj : top n 8 7 ∣ n-j) (dl : top n 8 2 ∣ n-l)
    (hap : j+l = 2*i) (hne : j ≠ l) :
    min (low 8 1000000 n 2) u.capC + min (low 8 1000000 n 3) u.capA +
    min (low 8 1000000 n 5) cap5 + min (low 8 1000000 n 7) u.capB < u.C := by
  obtain ⟨hn8,hlt⟩ := CostRow.start hv.1 (L:=100000000) (by decide) hv.2.2.2.2.2.2.2.2.1 hn
  clear hn
  have hv0 := hv
  obtain ⟨hH,_,_,_,_,ca,cb,cc,_,hJ,hS⟩ := hv0
  rw [ha3] at ca
  rw [hb7] at cb
  rw [hc2] at cc
  let k := Nat.log u.H n
  have hn0 : 0 < n := by omega
  have hH0 : 0 < u.H := by omega
  have hk : u.H^k ≤ n := Nat.pow_log_le_self _ hn0.ne'
  obtain ⟨a3,va3,ha₃,ta3⟩ := CostRow.take hn0 hH0 hk ca
  obtain ⟨a5,va5,ha₅,ta5⟩ := CostRow.take hn0 hH0 hk ca5
  have va := va3.mul va5
  have ha : a3*a5 ∣ 15^(u.x*(k+1)+1) := by
    rw [show 15 = 3*5 by decide, mul_pow]
    exact mul_dvd_mul ha₃ ha₅
  have ta : a3*a5 ∣ n-i :=
    (Nat.Coprime.of_dvd ha₃ ha₅ ((by decide : Nat.Coprime 3 5).pow _ _)).mul_dvd_of_dvd_of_dvd
      (ta3.trans di3) (ta5.trans di5)
  obtain ⟨b,vb,hb,tb⟩ := CostRow.take hn0 hH0 hk cb
  obtain ⟨c,vc,hc,tc⟩ := CostRow.take hn0 hH0 hk cc
  let f : ℤ := (n:ℤ)-i
  let d : ℤ := (l:ℤ)-i
  have hf : f.natAbs ≤ u.H^(k+1) := by
    have h : f.natAbs ≤ n := by unfold f;omega
    exact h.trans (Nat.lt_pow_succ_log_self hH _).le
  obtain ⟨p,q,h2,h3,h7,hz⟩ := choose_forms (r:=k+1) (c:=f) (d:=d) hs15 hbnd hu hv
    (by unfold k; omega) hf (by unfold d; omega) (by unfold d; omega)
  rw [hb7] at h3
  rw [hc2] at h7
  have hd : (a3*a5)*b*c ∣ (d*q-f*p).natAbs := by
    refine CostRow.linear ((show ((a3*a5:ℕ):ℤ) ∣ (15:ℤ)^(u.x*(k+1)+1) by exact_mod_cast ha).trans h2)
      ((show (b:ℤ) ∣ (7:ℤ)^(u.y*(k+1)+1) by exact_mod_cast hb).trans h3)
      ((show (c:ℤ) ∣ (2:ℤ)^(u.z*(k+1)+1) by exact_mod_cast hc).trans h7)
      ?_ ?_ ?_ (Nat.Coprime.of_dvd ha hb ((by decide : Nat.Coprime 15 7).pow _ _))
      (Nat.Coprime.of_dvd ha hc ((by decide : Nat.Coprime 15 2).pow _ _)) (Nat.Coprime.of_dvd hb hc ((by decide : Nat.Coprime 7 2).pow _ _))
    · rw [show f = ((n-i:ℕ):ℤ) by unfold f; omega]
      exact_mod_cast ta
    · rw [show f+d = ((n-j:ℕ):ℤ) by unfold f d; omega]
      exact_mod_cast tb.trans dj
    · rw [show f-d = ((n-l:ℕ):ℤ) by unfold f d; omega]
      exact_mod_cast tc.trans dl
  by_contra! hh
  rw [show ∀ x y z w : ℕ, x+y+z+w=y+z+w+x by intros; omega] at hh
  have h := CostRow.lower hH hlt hJ hS ((va.mul vb).mul vc) hh
  refine (not_lt_of_ge h) (hz _ hd ?_)
  intro t ht hht
  rw [ht.dvd_mul,ht.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨avoid (by decide) (by decide) ha ht hht,
    avoid (by decide) (by decide) hb ht hht⟩,avoid (by decide) (by decide) hc ht hht⟩

end Erdos699.Peaks.Eight.AP.Interval.Fifteen
