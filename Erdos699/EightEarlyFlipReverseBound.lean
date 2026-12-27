module

public import Erdos699.EightTight49
public import Erdos699.EightEarlyFlipReverseDivide
import all Erdos699.EightAPCost

/-!
# A common divisor for adjacent forms with midpoint seed −7
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.AP.Interval.Reverse
open Erdos699.Seven.Four Slots Nine
open Tight49 (Check pc qc ph qh)
open Flip (forms nonzero chooseFast_eq)
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000

private def Result (u : CostRow) (r : ℕ) (c d : ℤ) : Prop :=
  ∃ p q : ℤ, (u.a:ℤ)^(u.x*r+1) ∣ q ∧
    (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
    ∀ a : ℕ, a ∣ (d*q-c*p).natAbs → (∀ t : ℕ, t.Prime → 180 < t → ¬t ∣ a) →
      a < 2^40*u.J^r

private theorem constants {s : OddSeed} {u : CostRow} {Y m l k v : ℕ}
    (hu : Check s u Y m l k v) :
    (u.H:ℚ) * pc m l k ≤ u.J ∧ qc m l k v ≤ u.J := by
  obtain ⟨hm,hml,_,_,hkv,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hq⟩ := hu
  have h1 : (0:ℚ) < m := by exact_mod_cast hm
  have h2 : (0:ℚ) < l := by exact_mod_cast hm.trans_le hml
  have h3 : (0:ℚ) < (k-1).choose v := by exact_mod_cast Nat.choose_pos (by omega : v ≤ k-1)
  have h4 : 0 < 48*(l:ℚ)-m := by have h' : (m:ℚ) ≤ l := by exact_mod_cast hml
                                 linarith
  constructor
  · have hp' : (u.H:ℚ) * (((m:ℚ)+l)^(m+l) * (48*(l:ℚ))^m * (48*(l:ℚ))^k) ≤
        (u.J:ℚ) * ((l:ℚ)^(m+l) * (m:ℚ)^m * (48*(l:ℚ)-m)^k) := by
      rw [show (48:ℚ)*l-m=↑(48*l-m:ℕ) by rw [Nat.cast_sub (by omega)]; norm_num]
      exact_mod_cast hp
    rw [pc,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    exact hp'
  · rw [chooseFast_eq] at hq
    have hq' : (49:ℚ)^(m+l) * 48^(k-1) * 48^m ≤
        (u.J:ℚ) * (49^(k-1) * 46^m * ((k-1).choose v:ℚ)) := by exact_mod_cast hq
    rw [qc,div_pow,div_pow]
    field_simp
    convert hq' using 1
    ring

private theorem generate {s : OddSeed} {u : CostRow} {Y m l k v i j r G : ℕ} {c d : ℤ}
    (hbnd : Bound m k v G)
    (hu0 : Check s {u with J:=u.J*G} Y m l k v)
    (hvalid : u.valid) (hc : c.natAbs ≤ u.H^r) (hd : d.natAbs ≤ 7)
    (hr0 : 75500 ≤ r) (hi : m*r ≤ i)
    (hi' : i ≤ m*r+1) (he : i+j = (m+k)*r)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*((m+l)*r-j)+1) *
      (F (half (v*r-1)) (half ((m+l)*r)) j).eval (s.t:ℚ)) -
      c * (F (half ((m+l)*r)) (half (v*r-1)) i).eval (s.t:ℚ) ≠ 0) :
    Result u r c d := by
  have hr : 0 < r := by omega
  obtain ⟨hp0,hq0⟩ := constants hu0
  change (u.H:ℚ) * pc m l k ≤ (↑(u.J*G:ℕ):ℚ) at hp0
  change qc m l k v ≤ (↑(u.J*G:ℕ):ℚ) at hq0
  rw [Nat.cast_mul] at hp0 hq0
  have hu := hu0
  obtain ⟨hm,hml,hl,hv,hkv,hk,hs,_,hy,_,hB,h2,h3,h7,hx,hy',hz,hvm,_,_⟩ := hu
  have hvr := Nat.mul_pos hv hr
  have h1 := Nat.mul_le_mul_right r hvm
  have hk' : k*r = l*r+v*r := by rw [hk,add_mul]
  have he' := he
  rw [add_mul] at he'
  have hj : j ≤ (m+l)*r := by rw [add_mul]; omega
  have hA : (m+l)*r+(v*r-1)+1=i+j := by rw [add_mul]; omega
  obtain ⟨p,q,hp,hq,ha',hb',hc'⟩ := forms hs hj hA
  have hyy : (49:ℚ) = (s.y:ℚ)^2 := by rw [hB] at hy; exact_mod_cast hy
  have ht : (s.t:ℚ) = ((49:ℚ)-1)/4 := by
    have ht' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    linarith
  have hne : d*q-c*p ≠ 0 := by
    intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  have hp' : |(p:ℚ)| ≤ 2^20 * pc m l k ^r := by
    rw [hp,ht]
    exact ph (k:=k) (r:=r) (i:=i) (j:=j) (B:=v*r-1) hm hml hl hA hi' (by omega)
  have hq' : |(q:ℚ)| ≤ 2^20 * qc m l k v ^r := by
    rw [hq,ht]
    exact qh (m:=m) (l:=l) (k:=k) (v:=v) (i:=i) (j:=j) (r:=r) (B:=v*r-1)
      hyy hA hi' hj (by rw [Nat.sub_mul,one_mul];omega) (by omega) (by omega)
  change u.a = s.a at h2
  change u.b = s.b at h3
  change u.c = 2 at h7
  change u.x = s.e*(2*(m-v)) at hx
  change u.y = s.f*(m+k) at hy'
  change u.z = s.g*(m+k) at hz
  unfold Result
  rw [h2,h3,h7,hx,hy',hz,mul_assoc s.f,mul_assoc s.g,← he]
  norm_num only [Nat.cast_ofNat]
  refine ⟨p,q,(pow_dvd_pow _ ?_).trans ha',hb',hc',?_⟩
  · rw [mul_assoc,mul_assoc,Nat.sub_mul]
    have hle : m*r-v*r ≤ (m+l)*r-j := by rw [add_mul];omega
    gcongr
  intro a hdiv hsmall
  rw [ht] at hp hq
  have heq : m+k-v=m+l := by omega
  have hmul := lower (M:=49) (N:=s.y^(2*((m+l)*r-j)+1)) hbnd (by omega) hr0 hi hi' he
    (by simpa only [heq,Int.cast_ofNat] using hp)
    (by simpa only [heq,Int.cast_ofNat,Int.cast_pow] using hq) hne hdiv hsmall
  have hml' : (m:ℚ) ≤ l := by exact_mod_cast hml
  have hpos : 0 < 48*(l:ℚ)-m := by have h : (0:ℚ) < m := by exact_mod_cast hm
                                   linarith
  have hl' : 0 < l := by omega
  let J : ℚ := u.J*G
  have hJ : 0 < J := by
    have ht := hvalid.2.1
    have hG := hbnd.2.2.2.2.1
    unfold J
    positivity
  have hcp : (c.natAbs:ℚ)*p.natAbs ≤ 2^20*J^r := by
    rw [show (p.natAbs:ℚ)=|(p:ℚ)| by rw [Nat.cast_natAbs,Int.cast_abs]]
    refine (mul_le_mul (show (c.natAbs:ℚ) ≤ (u.H:ℚ)^r by exact_mod_cast hc)
      hp' (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold pc;positivity) hp0 _) (by positivity)
  have hdq : (d.natAbs:ℚ)*q.natAbs ≤ 7*(2^20*J^r) := by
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

private theorem choose_forms {s : OddSeed} {u : CostRow} {Y m l k v G r : ℕ} {c d : ℤ}
    (hbnd : Bound m k v G) (h : Check s {u with J:=u.J*G} Y m l k v)
    (hv0 : u.valid) (hr0 : 75500 ≤ r) (hc : c.natAbs ≤ u.H^r) (hd' : d.natAbs ≤ 7)
    (hd : d ≠ 0) : Result u r c d := by
  have hr : 0 < r := by omega
  have h0 := h
  obtain ⟨_,_,_,hv,_,hk,hs,ht,_,_,_,_,_,_,_,_,_,hvm,_,_⟩ := h0
  have hvr := Nat.mul_pos hv hr
  have h1 := Nat.mul_le_mul_right r hvm
  have hk' : k*r = l*r+v*r := by rw [hk,add_mul]
  have ht' : (0:ℚ) < s.t := by exact_mod_cast ht
  have hy : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
  have hz := nonzero (A:=(m+l)*r) (B:=v*r-1) (m:=m*r) (k:=k*r-1) (c:=c) ht' hy
    (by rw [add_mul];omega) (by rw [add_mul];omega) hd
  rcases hz with hz|hz
  · exact generate hbnd h hv0 hc hd' hr0 le_rfl (by omega) (by rw [add_mul];omega) hz
  · exact generate hbnd h hv0 hc hd' hr0 (by omega) le_rfl (by rw [add_mul];omega) hz

private theorem avoid {p a t N : ℕ} (hp : 0 < p) (hp' : p ≤ 7) (ha : a ∣ p^N)
    (ht : t.Prime) (h : 180 < t) : ¬ t ∣ a :=
  fun hd => Nat.not_dvd_of_pos_of_lt hp (by omega : p < t) (ht.dvd_of_dvd_pow (hd.trans ha))

theorem sound {s : OddSeed} {u : CostRow} {Y m e k0 v G n i j l : ℕ}
    (hbnd : Bound m k0 v G) (hu : Check s {u with J:=u.J*G} Y m e k0 v)
    (hv : u.valid) (ht0 : 75500 ≤ u.t) (hA : u.a = 7) (hB : u.b = 3) (hC : u.c = 2)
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
  obtain ⟨p,q,h2,h3,h7,hz⟩ := choose_forms (r:=k+1) (c:=f) (d:=d) hbnd hu hv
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
  intro t ht hht
  rw [ht.dvd_mul,ht.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨avoid (by omega) (by omega) ha ht hht,
    avoid (by omega) (by omega) hb ht hht⟩,avoid (by omega) (by omega) hc ht hht⟩

end Erdos699.Peaks.Eight.AP.Interval.Reverse
