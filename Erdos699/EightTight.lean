module

public import Erdos699.EightEarlyFlipFast
public import Erdos699.EightTightScale

/-!
# Odd-seed rows at 9 with a weighted binomial tail

The middle prime uses the power carried by the second form.  The two
endpoints use the sum and difference of the integral forms.
-/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.AP.Tight
open Erdos699.Seven.Four
open Flip (forms nonzero chooseFast chooseFast_eq)
set_option Elab.async false
set_option maxHeartbeats 460000
set_option exponentiation.threshold 1000000000

def Check (s : OddSeed) (u : CostRow) (Y m l k v : ℕ) : Prop :=
  0 < m ∧ m ≤ l ∧ l ≤ 8*m ∧ 0 < v ∧ 6*v+1 ≤ k ∧ k = l+v ∧
  s.good ∧ 0 < s.t ∧ (Y:ℤ) = s.y^2 ∧ 1 < Y ∧ Y = 81 ∧
  u.a = s.a ∧ u.b = s.b ∧ u.c = 2 ∧
  u.x = s.e*(2*(m-v)) ∧ u.y = s.f*(m+k) ∧ u.z = s.g*(m+k) ∧
  v ≤ m ∧
  u.H * ((m+l)^(m+l) * (80*l)^m * (80*l)^k) ≤
    u.J * (l^(m+l) * m^m * (80*l-m)^k) ∧
  81^(m+l) * 80^(k-1) * 80^m ≤ u.J * (81^(k-1) * 78^m * chooseFast (k-1) v)

instance (s : OddSeed) (u : CostRow) (Y m l k v : ℕ) :
    Decidable (Check s u Y m l k v) := by unfold Check; infer_instance

theorem pair {s : OddSeed} {u : CostRow} {Y m l k v i j r : ℕ} {c d : ℤ}
    (hu : Check s u Y m l k v) (hr : 0 < r) (hi : m*r ≤ i)
    (hi' : i ≤ m*r+1) (he : i+j = (m+k)*r)
    (hn : (d:ℚ) * ((s.y:ℚ)^(2*((m+l)*r-j)+1) *
      (F (half (v*r-1)) (half ((m+l)*r)) j).eval (s.t:ℚ)) -
      c * (F (half ((m+l)*r)) (half (v*r-1)) i).eval (s.t:ℚ) ≠ 0) :
    ∃ p q : ℤ, d*q-c*p ≠ 0 ∧ (u.a:ℤ)^(u.x*r+1) ∣ q ∧
      (u.b:ℤ)^(u.y*r+1) ∣ p+q ∧ (u.c:ℤ)^(u.z*r+1) ∣ p-q ∧
      |(p:ℚ)| ≤ 2^20 * pc m l k ^r ∧ |(q:ℚ)| ≤ 2^20 * qc m l k v ^r := by
  obtain ⟨hm,hml,hl,hv,hkv,hk,hs,_,hy,_,hB,h2,h3,h7,hx,hy',hz,hvm,_,_⟩ := hu
  have hvr := Nat.mul_pos hv hr
  have h1 := Nat.mul_le_mul_right r hvm
  have hk' : k*r = l*r+v*r := by rw [hk,add_mul]
  have he' := he
  rw [add_mul] at he'
  have hj : j ≤ (m+l)*r := by rw [add_mul]; omega
  have hA : (m+l)*r+(v*r-1)+1=i+j := by rw [add_mul]; omega
  obtain ⟨p,q,hp,hq,ha',hb',hc'⟩ := forms hs hj hA
  have hyy : (81:ℚ) = (s.y:ℚ)^2 := by rw [hB] at hy; exact_mod_cast hy
  have ht : (s.t:ℚ) = ((81:ℚ)-1)/4 := by
    have ht' : (s.y:ℚ)^2 = 1+4*(s.t:ℚ) := by exact_mod_cast hs.1
    linarith
  rw [h2,h3,h7,hx,hy',hz,mul_assoc s.f,mul_assoc s.g,← he]
  norm_num only [Nat.cast_ofNat]
  refine ⟨p,q,?_,(pow_dvd_pow _ ?_).trans ha',hb',hc',?_,?_⟩
  · intro h
    apply hn
    rw [← hp,← hq]
    exact_mod_cast h
  · rw [mul_assoc,mul_assoc,Nat.sub_mul]
    have hle : m*r-v*r ≤ (m+l)*r-j := by rw [add_mul];omega
    gcongr
  · rw [hp,ht]
    have hph := ph (k:=k) (r:=r) (i:=i) (j:=j) (B:=v*r-1) hm hml hl hA hi' (by omega)
    exact hph
  · rw [hq,ht]
    exact qh (m:=m) (l:=l) (k:=k) (v:=v) (i:=i) (j:=j) (r:=r) (B:=v*r-1) hyy hA hi' hj (by rw [Nat.sub_mul,one_mul];omega)
      (by omega) (by omega)

theorem approx {s : OddSeed} {u : CostRow} {Y m l k v : ℕ}
    (h : Check s u Y m l k v) : approximants u (pc m l k) (qc m l k v) := by
  intro r hr c d hd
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
  · exact pair h hr le_rfl (by omega) (by rw [add_mul];omega) hz
  · exact pair h hr (by omega) le_rfl (by rw [add_mul];omega) hz

theorem ready {s : OddSeed} {u : CostRow} {Y m l k v : ℕ}
    (hj : 0 < u.J) (hu : Check s u Y m l k v) : u.ready := by
  have ha := approx hu
  obtain ⟨hm,hml,_,_,hkv,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hq⟩ := hu
  have h1 : (0:ℚ) < m := by exact_mod_cast hm
  have h2 : (0:ℚ) < l := by exact_mod_cast hm.trans_le hml
  have h3 : (0:ℚ) < (k-1).choose v := by exact_mod_cast Nat.choose_pos (by omega : v ≤ k-1)
  have h4 : 0 < 80*(l:ℚ)-m := by have h' : (m:ℚ) ≤ l := by exact_mod_cast hml
                                 linarith
  refine ready_of_approximants hj (by unfold pc; positivity)
    (by unfold qc; positivity) ?_ ?_ ha
  · have hp' : (u.H:ℚ) * (((m:ℚ)+l)^(m+l) * (80*(l:ℚ))^m * (80*(l:ℚ))^k) ≤
        (u.J:ℚ) * ((l:ℚ)^(m+l) * (m:ℚ)^m * (80*(l:ℚ)-m)^k) := by
      rw [show (80:ℚ)*l-m=↑(80*l-m:ℕ) by rw [Nat.cast_sub (by omega)]; norm_num]
      exact_mod_cast hp
    rw [pc,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    exact hp'
  · rw [chooseFast_eq] at hq
    have hq' : (81:ℚ)^(m+l) * 80^(k-1) * 80^m ≤
        (u.J:ℚ) * (81^(k-1) * 78^m * ((k-1).choose v:ℚ)) := by exact_mod_cast hq
    rw [qc,div_pow,div_pow]
    field_simp
    convert hq' using 1
    ring

end Erdos699.Peaks.Eight.AP.Tight
