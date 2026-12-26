module

public import Erdos699.TenTail
import all Erdos699.TenBound

/-!
# Prime-power costs with rounding after all blocks

For each prime power, a block contributes a numerical lower bound U.
At index r use the lesser of the full available seed power and the
power supplied by the row. Both dominate the required base times U^r.
This avoids rounding U down to a prime power in every block.
-/

@[expose] public section
namespace Erdos699.Pade.Ten

private theorem cost_at {C F H E G S W K r t Y : ℕ} (hw : 0 < W) (he : 0 < E)
    (hC : 2*C ≤ W*K) (hF : 2*F*G^t ≤ W*S^t) (hE : E*H ≤ S) (hG : G ≤ S)
    (hrt : t ≤ r) (hy : Y*K < H^r) :
    C*E^r*Y + F*G^r < W*S^r := by
  have hm : 2*(C*E^r*Y) < W*S^r := by
    calc
      _ = (2*C)*(E^r*Y) := by ring
      _ ≤ (W*K)*(E^r*Y) := Nat.mul_le_mul_right _ hC
      _ = (W*E^r)*(Y*K) := by ring
      _ < (W*E^r)*H^r := Nat.mul_lt_mul_of_pos_left hy (by positivity)
      _ = W*(E*H)^r := by rw [mul_pow, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE _)
  have hf : 2*(F*G^r) ≤ W*S^r := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hrt
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hF (Nat.pow_le_pow_left hG _)
  omega

/-- Separation at any index r satisfying the height and common-divisor bounds. -/
theorem not_both_at {A B D P Q U V x y z M N E G H t L K r X Y R S : ℕ}
    (h : blockSeed A B D P Q U V x y z M N E G H t L)
    (hcom : ∀ k s : ℕ, t ≤ k → s ≤ 1 →
      Slot.common (x*k) (y*k+s) (z*k) (L^k) (A : ℤ) B D)
    (hK : 2*(D^2*M^3) ≤ P*Q*K) (hrt : t ≤ r)
    (hn' : Y*K < H^r) (hy : 0 < Y) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hR0 : P * U^(r) ≤ R) (hS : Q * V^(r) ≤ S)
    (hpa' : R ∣ A^((x+z)*(r)+1))
    (hSB : S ∣ B^((x+y)*(r)+1))
    (hpx : R ∣ X) (hqy : S ∣ Y) : False := by
  obtain ⟨ha,hb,hd,hpa,hqb,hM,hN,he0,_,hR,hT,hE,hG,_,hf⟩ := h
  have hpar : (-1 : ℤ)^(y*r) = 1 ∨ (-1 : ℤ)^(y*r) = -1 := by
    have hsq : ((-1 : ℤ)^(y*r))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    exact sq_eq_one_iff.mp hsq
  have hs : ∃ s : ℕ, s ≤ 1 ∧ 0 ≤ (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ∧
      (-1 : ℤ)^(y*r+s) * ((Y : ℤ) - X) ≤ 33 := by
    rcases hpar with he | he <;> rcases Nat.le_total X Y with h | h
    · exact ⟨0, by decide, by rw [Nat.add_zero, he, one_mul]; omega,
        by rw [Nat.add_zero, he, one_mul]; omega⟩
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_succ, he]; simp only [one_mul, neg_one_mul]; omega
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_succ, he]; simp only [neg_mul_neg, one_mul]; omega
    · exact ⟨0, by decide, by rw [Nat.add_zero, he, neg_one_mul]; omega,
        by rw [Nat.add_zero, he, neg_one_mul]; omega⟩
  obtain ⟨s,hs,hsgn⟩ := hs
  have hp := Nat.pos_of_dvd_of_pos hpa (by omega : 0 < A)
  have hq := Nat.pos_of_dvd_of_pos hqb hb
  have hRA : R ∣ A^(x*r+z*r+1) := by rw [← add_mul]; exact hpa'
  have hqb' : S ∣ B^(x*r+(y*r+s)+1) := by
    have he : (x+y)*r+1 ≤ x*r+(y*r+s)+1 := by rw [add_mul]; omega
    exact hSB.trans (pow_dvd_pow B he)
  have he := lower (hcom r s hrt hs) ha hb hd hRA hqb' hpx hqy hy hsgn
  have hb' : 0 < (B : ℤ) := by omega
  have hd' : 0 < (D : ℤ) := by omega
  have ha' : 0 < (A : ℤ) := by omega
  have hE' : (D : ℤ)^(y+z)*(M : ℤ)^(x+y+z) ≤
      (((M : ℤ)-A)^y*((M : ℤ)-B)^z)*E := by
    have hcast := Int.ofNat_le.mpr hR
    push_cast [Nat.cast_sub hM.le, Nat.cast_sub (show B ≤ M by omega)] at hcast
    exact hcast
  have hG' : (B : ℤ)^(x+y)*(N : ℤ)^(z+x+y) ≤
      (((N : ℤ)-D)^x*((N : ℤ)-A)^y)*G := by
    have hcast := Int.ofNat_le.mpr hT
    push_cast [Nat.cast_sub (show D ≤ N by omega), Nat.cast_sub hN.le] at hcast
    exact hcast
  have hmain := form_bound (e := s) (f := 0) (r := r) hb' ha' (by omega) (by omega)
    hd' (by omega) hE'
  have herr := form_bound (e := 0) (f := s) (r := r) ha' hd' (by omega) (by omega)
    hb' (by omega) hG'
  simp only [Nat.add_zero, show y*r+z*r+s = y*r+s+z*r by omega] at hmain
  simp only [Nat.add_zero, show x*r+y*r+s = x*r+(y*r+s) by omega] at herr
  have hsize : (P*U^r)*(Q*V^r)*L^r ≤
      (D^2*M^3)*E^r*Y + (33*(B^2*N^3))*G^r := by
    have hu := he.trans (add_le_add (mul_le_mul_of_nonneg_right hmain (by positivity))
      (mul_le_mul_of_nonneg_left herr (by decide : (0 : ℤ) ≤ 33)))
    rw [← mul_assoc (33 : ℤ)] at hu
    have hu' : R*S*L^r ≤ (D^2*M^3)*E^r*Y + (33*(B^2*N^3))*G^r := by exact_mod_cast hu
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR0 hS)).trans hu'
  have hl : (P*Q)*(U*V*L)^r = (P*U^r)*(Q*V^r)*L^r := by
    rw [mul_pow, mul_pow]
    ac_rfl
  exact (not_lt_of_ge (hl.trans_le hsize))
    (cost_at (Nat.mul_pos hp hq) he0 hK hf hE hG hrt hn')

private theorem not_both_dynamic {A B D P Q U V x y z M N E G H t L n X Y R S : ℕ}
    (h : blockSeed A B D P Q U V x y z M N E G H t L)
    (hcom : ∀ k s : ℕ, t ≤ k → s ≤ 1 →
      Slot.common (x*k) (y*k+s) (z*k) (L^k) (A : ℤ) B D)
    (hn : H^t ≤ n) (hy : 0 < Y) (hyn : Y ≤ n) (hxy : X ≤ Y + 33) (hyx : Y ≤ X + 33)
    (hR0 : P * U^(Nat.log H n+2) ≤ R) (hS : Q * V^(Nat.log H n+2) ≤ S)
    (hpa' : R ∣ A^((x+z)*(Nat.log H n+2)+1))
    (hSB : S ∣ B^((x+y)*(Nat.log H n+2)+1))
    (hpx : R ∣ X) (hqy : S ∣ Y) : False := by
  have hh := h.2.2.2.2.2.2.2.2.1
  have hc := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let r := Nat.log H n+2
  have hrt : t ≤ r := (Nat.le_log_of_pow_le hh hn).trans (by unfold r; omega)
  have hn' : Y*H < H^r := by
    unfold r
    rw [pow_succ H (Nat.log H n+1)]
    exact Nat.mul_lt_mul_of_pos_right (hyn.trans_lt (Nat.lt_pow_succ_log_self hh n)) (by omega)
  exact not_both_at h hcom hc hrt hn' hy hxy hyx hR0 hS hpa' hSB hpx hqy

end Erdos699.Pade.Ten

namespace Erdos699.Seven.DynamicAP
open Peaks Peaks.Slots

structure Cost where
  p : ℕ
  u : ℕ
  U : ℕ
  a : ℕ
  b : ℕ

def Cost.base (c : Cost) := c.p^c.u

def Cost.ok (c : Cost) (H e w : ℕ) : Prop :=
  0 < c.p ∧ c.U ≤ c.base^e ∧ (c.U^2400)^2 ≤ H^(c.a*w) ∧
    (c.base * c.U^2)^2400 ≤ (2^524288)^(c.b*w)

instance (c : Cost) (H e w : ℕ) : Decidable (c.ok H e w) := by
  unfold Cost.ok
  infer_instance

set_option exponentiation.threshold 7000000

private theorem contributes {n H e w : ℕ} {c : Cost} (hn : 2^524288 ≤ n)
    (hw : 0 < w) (hc : c.ok H e w) (hl : c.a+c.b < Ten.level n 7 c.p) :
    ∃ d : ℕ, c.base * c.U^(Nat.log H (n^2)+2) ≤ d ∧
      d ∣ c.base^(e*(Nat.log H (n^2)+2)+1) ∧ d ∣ top n 7 c.p ^ w := by
  obtain ⟨_,hU,h₁,h₂⟩ := hc
  have hn0 : 0 < n := by omega
  let k := Nat.log H (n^2)
  have hmain : (c.U^2400)^k ≤ n^(c.a*w) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    apply (Nat.pow_le_pow_left h₁ k).trans
    rw [← pow_mul, Nat.mul_comm _ k, pow_mul, ← pow_mul n, Nat.mul_comm (c.a*w), pow_mul n]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self H (pow_pos hn0 2).ne') _
  have hbound : (c.base * c.U^(k+2))^2400 ≤ (n^(c.a+c.b))^w := by
    calc
      _ = (c.U^2400)^k * (c.base * c.U^2)^2400 := by
        rw [← pow_mul c.U, Nat.mul_comm 2400 k, pow_mul, ← mul_pow, pow_add c.U k 2]
        ac_rfl
      _ ≤ n^(c.a*w) * n^(c.b*w) := Nat.mul_le_mul hmain (h₂.trans (Nat.pow_le_pow_left hn _))
      _ = _ := by rw [← pow_add, ← add_mul, pow_mul]
  have hx : c.base * c.U^(k+2) < top n 7 c.p ^ w := by
    by_contra! hu
    have hd := (Nat.pow_le_pow_left hu 2400).trans hbound
    rw [← pow_mul, Nat.mul_comm w, pow_mul] at hd
    exact (not_le_of_gt hl) (Nat.clog_le_of_le_pow ((Nat.pow_le_pow_iff_left hw.ne').mp hd))
  let m := e*(k+2)+1
  have hfull : c.base * c.U^(k+2) ≤ c.base^m := by
    unfold m
    rw [pow_succ' c.base, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _)
  change ∃ d : ℕ, c.base * c.U^(k+2) ≤ d ∧ d ∣ c.base^m ∧ d ∣ top n 7 c.p ^ w
  rw [show c.base^m = c.p^(c.u*m) by rw [Cost.base, pow_mul],
      show top n 7 c.p ^ w = c.p^(depth n 7 c.p*w) by rw [top, pow_mul]]
  rw [show c.base^m = c.p^(c.u*m) by rw [Cost.base, pow_mul]] at hfull
  rw [top, ← pow_mul] at hx
  rcases le_total (c.u*m) (depth n 7 c.p*w) with h | h
  · exact ⟨_,hfull,dvd_refl _,pow_dvd_pow _ h⟩
  · exact ⟨_,hx.le,pow_dvd_pow _ h,dvd_refl _⟩

structure Row where
  mid : Cost
  side : Cost
  other : Cost
  x : ℕ
  y : ℕ
  z : ℕ
  M : ℕ
  N : ℕ
  E : ℕ
  G : ℕ
  H : ℕ
  t : ℕ
  L : ℕ

def Row.A (r : Row) := r.mid.base
def Row.B (r : Row) := r.side.base * r.other.base

def Row.numeric (r : Row) : Prop :=
  Pade.Ten.blockSeed r.A r.B 1 r.A r.B r.mid.U (r.side.U * r.other.U)
    r.x r.y r.z r.M r.N r.E r.G r.H r.t r.L ∧
  r.H^r.t ≤ (2^524288)^2 ∧ r.mid.ok r.H (r.x+r.z) 2 ∧
  r.side.ok r.H (r.x+r.y) 1 ∧ r.other.ok r.H (r.x+r.y) 1

instance (r : Row) : Decidable r.numeric := by
  unfold Row.numeric
  infer_instance

def Row.cap (r : Row) (n : ℕ) : Prop :=
  Ten.level n 7 r.mid.p ≤ r.mid.a + r.mid.b ∨
  Ten.level n 7 r.side.p ≤ r.side.a + r.side.b ∨
  Ten.level n 7 r.other.p ≤ r.other.a + r.other.b

theorem Row.sound {n : ℕ} (r : Row) (hn : 2^524288 ≤ n)
    (hm : top n 7 r.mid.p ∣ n-1)
    (hs : top n 7 r.side.p * top n 7 r.other.p ∣ n*(n-2))
    (h : r.numeric)
    (hc : ∀ k s : ℕ, r.t ≤ k → s ≤ 1 →
      Pade.Slot.common (r.x*k) (r.y*k+s) (r.z*k) (r.L^k) r.A r.B 1) :
    r.cap n := by
  obtain ⟨hseed,hH,hm',hs',ho'⟩ := h
  unfold Row.cap
  by_contra! hu
  obtain ⟨h1,h2,h3⟩ := hu
  obtain ⟨u,hu,huA,huX⟩ := contributes hn (by decide) hm' h1
  obtain ⟨v,hv,hvB,hvY⟩ := contributes hn (by decide) hs' h2
  obtain ⟨w,hw,hwB,hwY⟩ := contributes hn (by decide) ho' h3
  rw [pow_one] at hvY hwY
  have hX := huX.trans (pow_dvd_pow_of_dvd hm 2)
  have hY := (mul_dvd_mul hvY hwY).trans hs
  have he : (n-1)^2 = n*(n-2)+1 := by
    have hh : 2 ≤ n := by omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [show 2+a-1 = a+1 by omega, show 2+a-2 = a by omega]
    ring
  refine Pade.Ten.not_both_dynamic hseed hc (hH.trans (Nat.pow_le_pow_left hn 2))
    (Nat.mul_pos (by omega) (by omega : 0 < n-2))
    (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 2)) (by omega) (by omega)
    hu ?_ huA ?_ hX hY
  · rw [Row.B, mul_pow, mul_mul_mul_comm]
    exact Nat.mul_le_mul hv hw
  · rw [Row.B, mul_pow]
    exact mul_dvd_mul hvB hwB

def Row.ok (r : Row) : Prop :=
  r.numeric ∧ Pade.Ten.boost r.x r.y r.z r.L r.t

instance (r : Row) : Decidable r.ok := by unfold Row.ok; infer_instance

theorem Row.bound {n : ℕ} (r : Row) (hn : 2^524288 ≤ n)
    (hm : top n 7 r.mid.p ∣ n-1)
    (hs : top n 7 r.side.p * top n 7 r.other.p ∣ n*(n-2))
    (h : r.ok) : r.cap n :=
  r.sound hn hm hs h.1 (fun _ _ hr ht => Pade.Ten.common h.2 hr ht _ _ _)

end Erdos699.Seven.DynamicAP
