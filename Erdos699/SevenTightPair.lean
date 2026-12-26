module

public import Erdos699.SevenDynamicAP

/-!
# A sharper comparison of the powers of two and three

Use r = log_H(K*n) + 1. The constant K accounts for the prefactor of
the first form, while the cost of rounding up the index is spread over
at least t blocks. The power retained at two can be chosen after all
blocks have been combined.
-/

@[expose] public section
namespace Erdos699.Seven.TightPair
open Peaks Peaks.Slots

set_option exponentiation.threshold 7000000
set_option maxHeartbeats 5000000

structure Cost where
  p : ℕ
  u : ℕ
  U : ℕ
  a : ℕ
  z : ℕ

def Cost.base (c : Cost) := c.p^c.u

def Cost.ok (c : Cost) (H K t e : ℕ) : Prop :=
  c.U ≤ c.base^e ∧ c.U^2400 * 2^c.z ≤ H^c.a ∧
    (c.base*c.U)^2400 * K^c.a ≤ (2^c.z)^t

instance (c : Cost) (H K t e : ℕ) : Decidable (c.ok H K t e) := by
  unfold Cost.ok
  infer_instance

private theorem contributes {n H K t e : ℕ} {c : Cost} (hK : 0 < K) (hn : 0 < n)
    (ht : t ≤ Nat.log H (K*n)) (hc : c.ok H K t e) (hl : c.a < Ten.level n 7 c.p) :
    ∃ d : ℕ, c.base * c.U^(Nat.log H (K*n)+1) ≤ d ∧
      d ∣ c.base^(e*(Nat.log H (K*n)+1)+1) ∧ d ∣ top n 7 c.p := by
  obtain ⟨hU,h₁,h₂⟩ := hc
  let k := Nat.log H (K*n)
  have hbound : (c.base*c.U^(k+1))^2400 ≤ n^c.a := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hK c.a)
    calc
      _ = (c.U^2400)^k * ((c.base*c.U)^2400 * K^c.a) := by
        rw [← pow_mul c.U, Nat.mul_comm 2400 k, pow_mul, ← mul_assoc, ← mul_pow, pow_succ c.U]
        rw [Nat.mul_left_comm c.base (c.U ^ k) c.U]
      _ ≤ (c.U^2400)^k * (2^c.z)^k := Nat.mul_le_mul_left _
        (h₂.trans (Nat.pow_le_pow_right (by positivity) ht))
      _ = (c.U^2400 * 2^c.z)^k := (mul_pow _ _ _).symm
      _ ≤ (H^c.a)^k := Nat.pow_le_pow_left h₁ _
      _ = (H^k)^c.a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (K*n)^c.a := Nat.pow_le_pow_left (Nat.pow_log_le_self H (Nat.mul_pos hK hn).ne') _
      _ = _ := by rw [mul_pow, Nat.mul_comm]
  have hx : c.base * c.U^(k+1) < top n 7 c.p := by
    by_contra! hfail
    exact (not_le_of_gt hl) (Nat.clog_le_of_le_pow ((Nat.pow_le_pow_left hfail 2400).trans hbound))
  let m := e*(k+1)+1
  have hfull : c.base * c.U^(k+1) ≤ c.base^m := by
    unfold m
    rw [pow_succ' c.base, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _)
  change ∃ d : ℕ, c.base * c.U^(k+1) ≤ d ∧ d ∣ c.base^m ∧ d ∣ top n 7 c.p
  rw [show c.base^m = c.p^(c.u*m) by rw [Cost.base, pow_mul], top]
  rw [show c.base^m = c.p^(c.u*m) by rw [Cost.base, pow_mul]] at hfull
  rw [top] at hx
  rcases le_total (c.u*m) (depth n 7 c.p) with h | h
  · exact ⟨_,hfull,dvd_refl _,pow_dvd_pow _ h⟩
  · exact ⟨_,hx.le,pow_dvd_pow _ h,dvd_refl _⟩

structure Row where
  left : Cost
  right : Cost
  A : ℕ
  B : ℕ
  D : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  M : ℕ
  N : ℕ
  E : ℕ
  G : ℕ
  H : ℕ
  K : ℕ
  t : ℕ
  L : ℕ

def Row.numeric (r : Row) : Prop :=
  Pade.Ten.blockSeed r.A r.B r.D r.left.base r.right.base r.left.U r.right.U
    r.x r.y r.z r.M r.N r.E r.G r.H r.t r.L ∧
  r.H^r.t ≤ 2^524288 ∧ 0 < r.K ∧ 2*(r.D^2*r.M^3) ≤ r.left.base*r.right.base*r.K ∧
  r.left.ok r.H r.K r.t (r.x+r.z) ∧ r.right.ok r.H r.K r.t (r.x+r.y)

instance (r : Row) : Decidable r.numeric := by unfold Row.numeric; infer_instance

def Row.cap (r : Row) (n : ℕ) : Prop :=
  Ten.level n 7 r.left.p ≤ r.left.a ∨ Ten.level n 7 r.right.p ≤ r.right.a

theorem Row.sound {n : ℕ} (r : Row) (hn : 2^524288 ≤ n) (h : r.numeric)
    (hc : ∀ k s : ℕ, r.t ≤ k → s ≤ 1 →
      Pade.Slot.common (r.x*k) (r.y*k+s) (r.z*k) (r.L^k) r.A r.B r.D) :
    r.cap n := by
  obtain ⟨hseed,hH,hK,hpref,h₁,h₂⟩ := h
  have hh : 1 < r.H := hseed.2.2.2.2.2.2.2.2.1
  have hn0 : 0 < n := by omega
  have ht : r.t ≤ Nat.log r.H (r.K*n) :=
    Nat.le_log_of_pow_le hh ((hH.trans hn).trans (Nat.le_mul_of_pos_left _ hK))
  unfold Row.cap
  by_contra! hfail
  obtain ⟨u,hu,huA,huX⟩ := contributes hK hn0 ht h₁ hfail.1
  obtain ⟨v,hv,hvB,hvY⟩ := contributes hK hn0 ht h₂ hfail.2
  obtain ⟨i,hi,hX⟩ := locate (by decide : 1 ≤ 7) n r.left.p
  obtain ⟨j,hj,hY⟩ := locate (by decide : 1 ≤ 7) n r.right.p
  have hy : (n-j)*r.K < r.H^(Nat.log r.H (r.K*n)+1) := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt (Nat.lt_pow_succ_log_self hh _)
  refine Pade.Ten.not_both_at hseed hc hpref (ht.trans (Nat.le_succ _)) hy (by omega)
    (by omega : n-i ≤ n-j+33) (by omega) hu hv ?_ ?_ (huX.trans hX) (hvY.trans hY)
  · exact huA.trans (pow_dvd_pow_of_dvd hseed.2.2.2.1 _)
  · exact hvB.trans (pow_dvd_pow_of_dvd hseed.2.2.2.2.1 _)

def Row.ok (r : Row) : Prop := r.numeric ∧ Pade.Ten.boost r.x r.y r.z r.L r.t

instance (r : Row) : Decidable r.ok := by unfold Row.ok; infer_instance

theorem Row.bound {n : ℕ} (r : Row) (hn : 2^524288 ≤ n) (h : r.ok) : r.cap n :=
  r.sound hn h.1 (fun _ _ hr hs => Pade.Ten.common h.2 hr hs _ _ _)

def at23 : Row :=
  ⟨⟨3,2,9^41,1828,111⟩, ⟨2,3,102*10^35,1729,105⟩,
   9,8,1,14,27,27,41,18,10725*10^24,248*10^77,24670*10^47,2048,3060,1950⟩

theorem at23_ok : at23.ok := by decide +kernel

theorem pair23 {n : ℕ} (hn : 2^524288 ≤ n) :
    Ten.level n 7 2 ≤ 1729 ∨ Ten.level n 7 3 ≤ 1828 :=
  (at23.bound hn at23_ok).symm

end Erdos699.Seven.TightPair
