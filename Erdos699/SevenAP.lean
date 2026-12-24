module

public import Erdos699.TenTail

/-!
# Joint bound for three powers on an arithmetic progression

The middle power divides n−1, so its square divides (n−1)².
The two other powers divide the two factors of n(n−2). These
integers differ by one, allowing a single approximation to constrain
all three powers. The height supplied to the approximation is n².
-/

@[expose] public section
namespace Erdos699.Seven.AP
open Peaks Peaks.Slots

structure Cost where
  p : ℕ
  u : ℕ
  step : ℕ
  a : ℕ
  b : ℕ

def Cost.base (c : Cost) := c.p^c.u

def Cost.block (c : Cost) := c.p^c.step

def Cost.ok (c : Cost) (H e w : ℕ) : Prop :=
  0 < c.p ∧ c.step ≤ c.u*e ∧ (c.block^2400)^2 ≤ H^(c.a*w) ∧
    (c.p^(2*c.step+c.u))^2400 ≤ (2^524288)^(c.b*w)

instance (c : Cost) (H e w : ℕ) : Decidable (c.ok H e w) := by
  unfold Cost.ok
  infer_instance

set_option exponentiation.threshold 7000000

private theorem block_dvd {H e w : ℕ} {c : Cost} (h : c.ok H e w) :
    c.block ∣ c.base^e := by
  unfold Cost.block Cost.base
  rw [← pow_mul]
  exact pow_dvd_pow _ h.2.1

private theorem contributes {n H e w : ℕ} {c : Cost} (hn : 2^524288 ≤ n)
    (hw : 0 < w) (hc : c.ok H e w) (hl : c.a+c.b < Ten.level n 7 c.p) :
    c.base * c.block^(Nat.log H (n^2)+2) ∣ top n 7 c.p ^ w := by
  obtain ⟨hp,_,h₁,h₂⟩ := hc
  have hn0 : 0 < n := by omega
  let k := Nat.log H (n^2)
  have hmain : (c.block^2400)^k ≤ n^(c.a*w) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    apply (Nat.pow_le_pow_left h₁ k).trans
    rw [← pow_mul, Nat.mul_comm _ k, pow_mul, ← pow_mul n, Nat.mul_comm (c.a*w), pow_mul n]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self H (pow_pos hn0 2).ne') _
  have hbound : (c.base * c.block^(k+2))^2400 ≤ (n^(c.a+c.b))^w := by
    calc
      _ = (c.block^2400)^k * (c.p^(2*c.step+c.u))^2400 := by
        unfold Cost.base Cost.block
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
      _ ≤ n^(c.a*w) * n^(c.b*w) := Nat.mul_le_mul hmain (h₂.trans (Nat.pow_le_pow_left hn _))
      _ = _ := by rw [← pow_add, ← add_mul, pow_mul]
  have hx : c.base * c.block^(k+2) < top n 7 c.p ^ w := by
    by_contra! hu
    have hd := (Nat.pow_le_pow_left hu 2400).trans hbound
    rw [← pow_mul, Nat.mul_comm w, pow_mul] at hd
    exact (not_le_of_gt hl) (Nat.clog_le_of_le_pow ((Nat.pow_le_pow_iff_left hw.ne').mp hd))
  unfold Cost.base Cost.block top at hx ⊢
  rw [← pow_mul, ← pow_add, ← pow_mul] at hx ⊢
  exact pow_dvd_pow _ (le_of_not_gt fun h =>
    (not_le_of_gt hx) (Nat.pow_le_pow_right hp h.le))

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
  Pade.Ten.blockSeed r.A r.B 1 r.A r.B r.mid.block (r.side.block * r.other.block)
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
  have hX := (contributes hn (by decide) hm' h1).trans (pow_dvd_pow_of_dvd hm 2)
  have hv := mul_dvd_mul (contributes hn (by decide) hs' h2) (contributes hn (by decide) ho' h3)
  rw [mul_mul_mul_comm, ← mul_pow, pow_one, pow_one] at hv
  have hY := hv.trans hs
  have he : (n-1)^2 = n*(n-2)+1 := by
    have hh : 2 ≤ n := by omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hh
    rw [show 2+a-1 = a+1 by omega, show 2+a-2 = a by omega]
    ring
  have hV : r.side.block * r.other.block ∣ r.B^(r.x+r.y) := by
    rw [Row.B, mul_pow]
    exact mul_dvd_mul (block_dvd hs') (block_dvd ho')
  exact Pade.Ten.not_both_blocks hseed (block_dvd hm') hV hc
    (hH.trans (Nat.pow_le_pow_left hn 2))
    (Nat.mul_pos (by omega) (by omega : 0 < n-2))
    (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le n 2)) (by omega) (by omega) hX hY

def Row.ok (r : Row) : Prop :=
  r.numeric ∧ Pade.Ten.boost r.x r.y r.z r.L r.t

instance (r : Row) : Decidable r.ok := by unfold Row.ok; infer_instance

theorem Row.bound {n : ℕ} (r : Row) (hn : 2^524288 ≤ n)
    (hm : top n 7 r.mid.p ∣ n-1)
    (hs : top n 7 r.side.p * top n 7 r.other.p ∣ n*(n-2))
    (h : r.ok) : r.cap n :=
  r.sound hn hm hs h.1 (fun _ _ hr ht => Pade.Ten.common h.2 hr ht _ _ _)

end Erdos699.Seven.AP
