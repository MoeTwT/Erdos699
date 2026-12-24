module

public import Erdos699.SevenSquareForms
public import Erdos699.TenTail

/-!
# Keeping the middle power in the difference of two squares

Here the powers of 2, 3 and 5 divide n, n−1 and n−2 respectively.
The two endpoints give the squares X and Y. The factor 3 in 128−125
allows a power of 3 from the difference X−Y = 4(n−1) to enter the
same divisibility bound.
-/

@[expose] public section
namespace Erdos699.Seven.Square
open Peaks Peaks.Slots Pade Pade.FloorRatio

structure Layer where
  step : ℕ
  a : ℕ
  b : ℕ

def Layer.valid (c : Layer) (p u w H : ℕ) : Prop :=
  (p^c.step)^2400 ≤ H^(c.a*w) ∧ (p^(2*c.step+u))^2400 ≤ (2^524288)^(c.b*w)

instance (c : Layer) (p u w H : ℕ) : Decidable (c.valid p u w H) := by
  unfold Layer.valid
  infer_instance

set_option exponentiation.threshold 7000000

private theorem contributes {n H w p u : ℕ} {c : Layer} (hn : 2^524288 ≤ n)
    (hp : 0 < p) (hw : 0 < w) (hc : c.valid p u w H) (hl : c.a+c.b < Ten.level n 7 p) :
    p^u * (p^c.step)^(Nat.log H n+2) ∣ top n 7 p ^ w := by
  obtain ⟨h₁,h₂⟩ := hc
  have hn0 : 0 < n := by omega
  let k := Nat.log H n
  have hmain : ((p^c.step)^2400)^k ≤ n^(c.a*w) := by
    apply (Nat.pow_le_pow_left h₁ k).trans
    rw [← pow_mul, Nat.mul_comm _ k, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self H hn0.ne') _
  have hbound : (p^u * (p^c.step)^(k+2))^2400 ≤ (n^(c.a+c.b))^w := by
    calc
      _ = ((p^c.step)^2400)^k * (p^(2*c.step+u))^2400 := by
        simp only [← pow_mul, ← pow_add]
        congr 1
        ring
      _ ≤ n^(c.a*w) * n^(c.b*w) := Nat.mul_le_mul hmain (h₂.trans (Nat.pow_le_pow_left hn _))
      _ = _ := by rw [← pow_add, ← add_mul, pow_mul]
  have hx : p^u * (p^c.step)^(k+2) < top n 7 p ^ w := by
    by_contra! hu
    have hd := (Nat.pow_le_pow_left hu 2400).trans hbound
    rw [← pow_mul, Nat.mul_comm w, pow_mul] at hd
    exact (not_le_of_gt hl) (Nat.clog_le_of_le_pow ((Nat.pow_le_pow_iff_left hw.ne').mp hd))
  unfold top at hx ⊢
  rw [← pow_mul, ← pow_add, ← pow_mul] at hx ⊢
  exact pow_dvd_pow _ (le_of_not_gt fun h =>
    (not_le_of_gt hx) (Nat.pow_le_pow_right hp h.le))

structure Row where
  two : Layer
  three : Layer
  five : Layer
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
  pos : List ℕ
  neg : List ℕ

def Row.ok (r : Row) : Prop :=
  Progression.seed 128 125 3 (2^r.two.step) (5^r.five.step) (3^r.three.step)
    r.x r.y r.z r.M r.N r.E r.G r.H r.L ∧
  r.H^r.t ≤ 2^524288 ∧ r.two.valid 2 7 2 r.H ∧ r.three.valid 3 0 1 r.H ∧
  r.five.valid 5 3 2 r.H ∧ test r.x r.y r.z r.pos r.neg = true ∧
  test r.z r.y r.x r.pos r.neg = true ∧ ratio r.pos r.neg r.y r.L r.t

instance (r : Row) : Decidable r.ok := by unfold Row.ok; infer_instance

def Row.cap (r : Row) (n : ℕ) : Prop :=
  Ten.level n 7 2 ≤ r.two.a + r.two.b ∨ Ten.level n 7 3 ≤ r.three.a + r.three.b ∨
    Ten.level n 7 5 ≤ r.five.a + r.five.b

theorem Row.bound {n : ℕ} (r : Row) (hn : 2^524288 ≤ n)
    (h2 : top n 7 2 ∣ n) (h3 : top n 7 3 ∣ n-1) (h5 : top n 7 5 ∣ n-2)
    (h : r.ok) : r.cap n := by
  obtain ⟨hseed,hH,hu,hv,hw,ht,hs,hg⟩ := h
  unfold Row.cap
  by_contra! he
  obtain ⟨a,b,c⟩ := he
  have hX := (contributes hn (by decide) (by decide) hu a).trans (pow_dvd_pow_of_dvd h2 2)
  have hY := (contributes hn (by decide) (by decide) hw c).trans (pow_dvd_pow_of_dvd h5 2)
  have hd := contributes hn (by decide) (by decide) hv b
  rw [pow_zero, one_mul, pow_one] at hd
  have hge : 2 < n := by omega
  have hrel : ((↑((n-2)^2 : ℕ) : ℤ) - ↑(n^2 : ℕ)) = -4*↑(n-1 : ℕ) := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hgap : (↑((3^r.three.step)^(Nat.log r.H n+2) : ℕ) : ℤ) ∣
      (↑((n-2)^2 : ℕ) : ℤ) - ↑(n^2 : ℕ) := by
    rw [hrel]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd.trans h3) _
  have hxy : n^2 ≤ (n-2)^2 + 4*n := by
    have hcut : n = n-2 + 2 := (Nat.sub_add_cancel (by omega : 2 ≤ n)).symm
    calc
      n^2 = (n-2+2)^2 := congrArg (fun k : ℕ => k^2) hcut
      _ ≤ (n-2)^2 + 4*n := by nlinarith only [hcut]
  have hyx : (n-2)^2 ≤ n^2 + 4*n :=
    (Nat.pow_le_pow_left (Nat.sub_le n 2) _).trans (Nat.le_add_right _ _)
  exact Progression.not_all hseed
    (fun _ _ hr hk => Progression.common ht hs hg hr hk _ _ _)
    (hH.trans hn) (pow_pos (by omega : 0 < n-2) 2) (Nat.pow_le_pow_left (Nat.sub_le n 2) _)
    hxy hyx hX hY hgap

end Erdos699.Seven.Square
