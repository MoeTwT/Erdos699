module

public import Erdos699.NineMoreRows
import all Erdos699.NineJoint
import all Erdos699.SevenJointPade

/-!
# The full factorization of 2400 at coincident positions

When 2 and 5 peak at the same endpoint, their truncated powers divide
that single term together. The other endpoint supplies the 3-part of
2400. The middle term squared supplies the 7-part of 2401.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Coincident
open Slots Erdos699.Seven.JointPade

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1000000000

def certified (r : Seed) (a b c d : ℕ) : Prop :=
  r.numeric 1000000 2 100000000 2401 2400 (d + (a + b + c)) ∧
  (Cost.mk 2 5 a).ok r.H (r.x+r.y) 2000000 ∧
  (Cost.mk 3 1 b).ok r.H (r.x+r.y) 2000000 ∧
  (Cost.mk 5 2 c).ok r.H (r.x+r.y) 2000000 ∧
  (Cost.mk 7 4 d).ok r.H (r.x+r.z) 2000000

instance (r : Seed) (a b c d : ℕ) : Decidable (certified r a b c d) := by
  unfold certified
  infer_instance

variable {n : ℕ} {pos : ℕ → ℕ}

/-- The 2- and 5-powers use one copy of their common term. -/
theorem sound {r : Seed} {a b c d : ℕ} (hr : certified r a b c d) (hc : r.common)
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p)
    (h25 : pos 2 = pos 5) (hap : pos 2 + pos 3 = pos 7 + pos 7) :
    let f := low 9 1000000 n
    min (f 2) a + min (f 3) b + min (f 5) c + min (2 * f 7) d < r.C := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 9) hn9
  obtain ⟨hs,h2,h3,h5,h7⟩ := hr
  obtain ⟨R₂,u₂,p₂,x₂⟩ :=
    Side.produce (s := .one ⟨2,5,a⟩) (e := r.x+r.y) hn' hd hs h2
  obtain ⟨R₃,u₃,p₃,x₃⟩ :=
    Side.produce (s := .one ⟨3,1,b⟩) (e := r.x+r.y) hn' hd hs h3
  obtain ⟨R₅,u₅,p₅,x₅⟩ :=
    Side.produce (s := .one ⟨5,2,c⟩) (e := r.x+r.y) hn' hd hs h5
  obtain ⟨R₇,u₇,p₇,x₇⟩ :=
    Side.produce (s := .square ⟨7,4,d⟩) (e := r.x+r.z) hn' hd hs h7
  have hcop : Nat.Coprime R₂ R₅ :=
    Nat.Coprime.of_dvd p₂ p₅ ((by decide : Nat.Coprime (2^5) (5^2)).pow _ _)
  change R₂ ∣ n - pos 2 at x₂
  change R₃ ∣ n - pos 3 at x₃
  change R₅ ∣ n - pos 5 at x₅
  change R₇ ∣ (n - pos 7) * (n - pos 7) at x₇
  rw [← h25] at x₅
  have hY : R₂ * R₃ * R₅ ∣ (n - pos 2) * (n - pos 3) := by
    rw [Nat.mul_right_comm R₂ R₃ R₅]
    exact mul_dvd_mul (hcop.mul_dvd_of_dvd_of_dvd x₂ x₅) x₃
  have hB : R₂ * R₃ * R₅ ∣ 2400^((r.x+r.y)*(r.idx n 2+1)+1) := by
    rw [show (2400 : ℕ) = 2^5 * 3^1 * 5^2 by decide, mul_pow, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul p₂ p₃) p₅
  have lt (p : ℕ) : pos p < n := (ht p).trans_le hn9
  have lt12 (p : ℕ) : pos p < 12 := (ht p).trans (by decide)
  have hy : 0 < (n - pos 2) * (n - pos 3) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (lt 2)) (Nat.sub_pos_of_lt (lt 3))
  have hyn : (n - pos 2) * (n - pos 3) ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  have hxy := product_bound (lt 7) (lt 7) (lt 2) (lt 3) (lt12 2) (lt12 3) hap.symm
  have hyx := product_bound (lt 2) (lt 3) (lt 7) (lt 7) (lt12 7) (lt12 7) hap
  have hu := Seed.separate hn hs hc hy hyn hxy hyx (u₇.mul ((u₂.mul u₃).mul u₅)) p₇ hB x₇ hY
  rw [Nat.add_comm] at hu
  exact hu

/- The comparison involving K uses all four caps and the full 2400.
Each seed therefore has a new s. Its common-factor estimate is unchanged. -/

def seed8 : Seed := { Rows.u8.seed with s := 21035 }

theorem checked8 : certified seed8 627003 198755 582342 1802465 := by decide +kernel

theorem cut8_holds
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p)
    (h25 : pos 2 = pos 5) (hap : pos 2 + pos 3 = pos 7 + pos 7) :
    let f := low 9 1000000 n
    min (f 2) 627003 + min (f 3) 198755 + min (f 5) 582342 + min (2 * f 7) 1802465 < 2768778 :=
  sound checked8 Rows.u8_common hn hn9 ht hd h25 hap

def seed13 : Seed := { Rows.u13.seed with s := 21441 }

theorem checked13 : certified seed13 669918 212359 622200 1727455 := by decide +kernel

theorem cut13_holds
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) (ht : ∀ p, pos p < 9)
    (hd : ∀ p, top n 9 p ∣ n - pos p)
    (h25 : pos 2 = pos 5) (hap : pos 2 + pos 3 = pos 7 + pos 7) :
    let f := low 9 1000000 n
    min (f 2) 669918 + min (f 3) 212359 + min (f 5) 622200 + min (2 * f 7) 1727455 < 2762367 :=
  sound checked13 Rows.u13_common hn hn9 ht hd h25 hap

end Erdos699.Peaks.Nine.Coincident
