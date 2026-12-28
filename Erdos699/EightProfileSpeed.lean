module

public import Erdos699.EightAffineCount
import all Erdos699.EightAbsProfile
import all Erdos699.EightGrowth

/-!
# Growth of two exceptional rows in the same staggered cell

We use the two largest reconstructed coordinates. When both powers
come from the smaller row, the pair error in the staggered grid is
smaller than the sum of the two coordinate errors. When one power comes
from the larger row, the known growth by 16/13 pays for the difference.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.ProfileSpeed
open Slots Nine Stagger ProfileCover

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1000000000

def score (a b : ℕ) :=
  if 1527400 ≤ a ∧ 1527400 ≤ b then a+b-723504 else 0

def speed (x : Quad) :=
  max (max (score x.a x.b) (score x.a x.c))
    (max (max (score x.a x.d) (score x.b x.c)) (max (score x.b x.d) (score x.c x.d)))

private def rate (x y : ℕ) := min (13*x) (16*y)

theorem coord {x : Quad} (hx : pairedBounds x) :
    (reconstructed (pairedProfile x)).LE (x.map cap) := by
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := frame hx (profile_good hx)
  have hs := hx.1
  clear hx
  simp only [Quad.sum, Quad.LE, Quad.map, cap, reconstructed] at *
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem pair {a b x y u v : ℕ} (ha : a ≤ cap x) (hb : b ≤ cap y)
    (hu : a ≤ cap u) (hv : b ≤ cap v)
    (hs : 1527400 ≤ a → 1527400 ≤ b → a+b ≤ 4*(x+y)+723504) :
    score a b * 13 ≤ 4*(rate x u + rate y v) := by
  unfold score
  split
  · rename_i h
    specialize hs h.1 h.2
    unfold rate
    unfold cap at ha hb hu hv
    omega
  · simp

private theorem pair_bound {x y : Quad} (hx : pairedBounds x) (hy : pairedBounds y)
    (he : pairedProfile x = pairedProfile y) :
    let z := fun a b => 4*(a+b)
    let a := rate x.a y.a
    let b := rate x.b y.b
    let c := rate x.c y.c
    let d := rate x.d y.d
    speed (reconstructed (pairedProfile x)) * 13 ≤
      max (max (z a b) (z a c)) (max (max (z a d) (z b c)) (max (z b d) (z c d))) := by
  obtain ⟨ha,hb,hc,hd⟩ := coord hx
  have hu := coord hy
  rw [← he] at hu
  obtain ⟨ha',hb',hc',hd'⟩ := hu
  obtain ⟨hu,hv,hw,_⟩ := frame hx (profile_good hx)
  have hs := hx.1
  simp only [Quad.sum] at hs hu hv hw
  dsimp only [speed]
  simp only [← Nat.mul_max_mul_right]
  refine max_le_max (max_le_max (pair ha hb ha' hb' ?_) (pair ha hc ha' hc' ?_))
    (max_le_max (max_le_max (pair ha hd ha' hd' ?_) (pair hb hc hb' hc' ?_))
      (max_le_max (pair hb hd hb' hd' ?_) (pair hc hd hc' hd' ?_)))
  all_goals
    clear * - hs hu hv hw
    simp only [reconstructed]
    omega

private theorem factor {m b t : ℕ} (hb : 0 < b) (h : t ≤ b^4) (hm : b^100000000 ≤ m) :
    t^1000000 ≤ m :=
  (Nat.pow_le_pow_left h 1000000).trans (by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hb (by decide)).trans hm)

theorem separation {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (he : pairedProfile (levels n) = pairedProfile (levels m)) :
    n ^ speed (reconstructed (pairedProfile (levels n))) ≤ m^4000004 := by
  have hn := large hij hj hbad
  have hn' : 0 < n := by clear * - hij hj; omega
  have hnm := Affine.separation hij hj hbad hik hk hbad' hlt he
  let w := fun p => rate (low 9 1000000 n p) (low 9 1000000 m p)
  have step (r : ℕ) (hr : r ∈ indices 8) :
      n ^ w r ≤ commonPower m n r ^ 13000000 := by
    unfold w rate
    rw [min_comm]
    exact common_lower (Finset.mem_filter.mp hr).2.pos hn' hnm le_rfl
  have ht := factor (by decide : 0 < 2) (by decide : 14 ≤ 2^4) (hn.trans hlt.le)
  have pair_step (p q : ℕ) (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hne : p ≠ q) :
      n^(4*(w p+w q)) ≤ (m^4000004)^13 := by
    have hprod := Nat.mul_le_mul (step p hp) (step q hq)
    rw [← pow_add, ← mul_pow] at hprod
    have hh := Affine.product_le hij hj hbad hik hk hbad' hlt hp hq hne
    unfold commonPower at hprod
    rw [min_comm (depth m 9 p), min_comm (depth m 9 q)] at hprod
    have h1 : (14*m)^1000000 ≤ m^1000001 := by
      rw [mul_pow, pow_succ m 1000000, Nat.mul_comm (m^1000000)]
      exact Nat.mul_le_mul_right _ ht
    calc
      _ = (n^(w p+w q))^4 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ ((14*m)^13000000)^4 := Nat.pow_le_pow_left
            (hprod.trans (Nat.pow_le_pow_left hh _)) _
      _ = ((14*m)^1000000)^52 := by rw [← pow_mul, ← pow_mul]
      _ ≤ (m^1000001)^52 := Nat.pow_le_pow_left h1 _
      _ = _ := by rw [← pow_mul, ← pow_mul]
  have bound := pair_bound (paired_bounds hij hj hbad) (paired_bounds hik hk hbad') he
  apply (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right hn' bound).trans ?_
  have liftmax {a b : ℕ} (ha : n^a ≤ (m^4000004)^13) (hb : n^b ≤ (m^4000004)^13) :
      n^max a b ≤ (m^4000004)^13 := by
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  exact liftmax (liftmax (pair_step 2 3 (by decide) (by decide) (by decide))
    (pair_step 2 5 (by decide) (by decide) (by decide)))
    (liftmax (liftmax (pair_step 2 7 (by decide) (by decide) (by decide))
      (pair_step 3 5 (by decide) (by decide) (by decide)))
      (liftmax (pair_step 3 7 (by decide) (by decide) (by decide))
        (pair_step 5 7 (by decide) (by decide) (by decide))))

end Erdos699.Peaks.Eight.ProfileSpeed
