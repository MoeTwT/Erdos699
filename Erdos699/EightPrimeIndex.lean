module

public import Erdos699.EightPrimeIndexRamp
public import Erdos699.EightRowFactors
import Erdos699.EightEarlyWeighted
import Erdos699.EightAPBridge

/-!
# A large prime shared with a shifted row at each endpoint

Outside the collision, the four row weights are bounded in some order
by 9, 8, 7 and 5. The bound on their scalar product follows from the
pair, triple and total estimates and the two weighted bounds for 3 and 7.
In the collision the powers of 3 and 5 both divide n−1.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Slots Nine Finset

set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 1000000000

namespace PrimeIndex

private def caps : List Quad :=
  [⟨5,7,8,9⟩, ⟨5,7,9,8⟩, ⟨5,8,7,9⟩, ⟨5,8,9,7⟩, ⟨5,9,7,8⟩, ⟨5,9,8,7⟩,
   ⟨7,5,8,9⟩, ⟨7,5,9,8⟩, ⟨8,5,7,9⟩, ⟨8,5,9,7⟩, ⟨9,5,7,8⟩, ⟨9,5,8,7⟩,
   ⟨7,8,5,9⟩, ⟨7,9,5,8⟩, ⟨8,7,5,9⟩, ⟨8,9,5,7⟩, ⟨9,7,5,8⟩, ⟨9,8,5,7⟩,
   ⟨7,8,9,5⟩, ⟨7,9,8,5⟩, ⟨8,7,9,5⟩, ⟨8,9,7,5⟩, ⟨9,7,8,5⟩, ⟨9,8,7,5⟩]

private theorem checked : ∀ w ∈ concentrated, (w.map weight).sum ≤ 36 ∧
    (w = ⟨2,1,1,0⟩ ∨ ∃ v ∈ caps, (w.map weight).LE v) := by
  decide +kernel

private theorem cap_bound {v z : Quad} (hv : v ∈ caps)
    (hp : pairedBounds z) (hm : z.LE ⟨999999,999999,999999,999999⟩)
    (hs : z.sum ≤ 2928084)
    (ht : z.a+z.c+z.d ≤ 2318000) (hu : z.a+z.b+z.c ≤ 2322000)
    (hw : 9*z.a+10*z.b+5*z.c+10*z.d ≤ 25330000 ∧
          5*z.a+10*z.b+9*z.c+10*z.d ≤ 25330000) :
    v.dot z ≤ 21999000 := by
  simp only [pairedBounds, Quad.LE, Quad.sum] at hp hm hs
  simp only [caps, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Quad.dot]; omega

theorem upper {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p) :
    let w := (Quad.pack pos).map weight
    w.dot (levels n) + w.sum + 4 < 22000000 := by
  let w := (Quad.pack pos).map weight
  obtain ⟨hs,he⟩ := checked _ (concentrated_cover hij hj hbad ht hd)
  have hm := levels_max (by omega : 9 ≤ n)
  have hdot : w.dot (levels n) ≤ 21999000 := by
    rcases he with hc|⟨v,hv,hw⟩
    · have h3 := ninth_dvd hij hj hbad (p:=3) (by decide) (ht 3) (hd 3)
      have h5 := ninth_dvd hij hj hbad (p:=5) (by decide) (ht 5) (hd 5)
      rw [show pos 3 = 1 from congrArg Quad.b hc] at h3
      rw [show pos 5 = 1 from congrArg Quad.c hc] at h5
      have hbc : (levels n).b + (levels n).c < 1000000 := by
        have hl := collision_low (i:=9) (s:={3,5}) (by omega : 1 < n)
          (by decide : 0 < 1000000) (by decide)
          (by
            intro p hp
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl|rfl
            · exact h3
            · exact h5)
        simpa only [sum_insert (by decide : 3 ∉ ({5} : Finset ℕ)), sum_singleton,
          levels, Quad.pack] using hl
      have hw' : w = ⟨8,9,9,5⟩ := by unfold w; rw [hc]; rfl
      have had := (paired_bounds hij hj hbad).2.2.2.1
      rw [hw']
      simp only [Quad.dot, Quad.LE] at hm ⊢
      omega
    · have hle : w.dot (levels n) ≤ v.dot (levels n) := by
        simpa only [Quad.dot, Nat.mul_comm, w] using Quad.dot_mono (levels n) hw
      refine hle.trans ?_
      have hn14 : 14 ≤ n := by omega
      have hn := large hij hj hbad
      have tr := triples_sharp hn hn14
      have heq (p : ℕ) (hp : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
        unfold low levelAt top
        rw [ninth_eq hij hj hbad hp (ht p) (hd p)]
      dsimp only at tr
      rw [heq 2 (by decide), heq 3 (by decide), heq 5 (by decide), heq 7 (by decide)] at tr
      exact cap_bound hv (paired_bounds hij hj hbad) hm (sum_sharp hn hn14)
        tr.2.2.1 tr.1 (weighted_37 hn hn14)
  change w.sum ≤ 36 at hs
  change w.dot (levels n) + w.sum + 4 < 22000000
  omega

end PrimeIndex

/-- Each endpoint contains a large prime dividing one of the seven shifted factors. -/
theorem endpoint_shift_prime {n j x : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hx : x = j ∨ x = n-j) :
    ∃ p s : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ x ∧ 1 ≤ s ∧ s < 8 ∧ p ∣ n-s := by
  by_contra h
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 8) n p
  exact (PrimeIndex.upper hij hj hbad ht hd).not_ge (PrimeIndex.ramp hij hj hbad hx h ht hd)

end Erdos699.Peaks.Eight
