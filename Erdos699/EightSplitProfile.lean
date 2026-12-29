module

public import Erdos699.EightSplitBounds
public import Erdos699.EightSplitSieve

/-!
# A larger-sieve bound for each profile, independent of the placement
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Nine _root_.Erdos699.Peaks.Eight.Span ProfileSpeed.Refined Erdos699.CyclicEight Finset

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000

private def base (t : ℕ) := 840/(t+1)

private def weights : List Quad := [
  ⟨840,420,280,210⟩,
  ⟨840,420,210,280⟩,
  ⟨840,280,420,210⟩,
  ⟨840,280,210,420⟩,
  ⟨840,210,420,280⟩,
  ⟨840,210,280,420⟩,
  ⟨420,840,280,210⟩,
  ⟨420,840,210,280⟩,
  ⟨420,280,840,210⟩,
  ⟨420,280,210,840⟩,
  ⟨420,210,840,280⟩,
  ⟨420,210,280,840⟩,
  ⟨280,840,420,210⟩,
  ⟨280,840,210,420⟩,
  ⟨280,420,840,210⟩,
  ⟨280,420,210,840⟩,
  ⟨280,210,840,420⟩,
  ⟨280,210,420,840⟩,
  ⟨210,840,420,280⟩,
  ⟨210,840,280,420⟩,
  ⟨210,420,840,280⟩,
  ⟨210,420,280,840⟩,
  ⟨210,280,840,420⟩,
  ⟨210,280,420,840⟩]

private theorem base_majorants :
    ∀ q ∈ placements68, q.LE ⟨7,7,7,7⟩ ∧
      ∃ z ∈ weights, (q.map base).LE z := by decide +kernel

private theorem top_sums {z x : Quad} (hz : z ∈ weights) :
    z.dot x ≤ 210*x.sum + (420*high x + 140*pair x + 70*triple x) := by
  have ha : x.a ≤ high x := (le_max_left _ _).trans (le_max_left _ _)
  have hb : x.b ≤ high x := (le_max_right _ _).trans (le_max_left _ _)
  have hc : x.c ≤ high x := (le_max_left _ _).trans (le_max_right _ _)
  have hd : x.d ≤ high x := (le_max_right _ _).trans (le_max_right _ _)
  have hp : max (max (x.a+x.b) (x.a+x.c))
      (max (max (x.a+x.d) (x.b+x.c)) (max (x.b+x.d) (x.c+x.d))) ≤ pair x := le_rfl
  have ht : max (max (x.a+x.b+x.c) (x.a+x.b+x.d)) (max (x.a+x.c+x.d) (x.b+x.c+x.d)) ≤
      triple x := le_rfl
  simp only [max_le_iff] at hp ht
  simp only [weights, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Quad.dot, Quad.sum]; omega

private theorem identity {R t : ℕ} (hr : 8 ≤ R) (ht : t ≤ 7) : w R t + 840 = R * base t := by
  have h : 105 ≤ base t :=
    (show ∀ t ∈ range 8, 105 ≤ base t by decide +kernel) t (mem_range.mpr (by omega))
  exact Nat.sub_add_cancel (show 840 ≤ R*base t from Nat.mul_le_mul hr h)

private theorem mass_eq {R : ℕ} (hr : 8 ≤ R) :
    (∑ t ∈ range 8, w R t) = 2283*R-6720 := by
  have h : (∑ t ∈ range 8, (w R t+840)) = ∑ t ∈ range 8, R*base t :=
    sum_congr rfl fun t ht => identity hr (Nat.le_of_lt_succ (mem_range.mp ht))
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum,
    show (∑ t ∈ range 8, base t) = 2283 by decide +kernel] at h
  omega

private theorem weighted_peak {R : ℕ} (hr : 8 ≤ R) {q x : Quad} (hq : q ∈ placements68) :
    (q.map (w R)).dot x + 840*x.sum ≤
      R*(210*x.sum + (420*high x + 140*pair x + 70*triple x)) ∧
    (q.map (w R)).sum ≤ 1750*R := by
  obtain ⟨hq',z,hz,hsub⟩ := base_majorants _ hq
  have hd : (q.map base).dot x ≤ z.dot x := by
    simpa only [Quad.dot, Nat.mul_comm] using Quad.dot_mono x hsub
  have hs : (q.map base).sum ≤ 1750 := by
    have hz' := (show ∀ z ∈ weights, z.sum = 1750 by decide +kernel) z hz
    clear * - hz' hsub
    simp only [Quad.sum, Quad.LE] at *
    omega
  simp only [Quad.LE] at hq'
  obtain ⟨ha,hb,hc,hd'⟩ := hq'
  have h1 : (q.map (w R)).dot x + 840*x.sum = R*(q.map base).dot x := by
    simp only [Quad.dot, Quad.map, Quad.sum, Nat.mul_add, ← Nat.mul_assoc,
      ← identity hr ha, ← identity hr hb, ← identity hr hc, ← identity hr hd', Nat.add_mul]
    omega
  have h2 : (q.map (w R)).sum + 3360 = R*(q.map base).sum := by
    simp only [Quad.map, Quad.sum, Nat.mul_add, ← identity hr ha, ← identity hr hb,
      ← identity hr hc, ← identity hr hd']
    omega
  have := Nat.mul_le_mul_left R hs
  exact ⟨h1.trans_le (Nat.mul_le_mul_left R (hd.trans (top_sums hz))), by omega⟩

def bonus (t : Cell) : ℕ := 420*oneBound t + 140*twoBound t + 70*threeBound t

def gap (t : Cell) : ℕ := 1443000000 - (210*total t + bonus t + 1979)

def profileCap (t : Cell) : ℕ :=
  if gap t = 0 then 82 else min 82 (max 2 (((5880000000-840*total t)/gap t-2)/2))

private theorem algebra {R U V X Y : ℕ} (hr : 8 ≤ R) (hx : X ≤ U)
    (h : (1443*R-5880)*1000000 ≤ Y + 1750*R + 10*(2283*R-6720)/100)
    (hw : Y + 840*X ≤ R*(210*X+V)) :
    R*(1443000000-(210*U+V+1979)) ≤ 5880000000-840*U := by
  have h' := Nat.mul_le_mul_left (210*R-840) hx
  have hu := Nat.mul_le_mul_right U (by omega : 840 ≤ 210*R)
  rw [Nat.mul_assoc] at hu
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc] at h'
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm R 210]
  rw [Nat.mul_add, Nat.mul_left_comm R 210] at hw
  omega

theorem column_profileCap {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {S : Finset ℕ} (hS : ∀ x ∈ S, Allowed n x) :
    S.card ≤ 2 * profileCap (pairedProfile (levels n)) + 3 := by
  let R := S.card
  let t := pairedProfile (levels n)
  have hu := column_count hij hj hbad hS
  change R ≤ 2*profileCap t+3
  unfold profileCap
  split
  · unfold R
    omega
  next hgap =>
    have hu' : R ≤ 166 := hu
    by_cases hr : 8 ≤ R
    · have hm : residues n 3 ∈ placements68 := (cover68 hij hj hbad le_rfl (by decide)).2
      obtain ⟨he1,he2,he3,he4⟩ := profile_bounds hij hj hbad
      have hw := weighted_peak (x:=levels n) hr hm
      have he : (1443*R-5880)+(R-1)*840 = 2283*R-6720 := by omega
      have hv := weight_lower hij hj hbad hS (by omega : 0 < R) le_rfl (mass_eq hr) he
      have hb : 420*high (levels n)+140*pair (levels n)+70*triple (levels n) ≤ bonus t :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ he1)
          (Nat.mul_le_mul_left _ he2)) (Nat.mul_le_mul_left _ he3)
      have hg : R * gap t ≤ 5880000000-840*total t := algebra hr he4
        (hv.trans (Nat.add_le_add_right (Nat.add_le_add_left hw.2 _) _))
        (hw.1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)))
      have hv' := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hgap)).mpr hg
      clear * - hv' hu'
      omega
    clear * - hr hu'
    omega

end Erdos699.Peaks.Eight.SplitSieve
