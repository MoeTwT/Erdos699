module

public import Erdos699.EightGrowth
public import Erdos699.EightStagger
import Erdos699.EightEarlyGridBounds

/-!
# Classifying the four normalized depths by three differences of pair sums

The sum of the four depths has a uniform lower bound. To compare two rows,
pair each two-element subset with its complement. The three differences
control the loss on taking coordinatewise minima. For a singleton the
relevant bound uses all three differences, each with a factor of one fourth.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight
open Finset Nine

set_option maxHeartbeats 1600000
set_option maxRecDepth 40000
set_option exponentiation.threshold 1000000000

def pairedBounds (x : Quad) : Prop :=
  2470584 ≤ x.sum ∧
  x.a + x.b ≤ 1632611 ∧ x.a + x.c ≤ 1609109 ∧ x.a + x.d ≤ 1664957 ∧
  x.b + x.c ≤ 1598079 ∧ x.b + x.d ≤ 1878019 ∧ x.c + x.d ≤ 1598909

theorem paired_bounds {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    pairedBounds (levels n) := by
  have hn14 : 14 ≤ n := by omega
  have h := levels_max (n:=n) (le_trans (by decide : 9 ≤ 14) hn14)
  have hn := large hij hj hbad
  refine ⟨growth_sum hij hj hbad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Quad.LE, levels, Quad.pack] at h ⊢
  · have h0 := Grid.edge (p:=2) (q:=3) (u:=902612) (v:=617533) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h1 := Grid.edge (p:=2) (q:=3) (u:=710080) (v:=716066) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h2 := Grid.edge (p:=2) (q:=3) (u:=632612) (v:=911987) hn hn14
      (by decide) (by decide) (by decide +kernel)
    clear hn
    omega
  · have h0 := Grid.edge (p:=2) (q:=5) (u:=942080) (v:=604985) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h1 := Grid.edge (p:=2) (q:=5) (u:=885112) (v:=639951) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h2 := Grid.edge (p:=2) (q:=5) (u:=800112) (v:=714513) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h3 := Grid.edge (p:=2) (q:=5) (u:=720112) (v:=794565) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h4 := Grid.edge (p:=2) (q:=5) (u:=647612) (v:=880894) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h5 := Grid.edge (p:=2) (q:=5) (u:=609110) (v:=938298) hn hn14
      (by decide) (by decide) (by decide +kernel)
    clear hn
    omega
  · have h0 := Grid.edge (p:=2) (q:=7) (u:=933110) (v:=664958) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h1 := Grid.edge (p:=2) (q:=7) (u:=734080) (v:=696629) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h2 := Grid.edge (p:=2) (q:=7) (u:=630105) (v:=883253) hn hn14
      (by decide) (by decide) (by decide +kernel)
    clear hn
    omega
  · have h0 := Grid.edge (p:=3) (q:=5) (u:=822612) (v:=565526) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h1 := Grid.edge (p:=3) (q:=5) (u:=677612) (v:=774780) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h2 := Grid.edge (p:=3) (q:=5) (u:=598080) (v:=884654) hn hn14
      (by decide) (by decide) (by decide +kernel)
    clear hn
    omega
  · have h0 := Grid.edge (p:=3) (q:=7) (u:=934225) (v:=869999) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h1 := Grid.edge (p:=3) (q:=7) (u:=883713) (v:=919588) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h2 := Grid.edge (p:=3) (q:=7) (u:=878020) (v:=971622) hn hn14
      (by decide) (by decide) (by decide +kernel)
    clear hn
    omega
  · have h0 := Grid.edge (p:=5) (q:=7) (u:=918080) (v:=598910) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h1 := Grid.edge (p:=5) (q:=7) (u:=795112) (v:=680245) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h2 := Grid.edge (p:=5) (q:=7) (u:=625112) (v:=755098) hn hn14
      (by decide) (by decide) (by decide +kernel)
    have h3 := Grid.edge (p:=5) (q:=7) (u:=395110) (v:=957203) hn hn14
      (by decide) (by decide) (by decide +kernel)
    clear hn
    omega

open Stagger

def axes (x : Quad) : ℕ × ℕ × ℕ :=
  (x.a + x.c + 1285454 - (x.b + x.d),
   x.a + x.b + 777672 - (x.c + x.d),
   x.b + x.c + 949768 - (x.a + x.d))

theorem covered {x : Quad} (h : pairedBounds x) :
    ∃ t, good (axes x).1 (axes x).2.1 (axes x).2.2 t := by
  simp only [pairedBounds, Quad.sum] at h
  apply cover <;> simp only [axes] <;> omega

noncomputable def pairedProfile (x : Quad) : ℕ × ℕ × ℕ := by
  classical
  exact if h : pairedBounds x then Classical.choose (covered h) else (0,0,0)

private theorem profile_good {x : Quad} (h : pairedBounds x) :
    good (axes x).1 (axes x).2.1 (axes x).2.2 (pairedProfile x) := by
  unfold pairedProfile
  rw [dite_eq_left h]
  exact Classical.choose_spec (covered h)

theorem paired_profile_mem {x : Quad} (h : pairedBounds x) :
    pairedProfile x ∈ range 9 ×ˢ range 9 ×ˢ range 10 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := profile_good h
  exact mem_product.mpr ⟨mem_range.mpr h₁,mem_product.mpr ⟨mem_range.mpr h₂,mem_range.mpr h₃⟩⟩

/-- A shared peak for 3 and 5 restricts the last coordinate to three layers. -/
theorem collision_profile {x : Quad} (h : pairedBounds x) (hs : x.b + x.c < 1000000) :
    (pairedProfile x).2.2 < 3 := by
  have hv := (profile_good h).2.2.2.2.2.1
  have ht := h.1
  clear h
  simp only [Quad.sum, axes, err, side] at ht hv
  omega

private theorem near (x y : ℕ) : x ≤ y + err x y ∧ y ≤ x + err x y := by
  unfold err
  omega

private theorem frame {x : Quad} {t : ℕ × ℕ × ℕ}
    (hx : pairedBounds x) (hg : good (axes x).1 (axes x).2.1 (axes x).2.2 t) :
    let u := side t.2.1
    let v := center t.1 t.2.1 t.2.2
    let w := side t.2.2
    let S := x.sum
    (2*(x.a + x.b) + 777672 ≤ S + u + 120584 ∧ S + u ≤ 2*(x.a + x.b) + 777672 + 120584) ∧
    (2*(x.a + x.c) + 1285454 ≤ S + v + 120584 ∧ S + v ≤ 2*(x.a + x.c) + 1285454 + 120584) ∧
    (2*(x.b + x.c) + 949768 ≤ S + w + 120584 ∧ S + w ≤ 2*(x.b + x.c) + 949768 + 120584) ∧
    (4*x.a + 1113358 + w ≤ S + u + v + 241168 ∧ S + u + v ≤ 4*x.a + 1113358 + w + 241168) ∧
    (4*x.b + 441986 + v ≤ S + u + w + 241168 ∧ S + u + w ≤ 4*x.b + 441986 + v + 241168) ∧
    (4*x.c + 1457550 + u ≤ S + v + w + 241168 ∧ S + v + w ≤ 4*x.c + 1457550 + u + 241168) ∧
    (4*x.d + u + v + w ≤ S + 3012894 + 241168 ∧ S + 3012894 ≤ 4*x.d + u + v + w + 241168) := by
  obtain ⟨_,_,_,ha,hb,hc,hs⟩ := hg
  have h₁ := near (axes x).1 (center t.1 t.2.1 t.2.2)
  have h₂ := near (axes x).2.1 (side t.2.1)
  have h₃ := near (axes x).2.2 (side t.2.2)
  simp only [pairedBounds, Quad.sum, axes] at *
  omega

theorem paired_overlap {x y : Quad} (hx : pairedBounds x) (hy : pairedBounds y)
    (he : pairedProfile x = pairedProfile y) :
    2350000 ≤ min x.a y.a + min x.b y.b + min x.c y.c + min x.d y.d := by
  have hg := profile_good hx
  rw [he] at hg
  have hs := hx.1
  have ht := hy.1
  obtain ⟨ha,hb,hc,hd,he',hf,hg'⟩ := frame hx hg
  obtain ⟨ka,kb,kc,kd,ke,kf,kg⟩ := frame hy (profile_good hy)
  clear hx hy he hg
  simp only [Quad.sum] at *
  have ca : 2350000 ≤ x.a + x.b + y.c + y.d ∧ 2350000 ≤ y.a + y.b + x.c + x.d := by
    clear * - hs ht ha ka
    omega
  clear ha ka
  have cb : 2350000 ≤ x.a + y.b + x.c + y.d ∧ 2350000 ≤ y.a + x.b + y.c + x.d := by
    clear * - hs ht hb kb
    omega
  clear hb kb
  have cc : 2350000 ≤ x.a + y.b + y.c + x.d ∧ 2350000 ≤ y.a + x.b + x.c + y.d := by
    clear * - hs ht hc kc
    omega
  clear hc kc
  have cd : 2350000 ≤ x.a + y.b + y.c + y.d ∧ 2350000 ≤ y.a + x.b + x.c + x.d := by
    clear * - hs ht hd kd
    omega
  clear hd kd
  have ce : 2350000 ≤ y.a + x.b + y.c + y.d ∧ 2350000 ≤ x.a + y.b + x.c + x.d := by
    clear * - hs ht he' ke
    omega
  clear he' ke
  have cf : 2350000 ≤ y.a + y.b + x.c + y.d ∧ 2350000 ≤ x.a + x.b + y.c + x.d := by
    clear * - hs ht hf kf
    omega
  clear hf kf
  have cg : 2350000 ≤ y.a + y.b + y.c + x.d ∧ 2350000 ≤ x.a + x.b + x.c + y.d := by
    clear * - hs ht hg' kg
    omega
  clear hg' kg
  omega

end Erdos699.Peaks.Eight
