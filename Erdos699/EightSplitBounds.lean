module

public import Erdos699.EightSpanSurplus
import all Erdos699.EightAbsProfile
import all Erdos699.WindowFloor
import Erdos699.EightEarlySharper
import Erdos699.LayerCaps
import Erdos699.ProjectedPowers

/-!
# Bounds for the four largest partial sums in a profile cell

Each of the three axes bounds a complementary pair difference in both
directions. Pair and triple estimates then bound the sum of all heights
inside the cell. Reinsert this bound into the same frame.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.SplitSieve
open Nine ProfileCover ProfileSpeed.Refined Stagger _root_.Erdos699.Peaks.Eight.Span

set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
set_option exponentiation.threshold 1000000000

def triple (x : Quad) :=
  max (max (x.a+x.b+x.c) (x.a+x.b+x.d)) (max (x.a+x.c+x.d) (x.b+x.c+x.d))

def total (t : Cell) : ℕ :=
  let u := side t.2.1
  let v := center t.1 t.2.1 t.2.2
  let z := side t.2.2
  let r := reconstructed t
  min 2928084 (min (min (2*1561714+777672+120584-u) (2*1524433+u+120584-777672))
    (min (min (2*1545400+1285454+120584-v) (2*1874166+v+120584-1285454))
    (min (min (2*1490125+949768+120584-z) (2*1601243+z+120584-949768))
    (min (min ((4*2230517+r.d-2470584)/3) ((4*2387999+r.c-2470584)/3))
      (min ((4*2211833+r.b-2470584)/3) ((4*2263991+r.a-2470584)/3))))))

private theorem total_le {x : Quad} (hx : pairedBounds x) (hs : x.sum ≤ 2928084)
    (hp : x.a+x.b ≤ 1561714 ∧ x.a+x.c ≤ 1545400 ∧ x.a+x.d ≤ 1601243 ∧
      x.b+x.c ≤ 1490125 ∧ x.b+x.d ≤ 1874166 ∧ x.c+x.d ≤ 1524433)
    (ht : x.a+x.b+x.c ≤ 2230517 ∧ x.a+x.b+x.d ≤ 2387999 ∧
      x.a+x.c+x.d ≤ 2211833 ∧ x.b+x.c+x.d ≤ 2263991) :
    x.sum ≤ total (pairedProfile x) := by
  obtain ⟨hu,hv,hw,_⟩ := frame hx (profile_good hx)
  obtain ⟨ha,hb,hc,hd⟩ := WindowCaps.upper hx
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hp
  obtain ⟨habc,habd,hacd,hbcd⟩ := ht
  simp only [total, le_min_iff, Quad.sum] at *
  refine ⟨hs,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · clear * - hu hab
    omega
  · clear * - hu hcd
    omega
  · clear * - hv hac
    omega
  · clear * - hv hbd
    omega
  · clear * - hw hbc
    omega
  · clear * - hw had
    omega
  · clear * - hd habc
    omega
  · clear * - hc habd
    omega
  · clear * - hb hacd
    omega
  · clear * - ha hbcd
    omega

def oneBound (t : Cell) : ℕ := min 999999 ((total t+high (reconstructed t)-2470584)/4)
def twoBound (t : Cell) : ℕ := min 1874166
  ((2*total t+pair (reconstructed t)-(2*2470584+241168))/4)
def threeBound (t : Cell) : ℕ :=
  let r := reconstructed t
  min 2387999 ((3*total t+2470584+482336-min (min r.a r.b) (min r.c r.d))/4)

private theorem triple_frame {x : Quad} (hx : pairedBounds x) (hs : x.sum ≤ 2928084) :
    let r := reconstructed (pairedProfile x)
    4*triple x + min (min r.a r.b) (min r.c r.d) ≤ 3*x.sum+2470584+482336 := by
  obtain ⟨_,_,_,ha,hb,hc,hd⟩ := frame hx (profile_good hx)
  have step {a b k : ℕ} (hu : 4*a+k ≤ 3* x.sum+2470584+482336)
      (hv : 4*b+k ≤ 3*x.sum+2470584+482336) :
      4*max a b + k ≤ 3*x.sum+2470584+482336 := by
    clear * - hu hv
    omega
  let r := reconstructed (pairedProfile x)
  change 4*triple x + min (min r.a r.b) (min r.c r.d) ≤ _
  generalize he : min (min r.a r.b) (min r.c r.d) = m
  have hm : m ≤ min (min r.a r.b) (min r.c r.d) := he.symm.le
  simp only [le_min_iff] at hm
  obtain ⟨⟨hma,hmb⟩,hmc,hmd⟩ := hm
  unfold triple
  refine step (step ?_ ?_) (step ?_ ?_)
  · clear * - hd hmd hs
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hc hmc hs
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - hb hmb hs
    simp only [r, reconstructed, Quad.sum] at *
    omega
  · clear * - ha hma hs
    simp only [r, reconstructed, Quad.sum] at *
    omega

private theorem shift1 {X T R S : ℕ} (ht : S ≤ T) (h : 4*X + 2470584 ≤ S + R) :
    X ≤ (T+R-2470584)/4 := by omega

private theorem shift2 {X T R S : ℕ} (ht : S ≤ T)
    (h : 4*X + (2*2470584+241168) ≤ 2*S + R) :
    X ≤ (2*T+R-(2*2470584+241168))/4 := by omega

private theorem shift3 {X T R S : ℕ} (ht : S ≤ T)
    (h : 4*X + R ≤ 3*S+2470584+482336) : X ≤ (3*T+2470584+482336-R)/4 := by omega

theorem profile_bounds {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    let x := levels n
    let t := pairedProfile x
    high x ≤ oneBound t ∧ pair x ≤ twoBound t ∧ triple x ≤ threeBound t ∧ x.sum ≤ total t := by
  have hx := paired_bounds hij hj hbad
  have hs := sum_sharp (large hij hj hbad) (by omega)
  have hp := ProjectedPowers.pair_of_failure hij hj hbad
  obtain ⟨habc,_,hacd,hbcd⟩ := ProjectedPowers.triple_of_failure hij hj hbad
  have habd := Layers.triple237_of_failure hij hj hbad
  have ht := total_le hx hs hp ⟨habc,habd,hacd,hbcd⟩
  have hi := levels_max (n:=n) (by omega)
  have h1 := high_frame hx
  have h2 := pair_frame hx
  have h3 := triple_frame hx hs
  refine ⟨le_min ?_ ?_,le_min ?_ ?_,le_min ?_ ?_,ht⟩
  · simp only [Quad.LE] at hi
    simp only [high, max_le_iff]
    exact ⟨⟨hi.1,hi.2.1⟩,hi.2.2⟩
  · exact shift1 ht h1
  · clear * - hp
    simp only [pair, max_le_iff]
    omega
  · exact shift2 ht h2
  · clear * - habc habd hacd hbcd
    simp only [triple, max_le_iff]
    omega
  · exact shift3 ht h3

end Erdos699.Peaks.Eight.SplitSieve
