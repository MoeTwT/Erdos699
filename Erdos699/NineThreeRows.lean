module

public import Erdos699.NineTriple

public import Erdos699.NineTriplePosition
public import Erdos699.NineJointCapacity

/-!
# Two simultaneous three-prime bounds

The identity 81 = 49 + 32 controls the moduli at 3, 7 and 2.
It applies at any three positions in the triangle. If the 2 and 3
positions coincide, their joint capacity already suffices.
-/

@[expose] public section
namespace Erdos699.Peaks.Nine.Three
open Slots
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000000000


private theorem any_positions {n : ℕ} (u : Data)
    (ha : u.a.p = 3) (hb : u.b.p = 7) (hc : u.c.p = 2)
    (hC : 1000000 + u.b.cap ≤ u.C) (hr : u.numeric 1000000 100000000)
    (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    u.value (low 9 1000000 n) < u.C := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  by_cases he : pos 3 = pos 2
  · have hd' : ∀ p ∈ ({2,3} : Finset ℕ), top n 9 p ∣ n-pos 2 := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hd 2
      · rw [← he]; exact hd 3
    have hu := collision_low ((ht 2).trans_le hn9) (by decide : 0 < 1000000)
      (by decide : ∀ p ∈ ({2,3} : Finset ℕ), p.Prime) hd'
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hu
    unfold Data.value
    rw [ha,hb,hc]
    clear hn
    omega
  obtain ⟨X,Y,Z,s,hX,hY,hZ,hY0,hY8,hZ8,hs,hsg⟩ :=
    Pade.Triple.positions hn9 (ht 3) (ht 7) (ht 2) he
  refine Data.sound u hr hn ?_ ?_ ?_ hY0 hY8 hZ8 hs hsg
  · rw [ha]
    exact dvd_trans (by exact_mod_cast hd 3 : (top n 9 3 : ℤ) ∣ (↑(n-pos 3) : ℤ)) hX
  · rw [hb]
    exact (hd 7).trans hY
  · rw [hc]
    exact (hd 2).trans hZ

def cut0 : Data :=
  ⟨⟨3,4,853908⟩, ⟨7,2,878873⟩, ⟨2,5,655244⟩,
   44,42,30,1000,183796,229701,
   4369881578220469991334533057512090970186102857874986468377960498233283887950645609505665190244798970763258860434925653678105796006321733247946548095656055765769688537372662786142794681299542683285772967463720462113925661893,
   97765178419742154919996284941709581809713373447314599904980923856327058930228745458862179146786642605723994860021911802408815732205282245669767924243300093433498610811203190927474984117098926093029714394945437622688852327551591,
   2454069472971818591960539739896541933664611532138579370329816273590707627690000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   182012,8053,2372470⟩

theorem checked0 : cut0.numeric 1000000 100000000 := by decide +kernel

theorem cut0_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    let f := low 9 1000000 n
    min (f 3) 853908 + min (f 7) 878873 + min (f 2) 655244 < 2372470 :=
  any_positions cut0 rfl rfl rfl (by decide +kernel) checked0 hn hn9

def cut1 : Data :=
  ⟨⟨3,4,874984⟩, ⟨7,2,904055⟩, ⟨2,5,613392⟩,
   46,38,26,1000,168172,242843,
   2803161371734974517375782538237611280859823269303232262059264298475578363788946001868105624460026042094355702118136313361466449405421016027634462148659770562563853706238721623741784357305344094706917801546185362724,
   3270348128060361256324168904302084264211181513302703979354348574927412752723838649869966704666676361234219692333609288200828370591392131956732110467870596838048506357837345484796617938387397651021426487613812298415,
   11063877174420600184252983074460957327038309095053888875434562586356373536200000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   191685,7272,2359600⟩

theorem checked1 : cut1.numeric 1000000 100000000 := by decide +kernel

theorem cut1_holds {n : ℕ} (hn : 2^100000000 ≤ n) (hn9 : 9 ≤ n) :
    let f := low 9 1000000 n
    min (f 3) 874984 + min (f 7) 904055 + min (f 2) 613392 < 2359600 :=
  any_positions cut1 rfl rfl rfl (by decide +kernel) checked1 hn hn9

end Erdos699.Peaks.Nine.Three
