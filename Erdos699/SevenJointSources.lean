module

public import Erdos699.SevenJointPade
public import Erdos699.SevenForest
public import Erdos699.SevenGap

/-!
# From the Padé bounds to the three peak levels

The pair estimates use both orientations of the small primes as given
by the seeds. The arithmetic progression uses n(n−2) and (n−1)².
-/

@[expose] public section
namespace Erdos699.Seven.JointPade
open Peaks Peaks.Slots

def Holds (d n : ℕ) (s : Forest.Source) : Prop :=
  s.holds (level d n 2 - 1) (level d n 3 - 1) (level d n 5 - 1)

def All (d n : ℕ) (l : List Forest.Source) : Prop :=
  Forest.satisfies (level d n 2 - 1) (level d n 3 - 1) (level d n 5 - 1) l

theorem all_cons {d n : ℕ} {s : Forest.Source} {l : List Forest.Source}
    (hs : Holds d n s) (hl : All d n l) : All d n (s::l) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact hs
  exact hl v hv

theorem all_nil (d n : ℕ) : All d n [] := by
  intro v hv
  exact (List.not_mem_nil hv).elim

def Pair.source23 (r : Pair) : Forest.Source :=
  ⟨1, 1, 0, r.right.cap, r.left.cap, 0, r.seed.C⟩

def Pair.source25 (r : Pair) : Forest.Source :=
  ⟨1, 0, 1, r.left.cap, 0, r.right.cap, r.seed.C⟩

def Pair.source35 (r : Pair) : Forest.Source :=
  ⟨0, 1, 1, 0, r.right.cap, r.left.cap, r.seed.C⟩

theorem Pair.holds23 {n d h : ℕ} (r : Pair) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hr : r.numeric d h) (hc : r.seed.common) (hp : r.left.p = 3) (hq : r.right.p = 2) :
    Holds d n r.source23 := by
  have ht := r.sound hn hn7 hr hc
  simp only [Holds, Forest.Source.holds, source23, Cost.value, hp, hq, one_mul,
    zero_mul, min_self, add_zero] at ht ⊢
  rwa [add_comm]

theorem Pair.holds25 {n d h : ℕ} (r : Pair) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hr : r.numeric d h) (hc : r.seed.common) (hp : r.left.p = 2) (hq : r.right.p = 5) :
    Holds d n r.source25 := by
  have ht := r.sound hn hn7 hr hc
  simpa only [Holds, Forest.Source.holds, source25, Cost.value, hp, hq, one_mul,
    zero_mul, min_self, add_zero] using ht

theorem Pair.holds35 {n d h : ℕ} (r : Pair) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hr : r.numeric d h) (hc : r.seed.common) (hp : r.left.p = 5) (hq : r.right.p = 3) :
    Holds d n r.source35 := by
  have ht := r.sound hn hn7 hr hc
  simp only [Holds, Forest.Source.holds, source35, Cost.value, hp, hq, one_mul,
    zero_mul, min_self, zero_add] at ht ⊢
  rwa [add_comm]

def AP.source201 (r : AP) : Forest.Source :=
  ⟨1, 1, 2, r.left.cap, r.right.cap, r.mid.cap, r.seed.C⟩

def AP.source120 (r : AP) : Forest.Source :=
  ⟨2, 1, 1, r.mid.cap, r.left.cap, r.right.cap, r.seed.C⟩

private theorem AP.middle {n d h : ℕ} (r : AP) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hm : top n 7 r.mid.p ∣ n-1)
    (hl : top n 7 r.left.p ∣ n-2) (hr : top n 7 r.right.p ∣ n)
    (hnr : r.numeric d h) (hc : r.seed.common) :
    r.mid.value d n 2 + (r.left.value d n 1 + r.right.value d n 1) < r.seed.C := by
  have he : (n-1)^2 = (n-2)*n+1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
    rw [show 2+a-1 = a+1 by omega, show 2+a-2 = a by omega]
    ring
  exact r.sound hn (Nat.mul_pos (by omega : 0 < n-2) (by omega : 0 < n))
    (by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le n 2)) (by omega) (by omega)
    (pow_dvd_pow_of_dvd hm 2) (mul_dvd_mul hl hr) hnr hc

theorem AP.holds201 {n d h : ℕ} (r : AP) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hs : AtSlots n 2 0 1) (hr : r.numeric d h) (hc : r.seed.common)
    (hp : r.mid.p = 5) (hq : r.left.p = 2) (hu : r.right.p = 3) :
    Holds d n r.source201 := by
  have ht := r.middle hn hn7 (by rw [hp]; exact hs.2.2) (by rw [hq]; exact hs.1)
    (by rw [hu]; exact hs.2.1) hr hc
  simp only [Holds, Forest.Source.holds, source201, Cost.value, hp, hq, hu, one_mul] at ht ⊢
  rwa [add_comm]

theorem AP.holds120 {n d h : ℕ} (r : AP) (hn : 2^h ≤ n) (hn7 : 7 ≤ n)
    (hs : AtSlots n 1 2 0) (hr : r.numeric d h) (hc : r.seed.common)
    (hp : r.mid.p = 2) (hq : r.left.p = 3) (hu : r.right.p = 5) :
    Holds d n r.source120 := by
  have ht := r.middle hn hn7 (by rw [hp]; exact hs.1) (by rw [hq]; exact hs.2.1)
    (by rw [hu]; exact hs.2.2) hr hc
  simpa only [Holds, Forest.Source.holds, source120, Cost.value, hp, hq, hu,
    one_mul, add_assoc] using ht

end Erdos699.Seven.JointPade
