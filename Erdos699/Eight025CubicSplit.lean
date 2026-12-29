module

public import Erdos699.Eight025CubicLine
public import Erdos699.Eight025CubicValue

/-!
# Excluding the cubic configuration

Dividing out the detected line gives a second polynomial vanishing
at the large point. At a simple root on the first row its value is
small and nonzero, contrary to the common divisor of the coordinates.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Cubic025

set_option Elab.async false
set_option maxHeartbeats 4000000

variable {n j t u v w : ℕ} {A B C : Tri} {e f g : ℕ}

private theorem distinct_bound {x y z : ℕ} (hy : x ≠ y) (hz : x ≠ z)
    (hx7 : x ≤ 7) (hy7 : y ≤ 7) (hz7 : z ≤ 7) :
    ((x:ℤ)-y)*((x:ℤ)-z) ≠ 0 ∧ (((x:ℤ)-y)*((x:ℤ)-z)).natAbs ≤ 49 := by
  rw [Int.natAbs_mul]
  exact ⟨mul_ne_zero (by omega) (by omega),
    Nat.mul_le_mul (by omega : ((x:ℤ)-y).natAbs ≤ 7) (by omega : ((x:ℤ)-z).natAbs ≤ 7)⟩

private theorem simple {x : ℕ} (ha : A.good t) (ht : t ≤ 7)
    (hx : x ∈ ({A.a,A.b,A.c} : Finset ℕ)) :
    A.Q x x ≠ 0 ∧ (A.Q x x).natAbs ≤ 49 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  unfold Tri.good at ha
  rcases hx with rfl|rfl|rfl
  · simpa [Tri.Q] using distinct_bound (by omega : A.a ≠ A.b) (by omega : A.a ≠ A.c)
      (by omega) (by omega) (by omega)
  · simpa [Tri.Q] using distinct_bound (by omega : A.b ≠ A.a) (by omega : A.b ≠ A.c)
      (by omega) (by omega) (by omega)
  · simpa [Tri.Q] using distinct_bound (by omega : A.c ≠ A.a) (by omega : A.c ≠ A.b)
      (by omega) (by omega) (by omega)

private theorem excluded (ho : ordering t u v w) (ha : A.good t) (hb : B.good u)
    (hef : e < f) (hf : f ≤ w) (hg : g ≤ v) (hij : 8 < j) (hj : j ≤ n/2)
    (hnj : F t u v w A B e f g n j = 0)
    (hbig : ∀ x ∈ ({A.a,A.b,A.c} : Finset ℕ), 2^100 < Nat.gcd (n-t) (j-x))
    {r z s : ℤ} (hs : 0 ≤ s ∧ s ≤ 1) (hne : (j:ℤ) ≠ r*n+z)
    (ht' : A.hit (r*t+z)) (hu' : B.hit (r*u+z))
    (hs' : F t u v w A B e f g s (r*s+z) = 0)
    (hv' : F t u v w A B e f g v (r*v+z) = 0) : False := by
  have ht : t ≤ 7 := by unfold ordering at ho; omega
  have hu : u ≤ 7 := by unfold ordering at ho; omega
  have htu : t < u := by unfold ordering at ho; omega
  have hvs : (v : ℤ) ≠ s := by unfold ordering at ho; omega
  have hst : s ≠ t := by unfold ordering at ho; omega
  have hsu : s ≠ u := by unfold ordering at ho; omega
  have hvt : (v : ℤ) ≠ t := by unfold ordering at ho; omega
  have hvu : (v : ℤ) ≠ u := by unfold ordering at ho; omega
  let c := coeff t u v w A B e f g
  have hv : eval t u A B c n (r*n+z) = 0 :=
    line_component ht' hu' hst hsu hvt hvu hvs hs' hv' n
  obtain ⟨x,hx,heq⟩ : ∃ x ∈ ({A.a,A.b,A.c} : Finset ℕ), r*t+z = x := by
    rcases ht' with h|h|h
    · exact ⟨A.a,by simp,h⟩
    · exact ⟨A.b,by simp,h⟩
    · exact ⟨A.c,by simp,h⟩
  have hxj : x ≤ j := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    unfold Tri.good at ha
    omega
  have div := derivative_dvd (by omega : t ≤ n) hxj heq hne hnj hv
  have hk : c.K ≠ 0 := leading_ne ho hef
  have hkb : c.K.natAbs ≤ 2^20 := (coeff_bound ho ha hb hef hf hg).1
  have hq := simple ha ht hx
  have hne' : c.K * (((u:ℤ)-t)*A.Q x x) ≠ 0 :=
    mul_ne_zero hk (mul_ne_zero (by omega) hq.1)
  have hle : Nat.gcd (n-t) (j-x) ≤ (c.K * (((u:ℤ)-t)*A.Q x x)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne') (Int.natAbs_dvd_natAbs.mpr div)
  rw [Int.natAbs_mul,Int.natAbs_mul] at hle
  have hm := hle.trans (Nat.mul_le_mul hkb
    (Nat.mul_le_mul (by omega : ((u:ℤ)-t).natAbs ≤ 7) hq.2))
  exact (hbig x hx).not_ge (hm.trans (by decide))

theorem impossible (ho : ordering t u v w) (ha : A.good t) (hb : B.good u) (hc : C.good v)
    (hef : e < f) (hf : f ≤ w) (hg : g ≤ v) (hij : 8 < j) (hj : j ≤ n/2)
    (hnj : F t u v w A B e f g n j = 0) (h00 : F t u v w A B e f g 0 0 = 0)
    (h1 : ∃ z : ℕ, z ≤ 1 ∧ F t u v w A B e f g 1 z = 0)
    (hvc : ∀ x ∈ ({C.a,C.b,C.c} : Finset ℕ), F t u v w A B e f g v x = 0)
    (hbig : ∀ x ∈ ({A.a,A.b,A.c} : Finset ℕ), 2^100 < Nat.gcd (n-t) (j-x)) : False := by
  obtain ⟨z,hz,h1⟩ := h1
  have ha' := hvc C.a (by simp)
  have hb' := hvc C.b (by simp)
  have hc' := hvc C.c (by simp)
  have hk := leading_ne (A:=A) (B:=B) (g:=g) ho hef
  have ht := trace_zero hk hc.1 hc.2.1 ha' hb' hc'
  have test' {X Y : ℤ} (h : F t u v w A B e f g X Y = 0) : test t u v A B C X Y = 0 :=
    test_zero hk h00 ha' hb' h
  have hm := pattern ho ha hb hc hef hf hz ht (test' h1) (test' root_e) (test' root_f)
  have go (r z s : ℤ) := excluded ho ha hb hef hf hg hij hj hnj hbig (r:=r) (z:=z) (s:=s)
  have hroot {x : ℤ} (hx : C.hit x) : F t u v w A B e f g v x = 0 := by
    rcases hx with rfl|rfl|rfl <;> assumption
  rcases hm with ⟨p,q,r⟩ | ⟨p,q,r⟩ | ⟨rfl,p,q,r⟩ | ⟨rfl,p,q,r⟩
  · exact go (r:=0) (z:=0) (s:=0) (by omega) (by omega) (by simpa using p)
      (by simpa using q) (by simpa using h00) (by simpa using hroot r)
  · exact go (r:=1) (z:=0) (s:=0) (by omega) (by omega) (by simpa using p)
      (by simpa using q) (by simpa using h00) (by simpa using hroot r)
  · exact go (r:=0) (z:=1) (s:=1) (by omega) (by omega) (by simpa using p)
      (by simpa using q) (by simpa using h1) (by simpa using hroot r)
  · exact go (r:=1) (z:= -1) (s:=1) (by omega) (by omega)
      (by simpa [sub_eq_add_neg] using p) (by simpa [sub_eq_add_neg] using q)
      (by simpa using h1) (by simpa [sub_eq_add_neg] using hroot r)

end Erdos699.Peaks.Eight.Cubic025
