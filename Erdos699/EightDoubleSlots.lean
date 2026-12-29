module

public import Erdos699.EightDoubleConic
import all Erdos699.EightDoubleConic
import Mathlib.Tactic.Ring

/-! # A repeated abscissa among the simple marks -/

@[expose] public section
noncomputable section
namespace Erdos699.Peaks.Eight.Quint.Wide
open Finset MvPolynomial

set_option Elab.async false
set_option maxHeartbeats 1600000

def sectionSize (S : Finset (ℕ × ℕ)) (t : ℕ) :=
  ((range 8).filter fun i => (t,i) ∈ S).card

variable {S : Finset (ℕ × ℕ)} {t u w : ℕ}

private theorem one_slot (ht : 0 < sectionSize S t) : ∃ y, (t,y) ∈ S := by
  obtain ⟨y, hy⟩ := card_pos.mp ht
  exact ⟨y, (mem_filter.mp hy).2⟩

private theorem two_slots (ht : 1 < sectionSize S t) :
    ∃ y z, (t,y) ∈ S ∧ (t,z) ∈ S ∧ (y:ℤ) ≠ z := by
  obtain ⟨y,z,hy,hz,hne⟩ := one_lt_card_iff.mp ht
  exact ⟨y,z,(mem_filter.mp hy).2,(mem_filter.mp hz).2,by omega⟩

theorem Rich.three_rows (hS : Rich S) (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (ht : 1 < sectionSize S t) (hu : 0 < sectionSize S u) (hw : 0 < sectionSize S w) : False := by
  obtain ⟨R, hn, hd, ho, hz⟩ := hS {expPair 1 1, expPair 0 2} card_le_two
  have he : v R 1 1 = 0 := ho _ (mem_insert_self ..)
  have hf : v R 0 2 = 0 := ho _ (by simp)
  have eq (x y : ℕ) (hh : (x,y) ∈ S) :
      (v R 0 0 + v R 1 0*x + v R 2 0*(x:ℤ)^2) + v R 0 1*y = 0 := by
    have h := hz _ hh
    rw [eval_six hd, he, hf] at h
    simpa only [zero_mul, add_zero, add_right_comm (v R 0 0 + _) (v R 0 1 * _)] using h
  obtain ⟨y,z,hy,hz',hyz⟩ := two_slots ht
  obtain ⟨p,hp⟩ := one_slot hu
  obtain ⟨q,hq⟩ := one_slot hw
  obtain ⟨h0,hc⟩ := affine hyz (eq t y hy) (eq t z hz')
  have h1 := eq u p hp
  have h2 := eq w q hq
  rw [hc, zero_mul, add_zero] at h1 h2
  obtain ⟨ha,hb,hd'⟩ := quadratic (by omega : (t:ℤ) ≠ u) (by omega : (t:ℤ) ≠ w)
    (by omega) h0 h1 h2
  exact conic_ne hn hd ha hb hc hd' he hf

theorem Rich.two_pairs (hS : Rich S) (htu : t ≠ u)
    (ht : 1 < sectionSize S t) (hu : 1 < sectionSize S u) : False := by
  obtain ⟨R, hn, hd, ho, hz⟩ := hS {expPair 2 0, expPair 0 2} card_le_two
  have hd' : v R 2 0 = 0 := ho _ (mem_insert_self ..)
  have hf : v R 0 2 = 0 := ho _ (by simp)
  have eq (x y : ℕ) (hh : (x,y) ∈ S) :
      (v R 0 0 + v R 1 0*x) + (v R 0 1 + v R 1 1*x)*y = 0 := by
    have h := hz _ hh
    rw [eval_six hd, hd', hf] at h
    simpa only [zero_mul, add_zero, add_mul, add_assoc] using h
  obtain ⟨y,z,hy,hz',hyz⟩ := two_slots ht
  obtain ⟨p,q,hp,hq,hpq⟩ := two_slots hu
  obtain ⟨h1,h2⟩ := affine hyz (eq t y hy) (eq t z hz')
  obtain ⟨h3,h4⟩ := affine hpq (eq u p hp) (eq u q hq)
  obtain ⟨ha,hb⟩ := affine (by omega : (t:ℤ) ≠ u) h1 h3
  obtain ⟨hc,he⟩ := affine (by omega : (t:ℤ) ≠ u) h2 h4
  exact conic_ne hn hd ha hb hc hd' he hf

theorem Rich.three_one (hS : Rich S) (htu : t ≠ u)
    (ht : 2 < sectionSize S t) (hu : 0 < sectionSize S u) : False := by
  obtain ⟨R, hn, hd, ho, hz⟩ := hS {expPair 2 0, expPair 1 1} card_le_two
  have hd' : v R 2 0 = 0 := ho _ (mem_insert_self ..)
  have he : v R 1 1 = 0 := ho _ (by simp)
  have eq (x y : ℕ) (hh : (x,y) ∈ S) :
      (v R 0 0 + v R 1 0*x) + v R 0 1*y + v R 0 2*(y:ℤ)^2 = 0 := by
    have h := hz _ hh
    rw [eval_six hd, hd', he] at h
    simpa only [zero_mul, add_zero] using h
  obtain ⟨x,y,z,hx,hy,hz',hxy,hxz,hyz⟩ := two_lt_card_iff.mp ht
  obtain ⟨p,hp⟩ := one_slot hu
  obtain ⟨h0,hc,hf⟩ := quadratic (by omega : (x:ℤ) ≠ y) (by omega : (x:ℤ) ≠ z)
    (by omega) (eq t x (mem_filter.mp hx).2) (eq t y (mem_filter.mp hy).2)
      (eq t z (mem_filter.mp hz').2)
  have h1 := eq u p hp
  rw [hc, hf, zero_mul, zero_mul, add_zero, add_zero] at h1
  obtain ⟨ha,hb⟩ := affine (by omega : (t:ℤ) ≠ u) h0 h1
  exact conic_ne hn hd ha hb hc hd' he hf

end Erdos699.Peaks.Eight.Quint.Wide
