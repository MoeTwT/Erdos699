module

public import Erdos699.EightRowPrice17
public import Erdos699.EightFreeAxisPick
public import Erdos699.EightPeakAxis5102
public import Erdos699.Eight025FullCaps
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Each of the four free rows contains at least three marks in placement 5102

Use row weights in degree seventeen. On row three the cost is too
large for constant orders. Keep the heavier of its two marks and
decrease orders along a line through that mark on six other rows.
The total score lost in that step is at most 502007.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive
open Finset Nine Slots Residual Quartic025 Solo ShortSpan Centered TwentyThree TwentyFour
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1000000000

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
include hij hj hbad hr

theorem row_prices :
    1000000 + 2000*(rowPoints n j 0).card ≤ low 9 1000000 n 5 + axisRow n j 0 + 2010 ∧
    1000000 + 2000*(rowPoints n j 1).card ≤ low 9 1000000 n 3 + axisRow n j 1 + 4010 ∧
    1000000 + 2000*(rowPoints n j 2).card ≤ low 9 1000000 n 7 + axisRow n j 2 + 6010 ∧
    1000000 + 2000*(rowPoints n j 3).card ≤ axisRow n j 3 + 8010 ∧
    1000000 + 2000*(rowPoints n j 4).card ≤ axisRow n j 4 + 10010 ∧
    1000000 + 2000*(rowPoints n j 5).card ≤ low 9 1000000 n 2 + axisRow n j 5 + 12010 ∧
    1000000 + 2000*(rowPoints n j 6).card ≤ axisRow n j 6 + 14010 ∧
    1000000 + 2000*(rowPoints n j 7).card ≤ axisRow n j 7 + 16010 := by
  have hs := slot_pack hij hj hbad
  rw [hr] at hs
  have hp : Three.placement (residues n 3) := Or.inr (Or.inl hr)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hu := rowPoints_le hij hj hbad (by decide : 0 < 8)
    have hm := occupied_mass hij hj hbad hr (p:=5) (t:=0) (by decide) (congrArg Quad.c hs)
    unfold axisRow massOf
    clear * - hu hm
    unfold massOf at hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 1 < 8)
    have hm := occupied_mass hij hj hbad hr (p:=3) (t:=1) (by decide) (congrArg Quad.b hs)
    unfold axisRow massOf
    clear * - hu hm
    unfold massOf at hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 2 < 8)
    have hm := occupied_mass hij hj hbad hr (p:=7) (t:=2) (by decide) (congrArg Quad.d hs)
    unfold axisRow massOf
    clear * - hu hm
    unfold massOf at hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 3 < 8)
    have hm := row_low hij hj hbad hp (by decide : 3 ∈ frees)
    change 999990 ≤ axisRow n j 3 + 2000*((3+1)-(rowPoints n j 3).card) at hm
    clear * - hu hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 4 < 8)
    have hm := row_low hij hj hbad hp (by decide : 4 ∈ frees)
    change 999990 ≤ axisRow n j 4 + 2000*((4+1)-(rowPoints n j 4).card) at hm
    clear * - hu hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 5 < 8)
    have hm := occupied_mass hij hj hbad hr (p:=2) (t:=5) (by decide) (congrArg Quad.a hs)
    unfold axisRow massOf
    clear * - hu hm
    unfold massOf at hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 6 < 8)
    have hm := row_low hij hj hbad hp (by decide : 6 ∈ frees)
    change 999990 ≤ axisRow n j 6 + 2000*((6+1)-(rowPoints n j 6).card) at hm
    clear * - hu hm
    omega
  · have hu := rowPoints_le hij hj hbad (by decide : 7 < 8)
    have hm := row_low hij hj hbad hp (by decide : 7 ∈ frees)
    change 999990 ≤ axisRow n j 7 + 2000*((7+1)-(rowPoints n j 7).card) at hm
    clear * - hu hm
    omega

theorem four_price :
    let x := levels n
    x.a + 3*x.b + 3*x.c + x.d < 5900000 := by
  have h := PeakBoundary.axis5102 hij hj hbad hr
  have ht := (PeakBoundary.tight5102 hij hj hbad hr).1
  have hb := (full_limits hij hj hbad (Or.inr (Or.inl hr))).2.1
  have hc := (full_limits hij hj hbad (Or.inr (Or.inl hr))).2.2.1
  change (levels n).b ≤ 876999 at hb
  change (levels n).c ≤ 876999 at hc
  simp only [Quad.sum] at ht
  dsimp only
  clear * - h ht hb hc
  omega

theorem three_each {t : ℕ} (ht : t ∈ frees) :
    3 ≤ (rowPoints n j t).card := by
  by_contra! h
  have he : (rowPoints n j t).card = 2 := by
    have hl : 2 ≤ (rowPoints n j t).card := by
      rw [rowPoints_card]
      exact strong_two hij hj hbad (Or.inr (Or.inl hr)) ht
    omega
  have h30 : 30 ≤ strongCount n j := by
    by_contra! he
    have := free_row_three hij hj hbad hr (by omega) ht
    omega
  rw [count_rows] at h30
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := row_prices hij hj hbad hr
  have u0 := rowPoints_le hij hj hbad (by decide : 0 < 8)
  have u1 := rowPoints_le hij hj hbad (by decide : 1 < 8)
  have u2 := rowPoints_le hij hj hbad (by decide : 2 < 8)
  have u3 := rowPoints_le hij hj hbad (by decide : 3 < 8)
  have u4 := rowPoints_le hij hj hbad (by decide : 4 < 8)
  have u5 := rowPoints_le hij hj hbad (by decide : 5 < 8)
  have u6 := rowPoints_le hij hj hbad (by decide : 6 < 8)
  have u7 := rowPoints_le hij hj hbad (by decide : 7 < 8)
  have hA := PeakBoundary.axis5102 hij hj hbad hr
  have hB := four_price hij hj hbad hr
  simp only [levels,Quad.pack] at hA hB
  have l0 : 1 ≤ (rowPoints n j 0).card := by
    rw [rowPoints_card]; exact strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide)
  have l1 : 1 ≤ (rowPoints n j 1).card := by
    rw [rowPoints_card]; exact strong_one hij hj hbad (Or.inr (Or.inl hr)) (by decide)
  have bound {c z : ℕ} (p : Pick (score n j) (points n j) c z) (hc : c ≤ 169) :
      z ≤ 17000012 := cap17 hij hj hbad hr (by decide : 17 ≤ 17) p hc
  simp only [frees,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · rcases hA with ha|ha
    · obtain ⟨c,z,p,hc,hz⟩ := axis_two_pick hij hj hbad hr he (u:=3) (v:=4) (Or.inl ⟨rfl,rfl⟩)
      have hcap := bound p hc
      linarith only [ha, hcap, hz, h0, h1, h2, h3, h4, h5, h6, h7, he, h30, u0, u1, u2, u3, u4, u5, u6, u7, l0, l1]
    · obtain ⟨c,z,p,hc,hz⟩ := axis_two_pick hij hj hbad hr he (u:=4) (v:=3) (Or.inr ⟨rfl,rfl⟩)
      have hcap := bound p hc
      linarith only [ha, hcap, hz, h0, h1, h2, h3, h4, h5, h6, h7, he, h30, u0, u1, u2, u3, u4, u5, u6, u7, l0, l1]
  · let m : ℕ → ℕ
      | 0 => 3
      | 1 => 3
      | 2 => 1
      | 3 => 3
      | 4 => 8
      | 5 => 1
      | 6 => 2
      | _ => 2
    have p := pick_rows (n:=n) (j:=j) m
    norm_num [m] at p
    have hcap := bound p (by linarith only [he,u0,u1,u2,u3,u4,u5,u6,u7])
    linarith only [hB, hcap, h0, h1, h2, h3, h4, h5, h6, h7, he, h30, u0, u1, u2, u3, u4, u5, u6, u7]
  · let m : ℕ → ℕ
      | 0 => 3
      | 1 => 3
      | 2 => 1
      | 3 => 3
      | 4 => 2
      | 5 => 1
      | 6 => 8
      | _ => 2
    have p := pick_rows (n:=n) (j:=j) m
    norm_num [m] at p
    have hcap := bound p (by linarith only [he,u0,u1,u2,u3,u4,u5,u6,u7])
    linarith only [hB, hcap, h0, h1, h2, h3, h4, h5, h6, h7, he, h30, u0, u1, u2, u3, u4, u5, u6, u7]
  · let m : ℕ → ℕ
      | 0 => 3
      | 1 => 3
      | 2 => 1
      | 3 => 3
      | 4 => 2
      | 5 => 1
      | 6 => 2
      | _ => 8
    have p := pick_rows (n:=n) (j:=j) m
    norm_num [m] at p
    have hcap := bound p (by linarith only [he,u0,u1,u2,u3,u4,u5,u6,u7])
    linarith only [hB, hcap, h0, h1, h2, h3, h4, h5, h6, h7, he, h30, u0, u1, u2, u3, u4, u5, u6, u7]

end Erdos699.Peaks.Eight.Quint.TwentyFive
