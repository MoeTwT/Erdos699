module

public import Erdos699.CubicHessianLow
public import Erdos699.CubicDyadicLower

/-!
# The interval between 1016 and 1264

In the remaining residue classes, the Hessian identity for a shortest
vector leaves only the pairs (k,p) = (28,245) and (25,182) in this
interval. Both give a forbidden root at seven.
-/

@[expose] public section
namespace Erdos699I3.Hessian

private def gapTest (e : ℕ) : Bool :=
  decide (e%8=0 ∨ e%16=5) &&
  (List.range 36).any fun k => [1,2].any fun a =>
    let r := 4*k^3-27*e*a^2
    let p := r.sqrt
    decide (k^2 ≤ e ∧ 0 < r ∧ p^2=r ∧ (3 ∣ k → 27 ∣ p) ∧ 7^3+p ≠ 3*k*7)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem gapEmpty : ((List.range 247).map (1017+·)).filter gapTest = [] := by
  decide +kernel

theorem after_1016 {e : ℕ} (hw : Witness e) (hl : 1016 ≤ e) (hne : e ≠ 1016)
    (h13 : e%16 ≠ 13) (hm : e%8=0 ∨ e%8=1 ∨ e%8=5)
    (hsp : e%8=1 → 3969 ≤ e) : 1264 ≤ e := by
  by_contra! hu
  have hc : e%8=0 ∨ e%16=5 := by omega
  obtain ⟨k,a,p,_,ha,hp,hke,heq,h3,_,hr⟩ := hw
  have hkl : k < 36 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have hal : 27*a^2 < 4*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    nlinarith only [Nat.mul_le_mul_left k hke,heq,pow_pos hp 2]
  have ha' : a < 3 := by
    by_contra! ht
    have := Nat.pow_le_pow_left ht 2
    omega
  have ht : gapTest e = true := by
    rw [gapTest,Bool.and_eq_true]
    refine ⟨decide_eq_true hc,List.any_eq_true.mpr ⟨k,List.mem_range.mpr hkl,
      List.any_eq_true.mpr ⟨a,by simp; omega,?_⟩⟩⟩
    dsimp only
    apply decide_eq_true
    rw [show 4*k^3-27*e*a^2=p^2 by omega,Nat.sqrt_eq']
    exact ⟨hke,pow_pos hp 2,rfl,h3,(hr 7).1⟩
  have hmem : e ∈ ((List.range 247).map (1017+·)).filter gapTest := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨e-1017,List.mem_range.mpr (by omega),by omega⟩,ht⟩
  rw [gapEmpty] at hmem
  exact List.not_mem_nil hmem


private def evenTest (e : ℕ) : Bool :=
  decide (e%8=0) &&
  (List.range 39).any fun k => [1,2].any fun a =>
    let r := 4*k^3-27*e*a^2
    let p := r.sqrt
    decide (k^2 ≤ e ∧ 0 < r ∧ p^2=r ∧ (3 ∣ k → 27 ∣ p) ∧ 4^3+p ≠ 3*k*4)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem evenList : ((List.range 245).map (1264+·)).filter evenTest =
    [1264,1296,1304,1384] := by
  decide +kernel

/-- After dyadic descent only two even discriminants can precede the
first possible odd discriminant. -/
theorem after_1016_frontier {e : ℕ} (hw : Witness e) (hl : 1016 ≤ e) (hne : e ≠ 1016)
    (h13 : e%16 ≠ 13) (hm : e%8=0 ∨ e%8=1 ∨ e%8=5)
    (hsp : e%8=1 → 3969 ≤ e) (hdy : DyadicLower e) (hodd : e%16=5 → 1509 ≤ e) :
    e=1304 ∨ e=1384 ∨ 1509 ≤ e := by
  have hl' := after_1016 hw hl hne h13 hm hsp
  by_cases hu : e < 1509
  · have hc : e%8=0 := by omega
    obtain ⟨k,a,p,_,ha,hp,hke,heq,h3,_,hr⟩ := hw
    have hkl : k < 39 := by
      by_contra! ht
      have := Nat.pow_le_pow_left ht 2
      omega
    have hal : 27*a^2 < 4*k := by
      apply Nat.lt_of_mul_lt_mul_left (a := e)
      nlinarith only [Nat.mul_le_mul_left k hke,heq,pow_pos hp 2]
    have ha' : a < 3 := by
      by_contra! ht
      have := Nat.pow_le_pow_left ht 2
      omega
    have ht : evenTest e = true := by
      rw [evenTest,Bool.and_eq_true]
      refine ⟨decide_eq_true hc,List.any_eq_true.mpr ⟨k,List.mem_range.mpr hkl,
        List.any_eq_true.mpr ⟨a,by simp; omega,?_⟩⟩⟩
      dsimp only
      apply decide_eq_true
      rw [show 4*k^3-27*e*a^2=p^2 by omega,Nat.sqrt_eq']
      exact ⟨hke,pow_pos hp 2,rfl,h3,(hr 4).1⟩
    have hmem : e ∈ ((List.range 245).map (1264+·)).filter evenTest := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨e-1264,List.mem_range.mpr (by omega),by omega⟩,ht⟩
    rw [evenList] at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    have h16 : e ≠ 1264 := by
      intro he
      have := (hdy 316 1 (by omega) (by decide)).1
      omega
    have h36 : e ≠ 1296 := by
      intro he
      have := (hdy 324 1 (by omega) (by decide)).1
      omega
    omega
  omega

theorem after_1016_dyadic {e : ℕ} (hw : Witness e) (hl : 1016 ≤ e) (hne : e ≠ 1016)
    (h13 : e%16 ≠ 13) (hm : e%8=0 ∨ e%8=1 ∨ e%8=5)
    (hsp : e%8=1 → 3969 ≤ e) (hdy : DyadicLower e) (hodd : e%16=5 → 1509 ≤ e) :
    1304 ≤ e := by
  have := after_1016_frontier hw hl hne h13 hm hsp hdy hodd
  omega

end Erdos699I3.Hessian
