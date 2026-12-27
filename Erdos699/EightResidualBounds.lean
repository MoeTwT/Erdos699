module

public import Erdos699.EightResidualDivisor
public import Erdos699.EightReverseSevenOther
public import Erdos699.EightSpacing
public import Erdos699.EightPoly80
public import Erdos699.EightEarlySides1602Poly136
public import Erdos699.EightEarlySides1620Poly102
public import Erdos699.EightEarlyVarThreePoly61
import all Erdos699.EightSpacing

/-!
# Restrictions on the second index for positions 2061 and 2071

Apply more than one interpolation polynomial to the same residual
vector. Each capped estimate is monotone in the four coordinates,
so it applies after discounting all powers shared with the shifts of j.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Residual
open Slots Nine ReverseSeven
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 1000000000

private theorem positions {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {w : Quad} (hr : residues n 3 = w) :
    ∃ pos : ℕ → ℕ, (∀ p, pos p < 8) ∧ (∀ p, top n 8 p ∣ n-pos p) ∧ Quad.pack pos = w := by
  refine ⟨fun p => n % top n 8 p, ?_, fun _ => Nat.dvd_sub_mod n, ?_⟩
  · intro p
    obtain ⟨s,hs,h⟩ := locate (by decide : 1 ≤ 8) n p
    have he : n % top n 8 p = s % top n 8 p :=
      ((Nat.modEq_iff_dvd' (by omega : s ≤ n)).mpr h).symm
    exact he.trans_lt ((Nat.mod_le _ _).trans_lt hs)
  · exact (residues_eq_pack hij hj hbad le_rfl (by decide)).symm.trans hr

theorem residual2071 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,7,1⟩) :
    Quad.LE ⟨409720,809105,303827,722621⟩ (vector n j pos) := by
  have hi := of_pack hij hj hbad ht hd hw
  have hx := vector_le n j pos
  have h0 := bounds2071_mono hi hx (by
    obtain ⟨F,hF,hb,hv⟩ := LastSeven.P75.witness hij hj
    have h := numerical (M:=542) (E:=223) (C:=5669) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 223000000 ≤ Quad.dot ⟨80,102,26,93⟩ (vector n j pos) + 301 + 56 at h
    clear * - h
    omega)
  have h1 := p80_2071_c_mono hi hx (by
    obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
    have h := numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 168000000 ≤ Quad.dot ⟨68,68,34,68⟩ (vector n j pos) + 238 + 48 at h
    clear * - h
    omega)
  exact ⟨h0.1, h0.2.1, h1, h0.2.2.2⟩

theorem common2071 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,7,1⟩) :
    common n j 2 ^ 1000000 < n^590280 ∧
    Nat.gcd n j ^ 1000000 < n^190895 ∧
    common n j 7 ^ 1000000 < n^696173 ∧
    common n j 1 ^ 1000000 < n^277379 := by
  obtain ⟨pos,ht,hd,hw⟩ := positions hij hj hbad hr
  obtain ⟨ha,hb,hc,he⟩ := residual2071 hij hj hbad ht hd hw
  have step (p L : ℕ) (hp : p.Prime) (hl : 0 < L) (hl' : L ≤ 1000000)
      (h : L ≤ effective n j (pos p) p) :=
    strict_bound hp (lt_trans (ht p) (show 8 < n by omega)) (hd p) hl hl' h
  have h2 := step 2 409720 (by decide) (by decide) (by decide) ha
  have h3 := step 3 809105 (by decide) (by decide) (by decide) hb
  have h5 := step 5 303827 (by decide) (by decide) (by decide) hc
  have h7 := step 7 722621 (by decide) (by decide) (by decide) he
  rw [show pos 2 = 2 from congrArg Quad.a hw] at h2
  rw [show pos 3 = 0 from congrArg Quad.b hw] at h3
  rw [show pos 5 = 7 from congrArg Quad.c hw] at h5
  rw [show pos 7 = 1 from congrArg Quad.d hw] at h7
  refine ⟨h2, ?_, h5, h7⟩
  have hg := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (common_dvd n j 0) (by omega))
    (dvd_common (n:=n) (j:=j) (t:=0) (u:=0) le_rfl)
  exact (Nat.pow_le_pow_left hg _).trans_lt h3

theorem residual2061 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,6,1⟩) :
    Quad.LE ⟨388473,763120,271845,672235⟩ (vector n j pos) := by
  have hi := of_pack hij hj hbad ht hd hw
  have hx := vector_le n j pos
  have h0 := bounds2061_mono hi hx (by
    obtain ⟨F,hF,hb,hv⟩ := Sides1620.P102.witness hij hj (large hij hj hbad)
    have h := numerical (M:=627) (E:=259) (C:=8112) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 259000000 ≤ Quad.dot ⟨90,129,39,99⟩ (vector n j pos) + 357 + 81 at h
    clear * - h
    omega)
  have h1 := p136_2061_b_mono hi hx (by
    obtain ⟨F,hF,hb,hv⟩ := Sides1602.P136.witness hij hj (large hij hj hbad)
    have h := numerical (M:=783) (E:=325) (C:=13484) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 325000000 ≤ Quad.dot ⟨111,165,46,125⟩ (vector n j pos) + 447 + 134 at h
    clear * - h
    omega)
  have h2 := p80_2061_c_mono hi hx (by
    obtain ⟨F,hF,hb,hv⟩ := P80.witness hij hj
    have h := numerical (M:=444) (E:=168) (C:=4800) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 168000000 ≤ Quad.dot ⟨68,68,38,68⟩ (vector n j pos) + 242 + 48 at h
    clear * - h
    omega)
  have h3 := p61_2061_d_mono hi hx (by
    obtain ⟨F,hF,hb,hv⟩ := VarThree.P61.witness hij hj
    have h := numerical (M:=426) (E:=175) (C:=4510) hij hj hbad ht hd hF hb hv
      (by decide +kernel) (by decide) (by decide +kernel)
    rw [hw] at h
    change 175000000 ≤ Quad.dot ⟨62,79,27,75⟩ (vector n j pos) + 243 + 45 at h
    clear * - h
    omega)
  exact ⟨h0.1, h1, h2, h3⟩

theorem common2061 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨2,0,6,1⟩) :
    common n j 2 ^ 1000000 < n^611527 ∧
    Nat.gcd n j ^ 1000000 < n^236880 ∧
    common n j 6 ^ 1000000 < n^728155 ∧
    common n j 1 ^ 1000000 < n^327765 := by
  obtain ⟨pos,ht,hd,hw⟩ := positions hij hj hbad hr
  obtain ⟨ha,hb,hc,he⟩ := residual2061 hij hj hbad ht hd hw
  have step (p L : ℕ) (hp : p.Prime) (hl : 0 < L) (hl' : L ≤ 1000000)
      (h : L ≤ effective n j (pos p) p) :=
    strict_bound hp (lt_trans (ht p) (show 8 < n by omega)) (hd p) hl hl' h
  have h2 := step 2 388473 (by decide) (by decide) (by decide) ha
  have h3 := step 3 763120 (by decide) (by decide) (by decide) hb
  have h5 := step 5 271845 (by decide) (by decide) (by decide) hc
  have h7 := step 7 672235 (by decide) (by decide) (by decide) he
  rw [show pos 2 = 2 from congrArg Quad.a hw] at h2
  rw [show pos 3 = 0 from congrArg Quad.b hw] at h3
  rw [show pos 5 = 6 from congrArg Quad.c hw] at h5
  rw [show pos 7 = 1 from congrArg Quad.d hw] at h7
  refine ⟨h2, ?_, h5, h7⟩
  have hg := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (common_dvd n j 0) (by omega))
    (dvd_common (n:=n) (j:=j) (t:=0) (u:=0) le_rfl)
  exact (Nat.pow_le_pow_left hg _).trans_lt h3

end Erdos699.Peaks.Eight.Residual
