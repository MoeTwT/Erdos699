module

public import Erdos699.EightPoly33
public import Erdos699.EightPoly44
public import Erdos699.EightPoly48
public import Erdos699.EightPoly73
public import Erdos699.EightTwinLinear
public import Erdos699.EightFirst

/-!
# Six impossible placements with a repeated peak
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Twins
open Slots Nine Fourteen Finset

set_option exponentiation.threshold 1000000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem same {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    {p q : ℕ} (hp : p ∈ indices 8) (hq : q ∈ indices 8) (hne : p ≠ q) (he : pos p = pos q) :
    low 9 1000000 n p + low 9 1000000 n q < 1000000 := by
  have hdiv (r : ℕ) (hr : r ∈ indices 8) : top n 9 r ∣ n-pos r :=
    ninth_dvd hij hj hbad hr (ht r) (hd r)
  have h := collision_low (i:=9) (s:={p,q}) ((ht p).trans_le (by omega : 8 ≤ n))
    (by decide : 0 < 1000000)
    (by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact (mem_filter.mp hp).2
      · exact (mem_filter.mp hq).2)
    (by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl|rfl
      · exact hdiv _ hp
      · rw [he]
        exact hdiv _ hq)
  simpa only [sum_insert (show p ∉ ({q} : Finset ℕ) by simpa using hne), sum_singleton] using h

private theorem ruled0120 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨0,1,2,0⟩) : False := by
  have he : pos 2 = pos 7 :=
    (congrArg Quad.a hw).trans (congrArg Quad.d hw).symm
  have hs := same hij hj hbad ht hd (p:=2) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair0120 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P73.witness hij hj
  have h := numerical (M:=311) (E:=90) (C:=3749) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 90000000 ≤ 11 * low 9 1000000 n 2 + 61 * low 9 1000000 n 3 + 46 * low 9 1000000 n 5 + 11 * low 9 1000000 n 7 + 129 + 37 at h
  omega

private theorem ruled1021 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,0,2,1⟩) : False := by
  have he : pos 2 = pos 7 :=
    (congrArg Quad.a hw).trans (congrArg Quad.d hw).symm
  have hs := same hij hj hbad ht hd (p:=2) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair1021 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P48.witness hij hj
  have h := numerical (M:=217) (E:=71) (C:=2661) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 71000000 ≤ 12 * low 9 1000000 n 2 + 47 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 + 12 * low 9 1000000 n 7 + 102 + 26 at h
  omega

private theorem ruled1120 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨1,1,2,0⟩) : False := by
  have he : pos 2 = pos 3 :=
    (congrArg Quad.a hw).trans (congrArg Quad.b hw).symm
  have hs := same hij hj hbad ht hd (p:=2) (q:=3) (by decide) (by decide) (by decide) he
  have hp := pair1120 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P48.witness hij hj
  have h := numerical (M:=217) (E:=71) (C:=2661) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 71000000 ≤ 12 * low 9 1000000 n 2 + 12 * low 9 1000000 n 3 + 31 * low 9 1000000 n 5 + 47 * low 9 1000000 n 7 + 102 + 26 at h
  omega

private theorem ruled2012 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,0,1,2⟩) : False := by
  have he : pos 2 = pos 7 :=
    (congrArg Quad.a hw).trans (congrArg Quad.d hw).symm
  have hs := same hij hj hbad ht hd (p:=2) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair2012 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P33.witness hij hj
  have h := numerical (M:=161) (E:=56) (C:=1809) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 56000000 ≤ 9 * low 9 1000000 n 2 + 37 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 + 9 * low 9 1000000 n 7 + 80 + 18 at h
  omega

private theorem ruled2210 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,2,1,0⟩) : False := by
  have he : pos 2 = pos 3 :=
    (congrArg Quad.a hw).trans (congrArg Quad.b hw).symm
  have hs := same hij hj hbad ht hd (p:=2) (q:=3) (by decide) (by decide) (by decide) he
  have hp := pair2210 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P33.witness hij hj
  have h := numerical (M:=161) (E:=56) (C:=1809) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 56000000 ≤ 9 * low 9 1000000 n 2 + 9 * low 9 1000000 n 3 + 25 * low 9 1000000 n 5 + 37 * low 9 1000000 n 7 + 80 + 18 at h
  omega

private theorem ruled2102 {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (hw : Quad.pack pos = ⟨2,1,0,2⟩) : False := by
  have he : pos 2 = pos 7 :=
    (congrArg Quad.a hw).trans (congrArg Quad.d hw).symm
  have hs := same hij hj hbad ht hd (p:=2) (q:=7) (by decide) (by decide) (by decide) he
  have hp := pair2102 (large hij hj hbad) (by omega)
  obtain ⟨F,hF,hb,hv⟩ := P44.witness hij hj
  have h := numerical (M:=201) (E:=67) (C:=2375) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  rw [hw] at h
  change 67000000 ≤ 12 * low 9 1000000 n 2 + 39 * low 9 1000000 n 3 + 34 * low 9 1000000 n 5 + 12 * low 9 1000000 n 7 + 97 + 23 at h
  omega

def excluded : List Quad := [
  ⟨0,1,2,0⟩, ⟨1,0,2,1⟩, ⟨1,1,2,0⟩, ⟨2,0,1,2⟩, ⟨2,2,1,0⟩, ⟨2,1,0,2⟩]

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h
  · exact ruled0120 hij hj hbad ht hd h
  · exact ruled1021 hij hj hbad ht hd h
  · exact ruled1120 hij hj hbad ht hd h
  · exact ruled2012 hij hj hbad ht hd h
  · exact ruled2210 hij hj hbad ht hd h
  · exact ruled2102 hij hj hbad ht hd h

end Erdos699.Peaks.Eight.Twins
