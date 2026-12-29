module

public import Erdos699.EightJetCoverSites
public import Erdos699.EightJetMirror

/-! # Adding two complementary lists of interpolation orders -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
open TwentyThree JetCover.LineReduction
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Compare corresponding orders after aligning the two lists. -/
def blends : Sites → Sites → Sites → Bool
  | [], [], [] => true
  | (t,s,r)::u, (x,y,a)::v, (w,z,b)::h =>
    decide (t = x ∧ s = y ∧ t = w ∧ s = z ∧ r ≤ a+b) && blends u v h
  | _, _, _ => false

def siteTotal (n j : ℕ) (S : Sites) :=
  (S.map fun u => u.2.2 * score n j (u.1,u.2.1)).sum

theorem blends_le {n j : ℕ} {S U V : Sites} (hb : blends S U V = true) :
    siteTotal n j S ≤ siteTotal n j U + siteTotal n j V := by
  induction S generalizing U V with
  | nil => simp [siteTotal]
  | cons t S ih =>
    obtain ⟨t,s,r⟩ := t
    cases U with
    | nil => simp [blends] at hb
    | cons a U =>
      obtain ⟨x,y,a⟩ := a
      cases V with
      | nil => simp [blends] at hb
      | cons b V =>
        obtain ⟨w,z,b⟩ := b
        rw [blends, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hx,hy,hw,hz,h⟩,hs⟩ := hb
        subst x y w z
        have ht := Nat.mul_le_mul_right (score n j (t,s)) h
        rw [Nat.add_mul] at ht
        have h₁ := ih hs
        simp only [siteTotal, List.map_cons, List.sum_cons] at h₁ ⊢
        omega

theorem blend_mirrored {n j B : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    {S U V : Sites} (hb : blends S U V = true) (hv : V.Perm (mirrored U))
    (hg : ∀ u ∈ U, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hu : ∀ l, 8 ≤ l → l ≤ n → siteTotal n l U ≤ B) :
    siteTotal n j S ≤ 2*B := by
  refine (blends_le hb).trans ?_
  rw [two_mul]
  apply Nat.add_le_add (hu _ hij.le (by omega))
  unfold siteTotal
  rw [(hv.map (fun u => u.2.2 * score n j (u.1,u.2.1))).sum_eq, mirrored_sum hij hj U hg]
  exact hu _ (by omega) (by omega)

open Finset Nine Slots ShortSpan Solo Geo
set_option exponentiation.threshold 2000000000

def without (t s : ℕ) (r : ℕ) :=
  if r = t then (range (r+1)).erase s else range (r+1)

/-- The same interpolation can be applied at j and n−j. If the two
resulting orders cover a plan except at one site, a strict upper bound
on the corresponding price forces that site to be strong. -/
theorem force_mirror {n j B : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hr : residues n 3 = ⟨5,1,0,2⟩)
    {w : Plan} {t s : ℕ} {S U V : Sites}
    (hf : w.fitsSites (without t s) S)
    (hb : blends S U V = true) (hv : V.Perm (mirrored U))
    (hg : ∀ u ∈ U, u.2.1 ≤ u.1 ∧ u.1 ≤ 7)
    (hcap : ∀ l, 8 ≤ l → l ≤ n → siteTotal n l U ≤ B)
    (hp : Quad.dot ⟨w.r 5,w.r 1,w.r 0,w.r 2⟩ (levels n) <
       w.demand (2*B) (w.fee (without t s))) :
    s ∈ strongMarks n j t := by
  by_contra h
  have hu (r : ℕ) (_ : r < 8) : without t s r ⊆ range (r+1) := by
    unfold without
    split
    · exact erase_subset _ _
    · exact Subset.rfl
  have hm (r : ℕ) (hr : r < 8) : strongMarks n j r ⊆ without t s r := by
    intro y hy
    have hh := strong_sub_grid hij hj hbad hr hy
    by_cases he : r = t
    · subst r
      simpa only [without, ite_true] using
        (mem_erase.mpr ⟨show y ≠ s from fun h' => h (h' ▸ hy),hh⟩)
    simpa [without, he] using hh
  exact (Nat.not_le_of_lt hp) (cover_sites hij hj hbad hr w (without t s) S hu hm hf
    (blend_mirrored hij hj hb hv hg hcap))

end Erdos699.Peaks.Eight.Quint.TwentyFive.Projected
