module

public import Erdos699.NineLocations

/-!
# Three residue classes for any counterexample in column nine

The peak of 5 occurs at a slot s ≤ 3. If it were just 5, slot s + 5
would be a second maximizer. Thus we may use modulus 25 together with
16, 9 and 7. The peak of 2 must be at slot 0, ruling out a tie at slot 8.
The Chinese remainder calculation is an identity for all n.
-/

@[expose] public section
namespace Erdos699
open Peaks Peaks.Nine Peaks.Slots

private theorem small_power_dvd_top {n p k : ℕ} (hn : 9 ≤ n) (hp : p.Prime)
    (hk : p^k ≤ 9) : p^k ∣ top n 9 p := by
  have ht : n % p^k < 9 := (Nat.mod_lt _ (pow_pos hp.pos _)).trans_le hk
  have hd := (hp.pow_dvd_iff_le_factorization (by omega : n - n % p^k ≠ 0)).mp
    (Nat.dvd_sub_mod n)
  exact pow_dvd_pow p (hd.trans (Finset.le_sup
    (f := fun t => (n-t).factorization p) (Finset.mem_range.mpr ht)))

private theorem five_square {n : ℕ} (h : NineLocations n)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    25 ∣ top n 9 5 := by
  have hs := (nine_location_bounds h ht hd).2.2.1
  have he : 2 ≤ depth n 9 5 := by
    by_contra! hlt
    have hd5 : top n 9 5 ∣ 5 :=
      pow_one (5 : ℕ) ▸ pow_dvd_pow 5 (show depth n 9 5 ≤ 1 by omega)
    have hnext : top n 9 5 ∣ n - (pos 5 + 5) := by
      rw [← Nat.sub_sub]
      exact Nat.dvd_sub (hd 5) hd5
    have hu := nine_location_unique h ht hd (p:=5) (by decide) (by omega) hnext
    omega
  exact pow_dvd_pow 5 he

private theorem two_fourth {n : ℕ} (h : NineLocations n)
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 9) (hd : ∀ p, top n 9 p ∣ n-pos p) :
    16 ∣ top n 9 2 := by
  have hz : pos 2 = 0 :=
    (show ∀ q ∈ Portfolio.remaining3, q.a = 0 from by decide +kernel) _ (h pos ht hd)
  have he : 4 ≤ depth n 9 2 := by
    by_contra! hlt
    have hd8 : top n 9 2 ∣ 8 := pow_dvd_pow 2 (show depth n 9 2 ≤ 3 by omega)
    have hd0 := hd 2
    rw [hz, Nat.sub_zero] at hd0
    have hnext : top n 9 2 ∣ n-8 := Nat.dvd_sub hd0 hd8
    have hu := nine_location_unique h ht hd (p:=2) (s:=8) (by decide) (by decide) hnext
    omega
  exact pow_dvd_pow 2 he

private def combineSlots (q : Quad) : ℕ :=
  (11025 * q.a + 2800 * q.b + 22176 * q.c + 14400 * q.d) % 25200

private theorem combine_moduli (n : ℕ) :
    combineSlots ⟨n % 16, n % 9, n % 25, n % 7⟩ = n % 25200 := by
  have he : 11025 * (n % 16) + 2800 * (n % 9) + 22176 * (n % 25) + 14400 * (n % 7) +
      25200 * (7 * (n / 16) + n / 9 + 22 * (n / 25) + 4 * (n / 7)) =
      n + 25200 * (2 * n) := by omega
  have hm := congrArg (fun t : ℕ => t % 25200) he
  simpa only [combineSlots, Nat.add_mul_mod_self_left] using hm

/-- The list bounds the residue of n alone, without a choice of peak positions. -/
theorem nine_residues {n : ℕ} (hn : 9 ≤ n) (h : NineLocations n) :
    n % 25200 ∈ [8976,10928,22528] := by
  choose pos ht hd using fun p => locate (by decide : 1 ≤ 9) n p
  obtain ⟨ha,hb,hc,hd',_⟩ := nine_location_bounds h ht hd
  have h2 : 16 ∣ n - pos 2 := (two_fourth h ht hd).trans (hd 2)
  have h3 : 9 ∣ n - pos 3 :=
    (small_power_dvd_top hn (by decide : Nat.Prime 3) (k:=2) (by decide)).trans (hd 3)
  have h5 := (five_square h ht hd).trans (hd 5)
  have h7 : 7 ∣ n - pos 7 :=
    (small_power_dvd_top hn (by decide : Nat.Prime 7) (k:=1) (by decide)).trans (hd 7)
  have hp : ⟨n % 16, n % 9, n % 25, n % 7⟩ = Quad.pack pos := by
    unfold Quad.pack
    congr 1 <;> omega
  have hw : ∀ q ∈ Portfolio.remaining3,
      combineSlots q ∈ [8976,10928,22528] := by decide +kernel
  rw [← combine_moduli n, hp]
  exact hw _ (h pos ht hd)

theorem nine_of_residue {n j : ℕ} (hij : 9 < j) (hj : j ≤ n/2)
    (hr : n % 25200 ∉ [8976,10928,22528]) :
    ∃ p : ℕ, p.Prime ∧ 9 ≤ p ∧ p ∣ Nat.gcd (n.choose 9) (n.choose j) := by
  by_contra hbad
  exact hr (nine_residues (by omega) (nine_locations hij hj hbad))

end Erdos699
