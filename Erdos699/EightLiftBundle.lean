module

public import Erdos699.EightLiftLine
public import Erdos699.EightLiftOneCenter
import all Erdos699.EightExactRowProduct

/-! # Aggregating powers without choosing one side

The base power belongs to the selected line. A block equal to one
goes to the center. A block equal to two can go to the center or the
same line. Distinct primes can choose different branches.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open PascalBlock Finset
set_option Elab.async false
set_option maxHeartbeats 2600000

def charge (L : Finset ℕ) (j p t e r : ℕ) :=
  if tag t (j % p^e) ∈ L then e+r else r

def allowed (n j : ℕ) (L : Finset ℕ) (p t e r : ℕ) : Prop :=
  p.Prime ∧ 8 < p ∧ t < 8 ∧ 0 < e ∧ n % p^e = t ∧
    (r = 0 ∨ (j % p^e < 4 ∧ t - j % p^e < 4 ∧
      (n % p^(e+r) = p^e+t ∨
        (tag t (j % p^e) ∈ L ∧ n % p^(e+r) = 2*p^e+t))))

def bundle (j : ℕ) (L S : Finset ℕ) (t e r : ℕ → ℕ) :=
  ∏ p ∈ S, p ^ charge L j p (t p) (e p) (r p)

variable {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem charge_dvd {p t e r : ℕ} {L : Finset ℕ} (h : allowed n j L p t e r) :
    p ^ charge L j p t e r ∣ lines n j L * rest8 n j 4 := by
  obtain ⟨hp,h8,ht,he,hn,hr⟩ := h
  have hg := (central_gap hij hj hbad).le
  have hl (hm : tag t (j % p^e) ∈ L) : line n j (tag t (j % p^e)) ∣ lines n j L :=
    dvd_prod_of_mem (line n j) hm
  have hc (hd : p^r ∣ rest8 n j 4) : p ^ charge L j p t e r ∣ lines n j L * rest8 n j 4 := by
    unfold charge
    split
    next hm =>
      rw [pow_add]
      exact Nat.mul_dvd_mul ((base_line hg ht hn rfl).trans (hl hm)) hd
    exact dvd_mul_of_dvd_right hd _
  by_cases hz : r = 0
  · apply hc
    simp [hz]
  obtain ⟨hs,hu,hd⟩ := hr.resolve_left hz
  rcases hd with hd|⟨hm,hd⟩
  · exact hc (one_center hij hj hbad hp h8 ht he (Nat.pos_of_ne_zero hz) hd hs hu)
  rcases two_center hij hj hbad hp h8 ht he (Nat.pos_of_ne_zero hz) hd hg hs hu with ha|ha
  · exact hc ha
  rw [charge, ite_eq_left hm]
  apply dvd_mul_of_dvd_left
  apply dvd_trans _ (hl hm)
  rwa [line_eq hg ht]

theorem bundle_dvd {L S : Finset ℕ} {t e r : ℕ → ℕ}
    (h : ∀ p ∈ S, allowed n j L p (t p) (e p) (r p)) :
    bundle j L S t e r ∣ lines n j L * rest8 n j 4 := by
  unfold bundle
  apply RowProduct.combine
  · intro p hp q hq hne
    exact ((Nat.coprime_primes (h p hp).1 (h q hq).1).mpr hne).pow _ _
  exact fun p hp => charge_dvd hij hj hbad (h p hp)

end Erdos699.Peaks.Eight.LiftDigit
