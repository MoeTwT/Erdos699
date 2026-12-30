module

public import Erdos699.EightLiftThirdLines
public import Erdos699.EightLiftProfile
public import Erdos699.EightLiftOneCenter
import all Erdos699.EightExactRowProduct

/-! # Double base powers at all four intersections

Each prime contributes its base power on both lines through the
selected cell. At digit three an additional block goes to one of
those lines or the center. Digit one also fits, using only the
center for its additional block. The branches may vary with p.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.LiftDigit
open PascalBlock Finset

set_option Elab.async false
set_option maxHeartbeats 2500000

def thirdAllowed (n j p t e r : ℕ) : Prop :=
  p.Prime ∧ 8 < p ∧ 0 < e ∧ n % p^e = t ∧ thirdCell t (j % p^e) ∧
    (r = 0 ∨ n % p^(e+r) = p^e+t ∨ n % p^(e+r) = 3*p^e+t)

def powerProduct (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, p^(f p)

private theorem base_dist {m x y : ℕ} (hx : m ∣ x) (hy : m ∣ y) :
    m ∣ Nat.dist x y := by
  rw [Nat.dist_eq_max_sub_min]
  rcases le_total x y with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact Nat.dvd_sub hy hx
  rw [max_eq_left h,min_eq_right h]
  exact Nat.dvd_sub hx hy

variable {n j p t e r : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ q : ℕ, q.Prime ∧ 8 ≤ q ∧ q ∣ Nat.gcd (n.choose 8) (n.choose j))
include hij hj hbad

theorem third_directions (hp : p.Prime) (hp8 : 8 < p) (ht : t < 8)
    (he : 0 < e) (hr : 0 < r) (hd : n % p^(e+r) = 3*p^e+t)
    (hs : j % p^e < 4) (hu : t-j%p^e < 4) :
    p^r ∣ rest8 n j 4 ∨
    p^(e+r) ∣ Nat.dist (3*(j-j%p^e)) (n-t) ∨
    p^(e+r) ∣ Nat.dist (3*(j-j%p^e)) (2*(n-t)) := by
  have hunit : ¬p ∣ 3 := fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)
  obtain ⟨s,u,rfl,_,hb,h⟩ := block_profile hij hj hbad hp hp8 ht he hr hd hunit hs hu
  obtain ⟨hc,hl⟩ := h r le_rfl
  interval_cases u
  · exact Or.inl (hc.mpr (Or.inl (dvd_zero _)))
  · right; left
    have hh := (hl 3 1).mpr rfl
    rwa [one_mul] at hh
  · right; right
    exact (hl 3 2).mpr rfl
  exact Or.inl (hc.mpr (Or.inr (dvd_zero _)))

theorem third_charge (h : thirdAllowed n j p t e r) :
    p^(e+e+r) ∣ thirdLines n j * rest8 n j 4 := by
  obtain ⟨hp,h8,he,hn,hc,hd⟩ := h
  have ht : t < 8 ∧ j % p^e < 4 ∧ t-j%p^e < 4 := by
    unfold thirdCell at hc
    omega
  have hn' : p^e ∣ n-t := by rw [← hn]; exact Nat.dvd_sub_mod _
  have hj' : p^e ∣ 3*(j-j%p^e) := dvd_mul_of_dvd_right (Nat.dvd_sub_mod j) _
  have h1 := base_dist hj' hn'
  have h2 := base_dist hj' (dvd_mul_of_dvd_right hn' 2)
  apply dvd_trans _ (Nat.mul_dvd_mul_right (third_pair_dvd hij hj hc) (rest8 n j 4))
  have hcenter (hx : p^r ∣ rest8 n j 4) :
      p^(e+e+r) ∣ thirdPair n j t (j%p^e) * rest8 n j 4 := by
    rw [pow_add,pow_add]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) hx
  by_cases hz : r = 0
  · apply hcenter
    simp [hz]
  rcases hd.resolve_left hz with h|h
  · exact hcenter (one_center hij hj hbad hp h8 ht.1 he (Nat.pos_of_ne_zero hz) h ht.2.1 ht.2.2)
  rcases third_directions hij hj hbad hp h8 ht.1 he (Nat.pos_of_ne_zero hz) h ht.2.1 ht.2.2
    with ha|ha|ha
  · exact hcenter ha
  · rw [show e+e+r = e+r+e by omega,pow_add]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul ha h2) _
  rw [Nat.add_assoc,pow_add]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h1 ha) _

theorem third_bundle_dvd {S : Finset ℕ} {t e r : ℕ → ℕ}
    (h : ∀ p ∈ S, thirdAllowed n j p (t p) (e p) (r p)) :
    powerProduct S e ^ 2 * powerProduct S r ∣ thirdLines n j * rest8 n j 4 := by
  rw [powerProduct,powerProduct,pow_two,← prod_mul_distrib,← prod_mul_distrib]
  simp only [← pow_add]
  apply RowProduct.combine
  · intro p hp q hq hne
    exact ((Nat.coprime_primes (h p hp).1 (h q hq).1).mpr hne).pow _ _
  exact fun p hp => third_charge hij hj hbad (h p hp)

end Erdos699.Peaks.Eight.LiftDigit
