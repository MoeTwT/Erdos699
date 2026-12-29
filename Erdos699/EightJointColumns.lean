module

public import Erdos699.EightSplitSieve
public import Erdos699.EightIntervalFactors
public import Erdos699.Middle

/-!
# From exceptional columns to full-power labels

Include both ends of the row and both members of every symmetric pair.
A large prime at offset zero gives a common divisor for all allowed labels.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.JointForm
open Finset Slots PairMass SplitSieve

set_option Elab.async false
set_option maxHeartbeats 1800000

def Fails (n j : ℕ) : Prop :=
  8 < j ∧ j ≤ n/2 ∧ ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)

variable {n j k : ℕ}

theorem lower (h : Fails n j) : j+1 < n/2 :=
  lt_of_not_ge fun hw => h.2.2 (near_middle (by decide) h.1 h.2.1 hw)

theorem both (h : Fails n j) : Allowed n j ∧ Allowed n (n-j) := by
  have hj := h.2.1
  constructor
  · refine ⟨by omega, fun p hp => ?_⟩
    obtain ⟨_,he,_,hd,_⟩ := point h.1 hj h.2.2 hp
    exact ⟨by omega, hd⟩
  · refine ⟨by omega, fun p hp => ?_⟩
    obtain ⟨_,he,_,_,hd⟩ := point h.1 hj h.2.2 hp
    exact ⟨by omega, hd⟩

theorem common (h : Fails n j) :
    ∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ n ∧ ∀ x, Allowed n x → p ∣ x := by
  have hj := h.2.1
  have hij := h.1
  obtain ⟨p,hp,h8,hd⟩ := interval_prime hij hj h.2.2 (t := 0) (by decide)
  rw [Nat.sub_zero] at hd
  have hp8 : 8 < p := lt_of_le_of_ne h8 (by rintro rfl; exact (by decide : ¬Nat.Prime 8) hp)
  have hn := Nat.mod_eq_zero_of_dvd hd
  have hd' : p ∣ n.choose 8 := E699B3.dvd_choose_of_digit hp (by omega) (by decide : 0 < 1)
    (by rw [pow_one, hn, Nat.mod_eq_of_lt hp8]; decide)
  have hm : p ∈ primes n := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd',Nat.choose_ne_zero (by omega)⟩,h8⟩
  refine ⟨p,hp,h8,hd, fun x hx => Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
  exact Nat.eq_zero_of_le_zero (((hx.2 p hm).1).trans_eq hn)

def expand (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  insert 0 (insert n (S ∪ S.image (fun x => n-x)))

theorem expand_spec {S : Finset ℕ} (h : Fails n j) (hS : ∀ x ∈ S, Fails n x) :
    (expand n S).card = 2*S.card+2 ∧ ∀ x ∈ expand n S, Allowed n x := by
  have hn := h.1
  have hj := h.2.1
  have bounds (x : ℕ) (hx : x ∈ S) : 8 < x ∧ x < n/2 :=
    ⟨(hS x hx).1, by have := lower (hS x hx); omega⟩
  have him (x : ℕ) (hx : x ∈ S.image (fun x => n-x)) : n/2 < x ∧ x < n := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := bounds _ hy
    omega
  have hu (x : ℕ) (hx : x ∈ S ∪ S.image (fun x => n-x)) : 0 < x ∧ x < n := by
    rcases mem_union.mp hx with hx|hx
    · have := bounds x hx
      omega
    · have := him x hx
      omega
  have hd : Disjoint S (S.image (fun x => n-x)) := disjoint_left.mpr fun x hx hy =>
    ((bounds x hx).2.not_gt (him x hy).1)
  have hi : Set.InjOn (fun x => n-x) ↑S := by
    intro x hx y hy he
    have hx' := bounds x hx
    have hy' := bounds y hy
    change n-x = n-y at he
    omega
  unfold expand
  constructor
  · rw [card_insert_of_notMem, card_insert_of_notMem, card_union_of_disjoint hd,
      card_image_of_injOn hi]
    · omega
    · exact fun hx => (hu n hx).2.false
    · intro hx
      rcases mem_insert.mp hx with he|he
      · omega
      · exact (hu 0 he).1.false
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨by omega, by intro p hp; simp⟩
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨le_rfl, fun p hp => ⟨le_rfl,(point h.1 h.2.1 h.2.2 hp).2.2.1⟩⟩
  rcases mem_union.mp hx with hx|hx
  · exact (both (hS _ hx)).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (both (hS _ hy)).2

theorem per_row {S : Finset ℕ} (hS : ∀ x ∈ S, Fails n x) : S.card ≤ 82 := by
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have h := hS x hx
  obtain ⟨he,hs⟩ := expand_spec h hS
  have := column_count h.1 h.2.1 h.2.2 hs
  omega

end Erdos699.Peaks.Eight.JointForm
