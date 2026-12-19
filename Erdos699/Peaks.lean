module

public import Erdos699.ClippedGain

/-!
# Bounding products of prime powers by disjoint pairs

For all the indices in this file the maximum prime power needed can be
taken over the same 34 consecutive integers. To lower the product bound,
it suffices to impose a cap on one member of each disjoint pair of bases.
-/

@[expose] public section

namespace Erdos699.Peaks
open Finset

def height (n p : ℕ) := (range 34).sup fun t => (n-t).factorization p
def peak (n p : ℕ) := p ^ height n p
def indices (i : ℕ) := (range i).filter Nat.Prime
def total (n i : ℕ) := ∏ p ∈ indices i, peak n p

theorem witness (n p : ℕ) : ∃ t < 34, peak n p ∣ n-t := by
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup (s := range 34)
    (by exact ⟨0, by simp⟩) (fun t => (n-t).factorization p)
  refine ⟨t, mem_range.mp ht, ?_⟩
  unfold peak height
  rw [he]
  exact Nat.ordProj_dvd _ _

theorem peak_le {n : ℕ} (hn : 34 ≤ n) (p : ℕ) : peak n p ≤ n := by
  obtain ⟨t, ht, h⟩ := witness n p
  exact (Nat.le_of_dvd (by omega : 0 < n-t) h).trans (by omega)

theorem carry_peak {n i p d : ℕ} (hn : 34 ≤ n) (hi : i ≤ 34) (hp : p.Prime)
    (hd : 1 ≤ d) (hc : p^d ≤ i%p^d + (n-i)%p^d) : p^d ≤ peak n p := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  have hh := E699Whole.carry_residue (by omega : i ≤ n) hq hc
  have hl := Nat.mod_lt (n-i) (show 0 < p^d by omega)
  have ht : n % p^d < 34 := by have := Nat.mod_le i (p^d); omega
  have hdv : p^d ∣ n - n%p^d := Nat.dvd_sub_mod n
  have he := (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp hdv
  apply Nat.pow_le_pow_right hp.pos
  exact he.trans (le_sup (f := fun t => (n-t).factorization p) (mem_range.mpr ht))

theorem forced {n p e T : ℕ} (hp : 0 < p) (hs : p^e ≤ T*p) (h : T < peak n p) :
    p^e ∣ peak n p := by
  apply pow_dvd_pow
  by_contra! he
  have hw : peak n p * p ≤ p^e := by
    unfold peak
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp he
  exact (not_lt_of_ge (hw.trans hs)) (Nat.mul_lt_mul_of_pos_right h hp)

abbrev Pair := ℕ × ℕ × ℕ

def entries : List Pair → List ℕ
  | [] => []
  | (p,q,_) :: L => p :: q :: entries L

def limited (n : ℕ) (x : Pair) : Prop :=
  peak n x.1 ≤ x.2.2 ∨ peak n x.2.1 ≤ x.2.2

private theorem selection {n : ℕ} (L : List Pair) (hd : (entries L).Nodup)
    (h : ∀ x ∈ L, limited n x) :
    ∃ S : Finset ℕ, S.card = L.length ∧ (∀ p ∈ S, p ∈ entries L) ∧
      (∏ p ∈ S, peak n p) ≤ (L.map (fun x => x.2.2)).prod := by
  induction L with
  | nil => exact ⟨∅, by simp⟩
  | cons x L ih =>
    rcases x with ⟨p,q,T⟩
    simp only [entries, List.nodup_cons] at hd
    obtain ⟨S,hc,hm,hw⟩ := ih hd.2.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hx : ∃ r, (r = p ∨ r = q) ∧ peak n r ≤ T := by
      rcases h (p,q,T) (by simp) with hh | hh
      · exact ⟨p, Or.inl rfl, hh⟩
      · exact ⟨q, Or.inr rfl, hh⟩
    obtain ⟨r,hr,hh⟩ := hx
    have hrS : r ∉ S := by
      intro hs
      rcases hr with rfl | rfl
      · exact hd.1 (List.mem_cons_of_mem _ (hm _ hs))
      · exact hd.2.1 (hm _ hs)
    refine ⟨insert r S, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hrS, hc, List.length_cons]
    · intro t ht
      simp only [entries, List.mem_cons]
      rcases mem_insert.mp ht with rfl | ht
      · tauto
      · exact Or.inr (Or.inr (hm _ ht))
    · rw [prod_insert hrS, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul hh hw

theorem pair_product {n i : ℕ} (hn : 34 ≤ n) (L : List Pair) (hd : (entries L).Nodup)
    (hb : ∀ p ∈ entries L, p ∈ indices i) (h : ∀ x ∈ L, limited n x) :
    total n i ≤ (L.map (fun x => x.2.2)).prod * n ^ ((indices i).card - L.length) := by
  obtain ⟨S,hc,hm,hw⟩ := selection L hd h
  have hs : S ⊆ indices i := fun p hp => hb _ (hm p hp)
  have hu : (∏ p ∈ indices i \ S, peak n p) ≤ n ^ ((indices i).card - L.length) := by
    rw [← hc, ← card_sdiff_of_subset hs, ← prod_const]
    exact prod_le_prod (fun p _ => peak_le hn p)
  unfold total
  rw [← prod_sdiff hs, Nat.mul_comm]
  exact Nat.mul_le_mul hw hu

end Erdos699.Peaks
