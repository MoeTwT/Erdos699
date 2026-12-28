module

public import Erdos699.EightThreeClasses

/-!
# Six choices of a uniform list of 65 residue classes

The pair 0612/0216 can supply at most one row, and the triple
2015/5102/1025 can supply at most one more. A single choice from
each group works for all exceptional rows at every allowed precision.
-/

@[expose] public section
namespace Erdos699.CyclicEight
open Finset Erdos699.Peaks.Eight Erdos699.Peaks.Nine

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

def outsideFive (r : ℕ) : Bool := decide (¬InPair r ∧ ¬InTriple r)

def remaining63 := rowClasses68.filter outsideFive

theorem remaining63_length : remaining63.length = 63 := by decide +kernel

def classes65 (a b : ℕ) : List ℕ := a :: b :: remaining63

theorem tables65_check {a b : ℕ} (ha : InPair a) (hb : InTriple b) :
    (classes65 a b).length = 65 ∧ (classes65 a b).Nodup ∧
      a ∈ classes65 a b ∧ b ∈ classes65 a b := by
  have hab : a ≠ b := by unfold InPair at ha; unfold InTriple at hb; omega
  have hrest (r : ℕ) (hr : r ∈ remaining63) : ¬InPair r ∧ ¬InTriple r :=
    of_decide_eq_true (List.mem_filter.mp hr).2
  have hna : a ∉ remaining63 := fun h => (hrest a h).1 ha
  have hnb : b ∉ remaining63 := fun h => (hrest b h).2 hb
  have nd : remaining63.Nodup := rowClasses68_check.2.1.filter _
  simp [classes65, remaining63_length, hab, hna, hnb, nd]

private def fails (n : ℕ) : Prop := ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
  ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)

private theorem choose_class (P : ℕ → Prop) {x : ℕ} (hx : P x)
    (hu : ∀ n m : ℕ, fails n → fails m → P (n % 9261000) → P (m % 9261000) → n = m) :
    ∃ a, P a ∧ ∀ n, fails n → P (n % 9261000) → n % 9261000 = a := by
  by_cases h : ∃ n, fails n ∧ P (n % 9261000)
  · obtain ⟨m,hm,hp⟩ := h
    exact ⟨_,hp,fun n hn hq => congrArg (· % 9261000) (hu n m hn hm hq hp)⟩
  · exact ⟨_,hx,fun n hn hp => (h ⟨n,hn,hp⟩).elim⟩

theorem cover65 : ∃ a b, InPair a ∧ InTriple b ∧ RowCover (classes65 a b) := by
  obtain ⟨a,ha,pa⟩ := choose_class InPair (x:=143376) (Or.inl rfl) (by
    rintro n m ⟨j,hj,hk,h⟩ ⟨v,hv,hw,g⟩
    exact two_residues_unique (by decide : 7 ≤ 8) hj hk h (by decide : 7 ≤ 8) hv hw g)
  obtain ⟨b,hb,pb⟩ := choose_class InTriple (x:=8419626) (Or.inl rfl) (by
    rintro n m ⟨j,hj,hk,h⟩ ⟨v,hv,hw,g⟩
    exact three_residues_unique (by decide : 7 ≤ 8) hj hk h (by decide : 7 ≤ 8) hv hw g)
  refine ⟨a,b,ha,hb,?_⟩
  intro n j k hij hj hbad hk hk'
  obtain ⟨hm,he⟩ := cover68.at_level hij hj hbad hk hk'
  have hs : fails n := ⟨j,hij,hj,hbad⟩
  have mem : n % 9261000 ∈ classes65 a b := by
    apply List.mem_cons.mpr
    by_cases h : InPair (n % 9261000)
    · exact Or.inl (pa n hs h)
    right
    apply List.mem_cons.mpr
    by_cases g : InTriple (n % 9261000)
    · exact Or.inl (pb n hs g)
    exact Or.inr (List.mem_filter.mpr ⟨hm,show outsideFive (n % 9261000) from decide_eq_true (And.intro h g)⟩)
  exact ⟨mem,List.mem_map.mpr ⟨_,mem,he.symm⟩⟩

theorem rows_in_block65_ge_seven {s : Finset ℕ} {a k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 1500000)
    (hbox : ∀ n ∈ s, a ≤ n ∧ n < a + 210^k)
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 65 := by
  obtain ⟨u,v,hu,hv,h⟩ := cover65
  exact (h.in_block hk hk' hbox hbad).trans_eq (tables65_check hu hv).1

theorem five_residues_count {s : Finset ℕ}
    (hr : ∀ n ∈ s, InPair (n % 9261000) ∨ InTriple (n % 9261000))
    (hbad : ∀ n ∈ s, ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ 2 := by
  let P := fun n : ℕ => InPair (n % 9261000)
  rw [← card_filter_add_card_filter_not (s:=s) P]
  rw [show (2 : ℕ) = 1 + 1 by decide]
  refine Nat.add_le_add ?_ ?_
  · exact two_residues_count (fun _ hn => (mem_filter.mp hn).2)
      (fun n hn => hbad n (mem_filter.mp hn).1)
  · exact three_residues_count
      (fun n hn => (hr n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2)
      (fun n hn => hbad n (mem_filter.mp hn).1)

theorem scaled_count65_ge_seven {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((93*t+57)/58) * 63 + 2 := by
  let P := fun n : ℕ => outsideFive (n % 9261000) = true
  rw [← card_filter_add_card_filter_not (s:=s) P]
  refine Nat.add_le_add ?_ ?_
  · rw [← remaining63_length]
    exact cover68.filtered_scaled outsideFive t
      (fun _ hn => (mem_filter.mp hn).2) (fun n hn => hbad n (mem_filter.mp hn).1)
  · refine five_residues_count ?_ (fun n hn => (hbad n (mem_filter.mp hn).1).2)
    intro n hn
    have h := (mem_filter.mp hn).2
    unfold P outsideFive at h
    rw [decide_eq_true_eq] at h
    by_cases hs : InPair (n % 9261000)
    · exact Or.inl hs
    exact Or.inr (Classical.byContradiction fun hnt => h ⟨hs,hnt⟩)

end Erdos699.CyclicEight
