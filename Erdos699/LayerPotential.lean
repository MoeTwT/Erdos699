module

public import Erdos699.LayerCaps
import Erdos699.EightTriple
import Erdos699.EightAPBridge
import all Erdos699.EightGrowth

/-!
# A two-valued weight for a chain of exceptional rows

A low coordinate at prime 2 or 5 weakens the step into a row, but
it also forces upper bounds on both of these coordinates. The step
out of that row can therefore absorb the loss on the way in.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Layers.Potential
open Slots Nine Finset Erdos699.CyclicEight

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1000000000

def weight (x : Quad) : ℕ := if x.a ≤ 120000 ∨ x.c ≤ 120000 then 27 else 26

theorem weight_bounds (x : Quad) : 26 ≤ weight x ∧ weight x ≤ 27 := by
  unfold weight
  split <;> decide

private def Data (x : Quad) : Prop :=
  pairedBounds x ∧ x.LE ⟨999999,999999,999999,999999⟩ ∧
  82585 ≤ x.a ∧ 148584 ≤ x.b ∧ 82585 ≤ x.c ∧ 148584 ≤ x.d

private theorem data {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    Data (levels n) := by
  have hn14 : 14 ≤ n := by omega
  have hn := large hij hj hbad
  have htr := triples_sharp hn hn14
  have heq {p : ℕ} (h : p ∈ indices 8) : low 8 1000000 n p = low 9 1000000 n p := by
    obtain ⟨t,ht,hd⟩ := locate (by decide : 1 ≤ 8) n p
    unfold low levelAt top
    rw [ninth_eq hij hj hbad h ht hd]
  dsimp only at htr
  rw [heq (p:=2) (by decide), heq (p:=3) (by decide),
    heq (p:=5) (by decide), heq (p:=7) (by decide)] at htr
  have hp := paired_bounds hij hj hbad
  refine ⟨hp,levels_max ((by decide : 9 ≤ 14).trans hn14),?_⟩
  have hs := hp.1
  have hc := triple237_of_failure hij hj hbad
  clear * - hs hc htr
  simp only [levels, Quad.pack, Quad.sum] at hs hc ⊢
  omega

private theorem loss {x : Quad} (hx : Data x) (h : x.a ≤ 120000 ∨ x.c ≤ 120000) :
    x.a ≤ 946984 ∧ x.c ≤ 946984 := by
  simp only [Data, pairedBounds, Quad.sum] at hx
  omega

private theorem transfer {x y : Quad} (hx : Data x) (hy : Data y) :
    let u := 50*weight y
    let v := 83*weight x
    1000000*v < min (u*x.a) (v*y.a) + min (u*x.b) (v*y.b) +
      min (u*x.c) (v*y.c) + min (u*x.d) (v*y.d) := by
  dsimp only [weight]
  split
  · rename_i hx'
    have hu := loss hx hx'
    clear hx'
    simp only [Data, pairedBounds, Quad.sum, Quad.LE] at hx hy
    split <;> omega
  · simp only [Data, pairedBounds, Quad.sum, Quad.LE] at hx hy
    split <;> omega

theorem growth {n m j k : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hik : 8 < k) (hk : k ≤ m/2)
    (hbad' : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (m.choose 8) (m.choose k))
    (hlt : n < m) (heq : residues n 3 = residues m 3) :
    n^(83*weight (levels n)) ≤ (m-n)^(50*weight (levels m)) :=
  growth_of_sum hij hj hbad hik hk hbad' hlt heq (transfer (data hij hj hbad) (data hik hk hbad'))

/-- A weight may vary along an ordered chain. Only the ratio of its two
endpoint bounds needs to be included in the estimate for its length. -/
theorem weighted_chain {s : Finset ℕ} {A Z P Q L H k : ℕ} (w : ℕ → ℕ)
    (hA : 0 < A) (hQ : 0 < Q) (hH : 0 < H) (hw : ∀ n ∈ s, L ≤ w n ∧ w n ≤ H)
    (hcover : Z * H * Q^k ≤ L * P^k)
    (hbox : ∀ n ∈ s, A ≤ n ∧ n < A^Z)
    (hg : ∀ n ∈ s, ∀ m ∈ s, n < m → n^(P*w n) ≤ m^(Q*w m)) : s.card ≤ k := by
  by_contra! hs
  let f := s.orderEmbOfFin rfl
  let z : Fin s.card := ⟨0,by omega⟩
  let g (n : ℕ) := n^(w n)
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i
  have chain (i : ℕ) (hi : i < s.card) :
      (g (f z))^(P^i) ≤ (g (f ⟨i,hi⟩))^(Q^i) := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have hlt : f ⟨i,by omega⟩ < f ⟨i+1,hi⟩ := f.strictMono (by exact Nat.lt_succ_self i)
      have ht := hg _ (hf _) _ (hf _) hlt
      rw [Nat.mul_comm P, Nat.mul_comm Q, pow_mul, pow_mul] at ht
      rw [pow_succ P i, pow_mul, pow_succ Q i, Nat.mul_comm (Q^i), pow_mul]
      refine (Nat.pow_le_pow_left (ih (by omega)) P).trans ?_
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left ht _
  have lo : A^L ≤ g (f z) :=
    (Nat.pow_le_pow_right hA (hw _ (hf z)).1).trans (Nat.pow_le_pow_left (hbox _ (hf z)).1 _)
  have hu : g (f ⟨k,hs⟩) < (A^Z)^H := by
    have hb := hbox _ (hf ⟨k,hs⟩)
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (hA.trans_le hb.1) (hw _ (hf ⟨k,hs⟩)).2)
      (Nat.pow_lt_pow_left hb.2 hH.ne')
  have up := Nat.pow_lt_pow_left hu (pow_ne_zero k hQ.ne')
  rw [← pow_mul A Z H, ← pow_mul A (Z*H)] at up
  refine up.not_ge ((Nat.pow_le_pow_right hA hcover).trans ?_)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left lo _).trans (chain k hs)

private theorem steps (t k : ℕ) (h : 137*t+8 ≤ 100*k) :
    2^t * 27 * 50^k ≤ 26 * 83^k := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul 2, ← pow_mul 50, ← pow_mul 83,
    Nat.mul_comm k, Nat.mul_comm t, hr, pow_add, pow_add, pow_add, pow_add, pow_mul 2,
    pow_mul 50, pow_mul 83]
  calc
    _ = (2^100*50^137)^t * (27^100*50^8) * 50^r := by
      rw [mul_pow]
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ (83^137)^t * (26^100*83^8) * 83^r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide +kernel) _)
        (by decide +kernel)) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem count_classes {s : Finset ℕ} (t k : ℕ) (placements : List Quad)
    (hcover : 2^t * 27 * 50^k ≤ 26 * 83^k)
    (hc : ∀ n ∈ s, residues n 3 ∈ placements)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    s.card ≤ k * placements.length := by
  have hmem (n : ℕ) (hn : n ∈ s) : residues n 3 ∈ placements.toFinset :=
    List.mem_toFinset.mpr (hc n hn)
  refine le_trans (card_le_mul_card_image_of_maps_to hmem k ?_)
    (Nat.mul_le_mul_left _ placements.toFinset_card_le)
  intro b _
  refine weighted_chain (fun n => weight (levels n)) (A:=2^100000000)
    (pow_pos (by decide) _) (by decide : 0 < 50) (by decide : 0 < 27)
    (fun n _ => weight_bounds (levels n)) hcover ?_ ?_
  · intro n hn
    obtain ⟨hu,j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
    rw [pow_mul] at hu
    exact ⟨large hij hj h,hu⟩
  intro n hn m hm hlt
  obtain ⟨_,j,hij,hj,h⟩ := hbad n (mem_filter.mp hn).1
  obtain ⟨_,l,hil,hl,h'⟩ := hbad m (mem_filter.mp hm).1
  have he := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
  exact (growth hij hj h hil hl h' hlt he).trans
    (Nat.pow_le_pow_left (Nat.sub_le m n) _)

theorem scaled_count {s : Finset ℕ} (t : ℕ)
    (hbad : ∀ n ∈ s, n < 2^(100000000 * 2^t) ∧ ∃ i j : ℕ, 7 ≤ i ∧ i < j ∧ j ≤ n/2 ∧
      ¬∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    s.card ≤ ((137*t+107)/100) * 63 + 2 := by
  let P := fun n : ℕ => outsideFive (n % 9261000) = true
  rw [← card_filter_add_card_filter_not (s:=s) P]
  refine Nat.add_le_add ?_ ?_
  · have h8 (n : ℕ) (hn : n ∈ s) : n < 2^(100000000 * 2^t) ∧
        ∃ j : ℕ, 8 < j ∧ j ≤ n/2 ∧
          ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j) := by
      obtain ⟨hu,i,j,hi,hij,hj,h⟩ := hbad n hn
      obtain rfl := failure_ge_seven hi hij hj h
      exact ⟨hu,j,hij,hj,h⟩
    rw [← (show (positionsOf remaining63).length = 63 by simp [positionsOf, remaining63_length])]
    refine count_classes t _ _ (steps _ _ (by omega)) ?_ (fun n hn => h8 n (mem_filter.mp hn).1)
    intro n hn
    obtain ⟨_,j,hij,hj,h⟩ := h8 n (mem_filter.mp hn).1
    exact (cover68.filtered outsideFive hij hj h le_rfl (by decide) (mem_filter.mp hn).2).2
  · refine five_residues_count ?_ (fun n hn => (hbad n (mem_filter.mp hn).1).2)
    intro n hn
    have h := (mem_filter.mp hn).2
    unfold P outsideFive at h
    rw [decide_eq_true_eq] at h
    by_cases hs : InPair (n % 9261000)
    · exact Or.inl hs
    exact Or.inr (Classical.byContradiction fun hnt => h ⟨hs,hnt⟩)

end Erdos699.Peaks.Eight.Layers.Potential
