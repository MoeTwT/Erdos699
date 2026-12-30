module

public import Erdos699.EightJetBatch

/-! # Reusing the same checked Hasse weights for all tables in a prime field -/

@[expose] public section
namespace Erdos699.JetCover.LineReduction.Batch
open Finset MvPolynomial Peaks.Eight.Quint.TopPair
set_option Elab.async false
set_option maxHeartbeats 2500000

abbrev Lookup := ℕ → ℕ → ℕ

def validate (p n r : ℕ) (W : Lookup) : Bool :=
  (List.range 8).all fun a => (List.range r).all fun u => W a u == backward n (power p a u)

def entry (n j w : ℕ) := (w >>> (32*(n-1-j))) &&& (2^32-1)

theorem entry_power {p n j : ℕ} (hp : 0 < p) (hn : n*p < 2^32) (hj : j < n) (a u : ℕ) :
    entry n j (backward n (power p a u)) = power p a u j := by
  have hb : ∑ z ∈ range n, power p a u z < 2^32 := by
    refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => p) fun z _ => (power_lt p a u z hp).le) ?_
    simpa using hn
  unfold entry
  rw [backward_spec,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
    read_sum _ (power p a u) (fun i => n-1-i) _ _ hb,
    sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  intro z hz hne
  have := mem_range.mp hz
  exact ite_eq_right (by omega)

def stage (p n : ℕ) (M : List ℕ) (w : ℕ) :=
  block (M.map fun row => dot p n row w)

def fast (p n r d i : ℕ) (W : Lookup) (S : Sites) (m : Table) : Bool :=
  (fits d m && admissible p n m) &&
  (decide (n*p < 2^32 ∧ d+1 < n ∧ i ≤ d+1) &&
  let M := m.map block
  S.all fun z =>
    let a := z.1
    let b := z.2.1
    let k := z.2.2
    decide (a < 8 ∧ b < 8 ∧ k ≤ r) &&
    (List.range k).all fun v =>
      let B := W b v
      let t := stage p n M B
      (List.range (k-v)).all fun u =>
        let A := W a u
        dot p n t A == entry n (d+1-i) A * entry n i B % p)

variable {p n r d i : ℕ} [Fact p.Prime] {S : Sites} {W : Lookup}

theorem fast_witness (hv : validate p n r W = true) (m : Table)
    (h : fast p n r d i W S m = true) :
    X 0 ^ (d+1-i) * X 1 ^ i ∈
      represented (fun j z => (coords S j z : ZMod p)) (orders S) d := by
  have hp := (Fact.out : p.Prime).pos
  have hw (x u : ℕ) (hx : x < 8) (hu : u < r) : W x u = backward n (power p x u) :=
    eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp hv x (List.mem_range.mpr hx))
      u (List.mem_range.mpr hu))
  unfold fast at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨hd,ha⟩,⟨hn,hd',hi⟩,hc⟩ := h
  have ht : checks p n S m (target p d i) = true := by
    unfold checks
    refine Bool.and_eq_true_iff.mpr ⟨ha,?_⟩
    simp only [List.all_eq_true,List.mem_range]
    intro z hz v hv' u hu
    obtain ⟨⟨hx,hy,hr⟩,hh⟩ := hc z hz
    have he := hh v hv' u hu
    rw [hw _ _ hx (by omega),hw _ _ hy (by omega),entry_power hp hn (by omega),
      entry_power hp hn (by omega)] at he
    exact he
  refine ⟨polyTable p m, fits_sound hd,checks_sound S _ _ ?_ ht⟩
  intro a b e
  rw [target,ZMod.natCast_mod,Nat.cast_mul,translated_power]

end Erdos699.JetCover.LineReduction.Batch
