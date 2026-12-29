module

public import Erdos699.EightPairDifference

/-!
# Four consecutive pairs with short labels

Both labels and both complementary labels are at most five. The two
vanishing second differences of the sums and the vanishing third
difference of the products leave three cases for the first quotient.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.PairMass

set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1000000000

def choices (t : ℕ) : List (ℕ × ℕ) :=
  ((List.range 6).flatMap fun a => (List.range 6).map fun b => (a,b)).filter
    fun z => decide (z.1 < z.2 ∧ z.2 ≤ t ∧ t ≤ 5+z.1)

def tot (z : ℕ × ℕ) : ℤ := (z.1:ℤ) + z.2
def mul (z : ℕ × ℕ) : ℤ := (z.1:ℤ) * z.2

private theorem cases_table :
    ∀ a ∈ choices 4, ∀ b ∈ choices 5, ∀ c ∈ choices 6, ∀ d ∈ choices 7,
      tot a - 2*tot b + tot c = 0 →
      tot b - 2*tot c + tot d = 0 →
      mul a - 3*mul b + 3*mul c - mul d = 0 →
      (2 ≤ mul a - 2*mul b + mul c ∧ tot b - tot a ≤ 2) ∨
      (mul a - 2*mul b + mul c = 0 ∧ tot b = tot a ∧ mul b = mul a) ∨
      (mul a - 2*mul b + mul c = 0 ∧ tot b - tot a = 1 ∧
        tot a = 4 ∧ mul a = 0 ∧ mul b = 4) := by
  decide +kernel

def HasPair (n j t : ℕ) : Prop :=
  ∃ a b : ℕ, a < b ∧ b ≤ t ∧ b ≤ 5 ∧ t ≤ 5+a ∧ n-t ∣ 420*(j-a)*(j-b)

private theorem sample_of_pair {n j t : ℕ} (hij : 8 < j) (hj : j ≤ n/2) (ht : t ≤ 7)
    (hp : HasPair n j t) :
    ∃ z ∈ choices t, ∃ R : ℤ, Sample n j t (tot z) (mul z) R := by
  obtain ⟨a,b,hab,hbt,hb,hta,c,hc⟩ := hp
  refine ⟨(a,b),?_,c,?_⟩
  · apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),rfl⟩⟩,decide_eq_true ⟨hab,hbt,hta⟩⟩
  have ha' : 0 ≤ (a:ℤ) := by omega
  have hb' : 0 ≤ (b:ℤ) := by omega
  have hp' : 0 < c := Nat.pos_of_mul_pos_left (by
    rw [← hc]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega) : 0 < (n-t)*c)
  refine ⟨by unfold tot; dsimp; omega, by unfold tot; dsimp; omega, mul_nonneg ha' hb', ?_,
    by omega, ?_⟩
  · exact mul_le_mul (by omega : (a:ℤ) ≤ 5) (by omega : (b:ℤ) ≤ 5) hb' (by decide)
  have he := congrArg Int.ofNat hc
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : a ≤ j), Nat.cast_sub (by omega : b ≤ j),
    Nat.cast_sub (by omega : t ≤ n)] at he
  change ((n:ℤ) - t)*c = 420*((j:ℤ)*j - ((a:ℤ)+b)*j + (a:ℤ)*b)
  rw [← he]
  ring

private theorem close_case {n j : ℤ} (hj : 8 < j) (hn : 2*j+31 ≤ n)
    {a b : ℕ × ℕ} {R T : ℤ}
    (h : Sample n j 4 (tot a) (mul a) R) (h' : Sample n j 5 (tot b) (mul b) T)
    (hs : tot b - tot a = 1) (ha : tot a = 4) (h0 : mul a = 0) (h1 : mul b = 4)
    (he : T = R) : False := by
  have hb : tot b = 5 := by omega
  have ht := h'.eq
  have hu := h.eq
  rw [hb,h1,he] at ht
  rw [ha,h0] at hu
  have hr : R = 420*(j-4) := by linarith
  rw [hr] at hu
  nlinarith [mul_pos (by omega : 0 < n-4-j) (by omega : 0 < j-4)]

theorem no_four_pairs {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    (hp4 : HasPair n j 4) (hp5 : HasPair n j 5)
    (hp6 : HasPair n j 6) (hp7 : HasPair n j 7) : False := by
  obtain ⟨a,ha,R,hR⟩ := sample_of_pair hij hj (by decide) hp4
  obtain ⟨b,hb,T,hT⟩ := sample_of_pair hij hj (by decide) hp5
  obtain ⟨c,hc,U,hU⟩ := sample_of_pair hij hj (by decide) hp6
  obtain ⟨d,hd,V,hV⟩ := sample_of_pair hij hj (by decide) hp7
  have hn : 2*(j:ℤ)+31 ≤ n := by
    by_contra! h
    have ht := no_linear hij hj hbad (by decide : (1:ℤ).natAbs ≤ 1000000)
      (by decide : (-2:ℤ).natAbs ≤ 1000000) (by omega)
    omega
  have hR' : Sample n j 4 (tot a) (mul a) R := hR
  have hT' : Sample n j 5 (tot b) (mul b) T := hT
  obtain ⟨h0,h1,h2⟩ := second_diff (t:=4) hij hj hbad (by decide) (by decide) hR hT hU
  obtain ⟨h3,_,h5⟩ := second_diff (t:=5) hij hj hbad (by decide) (by decide) hT hU hV
  have h6 : mul a - 3*mul b + 3*mul c - mul d = 0 := by omega
  have he : R = 420*((tot b-tot a)*j + (mul a-mul b)) + ((n:ℤ)-5)*(T-R) := by
    linear_combination hR'.eq - hT'.eq
  rcases cases_table a ha b hb c hc d hd h0 h3 h6 with ⟨h7,h8⟩|⟨h7,h8,h9⟩|⟨h7,h8,h9,h10,h11⟩
  · have ht : T-R ≤ -420 := by omega
    have hh := mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ (n:ℤ)-5)
    have hk := mul_le_mul_of_nonneg_right h8 (by omega : 0 ≤ (j:ℤ))
    linarith [hR'.pos,hR'.prod_hi,hT'.prod_lo]
  · rw [h8,h9,sub_self,sub_self,show T-R = 0 by omega] at he
    simp only [zero_mul, mul_zero, add_zero] at he
    exact hR'.pos.ne' he
  exact close_case (by omega) hn hR' hT' h8 h9 h10 h11 (by omega)

end Erdos699.Peaks.Eight.PairMass
