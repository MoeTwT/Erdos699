module

public import Erdos699.SevenJetCombo
import all Erdos699.SevenJetCombo

/-!
# Nonvanishing from a sparse polynomial combination

A multiplier is a list of triples giving the two exponents and the
signed coefficient of a monomial. The multipliers may have any degree.
-/

@[expose] public section
namespace Erdos699.Seven.Jet.Combo

abbrev Multiplier := List (ℕ × ℕ × ℤ)

def shiftX : ℕ → Grid → Grid
  | 0, A => A
  | i+1, A => [] :: shiftX i A

def shiftY : ℕ → Grid → Grid
  | 0, A => A
  | i+1, A => (shiftY i A).map fun r => 0 :: r

def product : Multiplier → Grid → Grid
  | [], _ => []
  | (i,j,c) :: U, A => addGrid (shiftX i (shiftY j (scale c A))) (product U A)

def linearCombination (P Q R S : List (List ℕ)) (U V : Multiplier) : Grid :=
  addGrid (product U (difference P Q)) (product V (difference R S))

def nonnegRows (A : Grid) : Bool :=
  A.all fun r => r.all fun c => decide (0 ≤ c)

def checkProduct (P Q R S : List (List ℕ)) (U V : Multiplier) : Bool :=
  let A := linearCombination P Q R S U V
  decide (0 < ((A.headD []).headD 0)) && nonnegRows A

private theorem val_shiftX (A : Grid) (x y i : ℕ) :
    val (shiftX i A) x y = (x : ℤ)^i * val A x y := by
  induction i with
  | zero => simp [shiftX]
  | succ i ih =>
    change (x : ℤ) * val (shiftX i A) x y + 0 = _
    rw [ih, pow_succ]
    ring

private theorem val_shiftY (A : Grid) (x y j : ℕ) :
    val (shiftY j A) x y = (y : ℤ)^j * val A x y := by
  have hy (C : Grid) : val (C.map fun r => 0 :: r) x y = y * val C x y := by
    induction C with
    | nil => simp [val]
    | cons r C ih =>
      simp only [val, row, List.foldr_cons, List.map_cons] at ih ⊢
      rw [ih]
      ring
  induction j with
  | zero => simp [shiftY]
  | succ j ih =>
    rw [shiftY, hy, ih, pow_succ]
    ring

private theorem product_zero (U : Multiplier) (A : Grid) (x y : ℕ) (h : val A x y = 0) :
    val (product U A) x y = 0 := by
  induction U with
  | nil => simp [product, val]
  | cons t U ih =>
    obtain ⟨i,j,c⟩ := t
    rw [product, val_add, val_shiftX, val_shiftY, val_scale, h, ih]
    simp

theorem nonzero_of_product {P Q R S : List (List ℕ)} {U V : Multiplier}
    (hc : checkProduct P Q R S U V = true) (x y : ℕ) :
    ((Pack.horner P x y : ℤ) - Pack.horner Q x y ≠ 0) ∨
    ((Pack.horner R x y : ℤ) - Pack.horner S x y ≠ 0) := by
  simp only [checkProduct, nonnegRows, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hc
  have hp := lt_of_lt_of_le hc.1 (lower _ x y hc.2)
  by_contra! h
  rw [linearCombination, val_add,
    product_zero U _ x y ((val_difference _ _ _ _).trans h.1),
    product_zero V _ x y ((val_difference _ _ _ _).trans h.2), add_zero] at hp
  exact (lt_irrefl _) hp

theorem nonnegRows_split {A : Grid} (n : ℕ) (h₁ : nonnegRows (A.take n) = true)
    (h₂ : nonnegRows (A.drop n) = true) : nonnegRows A = true := by
  unfold nonnegRows at *
  rw [← List.take_append_drop n A, List.all_append, h₁, h₂]
  rfl

/-- Test a range of rows. Dropping the prefix requires only its list structure. -/
def rowBlock (A : Grid) (start count : ℕ) : Bool :=
  nonnegRows ((A.drop start).take count)

theorem nonnegRows_continue {A : Grid} (start count : ℕ)
    (h₁ : rowBlock A start count = true) (h₂ : nonnegRows (A.drop (start+count)) = true) :
    nonnegRows (A.drop start) = true := by
  apply nonnegRows_split count h₁
  rwa [List.drop_drop]

theorem nonnegRows_first {A : Grid} (count : ℕ) (h₁ : rowBlock A 0 count = true)
    (h₂ : nonnegRows (A.drop count) = true) : nonnegRows A = true := by
  exact nonnegRows_split count (by simpa only [rowBlock, List.drop_zero] using h₁) h₂

theorem checkProduct_of_rows {P Q R S : List (List ℕ)} {U V : Multiplier}
    (hp : 0 < (((linearCombination P Q R S U V).headD []).headD 0))
    (ha : nonnegRows (linearCombination P Q R S U V) = true) :
    checkProduct P Q R S U V = true := by
  simp only [checkProduct, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp,ha⟩

end Erdos699.Seven.Jet.Combo
