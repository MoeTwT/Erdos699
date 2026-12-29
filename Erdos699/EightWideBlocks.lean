module

public import Erdos699.EightDoubleEarly

/-!
# Checking exhaustive sections in small blocks

Every join reconstructs the original list, independently of the block
lengths. The last block checks the entire remaining suffix.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

def testPair (sixth seventh : ℕ → List Row) (d : ℕ) (p : FinalTest) (A B : Row) : Bool :=
  !(freeFit2 d A B) ||
    (sixth (3*B.first-2*A.first)).all (scanThird seventh d p A B)

def testPair8 (sixth seventh : ℕ → List Row) (p : FinalTest) (A B : Row) : Bool :=
  !(simple2 A B) || !(freeFit2 8 A B) ||
    (sixth (3*B.first-2*A.first)).all (scanThird8 seventh p A B)

def band (d : ℕ) (p : Row → Bool) (i k : ℕ) : Bool :=
  (((freeRows 4 d).drop i).take k).all p

def suffix (d : ℕ) (p : Row → Bool) (i : ℕ) : Bool :=
  ((freeRows 4 d).drop i).all p

theorem stitch {d i k : ℕ} {p : Row → Bool} (hl : band d p i k = true)
    (hr : suffix d p (i+k) = true) : suffix d p i = true := by
  unfold suffix at *
  unfold band at hl
  rw [← List.take_append_drop k ((freeRows 4 d).drop i), List.all_append, List.drop_drop,
    hl,hr,Bool.true_and]

theorem checked_row {d : ℕ} {p : FinalTest} {sixth seventh : ℕ → List Row} {A : Row}
    (h : suffix d (testPair sixth seventh d p A) 0 = true) :
    scanOne sixth seventh d p A = true := by
  rw [suffix,List.drop_zero] at h
  exact h

theorem checked_eight {p : FinalTest} {sixth seventh : ℕ → List Row} {A : Row}
    (h : suffix 8 (testPair8 sixth seventh p A) 0 = true) :
    scanOne sixth seventh 8 p A = true := by
  rw [suffix,List.drop_zero] at h
  exact scanOne8_sound h

end Erdos699.Peaks.Eight.Quint.Wide
