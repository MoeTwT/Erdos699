module

public import Erdos699.EightDoubleSound
public import Erdos699.EightDoubleTable6
public import Erdos699.EightDoubleTable7
public import Erdos699.EightDoubleTable8
public import Erdos699.EightDoubleTable9

/-! # Exhaustion by the two moment lookups -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Wide

set_option Elab.async false
set_option maxHeartbeats 1000000

def lookupSix (d : ℕ) : ℕ → List Row :=
  if d = 6 then sixth6 else if d = 7 then sixth7 else
  if d = 8 then sixth8 else if d = 9 then sixth9 else fun _ => freeRows 6 d

def lookupSeven (d : ℕ) : ℕ → List Row :=
  if d = 6 then seventh6 else if d = 7 then seventh7 else
  if d = 8 then seventh8 else if d = 9 then seventh9 else fun _ => freeRows 7 d

theorem mem_lookupSix {d : ℕ} {C : Row} (h : allowedRow 6 d C) :
    C ∈ lookupSix d C.first := by
  unfold lookupSix
  split
  · subst d; exact mem_sixth6 h
  split
  · subst d; exact mem_sixth7 h
  split
  · subst d; exact mem_sixth8 h
  split
  · subst d; exact mem_sixth9 h
  exact mem_freeRows (by decide) h

theorem mem_lookupSeven {d : ℕ} {D : Row} (h : allowedRow 7 d D) :
    D ∈ lookupSeven d (rowKey D) := by
  unfold lookupSeven
  split
  · subst d; exact mem_seventh6 h
  split
  · subst d; exact mem_seventh7 h
  split
  · subst d; exact mem_seventh8 h
  split
  · subst d; exact mem_seventh9 h
  exact mem_freeRows (by decide) h

def scan (d : ℕ) (p : FinalTest) : Bool :=
  (freeRows 3 d).all (scanOne (lookupSix d) (lookupSeven d) d p)

theorem apply_scan {d : ℕ} {A B C D : Row} {p : FinalTest}
    (hs : scan d p = true)
    (ha : allowedRow 3 d A) (hb : allowedRow 4 d B)
    (hc : allowedRow 6 d C) (hd : allowedRow 7 d D)
    (hlo : 14 ≤ A.count+B.count+C.count+D.count)
    (hhi : A.count+B.count+C.count+D.count ≤ 17)
    (hm : C.first+2*A.first = 3*B.first ∧ D.first+3*A.first = 4*B.first ∧
      D.second+2*B.second = A.second+2*C.second)
    (hf : FreeBounds d A B C D) (hp : d = 8 → simplePattern A B C D = true) :
    p A B C D = true :=
  apply_scanOne (List.all_eq_true.mp hs _ (mem_freeRows (by decide) ha))
    hb (mem_lookupSix hc) (mem_lookupSeven hd) hlo hhi hm hf hp

end Erdos699.Peaks.Eight.Quint.Wide
