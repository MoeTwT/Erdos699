module

public import Erdos699.EightTable70

/-!
# Three progressions with small moduli

A finite check projects the list of necessary residues to the two smaller
moduli. The argument for an arbitrary row then uses divisibility of moduli.
-/

@[expose] public section
namespace Erdos699.CyclicEight

set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

theorem short_classes_check :
    ∀ r ∈ rowClasses70, r % 45 ≠ 13 ∧ r % 45 ≠ 39 ∧ r % 35 ≠ 24 := by
  decide +kernel

theorem outside_short_classes {n : ℕ}
    (h : n % 45 = 13 ∨ n % 45 = 39 ∨ n % 35 = 24) : n % 9261000 ∉ rowClasses70 := by
  intro hr
  have hne := short_classes_check _ hr
  rw [Nat.mod_mod_of_dvd n (by decide : 45 ∣ 9261000),
      Nat.mod_mod_of_dvd n (by decide : 35 ∣ 9261000)] at hne
  exact h.elim hne.1 (fun h' => h'.elim hne.2.1 hne.2.2)

theorem short_classes_count :
    ((List.range 315).filter fun r =>
      decide (r % 45 = 13 ∨ r % 45 = 39 ∨ r % 35 = 24)).length = 22 := by
  decide +kernel

end Erdos699.CyclicEight
