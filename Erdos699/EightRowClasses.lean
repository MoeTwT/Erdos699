module

public import Erdos699.EightSpacing

/-!
# An explicit residue test for column eight

Each surviving placement determines one row class modulo 210 cubed.
The list gives least representatives. Its coverage is checked against
the list obtained from the interpolation inequalities.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight

set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 8192

def rowClasses : List ℕ :=
  [1377, 143376, 187625, 255880, 356377, 468882, 885627, 927129, 928504,
   1012880, 1030376, 1558251, 1642627, 1701625, 1728378, 1871752, 2043252, 2256256,
   2442504, 2485378, 2544376, 2715876, 2800252, 2860625, 2943626, 2987875, 3072251,
   3073626, 3200877, 3243753, 3703376, 3728754, 3744875, 3786377, 3872128, 3873501,
   3916377, 3957877, 4043628, 4229876, 4358502, 4485754, 4503250, 4757753, 4800628,
   4886379, 5115502, 5131625, 5217376, 5303125, 5344626, 5387501, 5516127, 5516128,
   5643379, 5729130, 5974376, 6017250, 6060125, 6187377, 6188752, 6273128, 6376376,
   6486130, 6545126, 6589377, 6758129, 6775625, 7516504, 7532625, 7618376, 7702752,
   7729506, 7745626, 8273504, 8375376, 8419626, 8774626, 8861752]

theorem rowClasses_check :
    rowClasses.length = 79 ∧ rowClasses.Nodup ∧
    (∀ a ∈ rowClasses, a < 9261000) ∧
    ∀ w ∈ concentrated, w ∈ rowClasses.map (fun a => residues a 3) := by
  decide +kernel

theorem class_of_failure {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j)) :
    n % 9261000 ∈ rowClasses := by
  have h := residues_mem (k:=3) hij hj hbad le_rfl (by decide)
  obtain ⟨a,ha,he⟩ := List.mem_map.mp (rowClasses_check.2.2.2 _ h)
  have hmod : n % 9261000 = a % 9261000 := congruent_of_residues he.symm
  rw [hmod, Nat.mod_eq_of_lt (rowClasses_check.2.2.1 a ha)]
  exact ha

end Erdos699.Peaks.Eight
