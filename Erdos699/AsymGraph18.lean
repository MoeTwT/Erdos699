module

public import Erdos699.AsymTail

/-! A list of effective seeds and a complete branching certificate. -/

@[expose] public section
namespace Erdos699.Peaks.Asym
open CapTree

set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def rows18 : List Row := [
  ⟨17, 2, 1, 4, 17, 16, 1, 17, 16, 4, 5, 12, 27589, 29690, 1451212268555831459144, 9, 1117, 5, 615, 3⟩,
  ⟨3, 11, 5, 2, 243, 242, 1, 243, 121, 4, 13, 3, 22205, 2256, 165089456840698050166172023525925751122, 4, 525, 5, 1112, 10⟩,
  ⟨7, 13, 3, 2, 343, 338, 5, 343, 169, 3, 8, 6, 2758, 14196, 310702071276864052350874677, 27, 1034, 6, 1111, 7⟩,
  ⟨13, 5, 1, 2, 26, 25, 1, 13, 25, 7, 6, 10, 1374467, 39538, 1167641034319281940340, 47, 1079, 5, 1036, 5⟩,
  ⟨7, 2, 3, 10, 1029, 1024, 5, 343, 1024, 5, 10, 12, 415598, 3829341, 15718423009701217663935984758424092544927372445754760, 11, 991, 11, 1039, 12⟩,
  ⟨5, 7, 2, 2, 50, 49, 1, 25, 49, 5, 8, 7, 76627, 31693, 23366695534950696291242682, 10, 794, 5, 1040, 6⟩,
  ⟨3, 11, 5, 2, 243, 242, 1, 243, 121, 5, 14, 5, 215726, 56974, 14690984927384989778342552046900384702627685161, 3, 621, 7, 1029, 11⟩,
  ⟨17, 2, 1, 4, 17, 16, 1, 17, 16, 2, 3, 5, 150, 199, 9925519824, 25, 1034, 3, 723, 2⟩,
  ⟨2, 5, 7, 3, 128, 125, 3, 128, 125, 4, 12, 15, 150367, 113573706, 125684968402469260807259841701164482206770099133, 10, 1021, 10, 855, 9⟩,
  ⟨5, 7, 2, 2, 50, 49, 1, 25, 49, 5, 5, 9, 56974, 9179, 166952985168411436950343, 12, 1012, 5, 874, 5⟩,
  ⟨17, 2, 1, 4, 17, 16, 1, 17, 16, 5, 12, 8, 271051, 700980, 7595914406331033327784694, 18, 772, 5, 988, 6⟩,
  ⟨13, 3, 3, 7, 2197, 2187, 10, 2197, 2187, 3, 16, 15, 25510, 2113118736, 1506146694199405492361167888818842415667484089606978135798041767847595084413629, 5, 924, 16, 975, 17⟩,
  ⟨5, 7, 2, 2, 50, 49, 1, 25, 49, 8, 10, 13, 48725061, 6894086, 316779592968761634661165638515857720000, 10, 915, 8, 949, 8⟩,
  ⟨17, 2, 1, 4, 17, 16, 1, 17, 16, 5, 9, 11, 271051, 948633, 9111017450757902035987842, 72, 947, 5, 811, 5⟩,
  ⟨5, 3, 4, 7, 4375, 4374, 1, 625, 2187, 5, 5, 8, 41572, 5777, 83413597191237509483135064843827992771038076000, 10, 930, 10, 855, 9⟩,
  ⟨3, 11, 5, 2, 243, 242, 1, 243, 121, 4, 11, 6, 27589, 62145, 130221363134436161425893880884780507058085, 15, 697, 7, 912, 9⟩,
  ⟨17, 2, 1, 4, 17, 16, 1, 17, 16, 5, 10, 9, 215726, 510665, 633778557054097261018448, 10, 869, 5, 911, 5⟩,
  ⟨3, 11, 5, 2, 243, 242, 1, 243, 121, 5, 11, 12, 507966, 8208159, 176200267695046383321584173291760684794993814043998712051, 19, 866, 11, 711, 9⟩,
  ⟨3, 11, 5, 2, 243, 242, 1, 243, 121, 6, 15, 11, 5088442, 49274092, 1877487082278110482681433968189972713348039247976333979988610163, 13, 770, 11, 830, 12⟩]

private def tree18 : Tree :=
  (.split 17 (.split 13 (.split 12 (.split 15 (.split 10 (.split 4 (.split 1 (.split 8 .leaf .leaf) (.split 8 .leaf (.split 6 .leaf .leaf))) (.split 5 (.split 1 .leaf (.split 2 .leaf .leaf)) (.split 1 .leaf (.split 6 .leaf .leaf)))) (.split 5 (.split 1 (.split 2 .leaf .leaf) (.split 2 (.split 6 .leaf .leaf) (.split 6 (.split 16 .leaf .leaf) (.split 16 .leaf .leaf)))) (.split 1 (.split 16 .leaf .leaf) (.split 6 (.split 16 .leaf .leaf) (.split 16 .leaf .leaf))))) (.split 10 (.split 4 (.split 8 .leaf (.split 18 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) .leaf)) (.split 5 (.split 2 .leaf (.split 18 .leaf .leaf)) (.split 18 (.split 16 .leaf .leaf) (.split 16 .leaf .leaf))))) (.split 8 (.split 15 (.split 3 (.split 9 (.split 1 .leaf (.split 16 .leaf .leaf)) (.split 1 (.split 16 .leaf .leaf) (.split 16 (.split 6 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)) (.split 6 .leaf .leaf)))) (.split 1 (.split 16 (.split 10 .leaf .leaf) .leaf) (.split 16 (.split 6 (.split 10 .leaf (.split 9 .leaf .leaf)) (.split 10 .leaf (.split 9 .leaf .leaf))) (.split 6 (.split 9 .leaf .leaf) (.split 9 .leaf .leaf))))) (.split 3 (.split 9 (.split 16 .leaf .leaf) (.split 16 (.split 18 .leaf .leaf) (.split 18 .leaf .leaf))) (.split 16 (.split 18 (.split 10 .leaf .leaf) (.split 10 .leaf .leaf)) (.split 18 .leaf .leaf)))) (.split 15 (.split 10 (.split 1 .leaf (.split 6 .leaf .leaf)) (.split 1 .leaf .leaf)) (.split 10 .leaf .leaf)))) (.split 12 (.split 15 (.split 5 (.split 0 (.split 1 (.split 2 .leaf .leaf) (.split 2 (.split 7 .leaf .leaf) (.split 7 .leaf .leaf))) (.split 1 .leaf (.split 2 .leaf .leaf))) (.split 0 (.split 1 (.split 7 .leaf .leaf) (.split 7 (.split 6 .leaf .leaf) (.split 6 .leaf .leaf))) (.split 1 .leaf (.split 6 .leaf .leaf)))) (.split 5 (.split 0 (.split 2 .leaf (.split 7 .leaf .leaf)) (.split 2 .leaf .leaf)) (.split 0 (.split 7 (.split 18 .leaf .leaf) (.split 18 .leaf .leaf)) .leaf))) (.split 15 (.split 3 (.split 0 (.split 9 (.split 1 .leaf (.split 7 .leaf .leaf)) (.split 1 (.split 7 .leaf .leaf) (.split 7 (.split 6 .leaf .leaf) (.split 6 .leaf .leaf)))) (.split 9 .leaf (.split 1 .leaf (.split 6 .leaf .leaf)))) (.split 0 (.split 1 (.split 7 .leaf .leaf) (.split 7 (.split 6 (.split 9 .leaf .leaf) .leaf) (.split 6 .leaf .leaf))) (.split 1 .leaf (.split 6 .leaf .leaf)))) (.split 3 (.split 0 (.split 9 .leaf (.split 7 (.split 18 .leaf .leaf) (.split 18 .leaf .leaf))) (.split 9 .leaf .leaf)) (.split 0 (.split 7 (.split 18 .leaf .leaf) (.split 18 .leaf .leaf)) (.split 18 .leaf .leaf)))))) (.split 13 (.split 14 (.split 11 (.split 10 (.split 4 .leaf (.split 5 .leaf .leaf)) (.split 5 (.split 16 .leaf .leaf) .leaf)) (.split 10 (.split 4 (.split 8 .leaf .leaf) (.split 5 .leaf .leaf)) (.split 5 (.split 2 .leaf .leaf) (.split 16 .leaf .leaf)))) (.split 12 (.split 10 (.split 4 .leaf .leaf) (.split 5 .leaf .leaf)) (.split 8 (.split 3 (.split 9 .leaf .leaf) .leaf) .leaf))) (.split 14 (.split 11 (.split 5 (.split 0 .leaf .leaf) (.split 0 .leaf .leaf)) (.split 5 (.split 0 (.split 2 .leaf .leaf) .leaf) (.split 0 (.split 7 .leaf .leaf) .leaf))) (.split 12 (.split 5 .leaf .leaf) (.split 3 (.split 0 .leaf .leaf) .leaf)))))

private theorem checked18 : valid 18 4 6799 [2, 3, 5, 7, 11, 13, 17] rows18 tree18 = true := by
  decide +kernel

theorem tail18 {n i : ℕ} (hi : 18 ≤ i) (hn : 2^32768 ≤ n) :
    (512 * total n i)^3 ≤ n ^ (3*(indices i).card - 4) :=
  tail hi hn checked18

end Erdos699.Peaks.Asym
