module

public import Erdos699.JetMoment
import all Erdos699.JetCeiling
import all Erdos699.JetMoment

/-!
# Degree bounds using parallel-line moments

The two profiles are tests on abstract depths. Every certificate bounds
all natural multiplicities satisfying its hypotheses. The tail beyond the
finite intervals follows from the quadratic genus inequality.
-/

@[expose] public section
namespace Erdos699.JetCover.Grid.Moments

open Boundary
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def freshL1 : Fin 36 → ℕ :=
  ![280,
    147,147,
    89,102,89,
    246,254,254,246,
    184,212,208,212,184,
    0,62,78,78,62,0,
    48,133,207,224,207,133,48,
    6,90,164,240,240,164,90,6]

theorem freshL1_5102_cover :
    ∀ t, 1000 * demand ![720000,706000,720000,720000] ![5,1,0,2] t ≤
      1000000 * ∑ i with row i = t, freshL1 i := by decide +kernel

private theorem rangefreshL182 : ProofAt freshL1 1000 82 86 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 17 84 218 597595 3085
      ![39,39,300,0,0,239,26,26,20,20,318,314] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 4 19 12 140386 786
          ![72,85,79,0,47,59,89,60,60,63,80,92] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 5 24 18 172927 994
          ![85,85,104,116,67,64,0,68,115,77,106,107] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 1 5 3 32033 212
          ![15,36,14,0,13,15,20,16,29,16,18,20] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 2 9 8 67238 463
          ![33,66,37,37,31,30,0,32,80,33,37,47] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 4 19 12 140386 786
          ![85,72,79,47,0,59,60,89,63,60,80,92] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 5 24 18 172927 994
          ![85,85,104,67,116,64,68,0,77,115,106,107] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 1 5 3 32033 212
          ![36,15,14,13,0,15,16,20,16,29,18,20] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 2 9 8 67238 463
          ![66,33,37,31,37,30,32,0,33,80,37,47] (by decide +kernel) (by decide +kernel)

private theorem rangefreshL181 : ProofAt freshL1 1000 81 81 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 1 5 14 33659 195
      ![1,1,20,0,0,13,0,0,2,2,19,25] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 1 5 3 33075 201
          ![17,26,18,0,12,16,21,13,16,16,21,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 1 5 3 33424 197
          ![15,15,20,23,12,13,0,14,24,18,20,23] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 1 5 3 31877 214
          ![18,35,18,0,13,14,16,16,26,15,18,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 5 4 28891 252
          ![20,34,20,16,15,16,0,17,41,21,25,27] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 1 5 3 33075 201
          ![26,17,18,12,0,16,13,21,16,16,21,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 1 5 3 33424 197
          ![15,15,20,12,23,13,14,0,18,24,20,23] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 1 5 3 31877 214
          ![35,18,18,13,0,14,16,16,15,26,18,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 5 4 28891 252
          ![34,20,20,15,16,16,17,0,21,41,25,27] (by decide +kernel) (by decide +kernel)

theorem freshL1_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, freshL1 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 80 := by
  have hd : d ≤ 110 := by
    have hc := genus_cut freshL1 1000 5134 979772
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 111 ≤ d by omega)
    rw [show 2 * (1000 * (111 + u)) + 2 - 5134 = 216868 + 2000 * u by omega,
      show 111 + u - 1 = 110 + u by omega, show 111 + u - 2 = 109 + u by omega] at hc
    have hp : 979772 * (4 * ((110 + u) * (109 + u)) + 36) +
        (80912 * u ^ 2 + 9191728 * u + 6592512) = (216868 + 2000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h98 : 98 ≤ d
  · exact exclude 1000 freshL1 98 110 9 35 379186 1804
      ![156,156,181,114,114,136,127,127,154,154,166,219] (by decide +kernel)
      (by decide +kernel) d m h98 (by omega) h he hl
  by_cases h90 : 90 ≤ d
  · exact exclude 1000 freshL1 90 97 4 18 156511 694
      ![57,57,79,42,42,63,47,47,55,55,68,82] (by decide +kernel)
      (by decide +kernel) d m h90 (by omega) h he hl
  by_cases h87 : 87 ≤ d
  · exact exclude 1000 freshL1 87 89 3 14 108782 573
      ![42,42,57,41,41,46,43,43,47,47,62,62] (by decide +kernel)
      (by decide +kernel) d m h87 (by omega) h he hl
  by_cases h82 : 82 ≤ d
  · exact rangefreshL182 d m h82 (by omega) h he hl hm
  exact rangefreshL181 d m hlo (by omega) h he hl hm

def freshR1 : Fin 36 → ℕ :=
  ![287,
    146,146,
    89,102,89,
    245,255,255,245,
    187,210,206,210,187,
    0,64,76,76,64,0,
    45,134,209,224,209,134,45,
    1,89,165,245,245,165,89,1]

theorem freshR1_5102_cover :
    ∀ t, 1000 * demand ![720000,709300,713600,720000] ![5,1,0,2] t ≤
      1000000 * ∑ i with row i = t, freshR1 i := by decide +kernel

private theorem rangefreshR1178 : ProofAt freshR1 1000 178 182 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 9 22 79 715269 1133
      ![23,23,128,0,0,83,0,0,6,6,109,123] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 2 5 5 157871 236
          ![18,37,19,0,13,18,32,15,21,17,20,26] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 2 5 5 155759 249
          ![21,23,27,30,14,18,0,17,32,20,22,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 2 5 5 150079 277
          ![20,56,18,0,15,17,24,17,39,21,23,27] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 2 5 7 145630 302
          ![21,49,22,23,14,18,0,20,61,21,24,29] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 2 5 5 157871 236
          ![37,18,19,13,0,18,15,32,17,21,20,26] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 2 5 5 155759 249
          ![23,21,27,14,30,18,17,0,20,32,22,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 2 5 5 150079 277
          ![56,20,18,15,0,17,17,24,21,39,23,27] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 2 5 7 145630 302
          ![49,21,22,14,23,18,20,0,21,61,24,29] (by decide +kernel) (by decide +kernel)

private theorem rangefreshR1176 : ProofAt freshR1 1000 176 177 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 37 93 309 2898923 4446
      ![71,71,459,0,0,355,0,0,55,55,400,508] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 2 5 5 155052 252
          ![22,34,24,0,15,17,33,17,24,18,23,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 2 5 6 151587 273
          ![21,24,28,35,13,20,0,17,33,20,28,34] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 2 5 5 148704 285
          ![21,56,21,0,14,20,26,17,41,18,22,29] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 2 5 7 143097 317
          ![23,53,27,24,17,19,0,16,64,18,26,30] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 2 5 5 155052 252
          ![34,22,24,15,0,17,17,33,18,24,23,25] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 2 5 6 151587 273
          ![24,21,28,13,35,20,17,0,20,33,28,34] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 2 5 5 148704 285
          ![56,21,21,14,0,20,17,26,18,41,22,29] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 2 5 7 143097 317
          ![53,23,27,17,24,19,16,0,18,64,26,30] (by decide +kernel) (by decide +kernel)

theorem freshR1_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, freshR1 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 175 := by
  have hd : d ≤ 208 := by
    have hc := genus_cut freshR1 1000 5139 989509
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 209 ≤ d by omega)
    rw [show 2 * (1000 * (209 + u)) + 2 - 5139 = 412863 + 2000 * u by omega,
      show 209 + u - 1 = 208 + u by omega, show 209 + u - 2 = 207 + u by omega] at hc
    have hp : 989509 * (4 * ((208 + u) * (207 + u)) + 36) +
        (41964 * u ^ 2 + 8867060 * u + 3036429) = (412863 + 2000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h195 : 195 ≤ d
  · exact exclude 1000 freshR1 195 208 22 49 1986469 2404
      ![218,218,248,142,142,185,171,171,169,169,271,300] (by decide +kernel)
      (by decide +kernel) d m h195 (by omega) h he hl
  by_cases h186 : 186 ≤ d
  · exact exclude 1000 freshR1 186 194 53 126 4544821 5506
      ![443,443,612,325,325,430,322,322,430,430,650,774] (by decide +kernel)
      (by decide +kernel) d m h186 (by omega) h he hl
  by_cases h183 : 183 ≤ d
  · exact exclude 1000 freshR1 183 185 9 22 745658 965
      ![81,81,118,62,62,87,60,60,62,62,105,125] (by decide +kernel)
      (by decide +kernel) d m h183 (by omega) h he hl
  by_cases h178 : 178 ≤ d
  · exact rangefreshR1178 d m h178 (by omega) h he hl hm
  exact rangefreshR1176 d m hlo (by omega) h he hl hm

end Erdos699.JetCover.Grid.Moments
