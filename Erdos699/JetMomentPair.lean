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

def freshL : Fin 36 → ℕ :=
  ![294,
    140,140,
    88,104,88,
    244,256,256,244,
    184,212,208,212,184,
    0,63,77,77,63,0,
    46,134,207,226,207,134,46,
    4,91,164,241,241,164,91,4]

theorem freshL_2015_cover :
    ∀ t, 1000 * demand ![720000,706000,720000,720000] ![2,0,1,5] t ≤
      1000000 * ∑ i with row i = t, freshL i := by decide +kernel

theorem freshL_1025_cover :
    ∀ t, 1000 * demand ![720000,706000,720000,720000] ![1,0,2,5] t ≤
      1000000 * ∑ i with row i = t, freshL i := by decide +kernel

private theorem rangefreshL131 : ProofAt freshL 1000 131 135 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 4 13 44 230042 581
      ![4,4,60,0,0,32,0,0,2,2,56,69] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 3 10 9 168050 434
          ![30,62,32,0,26,30,59,28,47,35,37,48] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 4 13 11 225360 614
          ![44,59,67,78,37,48,0,35,68,48,59,71] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 1 3 3 60116 156
          ![11,30,12,0,9,10,12,11,21,11,12,17] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 3 4 56875 179
          ![13,28,14,15,9,12,0,11,33,12,15,17] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 3 10 9 168050 434
          ![62,30,32,26,0,30,28,59,35,47,37,48] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 4 13 11 225360 614
          ![59,44,67,37,78,48,35,0,48,68,59,71] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 1 3 3 60116 156
          ![30,11,12,9,0,10,11,12,11,21,12,17] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 3 4 56875 179
          ![28,13,14,9,15,12,11,0,12,33,15,17] (by decide +kernel) (by decide +kernel)

private theorem rangefreshL130 : ProofAt freshL 1000 130 130 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 10 33 106 571322 1417
      ![4,4,141,0,0,106,0,0,9,9,138,158] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 3 10 8 167028 442
          ![34,59,35,0,31,30,58,35,38,38,35,49] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 3 10 7 167963 437
          ![35,35,44,48,30,35,0,31,54,34,42,49] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 1 3 3 58301 169
          ![12,32,13,0,11,11,16,10,22,10,15,17] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 3 4 57836 172
          ![11,28,13,14,8,11,0,10,33,12,14,18] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 3 10 8 167028 442
          ![59,34,35,31,0,30,35,58,38,38,35,49] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 3 10 7 167963 437
          ![35,35,44,30,48,35,31,0,34,54,42,49] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 1 3 3 58301 169
          ![32,12,13,11,0,11,10,16,10,22,15,17] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 3 4 57836 172
          ![28,11,13,8,14,11,10,0,12,33,14,18] (by decide +kernel) (by decide +kernel)

theorem freshL_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, freshL i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 129 := by
  have hd : d ≤ 159 := by
    have hc := genus_cut freshL 1000 5134 986210
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 160 ≤ d by omega)
    rw [show 2 * (1000 * (160 + u)) + 2 - 5134 = 314868 + 2000 * u by omega,
      show 160 + u - 1 = 159 + u by omega, show 160 + u - 2 = 158 + u by omega] at hc
    have hp : 986210 * (4 * ((159 + u) * (158 + u)) + 36) +
        (55160 * u ^ 2 + 8957720 * u + 4083384) = (314868 + 2000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h147 : 147 ≤ d
  · exact exclude 1000 freshL 147 159 7 20 467479 939
      ![76,76,93,64,64,74,60,60,79,79,101,113] (by decide +kernel)
      (by decide +kernel) d m h147 (by omega) h he hl
  by_cases h139 : 139 ≤ d
  · exact exclude 1000 freshL 139 146 24 73 1478061 3436
      ![291,291,365,215,215,230,217,217,310,310,333,442] (by decide +kernel)
      (by decide +kernel) d m h139 (by omega) h he hl
  by_cases h136 : 136 ≤ d
  · exact exclude 1000 freshL 136 138 4 13 244075 476
      ![39,39,51,27,27,41,33,33,41,41,50,54] (by decide +kernel)
      (by decide +kernel) d m h136 (by omega) h he hl
  by_cases h131 : 131 ≤ d
  · exact rangefreshL131 d m h131 (by omega) h he hl hm
  exact rangefreshL130 d m hlo (by omega) h he hl hm

def freshR0 : Fin 36 → ℕ :=
  ![291,
    144,144,
    89,102,89,
    245,255,255,245,
    186,211,206,211,186,
    0,65,75,75,65,0,
    44,134,210,224,210,134,44,
    1,89,165,245,245,165,89,1]

theorem freshR0_2015_cover :
    ∀ t, 1000 * demand ![720000,709300,713600,720000] ![2,0,1,5] t ≤
      1000000 * ∑ i with row i = t, freshR0 i := by decide +kernel

private theorem rangefreshR0222 : ProofAt freshR0 1000 222 226 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 23 47 148 2354289 2104
      ![33,33,208,0,0,174,0,0,20,20,217,215] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 1 2 3 100770 107
          ![7,18,9,0,6,8,16,6,10,7,9,11] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 1 2 3 100680 108
          ![8,10,11,15,6,7,0,6,16,8,9,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 1 2 3 94433 134
          ![8,30,9,0,7,8,12,8,21,9,10,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 2 4 93691 137
          ![9,24,10,11,7,8,0,8,29,9,10,12] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 1 2 3 100770 107
          ![18,7,9,6,0,8,6,16,7,10,9,11] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 1 2 3 100680 108
          ![10,8,11,6,15,7,6,0,8,16,9,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 1 2 3 94433 134
          ![30,8,9,7,0,8,8,12,9,21,10,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 2 4 93691 137
          ![24,9,10,7,11,8,8,0,9,29,10,12] (by decide +kernel) (by decide +kernel)

private theorem rangefreshR0221 : ProofAt freshR0 1000 221 221 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 19 39 126 1914083 1839
      ![38,38,206,0,0,127,0,0,5,5,178,234] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 1 2 3 98325 118
          ![8,19,9,0,6,8,17,8,11,9,10,13] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 1 2 3 100906 107
          ![8,9,11,15,5,8,0,7,14,7,11,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 1 2 3 95523 129
          ![9,29,8,0,7,7,12,7,20,8,10,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 1 2 4 92399 143
          ![10,25,10,13,7,7,0,8,31,10,10,12] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 1 2 3 98325 118
          ![19,8,9,6,0,8,8,17,9,11,10,13] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 1 2 3 100906 107
          ![9,8,11,5,15,8,7,0,7,14,11,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 1 2 3 95523 129
          ![29,9,8,7,0,7,7,12,8,20,10,12] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 1 2 4 92399 143
          ![25,10,10,7,13,7,8,0,10,31,10,12] (by decide +kernel) (by decide +kernel)

theorem freshR0_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, freshR0 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 220 := by
  have hd : d ≤ 252 := by
    have hc := genus_cut freshR0 1000 5139 991373
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 253 ≤ d by omega)
    rw [show 2 * (1000 * (253 + u)) + 2 - 5139 = 500863 + 2000 * u by omega,
      show 253 + u - 1 = 252 + u by omega, show 253 + u - 2 = 251 + u by omega] at hc
    have hp : 991373 * (4 * ((252 + u) * (251 + u)) + 36) +
        (34508 * u ^ 2 + 8809524 * u + 2755357) = (500863 + 2000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h239 : 239 ≤ d
  · exact exclude 1000 freshR0 239 252 118 223 13429488 9180
      ![848,848,1048,534,534,776,612,612,657,657,962,1092] (by decide +kernel)
      (by decide +kernel) d m h239 (by omega) h he hl
  by_cases h231 : 231 ≤ d
  · exact exclude 1000 freshR0 231 238 18 35 1932020 1656
      ![143,143,190,79,79,158,115,115,113,113,182,226] (by decide +kernel)
      (by decide +kernel) d m h231 (by omega) h he hl
  by_cases h227 : 227 ≤ d
  · exact exclude 1000 freshR0 227 230 5 10 520934 465
      ![38,38,57,29,29,42,29,29,33,30,53,58] (by decide +kernel)
      (by decide +kernel) d m h227 (by omega) h he hl
  by_cases h222 : 222 ≤ d
  · exact rangefreshR0222 d m h222 (by omega) h he hl hm
  exact rangefreshR0221 d m hlo (by omega) h he hl hm

def freshR2 : Fin 36 → ℕ :=
  ![291,
    140,140,
    91,105,91,
    245,255,255,245,
    186,211,206,211,186,
    0,65,75,75,65,0,
    46,134,208,224,208,134,46,
    1,90,165,244,244,165,90,1]

theorem freshR2_1025_cover :
    ∀ t, 1000 * demand ![720000,709300,713600,720000] ![1,0,2,5] t ≤
      1000000 * ∑ i with row i = t, freshR2 i := by decide +kernel

private theorem rangefreshR2160 : ProofAt freshR2 1000 160 164 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 7 19 66 501669 883
      ![10,10,98,0,0,56,0,0,4,4,83,90] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 3 8 8 216340 389
          ![30,63,36,0,22,27,48,27,35,24,39,38] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 3 8 8 214078 405
          ![31,34,43,49,18,29,0,29,50,31,39,52] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 2 5 5 147099 293
          ![22,59,20,0,18,16,27,17,43,22,22,27] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 2 5 7 141749 324
          ![22,52,28,27,16,22,0,18,60,21,26,32] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 3 8 8 216340 389
          ![63,30,36,22,0,27,27,48,24,35,39,38] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 3 8 8 214078 405
          ![34,31,43,18,49,29,29,0,31,50,39,52] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 2 5 5 147099 293
          ![59,22,20,18,0,16,17,27,22,43,22,27] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 2 5 7 141749 324
          ![52,22,28,16,27,22,18,0,21,60,26,32] (by decide +kernel) (by decide +kernel)

private theorem rangefreshR2159 : ProofAt freshR2 1000 159 159 Compatible := by
  refine interval _ _ _ _ ?_ ?_
  · exact slack_price _ _ _ _ 13 36 122 917528 1616
      ![5,5,164,0,0,112,0,0,13,13,135,193] (by decide +kernel) (by decide +kernel)
  · intro v
    cases v
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ false 0 1 2 3 8 8 215351 395
          ![31,63,37,0,19,25,54,23,37,30,34,42] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 1 2 3 3 8 8 210844 425
          ![30,35,46,50,28,33,0,27,51,29,42,54] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 1 3 2 5 5 146932 294
          ![22,59,20,0,17,17,25,21,44,18,23,28] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ false 0 2 3 2 5 8 140084 334
          ![23,52,28,26,16,22,0,19,64,19,30,35] (by decide +kernel) (by decide +kernel)
    · refine ⟨?_,?_,?_,?_⟩
      · exact moment_price _ _ _ _ true 0 1 2 3 8 8 215351 395
          ![63,31,37,19,0,25,23,54,30,37,34,42] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 1 2 3 3 8 8 210844 425
          ![35,30,46,28,50,33,27,0,29,51,42,54] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 1 3 2 5 5 146932 294
          ![59,22,20,17,0,17,21,25,18,44,23,28] (by decide +kernel) (by decide +kernel)
      · exact moment_price _ _ _ _ true 0 2 3 2 5 8 140084 334
          ![52,23,28,16,26,22,19,0,19,64,30,35] (by decide +kernel) (by decide +kernel)

theorem freshR2_ceiling (d : ℕ) (m : Fin 36 → ℕ)
    (h : (∑ i, m i * (m i - 1)) ≤ (d - 1) * (d - 2))
    (he : 1000 * d < ∑ i, freshR2 i * m i)
    (hl : ∀ l, (∑ i, hit l i * m i) ≤ d) (hm : Compatible d m) : d ≤ 158 := by
  have hd : d ≤ 190 := by
    have hc := genus_cut freshR2 1000 5138 988510
      (by decide +kernel) (by decide +kernel) d m h he
    by_contra! hgt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show 191 ≤ d by omega)
    rw [show 2 * (1000 * (191 + u)) + 2 - 5138 = 376864 + 2000 * u by omega,
      show 191 + u - 1 = 190 + u by omega, show 191 + u - 2 = 189 + u by omega] at hc
    have hp : 988510 * (4 * ((190 + u) * (189 + u)) + 36) +
        (45960 * u ^ 2 + 8874840 * u + 1311736) = (376864 + 2000 * u) ^ 2 := by ring
    omega
  by_contra! hlo
  by_cases h177 : 177 ≤ d
  · exact exclude 1000 freshR2 177 190 19 46 1547252 2254
      ![188,188,287,135,135,203,161,161,160,160,217,259] (by decide +kernel)
      (by decide +kernel) d m h177 (by omega) h he hl
  by_cases h169 : 169 ≤ d
  · exact exclude 1000 freshR2 169 176 9 23 684669 1130
      ![95,95,128,79,66,89,80,80,89,89,106,134] (by decide +kernel)
      (by decide +kernel) d m h169 (by omega) h he hl
  by_cases h165 : 165 ≤ d
  · exact exclude 1000 freshR2 165 168 3 8 221900 359
      ![30,30,40,22,22,28,23,23,26,26,41,48] (by decide +kernel)
      (by decide +kernel) d m h165 (by omega) h he hl
  by_cases h160 : 160 ≤ d
  · exact rangefreshR2160 d m h160 (by omega) h he hl hm
  exact rangefreshR2159 d m hlo (by omega) h he hl hm

end Erdos699.JetCover.Grid.Moments
