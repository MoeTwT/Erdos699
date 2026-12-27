module

public import Erdos699.EightInterpolation
public import Erdos699.NineCompact
public import Erdos699.EightProduct2010PolyData
import Erdos699.SevenJetDenseWide

/-!
# Certificate for column eight from separately checked Taylor conditions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Product2010.Poly
open Nine.Interpolation

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 180000000
set_option exponentiation.threshold 1000000

open Erdos699.Seven.Jet in
private theorem packed00 : Dense.widePack data 483 1 0 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed01 : Dense.widePack data 483 4 0 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed02 : Dense.widePack data 483 6 0 2 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed03 : Dense.widePack data 483 15 0 3 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed04 : Dense.widePack data 483 14 0 4 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed05 : Dense.widePack data 483 8 0 5 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed06 : Dense.widePack data 483 4 0 6 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed07 : Dense.widePack data 483 1 0 7 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed10 : Dense.widePack data 483 4 1 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed11 : Dense.widePack data 483 4 1 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed12 : Dense.widePack data 483 13 1 2 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed13 : Dense.widePack data 483 8 1 3 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed14 : Dense.widePack data 483 11 1 4 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed15 : Dense.widePack data 483 7 1 5 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed16 : Dense.widePack data 483 4 1 6 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed20 : Dense.widePack data 483 6 2 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed21 : Dense.widePack data 483 13 2 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed22 : Dense.widePack data 483 8 2 2 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed23 : Dense.widePack data 483 7 2 3 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed24 : Dense.widePack data 483 12 2 4 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed25 : Dense.widePack data 483 9 2 5 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed30 : Dense.widePack data 483 15 3 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed31 : Dense.widePack data 483 8 3 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed32 : Dense.widePack data 483 7 3 2 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed33 : Dense.widePack data 483 8 3 3 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed34 : Dense.widePack data 483 14 3 4 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed40 : Dense.widePack data 483 14 4 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed41 : Dense.widePack data 483 11 4 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed42 : Dense.widePack data 483 12 4 2 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed43 : Dense.widePack data 483 14 4 3 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed50 : Dense.widePack data 483 8 5 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed51 : Dense.widePack data 483 7 5 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed52 : Dense.widePack data 483 9 5 2 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed60 : Dense.widePack data 483 4 6 0 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed61 : Dense.widePack data 483 4 6 1 0 = 0 := by decide +kernel

open Erdos699.Seven.Jet in
private theorem packed70 : Dense.widePack data 483 1 7 0 0 = 0 := by decide +kernel

private theorem row0 : row data 483 m axis 0 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 9 := ht
  interval_cases t
  · exact Compact.of_pack (r := 1) (by decide) packed00
  · exact Compact.of_pack (r := 4) (by decide) packed01
  · exact Compact.of_pack (r := 6) (by decide) packed02
  · exact Compact.of_pack (r := 15) (by decide) packed03
  · exact Compact.of_pack (r := 14) (by decide) packed04
  · exact Compact.of_pack (r := 8) (by decide) packed05
  · exact Compact.of_pack (r := 4) (by decide) packed06
  · exact Compact.of_pack (r := 1) (by decide) packed07
  · exact Compact.of_zero (by decide)

private theorem row1 : row data 483 m axis 1 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 8 := ht
  interval_cases t
  · exact Compact.of_pack (r := 4) (by decide) packed10
  · exact Compact.of_pack (r := 4) (by decide) packed11
  · exact Compact.of_pack (r := 13) (by decide) packed12
  · exact Compact.of_pack (r := 8) (by decide) packed13
  · exact Compact.of_pack (r := 11) (by decide) packed14
  · exact Compact.of_pack (r := 7) (by decide) packed15
  · exact Compact.of_pack (r := 4) (by decide) packed16
  · exact Compact.of_zero (by decide)

private theorem row2 : row data 483 m axis 2 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 7 := ht
  interval_cases t
  · exact Compact.of_pack (r := 6) (by decide) packed20
  · exact Compact.of_pack (r := 13) (by decide) packed21
  · exact Compact.of_pack (r := 8) (by decide) packed22
  · exact Compact.of_pack (r := 7) (by decide) packed23
  · exact Compact.of_pack (r := 12) (by decide) packed24
  · exact Compact.of_pack (r := 9) (by decide) packed25
  · exact Compact.of_zero (by decide)

private theorem row3 : row data 483 m axis 3 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 6 := ht
  interval_cases t
  · exact Compact.of_pack (r := 15) (by decide) packed30
  · exact Compact.of_pack (r := 8) (by decide) packed31
  · exact Compact.of_pack (r := 7) (by decide) packed32
  · exact Compact.of_pack (r := 8) (by decide) packed33
  · exact Compact.of_pack (r := 14) (by decide) packed34
  · exact Compact.of_zero (by decide)

private theorem row4 : row data 483 m axis 4 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 5 := ht
  interval_cases t
  · exact Compact.of_pack (r := 14) (by decide) packed40
  · exact Compact.of_pack (r := 11) (by decide) packed41
  · exact Compact.of_pack (r := 12) (by decide) packed42
  · exact Compact.of_pack (r := 14) (by decide) packed43
  · exact Compact.of_zero (by decide)

private theorem row5 : row data 483 m axis 5 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 4 := ht
  interval_cases t
  · exact Compact.of_pack (r := 8) (by decide) packed50
  · exact Compact.of_pack (r := 7) (by decide) packed51
  · exact Compact.of_pack (r := 9) (by decide) packed52
  · exact Compact.of_zero (by decide)

private theorem row6 : row data 483 m axis 6 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 3 := ht
  interval_cases t
  · exact Compact.of_pack (r := 4) (by decide) packed60
  · exact Compact.of_pack (r := 4) (by decide) packed61
  · exact Compact.of_zero (by decide)

private theorem row7 : row data 483 m axis 7 = true := by
  apply Compact.row_of_points
  intro t ht
  have hlt : t < 2 := ht
  interval_cases t
  · exact Compact.of_pack (r := 1) (by decide) packed70
  · exact Compact.of_zero (by decide)

private theorem all_rows (s : ℕ) (hs : s < 8) : row data 483 m axis s = true := by
  interval_cases s
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

theorem witness {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2) :
    ∃ F : ℕ, 0 < F ∧ F ≤ 2^269 * n^184 ∧ Covers j (n-j) F m :=
  Eight.Interpolation.witness (L:=data) (D:=56) (B:=269) (A:=64)
    (h:=483) (axis:=axis) (m:=m) hij hj (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) all_rows

end Erdos699.Peaks.Eight.Product2010.Poly
