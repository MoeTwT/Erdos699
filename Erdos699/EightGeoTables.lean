module

public import Erdos699.EightGeoRows

/-!
# Decic sections indexed by moments

The coverage theorems check each lookup against the complete list of rows.
The first table uses the first moment, the second uses both moments.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo
open Wide
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

def sixth13 (i : ℕ) : List Row :=
  if i < 18 then
    if i < 15 then
      if i < 14 then
        if i = 13 then [⟨3,3,2,2,0,0,0,0⟩] else []
      else
        if i = 14 then [⟨3,2,3,2,0,0,0,0⟩] else []
    else
      if i < 16 then
        if i = 15 then [⟨2,3,3,2,0,0,0,0⟩, ⟨3,2,2,3,0,0,0,0⟩, ⟨3,3,2,0,2,0,0,0⟩] else []
      else
        if i < 17 then
          if i = 16 then [⟨2,3,2,3,0,0,0,0⟩, ⟨3,2,3,0,2,0,0,0⟩] else []
        else
          if i = 17 then [⟨2,2,3,3,0,0,0,0⟩, ⟨2,3,3,0,2,0,0,0⟩, ⟨3,3,0,2,2,0,0,0⟩, ⟨3,3,2,0,0,2,0,0⟩] else []
  else
    if i < 20 then
      if i < 19 then
        if i = 18 then [⟨3,2,2,0,3,0,0,0⟩, ⟨3,2,3,0,0,2,0,0⟩] else []
      else
        if i = 19 then [⟨2,3,2,0,3,0,0,0⟩, ⟨2,3,3,0,0,2,0,0⟩, ⟨3,2,0,3,2,0,0,0⟩, ⟨3,3,0,2,0,2,0,0⟩, ⟨3,3,2,0,0,0,2,0⟩] else []
    else
      if i < 21 then
        if i = 20 then [⟨2,2,2,2,2,0,0,0⟩, ⟨2,2,3,0,3,0,0,0⟩, ⟨2,3,0,3,2,0,0,0⟩, ⟨3,0,3,2,2,0,0,0⟩, ⟨3,2,0,2,3,0,0,0⟩, ⟨3,2,3,0,0,0,2,0⟩] else []
      else
        if i < 22 then
          if i = 21 then [⟨2,3,0,2,3,0,0,0⟩, ⟨2,3,3,0,0,0,2,0⟩, ⟨3,0,2,3,2,0,0,0⟩, ⟨3,2,0,3,0,2,0,0⟩, ⟨3,2,2,0,0,3,0,0⟩, ⟨3,3,0,0,2,2,0,0⟩, ⟨3,3,0,2,0,0,2,0⟩] else []
        else
          if i = 22 then [⟨2,2,2,2,0,2,0,0⟩, ⟨2,3,0,3,0,2,0,0⟩, ⟨2,3,2,0,0,3,0,0⟩, ⟨3,0,2,2,3,0,0,0⟩, ⟨3,0,3,2,0,2,0,0⟩] else []

def sixth23 (i : ℕ) : List Row :=
  if i < 28 then
    if i < 25 then
      if i < 24 then
        if i = 23 then [⟨0,3,3,2,2,0,0,0⟩, ⟨2,0,3,3,2,0,0,0⟩, ⟨2,2,0,3,3,0,0,0⟩, ⟨2,2,3,0,0,3,0,0⟩, ⟨3,0,2,3,0,2,0,0⟩, ⟨3,2,0,2,0,3,0,0⟩, ⟨3,2,0,3,0,0,2,0⟩, ⟨3,3,0,0,2,0,2,0⟩] else []
      else
        if i = 24 then [⟨0,3,2,3,2,0,0,0⟩, ⟨2,0,3,2,3,0,0,0⟩, ⟨2,2,2,0,2,2,0,0⟩, ⟨2,2,2,2,0,0,2,0⟩, ⟨2,3,0,2,0,3,0,0⟩, ⟨2,3,0,3,0,0,2,0⟩, ⟨3,0,3,0,2,2,0,0⟩, ⟨3,0,3,2,0,0,2,0⟩, ⟨3,2,0,0,3,2,0,0⟩, ⟨3,2,2,0,0,0,3,0⟩] else []
    else
      if i < 26 then
        if i = 25 then [⟨0,2,3,3,2,0,0,0⟩, ⟨0,3,2,2,3,0,0,0⟩, ⟨0,3,3,2,0,2,0,0⟩, ⟨2,0,2,3,3,0,0,0⟩, ⟨2,0,3,3,0,2,0,0⟩, ⟨2,3,0,0,3,2,0,0⟩, ⟨2,3,2,0,0,0,3,0⟩, ⟨3,0,2,2,0,3,0,0⟩, ⟨3,0,2,3,0,0,2,0⟩, ⟨3,2,0,0,2,3,0,0⟩, ⟨3,3,0,0,0,2,2,0⟩] else []
      else
        if i < 27 then
          if i = 26 then [⟨0,2,3,2,3,0,0,0⟩, ⟨0,3,2,3,0,2,0,0⟩, ⟨2,2,0,2,2,2,0,0⟩, ⟨2,2,0,3,0,3,0,0⟩, ⟨2,2,2,0,2,0,2,0⟩, ⟨2,2,3,0,0,0,3,0⟩, ⟨2,3,0,0,2,3,0,0⟩, ⟨3,0,2,0,3,2,0,0⟩, ⟨3,0,3,0,2,0,2,0⟩, ⟨3,2,0,0,3,0,2,0⟩, ⟨3,2,0,2,0,0,3,0⟩] else []
        else
          if i = 27 then [⟨0,2,2,3,3,0,0,0⟩, ⟨0,2,3,3,0,2,0,0⟩, ⟨0,3,3,0,2,2,0,0⟩, ⟨0,3,3,2,0,0,2,0⟩, ⟨2,0,3,2,0,3,0,0⟩, ⟨2,0,3,3,0,0,2,0⟩, ⟨2,3,0,0,3,0,2,0⟩, ⟨2,3,0,2,0,0,3,0⟩, ⟨3,0,0,3,2,2,0,0⟩, ⟨3,0,2,0,2,3,0,0⟩] else []
  else
    if i < 30 then
      if i < 29 then
        if i = 28 then [⟨0,3,2,2,0,3,0,0⟩, ⟨0,3,2,3,0,0,2,0⟩, ⟨2,0,2,2,2,2,0,0⟩, ⟨2,0,2,3,0,3,0,0⟩, ⟨2,0,3,0,3,2,0,0⟩, ⟨2,2,0,2,2,0,2,0⟩, ⟨2,2,2,0,0,2,2,0⟩, ⟨3,0,0,2,3,2,0,0⟩, ⟨3,0,2,0,3,0,2,0⟩, ⟨3,0,2,2,0,0,3,0⟩, ⟨3,0,3,0,0,2,2,0⟩, ⟨3,2,0,0,2,0,3,0⟩] else []
      else
        if i = 29 then [⟨0,2,3,2,0,3,0,0⟩, ⟨0,2,3,3,0,0,2,0⟩, ⟨0,3,2,0,3,2,0,0⟩, ⟨0,3,3,0,2,0,2,0⟩, ⟨2,0,3,0,2,3,0,0⟩, ⟨2,2,0,0,3,3,0,0⟩, ⟨2,2,0,3,0,0,3,0⟩, ⟨2,3,0,0,2,0,3,0⟩, ⟨3,0,0,2,2,3,0,0⟩, ⟨3,0,0,3,2,0,2,0⟩, ⟨3,2,0,0,0,3,2,0⟩] else []
    else
      if i < 31 then
        if i = 30 then [⟨0,2,2,2,2,2,0,0⟩, ⟨0,2,2,3,0,3,0,0⟩, ⟨0,2,3,0,3,2,0,0⟩, ⟨0,3,0,3,2,2,0,0⟩, ⟨0,3,2,0,2,3,0,0⟩, ⟨2,0,2,2,2,0,2,0⟩, ⟨2,0,3,0,3,0,2,0⟩, ⟨2,0,3,2,0,0,3,0⟩, ⟨2,2,0,2,0,2,2,0⟩, ⟨2,3,0,0,0,3,2,0⟩, ⟨3,0,0,2,3,0,2,0⟩, ⟨3,0,2,0,2,0,3,0⟩, ⟨3,2,0,0,0,2,3,0⟩] else []
      else
        if i < 32 then
          if i = 31 then [⟨0,2,3,0,2,3,0,0⟩, ⟨0,3,0,2,3,2,0,0⟩, ⟨0,3,2,0,3,0,2,0⟩, ⟨0,3,2,2,0,0,3,0⟩, ⟨0,3,3,0,0,2,2,0⟩, ⟨2,0,0,3,3,2,0,0⟩, ⟨2,0,2,0,3,3,0,0⟩, ⟨2,0,2,3,0,0,3,0⟩, ⟨2,3,0,0,0,2,3,0⟩, ⟨3,0,0,3,0,2,2,0⟩, ⟨3,0,2,0,0,3,2,0⟩] else []
        else
          if i = 32 then [⟨0,2,2,2,2,0,2,0⟩, ⟨0,2,3,0,3,0,2,0⟩, ⟨0,2,3,2,0,0,3,0⟩, ⟨0,3,0,2,2,3,0,0⟩, ⟨0,3,0,3,2,0,2,0⟩, ⟨2,0,0,3,2,3,0,0⟩, ⟨2,0,2,2,0,2,2,0⟩, ⟨2,0,3,0,2,0,3,0⟩, ⟨2,2,0,0,2,2,2,0⟩, ⟨2,2,0,0,3,0,3,0⟩, ⟨3,0,0,2,2,0,3,0⟩, ⟨3,0,2,0,0,2,3,0⟩] else []

def sixth33 (i : ℕ) : List Row :=
  if i < 38 then
    if i < 35 then
      if i < 34 then
        if i = 33 then [⟨0,0,3,3,2,2,0,0⟩, ⟨0,2,0,3,3,2,0,0⟩, ⟨0,2,2,0,3,3,0,0⟩, ⟨0,2,2,3,0,0,3,0⟩, ⟨0,3,0,2,3,0,2,0⟩, ⟨0,3,2,0,2,0,3,0⟩, ⟨2,0,0,2,3,3,0,0⟩, ⟨2,0,0,3,3,0,2,0⟩, ⟨2,0,3,0,0,3,2,0⟩, ⟨3,0,0,2,0,3,2,0⟩] else []
      else
        if i = 34 then [⟨0,0,3,2,3,2,0,0⟩, ⟨0,2,0,3,2,3,0,0⟩, ⟨0,2,2,2,0,2,2,0⟩, ⟨0,2,3,0,2,0,3,0⟩, ⟨0,3,0,3,0,2,2,0⟩, ⟨0,3,2,0,0,3,2,0⟩, ⟨2,0,2,0,2,2,2,0⟩, ⟨2,0,2,0,3,0,3,0⟩, ⟨2,0,3,0,0,2,3,0⟩, ⟨3,0,0,0,3,2,2,0⟩, ⟨3,0,0,2,0,2,3,0⟩] else []
    else
      if i < 36 then
        if i = 35 then [⟨0,0,2,3,3,2,0,0⟩, ⟨0,0,3,2,2,3,0,0⟩, ⟨0,0,3,3,2,0,2,0⟩, ⟨0,2,0,2,3,3,0,0⟩, ⟨0,2,0,3,3,0,2,0⟩, ⟨0,2,3,0,0,3,2,0⟩, ⟨0,3,0,2,2,0,3,0⟩, ⟨0,3,2,0,0,2,3,0⟩, ⟨2,0,0,3,2,0,3,0⟩, ⟨2,2,0,0,0,3,3,0⟩, ⟨3,0,0,0,2,3,2,0⟩] else []
      else
        if i < 37 then
          if i = 36 then [⟨0,0,2,3,2,3,0,0⟩, ⟨0,0,3,2,3,0,2,0⟩, ⟨0,2,2,0,2,2,2,0⟩, ⟨0,2,2,0,3,0,3,0⟩, ⟨0,2,3,0,0,2,3,0⟩, ⟨0,3,0,2,0,3,2,0⟩, ⟨2,0,0,2,2,2,2,0⟩, ⟨2,0,0,2,3,0,3,0⟩, ⟨2,0,0,3,0,3,2,0⟩, ⟨3,0,0,0,2,2,3,0⟩] else []
        else
          if i = 37 then [⟨0,0,2,2,3,3,0,0⟩, ⟨0,0,2,3,3,0,2,0⟩, ⟨0,0,3,3,0,2,2,0⟩, ⟨0,2,0,3,2,0,3,0⟩, ⟨0,3,0,0,3,2,2,0⟩, ⟨0,3,0,2,0,2,3,0⟩, ⟨2,0,0,3,0,2,3,0⟩, ⟨2,0,2,0,0,3,3,0⟩] else []
  else
    if i < 40 then
      if i < 39 then
        if i = 38 then [⟨0,0,3,2,2,0,3,0⟩, ⟨0,2,0,2,2,2,2,0⟩, ⟨0,2,0,2,3,0,3,0⟩, ⟨0,2,0,3,0,3,2,0⟩, ⟨0,3,0,0,2,3,2,0⟩] else []
      else
        if i = 39 then [⟨0,0,2,3,2,0,3,0⟩, ⟨0,0,3,2,0,3,2,0⟩, ⟨0,2,0,3,0,2,3,0⟩, ⟨0,2,2,0,0,3,3,0⟩, ⟨0,3,0,0,2,2,3,0⟩, ⟨2,0,0,0,3,3,2,0⟩, ⟨2,0,0,2,0,3,3,0⟩] else []
    else
      if i < 41 then
        if i = 40 then [⟨0,0,2,2,2,2,2,0⟩, ⟨0,0,2,2,3,0,3,0⟩, ⟨0,0,2,3,0,3,2,0⟩, ⟨0,0,3,0,3,2,2,0⟩, ⟨0,0,3,2,0,2,3,0⟩, ⟨2,0,0,0,3,2,3,0⟩] else []
      else
        if i < 42 then
          if i = 41 then [⟨0,0,2,3,0,2,3,0⟩, ⟨0,0,3,0,2,3,2,0⟩, ⟨0,2,0,0,3,3,2,0⟩, ⟨0,2,0,2,0,3,3,0⟩, ⟨2,0,0,0,2,3,3,0⟩] else []
        else
          if i = 42 then [⟨0,0,3,0,2,2,3,0⟩, ⟨0,2,0,0,3,2,3,0⟩] else []

def sixth43 (i : ℕ) : List Row :=
  if i < 45 then
    if i < 44 then
      if i = 43 then [⟨0,0,0,3,3,2,2,0⟩, ⟨0,0,2,0,3,3,2,0⟩, ⟨0,0,2,2,0,3,3,0⟩, ⟨0,2,0,0,2,3,3,0⟩] else []
    else
      if i = 44 then [⟨0,0,0,3,2,3,2,0⟩, ⟨0,0,2,0,3,2,3,0⟩] else []
  else
    if i < 46 then
      if i = 45 then [⟨0,0,0,2,3,3,2,0⟩, ⟨0,0,0,3,2,2,3,0⟩, ⟨0,0,2,0,2,3,3,0⟩] else []
    else
      if i < 47 then
        if i = 46 then [⟨0,0,0,2,3,2,3,0⟩] else []
      else
        if i = 47 then [⟨0,0,0,2,2,3,3,0⟩] else []

def sixth (i : ℕ) : List Row :=
  if i < 33 then
    if i < 23 then
      sixth13 i
    else
      sixth23 i
  else
    if i < 43 then
      sixth33 i
    else
      sixth43 i

private theorem sixth_cover :
    (sections 6 10).all (fun r => (sixth r.first).contains r) = true := by
  decide +kernel

theorem mem_sixth {r : Row} (h : r ∈ sections 6 10) : r ∈ sixth r.first :=
  List.contains_iff_mem.mp (List.all_eq_true.mp sixth_cover _ h)

def seventh6685 (i : ℕ) : List Row :=
  if i < 8230 then
    if i < 7713 then
      if i < 7200 then
        if i = 6685 then [⟨3,3,2,2,0,0,0,0⟩] else []
      else
        if i = 7200 then [⟨3,2,3,2,0,0,0,0⟩] else []
    else
      if i < 7717 then
        if i = 7713 then [⟨2,3,3,2,0,0,0,0⟩] else []
      else
        if i < 7723 then
          if i = 7717 then [⟨3,2,2,3,0,0,0,0⟩] else []
        else
          if i = 7723 then [⟨3,3,2,0,2,0,0,0⟩] else []
  else
    if i < 8745 then
      if i < 8238 then
        if i = 8230 then [⟨2,3,2,3,0,0,0,0⟩] else []
      else
        if i = 8238 then [⟨3,2,3,0,2,0,0,0⟩] else []
    else
      if i < 8751 then
        if i = 8745 then [⟨2,2,3,3,0,0,0,0⟩] else []
      else
        if i < 8757 then
          if i = 8751 then [⟨2,3,3,0,2,0,0,0⟩] else []
        else
          if i = 8757 then [⟨3,3,0,2,2,0,0,0⟩] else []

def seventh8765 (i : ℕ) : List Row :=
  if i < 9793 then
    if i < 9280 then
      if i < 9274 then
        if i = 8765 then [⟨3,3,2,0,0,2,0,0⟩] else []
      else
        if i = 9274 then [⟨3,2,2,0,3,0,0,0⟩] else []
    else
      if i < 9787 then
        if i = 9280 then [⟨3,2,3,0,0,2,0,0⟩] else []
      else
        if i < 9789 then
          if i = 9787 then [⟨2,3,2,0,3,0,0,0⟩] else []
        else
          if i = 9789 then [⟨3,2,0,3,2,0,0,0⟩] else []
  else
    if i < 9811 then
      if i < 9799 then
        if i = 9793 then [⟨2,3,3,0,0,2,0,0⟩] else []
      else
        if i = 9799 then [⟨3,3,0,2,0,2,0,0⟩] else []
    else
      if i < 10300 then
        if i = 9811 then [⟨3,3,2,0,0,0,2,0⟩] else []
      else
        if i < 10302 then
          if i = 10300 then [⟨2,2,2,2,2,0,0,0⟩] else []
        else
          if i = 10302 then [⟨2,2,3,0,3,0,0,0⟩, ⟨2,3,0,3,2,0,0,0⟩, ⟨3,0,3,2,2,0,0,0⟩] else []

def seventh10308 (i : ℕ) : List Row :=
  if i < 10837 then
    if i < 10819 then
      if i < 10326 then
        if i = 10308 then [⟨3,2,0,2,3,0,0,0⟩] else []
      else
        if i = 10326 then [⟨3,2,3,0,0,0,2,0⟩] else []
    else
      if i < 10821 then
        if i = 10819 then [⟨3,0,2,3,2,0,0,0⟩] else []
      else
        if i < 10831 then
          if i = 10821 then [⟨2,3,0,2,3,0,0,0⟩] else []
        else
          if i = 10831 then [⟨3,2,0,3,0,2,0,0⟩] else []
  else
    if i < 10845 then
      if i < 10839 then
        if i = 10837 then [⟨3,2,2,0,0,3,0,0⟩, ⟨3,3,0,0,2,2,0,0⟩] else []
      else
        if i = 10839 then [⟨2,3,3,0,0,0,2,0⟩] else []
    else
      if i < 10861 then
        if i = 10845 then [⟨3,3,0,2,0,0,2,0⟩] else []
      else
        if i < 11338 then
          if i = 10861 then [⟨3,3,2,0,0,0,0,2⟩] else []
        else
          if i = 11338 then [⟨3,0,2,2,3,0,0,0⟩] else []

def seventh11342 (i : ℕ) : List Row :=
  if i < 11847 then
    if i < 11350 then
      if i < 11344 then
        if i = 11342 then [⟨2,2,2,2,0,2,0,0⟩] else []
      else
        if i = 11344 then [⟨2,3,0,3,0,2,0,0⟩, ⟨3,0,3,2,0,2,0,0⟩] else []
    else
      if i < 11376 then
        if i = 11350 then [⟨2,3,2,0,0,3,0,0⟩] else []
      else
        if i < 11841 then
          if i = 11376 then [⟨3,2,3,0,0,0,0,2⟩] else []
        else
          if i = 11841 then [⟨0,3,3,2,2,0,0,0⟩] else []
  else
    if i < 11861 then
      if i < 11853 then
        if i = 11847 then [⟨2,0,3,3,2,0,0,0⟩] else []
      else
        if i = 11853 then [⟨2,2,0,3,3,0,0,0⟩] else []
    else
      if i < 11865 then
        if i = 11861 then [⟨3,0,2,3,0,2,0,0⟩] else []
      else
        if i < 11871 then
          if i = 11865 then [⟨2,2,3,0,0,3,0,0⟩] else []
        else
          if i = 11871 then [⟨3,2,0,2,0,3,0,0⟩] else []

def seventh11877 (i : ℕ) : List Row :=
  if i < 12366 then
    if i < 11889 then
      if i < 11883 then
        if i = 11877 then [⟨3,2,0,3,0,0,2,0⟩] else []
      else
        if i = 11883 then [⟨3,3,0,0,2,0,2,0⟩] else []
    else
      if i < 11895 then
        if i = 11889 then [⟨2,3,3,0,0,0,0,2⟩] else []
      else
        if i < 12358 then
          if i = 11895 then [⟨3,3,0,2,0,0,0,2⟩] else []
        else
          if i = 12358 then [⟨0,3,2,3,2,0,0,0⟩] else []
  else
    if i < 12382 then
      if i < 12380 then
        if i = 12366 then [⟨2,0,3,2,3,0,0,0⟩] else []
      else
        if i = 12380 then [⟨2,2,2,0,2,2,0,0⟩] else []
    else
      if i < 12384 then
        if i = 12382 then [⟨3,0,3,0,2,2,0,0⟩] else []
      else
        if i < 12388 then
          if i = 12384 then [⟨2,3,0,2,0,3,0,0⟩] else []
        else
          if i = 12388 then [⟨2,2,2,2,0,0,2,0⟩, ⟨3,2,0,0,3,2,0,0⟩] else []

def seventh12390 (i : ℕ) : List Row :=
  if i < 12889 then
    if i < 12873 then
      if i < 12406 then
        if i = 12390 then [⟨2,3,0,3,0,0,2,0⟩, ⟨3,0,3,2,0,0,2,0⟩] else []
      else
        if i = 12406 then [⟨3,2,2,0,0,0,3,0⟩] else []
    else
      if i < 12877 then
        if i = 12873 then [⟨0,2,3,3,2,0,0,0⟩] else []
      else
        if i < 12883 then
          if i = 12877 then [⟨0,3,2,2,3,0,0,0⟩] else []
        else
          if i = 12883 then [⟨0,3,3,2,0,2,0,0⟩, ⟨2,0,2,3,3,0,0,0⟩] else []
  else
    if i < 12907 then
      if i < 12901 then
        if i = 12889 then [⟨2,0,3,3,0,2,0,0⟩] else []
      else
        if i = 12901 then [⟨2,3,0,0,3,2,0,0⟩, ⟨3,0,2,2,0,3,0,0⟩] else []
    else
      if i < 12909 then
        if i = 12907 then [⟨3,0,2,3,0,0,2,0⟩] else []
      else
        if i < 12919 then
          if i = 12909 then [⟨3,2,0,0,2,3,0,0⟩] else []
        else
          if i = 12919 then [⟨2,3,2,0,0,0,3,0⟩] else []

def seventh12925 (i : ℕ) : List Row :=
  if i < 13414 then
    if i < 12933 then
      if i < 12927 then
        if i = 12925 then [⟨3,3,0,0,0,2,2,0⟩] else []
      else
        if i = 12927 then [⟨3,2,0,3,0,0,0,2⟩] else []
    else
      if i < 13392 then
        if i = 12933 then [⟨3,3,0,0,2,0,0,2⟩] else []
      else
        if i < 13400 then
          if i = 13392 then [⟨0,2,3,2,3,0,0,0⟩] else []
        else
          if i = 13400 then [⟨0,3,2,3,0,2,0,0⟩] else []
  else
    if i < 13418 then
      if i < 13416 then
        if i = 13414 then [⟨2,2,0,2,2,2,0,0⟩] else []
      else
        if i = 13416 then [⟨2,2,0,3,0,3,0,0⟩] else []
    else
      if i < 13422 then
        if i = 13418 then [⟨3,0,2,0,3,2,0,0⟩] else []
      else
        if i < 13426 then
          if i = 13422 then [⟨2,3,0,0,2,3,0,0⟩] else []
        else
          if i = 13426 then [⟨2,2,2,0,2,0,2,0⟩] else []

def seventh13428 (i : ℕ) : List Row :=
  if i < 13915 then
    if i < 13438 then
      if i < 13434 then
        if i = 13428 then [⟨3,0,3,0,2,0,2,0⟩] else []
      else
        if i = 13434 then [⟨2,2,3,0,0,0,3,0⟩, ⟨3,2,0,0,3,0,2,0⟩] else []
    else
      if i < 13440 then
        if i = 13438 then [⟨2,2,2,2,0,0,0,2⟩] else []
      else
        if i < 13909 then
          if i = 13440 then [⟨2,3,0,3,0,0,0,2⟩, ⟨3,0,3,2,0,0,0,2⟩, ⟨3,2,0,2,0,0,3,0⟩] else []
        else
          if i = 13909 then [⟨0,2,2,3,3,0,0,0⟩] else []
  else
    if i < 13929 then
      if i < 13921 then
        if i = 13915 then [⟨0,2,3,3,0,2,0,0⟩] else []
      else
        if i = 13921 then [⟨0,3,3,0,2,2,0,0⟩] else []
    else
      if i < 13933 then
        if i = 13929 then [⟨0,3,3,2,0,0,2,0⟩, ⟨2,0,3,2,0,3,0,0⟩] else []
      else
        if i < 13935 then
          if i = 13933 then [⟨3,0,0,3,2,2,0,0⟩] else []
        else
          if i = 13935 then [⟨2,0,3,3,0,0,2,0⟩] else []

def seventh13939 (i : ℕ) : List Row :=
  if i < 13981 then
    if i < 13953 then
      if i < 13947 then
        if i = 13939 then [⟨3,0,2,0,2,3,0,0⟩] else []
      else
        if i = 13947 then [⟨2,3,0,0,3,0,2,0⟩] else []
    else
      if i < 13957 then
        if i = 13953 then [⟨2,3,0,2,0,0,3,0⟩] else []
      else
        if i < 13975 then
          if i = 13957 then [⟨3,0,2,3,0,0,0,2⟩] else []
        else
          if i = 13975 then [⟨3,3,0,0,0,2,0,2⟩] else []
  else
    if i < 14444 then
      if i < 14440 then
        if i = 13981 then [⟨3,2,2,0,0,0,0,3⟩] else []
      else
        if i = 14440 then [⟨0,3,2,2,0,3,0,0⟩] else []
    else
      if i < 14446 then
        if i = 14444 then [⟨2,0,2,2,2,2,0,0⟩] else []
      else
        if i < 14452 then
          if i = 14446 then [⟨0,3,2,3,0,0,2,0⟩, ⟨2,0,2,3,0,3,0,0⟩, ⟨2,0,3,0,3,2,0,0⟩] else []
        else
          if i = 14452 then [⟨3,0,0,2,3,2,0,0⟩] else []

def seventh14460 (i : ℕ) : List Row :=
  if i < 14478 then
    if i < 14468 then
      if i < 14464 then
        if i = 14460 then [⟨2,2,0,2,2,0,2,0⟩] else []
      else
        if i = 14464 then [⟨3,0,2,0,3,0,2,0⟩] else []
    else
      if i < 14470 then
        if i = 14468 then [⟨2,2,2,0,0,2,2,0⟩] else []
      else
        if i < 14476 then
          if i = 14470 then [⟨3,0,2,2,0,0,3,0⟩, ⟨3,0,3,0,0,2,2,0⟩] else []
        else
          if i = 14476 then [⟨2,2,2,0,2,0,0,2⟩] else []
  else
    if i < 14494 then
      if i < 14484 then
        if i = 14478 then [⟨3,0,3,0,2,0,0,2⟩, ⟨3,2,0,0,2,0,3,0⟩] else []
      else
        if i = 14484 then [⟨3,2,0,0,3,0,0,2⟩] else []
    else
      if i < 14955 then
        if i = 14494 then [⟨2,3,2,0,0,0,0,3⟩] else []
      else
        if i < 14957 then
          if i = 14955 then [⟨0,2,3,2,0,3,0,0⟩] else []
        else
          if i = 14957 then [⟨0,3,2,0,3,2,0,0⟩] else []

def seventh14961 (i : ℕ) : List Row :=
  if i < 14991 then
    if i < 14973 then
      if i < 14967 then
        if i = 14961 then [⟨0,2,3,3,0,0,2,0⟩] else []
      else
        if i = 14967 then [⟨0,3,3,0,2,0,2,0⟩, ⟨2,0,3,0,2,3,0,0⟩] else []
    else
      if i < 14979 then
        if i = 14973 then [⟨2,2,0,0,3,3,0,0⟩, ⟨3,0,0,2,2,3,0,0⟩] else []
      else
        if i < 14985 then
          if i = 14979 then [⟨0,3,3,2,0,0,0,2⟩, ⟨3,0,0,3,2,0,2,0⟩] else []
        else
          if i = 14985 then [⟨2,0,3,3,0,0,0,2⟩, ⟨2,2,0,3,0,0,3,0⟩] else []
  else
    if i < 15009 then
      if i < 14997 then
        if i = 14991 then [⟨2,3,0,0,2,0,3,0⟩] else []
      else
        if i = 14997 then [⟨2,3,0,0,3,0,0,2⟩, ⟨3,2,0,0,0,3,2,0⟩] else []
    else
      if i < 15015 then
        if i = 15009 then [⟨2,2,3,0,0,0,0,3⟩] else []
      else
        if i < 15021 then
          if i = 15015 then [⟨3,2,0,2,0,0,0,3⟩] else []
        else
          if i = 15021 then [⟨3,3,0,0,0,0,2,2⟩] else []

def seventh15470 (i : ℕ) : List Row :=
  if i < 15496 then
    if i < 15478 then
      if i < 15472 then
        if i = 15470 then [⟨0,2,2,2,2,2,0,0⟩] else []
      else
        if i = 15472 then [⟨0,2,2,3,0,3,0,0⟩, ⟨0,2,3,0,3,2,0,0⟩, ⟨0,3,0,3,2,2,0,0⟩] else []
    else
      if i < 15490 then
        if i = 15478 then [⟨0,3,2,0,2,3,0,0⟩] else []
      else
        if i < 15492 then
          if i = 15490 then [⟨2,0,2,2,2,0,2,0⟩] else []
        else
          if i = 15492 then [⟨2,0,3,0,3,0,2,0⟩] else []
  else
    if i < 15502 then
      if i < 15498 then
        if i = 15496 then [⟨0,3,2,3,0,0,0,2⟩] else []
      else
        if i = 15498 then [⟨2,0,3,2,0,0,3,0⟩, ⟨3,0,0,2,3,0,2,0⟩] else []
    else
      if i < 15508 then
        if i = 15502 then [⟨2,2,0,2,0,2,2,0⟩] else []
      else
        if i < 15510 then
          if i = 15508 then [⟨3,0,2,0,2,0,3,0⟩] else []
        else
          if i = 15510 then [⟨2,2,0,2,2,0,0,2⟩, ⟨2,3,0,0,0,3,2,0⟩] else []

def seventh15514 (i : ℕ) : List Row :=
  if i < 15993 then
    if i < 15520 then
      if i < 15518 then
        if i = 15514 then [⟨3,0,2,0,3,0,0,2⟩] else []
      else
        if i = 15518 then [⟨2,2,2,0,0,2,0,2⟩] else []
    else
      if i < 15528 then
        if i = 15520 then [⟨3,0,3,0,0,2,0,2⟩, ⟨3,2,0,0,0,2,3,0⟩] else []
      else
        if i < 15991 then
          if i = 15528 then [⟨2,3,0,2,0,0,0,3⟩] else []
        else
          if i = 15991 then [⟨0,3,0,2,3,2,0,0⟩] else []
  else
    if i < 16003 then
      if i < 15997 then
        if i = 15993 then [⟨0,2,3,0,2,3,0,0⟩] else []
      else
        if i = 15997 then [⟨2,0,0,3,3,2,0,0⟩] else []
    else
      if i < 16009 then
        if i = 16003 then [⟨0,3,2,0,3,0,2,0⟩, ⟨2,0,2,0,3,3,0,0⟩] else []
      else
        if i < 16011 then
          if i = 16009 then [⟨0,3,2,2,0,0,3,0⟩, ⟨0,3,3,0,0,2,2,0⟩] else []
        else
          if i = 16011 then [⟨0,2,3,3,0,0,0,2⟩] else []

def seventh16015 (i : ℕ) : List Row :=
  if i < 16033 then
    if i < 16021 then
      if i < 16017 then
        if i = 16015 then [⟨2,0,2,3,0,0,3,0⟩] else []
      else
        if i = 16017 then [⟨0,3,3,0,2,0,0,2⟩] else []
    else
      if i < 16027 then
        if i = 16021 then [⟨3,0,0,3,0,2,2,0⟩] else []
      else
        if i < 16029 then
          if i = 16027 then [⟨3,0,2,0,0,3,2,0⟩] else []
        else
          if i = 16029 then [⟨3,0,0,3,2,0,0,2⟩] else []
  else
    if i < 16047 then
      if i < 16045 then
        if i = 16033 then [⟨2,3,0,0,0,2,3,0⟩] else []
      else
        if i = 16045 then [⟨3,0,2,2,0,0,0,3⟩] else []
    else
      if i < 16053 then
        if i = 16047 then [⟨3,2,0,0,0,3,0,2⟩] else []
      else
        if i < 16512 then
          if i = 16053 then [⟨3,2,0,0,2,0,0,3⟩] else []
        else
          if i = 16512 then [⟨0,3,0,2,2,3,0,0⟩] else []

def seventh16516 (i : ℕ) : List Row :=
  if i < 16540 then
    if i < 16524 then
      if i < 16518 then
        if i = 16516 then [⟨0,2,2,2,2,0,2,0⟩] else []
      else
        if i = 16518 then [⟨0,2,3,0,3,0,2,0⟩, ⟨0,3,0,3,2,0,2,0⟩, ⟨2,0,0,3,2,3,0,0⟩] else []
    else
      if i < 16532 then
        if i = 16524 then [⟨0,2,3,2,0,0,3,0⟩] else []
      else
        if i < 16536 then
          if i = 16532 then [⟨2,0,2,2,0,2,2,0⟩] else []
        else
          if i = 16536 then [⟨2,0,3,0,2,0,3,0⟩] else []
  else
    if i < 16548 then
      if i < 16542 then
        if i = 16540 then [⟨2,0,2,2,2,0,0,2⟩, ⟨2,2,0,0,2,2,2,0⟩] else []
      else
        if i = 16542 then [⟨2,0,3,0,3,0,0,2⟩, ⟨2,2,0,0,3,0,3,0⟩, ⟨3,0,0,2,2,0,3,0⟩] else []
    else
      if i < 16550 then
        if i = 16548 then [⟨3,0,0,2,3,0,0,2⟩] else []
      else
        if i < 16552 then
          if i = 16550 then [⟨3,0,2,0,0,2,3,0⟩] else []
        else
          if i = 16552 then [⟨2,2,0,2,0,2,0,2⟩] else []

def seventh16560 (i : ℕ) : List Row :=
  if i < 17029 then
    if i < 16566 then
      if i < 16564 then
        if i = 16560 then [⟨2,2,0,3,0,0,0,3⟩, ⟨2,3,0,0,0,3,0,2⟩] else []
      else
        if i = 16564 then [⟨2,2,2,0,0,0,2,2⟩] else []
    else
      if i < 17017 then
        if i = 16566 then [⟨2,3,0,0,2,0,0,3⟩, ⟨3,0,3,0,0,0,2,2⟩] else []
      else
        if i < 17023 then
          if i = 17017 then [⟨0,0,3,3,2,2,0,0⟩] else []
        else
          if i = 17023 then [⟨0,2,0,3,3,2,0,0⟩] else []
  else
    if i < 17041 then
      if i < 17037 then
        if i = 17029 then [⟨0,2,2,0,3,3,0,0⟩] else []
      else
        if i = 17037 then [⟨0,3,0,2,3,0,2,0⟩, ⟨2,0,0,2,3,3,0,0⟩] else []
    else
      if i < 17043 then
        if i = 17041 then [⟨0,2,2,3,0,0,3,0⟩] else []
      else
        if i < 17047 then
          if i = 17043 then [⟨2,0,0,3,3,0,2,0⟩] else []
        else
          if i = 17047 then [⟨0,3,2,0,2,0,3,0⟩] else []

def seventh17053 (i : ℕ) : List Row :=
  if i < 17073 then
    if i < 17059 then
      if i < 17055 then
        if i = 17053 then [⟨0,3,2,0,3,0,0,2⟩] else []
      else
        if i = 17055 then [⟨2,0,3,0,0,3,2,0⟩] else []
    else
      if i < 17061 then
        if i = 17059 then [⟨0,3,3,0,0,2,0,2⟩] else []
      else
        if i < 17071 then
          if i = 17061 then [⟨3,0,0,2,0,3,2,0⟩] else []
        else
          if i = 17071 then [⟨3,0,0,3,0,2,0,2⟩] else []
  else
    if i < 17083 then
      if i < 17077 then
        if i = 17073 then [⟨2,0,3,2,0,0,0,3⟩] else []
      else
        if i = 17077 then [⟨3,0,2,0,0,3,0,2⟩] else []
    else
      if i < 17095 then
        if i = 17083 then [⟨3,0,2,0,2,0,0,3⟩] else []
      else
        if i < 17536 then
          if i = 17095 then [⟨3,2,0,0,0,2,0,3⟩] else []
        else
          if i = 17536 then [⟨0,0,3,2,3,2,0,0⟩] else []

def seventh17544 (i : ℕ) : List Row :=
  if i < 17568 then
    if i < 17560 then
      if i < 17558 then
        if i = 17544 then [⟨0,2,0,3,2,3,0,0⟩] else []
      else
        if i = 17558 then [⟨0,2,2,2,0,2,2,0⟩] else []
    else
      if i < 17562 then
        if i = 17560 then [⟨0,3,0,3,0,2,2,0⟩] else []
      else
        if i < 17566 then
          if i = 17562 then [⟨0,2,3,0,2,0,3,0⟩] else []
        else
          if i = 17566 then [⟨0,2,2,2,2,0,0,2⟩, ⟨0,3,2,0,0,3,2,0⟩] else []
  else
    if i < 17572 then
      if i < 17570 then
        if i = 17568 then [⟨0,2,3,0,3,0,0,2⟩, ⟨0,3,0,3,2,0,0,2⟩] else []
      else
        if i = 17570 then [⟨2,0,2,0,2,2,2,0⟩] else []
    else
      if i < 17578 then
        if i = 17572 then [⟨2,0,2,0,3,0,3,0⟩] else []
      else
        if i < 17582 then
          if i = 17578 then [⟨2,0,3,0,0,2,3,0⟩, ⟨3,0,0,0,3,2,2,0⟩] else []
        else
          if i = 17582 then [⟨2,0,2,2,0,2,0,2⟩] else []

def seventh17584 (i : ℕ) : List Row :=
  if i < 18053 then
    if i < 17598 then
      if i < 17590 then
        if i = 17584 then [⟨0,3,2,2,0,0,0,3⟩, ⟨3,0,0,2,0,2,3,0⟩] else []
      else
        if i = 17590 then [⟨2,0,2,3,0,0,0,3⟩, ⟨2,2,0,0,2,2,0,2⟩] else []
    else
      if i < 17608 then
        if i = 17598 then [⟨2,2,0,2,0,0,2,2⟩] else []
      else
        if i < 17616 then
          if i = 17608 then [⟨2,3,0,0,0,2,0,3⟩] else []
        else
          if i = 17616 then [⟨3,2,0,0,0,0,3,2⟩] else []
  else
    if i < 18063 then
      if i < 18057 then
        if i = 18053 then [⟨0,0,2,3,3,2,0,0⟩] else []
      else
        if i = 18057 then [⟨0,0,3,2,2,3,0,0⟩] else []
    else
      if i < 18069 then
        if i = 18063 then [⟨0,0,3,3,2,0,2,0⟩, ⟨0,2,0,2,3,3,0,0⟩] else []
      else
        if i < 18081 then
          if i = 18069 then [⟨0,2,0,3,3,0,2,0⟩] else []
        else
          if i = 18081 then [⟨0,2,3,0,0,3,2,0⟩, ⟨0,3,0,2,2,0,3,0⟩] else []

def seventh18087 (i : ℕ) : List Row :=
  if i < 18111 then
    if i < 18093 then
      if i < 18089 then
        if i = 18087 then [⟨0,3,0,2,3,0,0,2⟩, ⟨2,0,0,3,2,0,3,0⟩] else []
      else
        if i = 18089 then [⟨0,3,2,0,0,2,3,0⟩] else []
    else
      if i < 18099 then
        if i = 18093 then [⟨2,0,0,3,3,0,0,2⟩] else []
      else
        if i < 18105 then
          if i = 18099 then [⟨0,2,3,2,0,0,0,3⟩, ⟨3,0,0,0,2,3,2,0⟩] else []
        else
          if i = 18105 then [⟨0,3,3,0,0,0,2,2⟩, ⟨2,0,3,0,0,3,0,2⟩, ⟨2,2,0,0,0,3,3,0⟩] else []
  else
    if i < 18125 then
      if i < 18117 then
        if i = 18111 then [⟨2,0,3,0,2,0,0,3⟩, ⟨3,0,0,2,0,3,0,2⟩] else []
      else
        if i = 18117 then [⟨2,2,0,0,3,0,0,3⟩, ⟨3,0,0,2,2,0,0,3⟩, ⟨3,0,0,3,0,0,2,2⟩] else []
    else
      if i < 18129 then
        if i = 18125 then [⟨3,0,2,0,0,2,0,3⟩] else []
      else
        if i < 18141 then
          if i = 18129 then [⟨2,3,0,0,0,0,3,2⟩] else []
        else
          if i = 18141 then [⟨3,2,0,0,0,0,2,3⟩] else []

def seventh18574 (i : ℕ) : List Row :=
  if i < 18604 then
    if i < 18596 then
      if i < 18582 then
        if i = 18574 then [⟨0,0,2,3,2,3,0,0⟩] else []
      else
        if i = 18582 then [⟨0,0,3,2,3,0,2,0⟩] else []
    else
      if i < 18598 then
        if i = 18596 then [⟨0,2,2,0,2,2,2,0⟩] else []
      else
        if i < 18600 then
          if i = 18598 then [⟨0,2,2,0,3,0,3,0⟩] else []
        else
          if i = 18600 then [⟨0,3,0,2,0,3,2,0⟩] else []
  else
    if i < 18608 then
      if i < 18606 then
        if i = 18604 then [⟨0,2,3,0,0,2,3,0⟩, ⟨2,0,0,2,2,2,2,0⟩] else []
      else
        if i = 18606 then [⟨2,0,0,2,3,0,3,0⟩, ⟨2,0,0,3,0,3,2,0⟩] else []
    else
      if i < 18610 then
        if i = 18608 then [⟨0,2,2,2,0,2,0,2⟩] else []
      else
        if i < 18616 then
          if i = 18610 then [⟨0,3,0,3,0,2,0,2⟩] else []
        else
          if i = 18616 then [⟨0,2,2,3,0,0,0,3⟩, ⟨0,3,2,0,0,3,0,2⟩] else []

def seventh18620 (i : ℕ) : List Row :=
  if i < 18654 then
    if i < 18628 then
      if i < 18622 then
        if i = 18620 then [⟨2,0,2,0,2,2,0,2⟩] else []
      else
        if i = 18622 then [⟨0,3,2,0,2,0,0,3⟩, ⟨3,0,0,0,2,2,3,0⟩] else []
    else
      if i < 18636 then
        if i = 18628 then [⟨2,0,2,2,0,0,2,2⟩, ⟨3,0,0,0,3,2,0,2⟩] else []
      else
        if i < 18646 then
          if i = 18636 then [⟨2,2,0,0,2,0,2,2⟩] else []
        else
          if i = 18646 then [⟨3,0,2,0,0,0,3,2⟩] else []
  else
    if i < 19099 then
      if i < 19093 then
        if i = 18654 then [⟨2,3,0,0,0,0,2,3⟩] else []
      else
        if i = 19093 then [⟨0,0,2,2,3,3,0,0⟩] else []
    else
      if i < 19105 then
        if i = 19099 then [⟨0,0,2,3,3,0,2,0⟩] else []
      else
        if i < 19113 then
          if i = 19105 then [⟨0,0,3,3,0,2,2,0⟩] else []
        else
          if i = 19113 then [⟨0,0,3,3,2,0,0,2⟩, ⟨0,2,0,3,2,0,3,0⟩] else []

def seventh19117 (i : ℕ) : List Row :=
  if i < 19135 then
    if i < 19123 then
      if i < 19119 then
        if i = 19117 then [⟨0,3,0,0,3,2,2,0⟩] else []
      else
        if i = 19119 then [⟨0,2,0,3,3,0,0,2⟩] else []
    else
      if i < 19129 then
        if i = 19123 then [⟨0,3,0,2,0,2,3,0⟩] else []
      else
        if i < 19131 then
          if i = 19129 then [⟨2,0,0,3,0,2,3,0⟩] else []
        else
          if i = 19131 then [⟨0,2,3,0,0,3,0,2⟩] else []
  else
    if i < 19147 then
      if i < 19137 then
        if i = 19135 then [⟨2,0,2,0,0,3,3,0⟩] else []
      else
        if i = 19137 then [⟨0,2,3,0,2,0,0,3⟩] else []
    else
      if i < 19149 then
        if i = 19147 then [⟨2,0,2,0,3,0,0,3⟩] else []
      else
        if i < 19153 then
          if i = 19149 then [⟨3,0,0,0,2,3,0,2⟩] else []
        else
          if i = 19153 then [⟨2,0,3,0,0,2,0,3⟩] else []

def seventh19159 (i : ℕ) : List Row :=
  if i < 19638 then
    if i < 19626 then
      if i < 19171 then
        if i = 19159 then [⟨3,0,0,2,0,2,0,3⟩] else []
      else
        if i = 19171 then [⟨3,0,2,0,0,0,2,3⟩] else []
    else
      if i < 19630 then
        if i = 19626 then [⟨0,0,3,2,2,0,3,0⟩] else []
      else
        if i < 19632 then
          if i = 19630 then [⟨0,2,0,2,2,2,2,0⟩] else []
        else
          if i = 19632 then [⟨0,0,3,2,3,0,0,2⟩, ⟨0,2,0,2,3,0,3,0⟩, ⟨0,2,0,3,0,3,2,0⟩] else []
  else
    if i < 19650 then
      if i < 19646 then
        if i = 19638 then [⟨0,3,0,0,2,3,2,0⟩] else []
      else
        if i = 19646 then [⟨0,2,2,0,2,2,0,2⟩] else []
    else
      if i < 19654 then
        if i = 19650 then [⟨0,3,0,2,0,3,0,2⟩] else []
      else
        if i < 19656 then
          if i = 19654 then [⟨0,2,2,2,0,0,2,2⟩, ⟨2,0,0,2,2,2,0,2⟩] else []
        else
          if i = 19656 then [⟨0,3,0,2,2,0,0,3⟩, ⟨0,3,0,3,0,0,2,2⟩, ⟨2,0,0,3,0,3,0,2⟩] else []

def seventh19662 (i : ℕ) : List Row :=
  if i < 19680 then
    if i < 19666 then
      if i < 19664 then
        if i = 19662 then [⟨2,0,0,3,2,0,0,3⟩] else []
      else
        if i = 19664 then [⟨0,3,2,0,0,2,0,3⟩] else []
    else
      if i < 19674 then
        if i = 19666 then [⟨2,0,2,0,2,0,2,2⟩] else []
      else
        if i < 19678 then
          if i = 19674 then [⟨2,0,3,0,0,0,3,2⟩, ⟨3,0,0,0,3,0,2,2⟩] else []
        else
          if i = 19678 then [⟨2,2,0,0,0,2,2,2⟩] else []
  else
    if i < 20145 then
      if i < 20143 then
        if i = 19680 then [⟨2,2,0,0,0,3,0,3⟩, ⟨3,0,0,2,0,0,3,2⟩] else []
      else
        if i = 20143 then [⟨0,0,2,3,2,0,3,0⟩] else []
    else
      if i < 20149 then
        if i = 20145 then [⟨0,0,3,2,0,3,2,0⟩] else []
      else
        if i < 20155 then
          if i = 20149 then [⟨0,0,2,3,3,0,0,2⟩] else []
        else
          if i = 20155 then [⟨0,0,3,3,0,2,0,2⟩, ⟨0,2,0,3,0,2,3,0⟩] else []

def seventh20161 (i : ℕ) : List Row :=
  if i < 20179 then
    if i < 20167 then
      if i < 20163 then
        if i = 20161 then [⟨0,2,2,0,0,3,3,0⟩, ⟨0,3,0,0,2,2,3,0⟩] else []
      else
        if i = 20163 then [⟨2,0,0,0,3,3,2,0⟩] else []
    else
      if i < 20169 then
        if i = 20167 then [⟨0,3,0,0,3,2,0,2⟩] else []
      else
        if i < 20173 then
          if i = 20169 then [⟨2,0,0,2,0,3,3,0⟩] else []
        else
          if i = 20173 then [⟨0,2,2,0,3,0,0,3⟩] else []
  else
    if i < 20185 then
      if i < 20181 then
        if i = 20179 then [⟨0,2,3,0,0,2,0,3⟩] else []
      else
        if i = 20181 then [⟨2,0,0,2,3,0,0,3⟩] else []
    else
      if i < 20197 then
        if i = 20185 then [⟨0,3,2,0,0,0,3,2⟩] else []
      else
        if i < 20199 then
          if i = 20197 then [⟨3,0,0,0,2,2,0,3⟩] else []
        else
          if i = 20199 then [⟨2,0,3,0,0,0,2,3⟩] else []

def seventh20205 (i : ℕ) : List Row :=
  if i < 20682 then
    if i < 20662 then
      if i < 20660 then
        if i = 20205 then [⟨3,0,0,2,0,0,2,3⟩] else []
      else
        if i = 20660 then [⟨0,0,2,2,2,2,2,0⟩] else []
    else
      if i < 20668 then
        if i = 20662 then [⟨0,0,2,2,3,0,3,0⟩, ⟨0,0,2,3,0,3,2,0⟩, ⟨0,0,3,0,3,2,2,0⟩] else []
      else
        if i < 20680 then
          if i = 20668 then [⟨0,0,3,2,0,2,3,0⟩] else []
        else
          if i = 20680 then [⟨0,2,0,2,2,2,0,2⟩] else []
  else
    if i < 20688 then
      if i < 20686 then
        if i = 20682 then [⟨0,2,0,3,0,3,0,2⟩] else []
      else
        if i = 20686 then [⟨2,0,0,0,3,2,3,0⟩] else []
    else
      if i < 20692 then
        if i = 20688 then [⟨0,2,0,3,2,0,0,3⟩, ⟨0,3,0,0,2,3,0,2⟩] else []
      else
        if i < 20698 then
          if i = 20692 then [⟨0,2,2,0,2,0,2,2⟩] else []
        else
          if i = 20698 then [⟨0,3,0,2,0,2,0,3⟩] else []

def seventh20700 (i : ℕ) : List Row :=
  if i < 21183 then
    if i < 20708 then
      if i < 20704 then
        if i = 20700 then [⟨0,2,3,0,0,0,3,2⟩, ⟨2,0,0,2,2,0,2,2⟩] else []
      else
        if i = 20704 then [⟨2,0,0,3,0,2,0,3⟩] else []
    else
      if i < 20710 then
        if i = 20708 then [⟨2,0,2,0,0,2,2,2⟩] else []
      else
        if i < 20718 then
          if i = 20710 then [⟨0,3,2,0,0,0,2,3⟩, ⟨2,0,2,0,0,3,0,3⟩] else []
        else
          if i = 20718 then [⟨3,0,0,0,2,0,3,2⟩] else []
  else
    if i < 21189 then
      if i < 21185 then
        if i = 21183 then [⟨0,0,3,0,2,3,2,0⟩] else []
      else
        if i = 21185 then [⟨0,0,2,3,0,2,3,0⟩] else []
    else
      if i < 21195 then
        if i = 21189 then [⟨0,2,0,0,3,3,2,0⟩] else []
      else
        if i < 21201 then
          if i = 21195 then [⟨0,0,3,2,0,3,0,2⟩, ⟨0,2,0,2,0,3,3,0⟩] else []
        else
          if i = 21201 then [⟨0,0,3,2,2,0,0,3⟩, ⟨0,0,3,3,0,0,2,2⟩] else []

def seventh21207 (i : ℕ) : List Row :=
  if i < 21243 then
    if i < 21219 then
      if i < 21213 then
        if i = 21207 then [⟨0,2,0,2,3,0,0,3⟩, ⟨2,0,0,0,2,3,3,0⟩] else []
      else
        if i = 21213 then [⟨0,3,0,0,3,0,2,2⟩, ⟨2,0,0,0,3,3,0,2⟩] else []
    else
      if i < 21225 then
        if i = 21219 then [⟨0,3,0,2,0,0,3,2⟩] else []
      else
        if i < 21237 then
          if i = 21225 then [⟨0,2,3,0,0,0,2,3⟩, ⟨2,0,0,3,0,0,3,2⟩] else []
        else
          if i = 21237 then [⟨3,0,0,0,0,3,2,2⟩] else []
  else
    if i < 21706 then
      if i < 21249 then
        if i = 21243 then [⟨3,0,0,0,2,0,2,3⟩] else []
      else
        if i = 21249 then [⟨2,2,0,0,0,0,3,3⟩] else []
    else
      if i < 21710 then
        if i = 21706 then [⟨0,0,3,0,2,2,3,0⟩] else []
      else
        if i < 21712 then
          if i = 21710 then [⟨0,0,2,2,2,2,0,2⟩] else []
        else
          if i = 21712 then [⟨0,0,2,3,0,3,0,2⟩, ⟨0,0,3,0,3,2,0,2⟩, ⟨0,2,0,0,3,2,3,0⟩] else []

def seventh21718 (i : ℕ) : List Row :=
  if i < 21742 then
    if i < 21730 then
      if i < 21726 then
        if i = 21718 then [⟨0,0,2,3,2,0,0,3⟩] else []
      else
        if i = 21726 then [⟨0,2,0,2,2,0,2,2⟩] else []
    else
      if i < 21734 then
        if i = 21730 then [⟨0,2,0,3,0,2,0,3⟩] else []
      else
        if i < 21736 then
          if i = 21734 then [⟨0,2,2,0,0,2,2,2⟩] else []
        else
          if i = 21736 then [⟨0,2,2,0,0,3,0,3⟩, ⟨0,3,0,0,2,2,0,3⟩] else []
  else
    if i < 21750 then
      if i < 21744 then
        if i = 21742 then [⟨2,0,0,2,0,2,2,2⟩] else []
      else
        if i = 21744 then [⟨0,3,0,2,0,0,2,3⟩, ⟨2,0,0,2,0,3,0,3⟩] else []
    else
      if i < 21760 then
        if i = 21750 then [⟨2,0,0,3,0,0,2,3⟩] else []
      else
        if i < 22213 then
          if i = 21760 then [⟨3,0,0,0,0,2,3,2⟩] else []
        else
          if i = 22213 then [⟨0,0,0,3,3,2,2,0⟩] else []

def seventh22219 (i : ℕ) : List Row :=
  if i < 22243 then
    if i < 22233 then
      if i < 22225 then
        if i = 22219 then [⟨0,0,2,0,3,3,2,0⟩] else []
      else
        if i = 22225 then [⟨0,0,2,2,0,3,3,0⟩] else []
    else
      if i < 22237 then
        if i = 22233 then [⟨0,0,3,0,2,3,0,2⟩, ⟨0,2,0,0,2,3,3,0⟩] else []
      else
        if i < 22239 then
          if i = 22237 then [⟨0,0,2,2,3,0,0,3⟩] else []
        else
          if i = 22239 then [⟨0,2,0,0,3,3,0,2⟩] else []
  else
    if i < 22257 then
      if i < 22251 then
        if i = 22243 then [⟨0,0,3,2,0,2,0,3⟩] else []
      else
        if i = 22251 then [⟨0,2,0,3,0,0,3,2⟩] else []
    else
      if i < 22261 then
        if i = 22257 then [⟨0,3,0,0,2,0,3,2⟩] else []
      else
        if i < 22279 then
          if i = 22261 then [⟨2,0,0,0,3,2,0,3⟩] else []
        else
          if i = 22279 then [⟨2,0,2,0,0,0,3,3⟩] else []

def seventh22285 (i : ℕ) : List Row :=
  if i < 22760 then
    if i < 22742 then
      if i < 22734 then
        if i = 22285 then [⟨3,0,0,0,0,2,2,3⟩] else []
      else
        if i = 22734 then [⟨0,0,0,3,2,3,2,0⟩] else []
    else
      if i < 22756 then
        if i = 22742 then [⟨0,0,2,0,3,2,3,0⟩] else []
      else
        if i < 22758 then
          if i = 22756 then [⟨0,0,2,2,2,0,2,2⟩] else []
        else
          if i = 22758 then [⟨0,0,3,0,3,0,2,2⟩] else []
  else
    if i < 22768 then
      if i < 22764 then
        if i = 22760 then [⟨0,0,2,3,0,2,0,3⟩] else []
      else
        if i = 22764 then [⟨0,0,3,2,0,0,3,2⟩] else []
    else
      if i < 22770 then
        if i = 22768 then [⟨0,2,0,2,0,2,2,2⟩] else []
      else
        if i < 22776 then
          if i = 22770 then [⟨0,2,0,2,0,3,0,3⟩] else []
        else
          if i = 22776 then [⟨0,2,0,3,0,0,2,3⟩, ⟨0,3,0,0,0,3,2,2⟩] else []

def seventh22780 (i : ℕ) : List Row :=
  if i < 23269 then
    if i < 23253 then
      if i < 22782 then
        if i = 22780 then [⟨2,0,0,0,2,2,2,2⟩] else []
      else
        if i = 22782 then [⟨0,3,0,0,2,0,2,3⟩, ⟨2,0,0,0,2,3,0,3⟩, ⟨2,0,0,0,3,0,3,2⟩] else []
    else
      if i < 23257 then
        if i = 23253 then [⟨0,0,0,2,3,3,2,0⟩] else []
      else
        if i < 23263 then
          if i = 23257 then [⟨0,0,0,3,2,2,3,0⟩] else []
        else
          if i = 23263 then [⟨0,0,0,3,3,2,0,2⟩, ⟨0,0,2,0,2,3,3,0⟩] else []
  else
    if i < 23287 then
      if i < 23281 then
        if i = 23269 then [⟨0,0,2,0,3,3,0,2⟩] else []
      else
        if i = 23281 then [⟨0,0,2,3,0,0,3,2⟩, ⟨0,0,3,0,2,2,0,3⟩] else []
    else
      if i < 23289 then
        if i = 23287 then [⟨0,2,0,0,3,2,0,3⟩] else []
      else
        if i < 23299 then
          if i = 23289 then [⟨0,0,3,2,0,0,2,3⟩] else []
        else
          if i = 23299 then [⟨0,3,0,0,0,2,3,2⟩] else []

def seventh23305 (i : ℕ) : List Row :=
  if i < 23798 then
    if i < 23313 then
      if i < 23307 then
        if i = 23305 then [⟨0,2,2,0,0,0,3,3⟩] else []
      else
        if i = 23307 then [⟨2,0,0,0,3,0,2,3⟩] else []
    else
      if i < 23776 then
        if i = 23313 then [⟨2,0,0,2,0,0,3,3⟩] else []
      else
        if i < 23784 then
          if i = 23776 then [⟨0,0,0,2,3,2,3,0⟩] else []
        else
          if i = 23784 then [⟨0,0,0,3,2,3,0,2⟩] else []
  else
    if i < 23802 then
      if i < 23800 then
        if i = 23798 then [⟨0,0,2,2,0,2,2,2⟩] else []
      else
        if i = 23800 then [⟨0,0,2,2,0,3,0,3⟩] else []
    else
      if i < 23806 then
        if i = 23802 then [⟨0,0,3,0,2,0,3,2⟩] else []
      else
        if i < 23808 then
          if i = 23806 then [⟨0,0,2,3,0,0,2,3⟩, ⟨0,2,0,0,2,2,2,2⟩] else []
        else
          if i = 23808 then [⟨0,2,0,0,2,3,0,3⟩, ⟨0,2,0,0,3,0,3,2⟩] else []

def seventh23824 (i : ℕ) : List Row :=
  if i < 24321 then
    if i < 24303 then
      if i < 24297 then
        if i = 23824 then [⟨0,3,0,0,0,2,2,3⟩] else []
      else
        if i = 24297 then [⟨0,0,0,2,2,3,3,0⟩] else []
    else
      if i < 24309 then
        if i = 24303 then [⟨0,0,0,2,3,3,0,2⟩] else []
      else
        if i < 24317 then
          if i = 24309 then [⟨0,0,0,3,3,0,2,2⟩] else []
        else
          if i = 24317 then [⟨0,0,2,0,3,2,0,3⟩] else []
  else
    if i < 24333 then
      if i < 24327 then
        if i = 24321 then [⟨0,0,3,0,0,3,2,2⟩] else []
      else
        if i = 24327 then [⟨0,0,3,0,2,0,2,3⟩] else []
    else
      if i < 24339 then
        if i = 24333 then [⟨0,2,0,0,3,0,2,3⟩] else []
      else
        if i < 24345 then
          if i = 24339 then [⟨0,2,0,2,0,0,3,3⟩] else []
        else
          if i = 24345 then [⟨2,0,0,0,0,3,3,2⟩] else []

def seventh24351 (i : ℕ) : List Row :=
  if i < 24870 then
    if i < 24836 then
      if i < 24832 then
        if i = 24351 then [⟨2,0,0,0,2,0,3,3⟩] else []
      else
        if i = 24832 then [⟨0,0,0,3,2,2,0,3⟩] else []
    else
      if i < 24838 then
        if i = 24836 then [⟨0,0,2,0,2,2,2,2⟩] else []
      else
        if i < 24844 then
          if i = 24838 then [⟨0,0,2,0,2,3,0,3⟩, ⟨0,0,2,0,3,0,3,2⟩] else []
        else
          if i = 24844 then [⟨0,0,3,0,0,2,3,2⟩] else []
  else
    if i < 25353 then
      if i < 25351 then
        if i = 24870 then [⟨2,0,0,0,0,3,2,3⟩] else []
      else
        if i = 25351 then [⟨0,0,0,2,3,2,0,3⟩] else []
    else
      if i < 25363 then
        if i = 25353 then [⟨0,0,0,3,2,0,3,2⟩] else []
      else
        if i < 25369 then
          if i = 25363 then [⟨0,0,2,0,3,0,2,3⟩] else []
        else
          if i = 25369 then [⟨0,0,2,2,0,0,3,3⟩, ⟨0,0,3,0,0,2,2,3⟩] else []

def seventh25371 (i : ℕ) : List Row :=
  if i < 25878 then
    if i < 25393 then
      if i < 25377 then
        if i = 25371 then [⟨0,2,0,0,0,3,3,2⟩] else []
      else
        if i = 25377 then [⟨0,2,0,0,2,0,3,3⟩] else []
    else
      if i < 25870 then
        if i = 25393 then [⟨2,0,0,0,0,2,3,3⟩] else []
      else
        if i < 25872 then
          if i = 25870 then [⟨0,0,0,2,2,2,2,2⟩] else []
        else
          if i = 25872 then [⟨0,0,0,2,2,3,0,3⟩, ⟨0,0,0,2,3,0,3,2⟩, ⟨0,0,0,3,0,3,2,2⟩] else []
  else
    if i < 26395 then
      if i < 25896 then
        if i = 25878 then [⟨0,0,0,3,2,0,2,3⟩] else []
      else
        if i = 25896 then [⟨0,2,0,0,0,3,2,3⟩] else []
    else
      if i < 26397 then
        if i = 26395 then [⟨0,0,0,3,0,2,3,2⟩] else []
      else
        if i < 26401 then
          if i = 26397 then [⟨0,0,0,2,3,0,2,3⟩] else []
        else
          if i = 26401 then [⟨0,0,2,0,0,3,3,2⟩] else []

def seventh26407 (i : ℕ) : List Row :=
  if i < 27435 then
    if i < 26920 then
      if i < 26419 then
        if i = 26407 then [⟨0,0,2,0,2,0,3,3⟩] else []
      else
        if i = 26419 then [⟨0,2,0,0,0,2,3,3⟩] else []
    else
      if i < 26926 then
        if i = 26920 then [⟨0,0,0,3,0,2,2,3⟩] else []
      else
        if i < 27429 then
          if i = 26926 then [⟨0,0,2,0,0,3,2,3⟩] else []
        else
          if i = 27429 then [⟨0,0,0,0,3,3,2,2⟩] else []
  else
    if i < 27449 then
      if i < 27441 then
        if i = 27435 then [⟨0,0,0,2,0,3,3,2⟩] else []
      else
        if i = 27441 then [⟨0,0,0,2,2,0,3,3⟩] else []
    else
      if i < 27952 then
        if i = 27449 then [⟨0,0,2,0,0,2,3,3⟩] else []
      else
        if i < 27960 then
          if i = 27952 then [⟨0,0,0,0,3,2,3,2⟩] else []
        else
          if i = 27960 then [⟨0,0,0,2,0,3,2,3⟩] else []

def seventh28473 (i : ℕ) : List Row :=
  if i < 28483 then
    if i < 28477 then
      if i = 28473 then [⟨0,0,0,0,2,3,3,2⟩] else []
    else
      if i = 28477 then [⟨0,0,0,0,3,2,2,3⟩] else []
  else
    if i < 28998 then
      if i = 28483 then [⟨0,0,0,2,0,2,3,3⟩] else []
    else
      if i < 29521 then
        if i = 28998 then [⟨0,0,0,0,2,3,2,3⟩] else []
      else
        if i = 29521 then [⟨0,0,0,0,2,2,3,3⟩] else []

def seventh (i : ℕ) : List Row :=
  if i < 18087 then
    if i < 14460 then
      if i < 11877 then
        if i < 10308 then
          if i < 8765 then
            seventh6685 i
          else
            seventh8765 i
        else
          if i < 11342 then
            seventh10308 i
          else
            seventh11342 i
      else
        if i < 12925 then
          if i < 12390 then
            seventh11877 i
          else
            seventh12390 i
        else
          if i < 13428 then
            seventh12925 i
          else
            if i < 13939 then
              seventh13428 i
            else
              seventh13939 i
    else
      if i < 16516 then
        if i < 15470 then
          if i < 14961 then
            seventh14460 i
          else
            seventh14961 i
        else
          if i < 15514 then
            seventh15470 i
          else
            if i < 16015 then
              seventh15514 i
            else
              seventh16015 i
      else
        if i < 17053 then
          if i < 16560 then
            seventh16516 i
          else
            seventh16560 i
        else
          if i < 17544 then
            seventh17053 i
          else
            if i < 17584 then
              seventh17544 i
            else
              seventh17584 i
  else
    if i < 21718 then
      if i < 19662 then
        if i < 18620 then
          if i < 18574 then
            seventh18087 i
          else
            seventh18574 i
        else
          if i < 19117 then
            seventh18620 i
          else
            if i < 19159 then
              seventh19117 i
            else
              seventh19159 i
      else
        if i < 20205 then
          if i < 20161 then
            seventh19662 i
          else
            seventh20161 i
        else
          if i < 20700 then
            seventh20205 i
          else
            if i < 21207 then
              seventh20700 i
            else
              seventh21207 i
    else
      if i < 23824 then
        if i < 22285 then
          if i < 22219 then
            seventh21718 i
          else
            seventh22219 i
        else
          if i < 22780 then
            seventh22285 i
          else
            if i < 23305 then
              seventh22780 i
            else
              seventh23305 i
      else
        if i < 25371 then
          if i < 24351 then
            seventh23824 i
          else
            seventh24351 i
        else
          if i < 26407 then
            seventh25371 i
          else
            if i < 28473 then
              seventh26407 i
            else
              seventh28473 i

private theorem seventh_cover :
    (sections 7 10).all (fun r => (seventh (512*r.first+r.second)).contains r) = true := by
  decide +kernel

theorem mem_seventh {r : Row} (h : r ∈ sections 7 10) : r ∈ seventh (512*r.first+r.second) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp seventh_cover _ h)

end Erdos699.Peaks.Eight.Quint.Geo
