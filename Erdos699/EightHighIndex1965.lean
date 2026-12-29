module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 19, row 6 with 5 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1965Part0 (k : ℕ) : List Row :=
  if k < 40 then
    if k < 38 then
      if k < 37 then
        if k = 36 then [⟨4,4,4,4,3,0,0,0⟩] else []
      else
        if k = 37 then [⟨4,4,4,3,4,0,0,0⟩] else []
    else
      if k < 39 then
        if k = 38 then [⟨4,4,3,4,4,0,0,0⟩] else []
      else
        if k = 39 then [⟨4,3,4,4,4,0,0,0⟩,⟨4,4,4,4,0,3,0,0⟩] else []
  else
    if k < 42 then
      if k < 41 then
        if k = 40 then [⟨3,4,4,4,4,0,0,0⟩] else []
      else
        if k = 41 then [⟨4,4,4,3,0,4,0,0⟩] else []
    else
      if k < 43 then
        if k = 42 then [⟨4,4,3,4,0,4,0,0⟩,⟨4,4,4,4,0,0,3,0⟩] else []
      else
        if k = 43 then [⟨4,3,4,4,0,4,0,0⟩,⟨4,4,4,0,4,3,0,0⟩] else []

def index1965Part1 (k : ℕ) : List Row :=
  if k < 48 then
    if k < 46 then
      if k < 45 then
        if k = 44 then [⟨3,4,4,4,0,4,0,0⟩,⟨4,4,4,0,3,4,0,0⟩] else []
      else
        if k = 45 then [⟨4,4,4,3,0,0,4,0⟩] else []
    else
      if k < 47 then
        if k = 46 then [⟨4,4,3,0,4,4,0,0⟩,⟨4,4,3,4,0,0,4,0⟩,⟨4,4,4,0,4,0,3,0⟩] else []
      else
        if k = 47 then [⟨4,3,4,0,4,4,0,0⟩,⟨4,3,4,4,0,0,4,0⟩,⟨4,4,0,4,4,3,0,0⟩] else []
  else
    if k < 50 then
      if k < 49 then
        if k = 48 then [⟨3,4,4,0,4,4,0,0⟩,⟨3,4,4,4,0,0,4,0⟩,⟨4,4,0,4,3,4,0,0⟩,⟨4,4,4,0,3,0,4,0⟩] else []
      else
        if k = 49 then [⟨4,4,0,3,4,4,0,0⟩] else []
    else
      if k < 51 then
        if k = 50 then [⟨4,4,0,4,4,0,3,0⟩,⟨4,4,3,0,4,0,4,0⟩,⟨4,4,4,0,0,4,3,0⟩] else []
      else
        if k = 51 then [⟨4,0,4,4,4,3,0,0⟩,⟨4,3,0,4,4,4,0,0⟩,⟨4,3,4,0,4,0,4,0⟩,⟨4,4,4,0,0,3,4,0⟩] else []

def index1965Part2 (k : ℕ) : List Row :=
  if k < 56 then
    if k < 54 then
      if k < 53 then
        if k = 52 then [⟨3,4,0,4,4,4,0,0⟩,⟨3,4,4,0,4,0,4,0⟩,⟨4,0,4,4,3,4,0,0⟩,⟨4,4,0,4,3,0,4,0⟩] else []
      else
        if k = 53 then [⟨4,0,4,3,4,4,0,0⟩,⟨4,4,0,3,4,0,4,0⟩] else []
    else
      if k < 55 then
        if k = 54 then [⟨4,0,3,4,4,4,0,0⟩,⟨4,0,4,4,4,0,3,0⟩,⟨4,4,0,4,0,4,3,0⟩,⟨4,4,3,0,0,4,4,0⟩] else []
      else
        if k = 55 then [⟨0,4,4,4,4,3,0,0⟩,⟨4,3,0,4,4,0,4,0⟩,⟨4,3,4,0,0,4,4,0⟩,⟨4,4,0,4,0,3,4,0⟩] else []
  else
    if k < 58 then
      if k < 57 then
        if k = 56 then [⟨0,4,4,4,3,4,0,0⟩,⟨3,0,4,4,4,4,0,0⟩,⟨3,4,0,4,4,0,4,0⟩,⟨3,4,4,0,0,4,4,0⟩,⟨4,0,4,4,3,0,4,0⟩] else []
      else
        if k = 57 then [⟨0,4,4,3,4,4,0,0⟩,⟨4,0,4,3,4,0,4,0⟩,⟨4,4,0,3,0,4,4,0⟩] else []
    else
      if k < 59 then
        if k = 58 then [⟨0,4,3,4,4,4,0,0⟩,⟨0,4,4,4,4,0,3,0⟩,⟨4,0,3,4,4,0,4,0⟩,⟨4,0,4,4,0,4,3,0⟩,⟨4,4,0,0,4,4,3,0⟩] else []
      else
        if k = 59 then [⟨0,3,4,4,4,4,0,0⟩,⟨4,0,4,4,0,3,4,0⟩,⟨4,3,0,4,0,4,4,0⟩,⟨4,4,0,0,4,3,4,0⟩] else []

def index1965Part3 (k : ℕ) : List Row :=
  if k < 64 then
    if k < 62 then
      if k < 61 then
        if k = 60 then [⟨0,4,4,4,3,0,4,0⟩,⟨3,0,4,4,4,0,4,0⟩,⟨3,4,0,4,0,4,4,0⟩,⟨4,4,0,0,3,4,4,0⟩] else []
      else
        if k = 61 then [⟨0,4,4,3,4,0,4,0⟩,⟨4,0,4,3,0,4,4,0⟩] else []
    else
      if k < 63 then
        if k = 62 then [⟨0,4,3,4,4,0,4,0⟩,⟨0,4,4,4,0,4,3,0⟩,⟨4,0,3,4,0,4,4,0⟩,⟨4,0,4,0,4,4,3,0⟩] else []
      else
        if k = 63 then [⟨0,3,4,4,4,0,4,0⟩,⟨0,4,4,4,0,3,4,0⟩,⟨4,0,4,0,4,3,4,0⟩,⟨4,3,0,0,4,4,4,0⟩] else []
  else
    if k < 66 then
      if k < 65 then
        if k = 64 then [⟨3,0,4,4,0,4,4,0⟩,⟨3,4,0,0,4,4,4,0⟩,⟨4,0,4,0,3,4,4,0⟩] else []
      else
        if k = 65 then [⟨0,4,4,3,0,4,4,0⟩] else []
    else
      if k < 67 then
        if k = 66 then [⟨0,4,3,4,0,4,4,0⟩,⟨0,4,4,0,4,4,3,0⟩,⟨4,0,0,4,4,4,3,0⟩,⟨4,0,3,0,4,4,4,0⟩] else []
      else
        if k = 67 then [⟨0,3,4,4,0,4,4,0⟩,⟨0,4,4,0,4,3,4,0⟩,⟨4,0,0,4,4,3,4,0⟩] else []

def index1965Part4 (k : ℕ) : List Row :=
  if k < 72 then
    if k < 70 then
      if k < 69 then
        if k = 68 then [⟨0,4,4,0,3,4,4,0⟩,⟨3,0,4,0,4,4,4,0⟩,⟨4,0,0,4,3,4,4,0⟩] else []
      else
        if k = 69 then [⟨4,0,0,3,4,4,4,0⟩] else []
    else
      if k < 71 then
        if k = 70 then [⟨0,4,0,4,4,4,3,0⟩,⟨0,4,3,0,4,4,4,0⟩] else []
      else
        if k = 71 then [⟨0,3,4,0,4,4,4,0⟩,⟨0,4,0,4,4,3,4,0⟩] else []
  else
    if k < 74 then
      if k < 73 then
        if k = 72 then [⟨0,4,0,4,3,4,4,0⟩,⟨3,0,0,4,4,4,4,0⟩] else []
      else
        if k = 73 then [⟨0,4,0,3,4,4,4,0⟩] else []
    else
      if k < 75 then
        if k = 74 then [⟨0,0,4,4,4,4,3,0⟩] else []
      else
        if k = 75 then [⟨0,0,4,4,4,3,4,0⟩,⟨0,3,0,4,4,4,4,0⟩] else []

def index1965Part5 (k : ℕ) : List Row :=
  if k < 77 then
    if k = 76 then [⟨0,0,4,4,3,4,4,0⟩] else []
  else
    if k < 78 then
      if k = 77 then [⟨0,0,4,3,4,4,4,0⟩] else []
    else
      if k = 78 then [⟨0,0,3,4,4,4,4,0⟩] else []

def index1965 (k : ℕ) : List Row :=
  if k < 60 then
    if k < 44 then
      index1965Part0 k
    else
      if k < 52 then
        index1965Part1 k
      else
        index1965Part2 k
  else
    if k < 68 then
      index1965Part3 k
    else
      if k < 76 then
        index1965Part4 k
      else
        index1965Part5 k

private theorem coverage :
    (rowList 19 6 5 0).all (fun r => (index1965 (200000 * weight 19 r + r.first)).contains r) = true := by
  decide +kernel

theorem mem_index1965 {r : Row} (h : OnRow 19 6 5 0 r) :
    r ∈ index1965 (200000 * weight 19 r + r.first) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
