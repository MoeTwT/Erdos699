module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 20, row 6 with 4 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index2064Part0 (k : ℕ) : List Row :=
  if k < 50 then
    if k < 40 then
      if k < 35 then
        if k = 30 then [⟨5,5,5,5,0,0,0,0⟩] else []
      else
        if k = 35 then [⟨5,5,5,0,5,0,0,0⟩] else []
    else
      if k < 45 then
        if k = 40 then [⟨5,5,0,5,5,0,0,0⟩,⟨5,5,5,0,0,5,0,0⟩] else []
      else
        if k = 45 then [⟨5,0,5,5,5,0,0,0⟩,⟨5,5,0,5,0,5,0,0⟩,⟨5,5,5,0,0,0,5,0⟩] else []
  else
    if k < 60 then
      if k < 55 then
        if k = 50 then [⟨0,5,5,5,5,0,0,0⟩,⟨5,0,5,5,0,5,0,0⟩,⟨5,5,0,0,5,5,0,0⟩,⟨5,5,0,5,0,0,5,0⟩] else []
      else
        if k = 55 then [⟨0,5,5,5,0,5,0,0⟩,⟨5,0,5,0,5,5,0,0⟩,⟨5,0,5,5,0,0,5,0⟩,⟨5,5,0,0,5,0,5,0⟩] else []
    else
      if k < 65 then
        if k = 60 then [⟨0,5,5,0,5,5,0,0⟩,⟨0,5,5,5,0,0,5,0⟩,⟨5,0,0,5,5,5,0,0⟩,⟨5,0,5,0,5,0,5,0⟩,⟨5,5,0,0,0,5,5,0⟩] else []
      else
        if k = 65 then [⟨0,5,0,5,5,5,0,0⟩,⟨0,5,5,0,5,0,5,0⟩,⟨5,0,0,5,5,0,5,0⟩,⟨5,0,5,0,0,5,5,0⟩] else []

def index2064Part1 (k : ℕ) : List Row :=
  if k < 80 then
    if k < 75 then
      if k = 70 then [⟨0,0,5,5,5,5,0,0⟩,⟨0,5,0,5,5,0,5,0⟩,⟨0,5,5,0,0,5,5,0⟩,⟨5,0,0,5,0,5,5,0⟩] else []
    else
      if k = 75 then [⟨0,0,5,5,5,0,5,0⟩,⟨0,5,0,5,0,5,5,0⟩,⟨5,0,0,0,5,5,5,0⟩] else []
  else
    if k < 85 then
      if k = 80 then [⟨0,0,5,5,0,5,5,0⟩,⟨0,5,0,0,5,5,5,0⟩] else []
    else
      if k < 90 then
        if k = 85 then [⟨0,0,5,0,5,5,5,0⟩] else []
      else
        if k = 90 then [⟨0,0,0,5,5,5,5,0⟩] else []

def index2064 (k : ℕ) : List Row :=
  if k < 70 then
    index2064Part0 k
  else
    index2064Part1 k

private theorem coverage :
    (rowList 20 6 4 0).all (fun r => (index2064 (200000 * weight 20 r + r.first)).contains r) = true := by
  decide +kernel

theorem mem_index2064 {r : Row} (h : OnRow 20 6 4 0 r) :
    r ∈ index2064 (200000 * weight 20 r + r.first) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
