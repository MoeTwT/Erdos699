module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 20, row 7 with 4 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index2074Part0 (k : ℕ) : List Row :=
  if k < 46225 then
    if k < 41090 then
      if k < 35945 then
        if k = 30790 then [⟨5,5,5,5,0,0,0,0⟩] else []
      else
        if k = 35945 then [⟨5,5,5,0,5,0,0,0⟩] else []
    else
      if k < 41110 then
        if k = 41090 then [⟨5,5,0,5,5,0,0,0⟩] else []
      else
        if k = 41110 then [⟨5,5,5,0,0,5,0,0⟩] else []
  else
    if k < 46285 then
      if k < 46255 then
        if k = 46225 then [⟨5,0,5,5,5,0,0,0⟩] else []
      else
        if k = 46255 then [⟨5,5,0,5,0,5,0,0⟩] else []
    else
      if k < 51350 then
        if k = 46285 then [⟨5,5,5,0,0,0,5,0⟩] else []
      else
        if k = 51350 then [⟨0,5,5,5,5,0,0,0⟩] else []

def index2074Part1 (k : ℕ) : List Row :=
  if k < 56515 then
    if k < 51430 then
      if k < 51410 then
        if k = 51390 then [⟨5,0,5,5,0,5,0,0⟩] else []
      else
        if k = 51410 then [⟨5,5,0,0,5,5,0,0⟩] else []
    else
      if k < 51470 then
        if k = 51430 then [⟨5,5,0,5,0,0,5,0⟩] else []
      else
        if k = 51470 then [⟨5,5,5,0,0,0,0,5⟩] else []
  else
    if k < 56565 then
      if k < 56545 then
        if k = 56515 then [⟨0,5,5,5,0,5,0,0⟩] else []
      else
        if k = 56545 then [⟨5,0,5,0,5,5,0,0⟩] else []
    else
      if k < 56585 then
        if k = 56565 then [⟨5,0,5,5,0,0,5,0⟩] else []
      else
        if k = 56585 then [⟨5,5,0,0,5,0,5,0⟩] else []

def index2074Part2 (k : ℕ) : List Row :=
  if k < 61750 then
    if k < 61690 then
      if k < 61670 then
        if k = 56615 then [⟨5,5,0,5,0,0,0,5⟩] else []
      else
        if k = 61670 then [⟨0,5,5,0,5,5,0,0⟩] else []
    else
      if k < 61720 then
        if k = 61690 then [⟨0,5,5,5,0,0,5,0⟩,⟨5,0,0,5,5,5,0,0⟩] else []
      else
        if k = 61720 then [⟨5,0,5,0,5,0,5,0⟩] else []
  else
    if k < 66815 then
      if k < 61770 then
        if k = 61750 then [⟨5,0,5,5,0,0,0,5⟩,⟨5,5,0,0,0,5,5,0⟩] else []
      else
        if k = 61770 then [⟨5,5,0,0,5,0,0,5⟩] else []
    else
      if k < 66845 then
        if k = 66815 then [⟨0,5,0,5,5,5,0,0⟩] else []
      else
        if k = 66845 then [⟨0,5,5,0,5,0,5,0⟩] else []

def index2074Part3 (k : ℕ) : List Row :=
  if k < 66935 then
    if k < 66885 then
      if k < 66875 then
        if k = 66865 then [⟨5,0,0,5,5,0,5,0⟩] else []
      else
        if k = 66875 then [⟨0,5,5,5,0,0,0,5⟩] else []
    else
      if k < 66905 then
        if k = 66885 then [⟨5,0,5,0,0,5,5,0⟩] else []
      else
        if k = 66905 then [⟨5,0,5,0,5,0,0,5⟩] else []
  else
    if k < 71990 then
      if k < 71950 then
        if k = 66935 then [⟨5,5,0,0,0,5,0,5⟩] else []
      else
        if k = 71950 then [⟨0,0,5,5,5,5,0,0⟩] else []
    else
      if k < 72010 then
        if k = 71990 then [⟨0,5,0,5,5,0,5,0⟩] else []
      else
        if k = 72010 then [⟨0,5,5,0,0,5,5,0⟩] else []

def index2074Part4 (k : ℕ) : List Row :=
  if k < 77125 then
    if k < 72070 then
      if k < 72050 then
        if k = 72030 then [⟨0,5,5,0,5,0,0,5⟩,⟨5,0,0,5,0,5,5,0⟩] else []
      else
        if k = 72050 then [⟨5,0,0,5,5,0,0,5⟩] else []
    else
      if k < 72110 then
        if k = 72070 then [⟨5,0,5,0,0,5,0,5⟩] else []
      else
        if k = 72110 then [⟨5,5,0,0,0,0,5,5⟩] else []
  else
    if k < 77175 then
      if k < 77155 then
        if k = 77125 then [⟨0,0,5,5,5,0,5,0⟩] else []
      else
        if k = 77155 then [⟨0,5,0,5,0,5,5,0⟩] else []
    else
      if k < 77185 then
        if k = 77175 then [⟨0,5,0,5,5,0,0,5⟩] else []
      else
        if k = 77185 then [⟨5,0,0,0,5,5,5,0⟩] else []

def index2074Part5 (k : ℕ) : List Row :=
  if k < 82310 then
    if k < 77245 then
      if k < 77215 then
        if k = 77195 then [⟨0,5,5,0,0,5,0,5⟩] else []
      else
        if k = 77215 then [⟨5,0,0,5,0,5,0,5⟩] else []
    else
      if k < 82290 then
        if k = 77245 then [⟨5,0,5,0,0,0,5,5⟩] else []
      else
        if k = 82290 then [⟨0,0,5,5,0,5,5,0⟩] else []
  else
    if k < 82370 then
      if k < 82340 then
        if k = 82310 then [⟨0,0,5,5,5,0,0,5⟩,⟨0,5,0,0,5,5,5,0⟩] else []
      else
        if k = 82340 then [⟨0,5,0,5,0,5,0,5⟩] else []
    else
      if k < 82390 then
        if k = 82370 then [⟨0,5,5,0,0,0,5,5⟩,⟨5,0,0,0,5,5,0,5⟩] else []
      else
        if k = 82390 then [⟨5,0,0,5,0,0,5,5⟩] else []

def index2074Part6 (k : ℕ) : List Row :=
  if k < 87545 then
    if k < 87495 then
      if k < 87475 then
        if k = 87445 then [⟨0,0,5,0,5,5,5,0⟩] else []
      else
        if k = 87475 then [⟨0,0,5,5,0,5,0,5⟩] else []
    else
      if k < 87515 then
        if k = 87495 then [⟨0,5,0,0,5,5,0,5⟩] else []
      else
        if k = 87515 then [⟨0,5,0,5,0,0,5,5⟩] else []
  else
    if k < 92630 then
      if k < 92590 then
        if k = 87545 then [⟨5,0,0,0,5,0,5,5⟩] else []
      else
        if k = 92590 then [⟨0,0,0,5,5,5,5,0⟩] else []
    else
      if k < 92650 then
        if k = 92630 then [⟨0,0,5,0,5,5,0,5⟩] else []
      else
        if k = 92650 then [⟨0,0,5,5,0,0,5,5⟩] else []

def index2074Part7 (k : ℕ) : List Row :=
  if k < 97835 then
    if k < 97775 then
      if k < 92710 then
        if k = 92670 then [⟨0,5,0,0,5,0,5,5⟩] else []
      else
        if k = 92710 then [⟨5,0,0,0,0,5,5,5⟩] else []
    else
      if k < 97805 then
        if k = 97775 then [⟨0,0,0,5,5,5,0,5⟩] else []
      else
        if k = 97805 then [⟨0,0,5,0,5,0,5,5⟩] else []
  else
    if k < 102970 then
      if k < 102950 then
        if k = 97835 then [⟨0,5,0,0,0,5,5,5⟩] else []
      else
        if k = 102950 then [⟨0,0,0,5,5,0,5,5⟩] else []
    else
      if k < 108115 then
        if k = 102970 then [⟨0,0,5,0,0,5,5,5⟩] else []
      else
        if k = 108115 then [⟨0,0,0,5,0,5,5,5⟩] else []

def index2074Part8 (k : ℕ) : List Row :=
  if k = 113270 then [⟨0,0,0,0,5,5,5,5⟩] else []

def index2074 (k : ℕ) : List Row :=
  if k < 72030 then
    if k < 56615 then
      if k < 51390 then
        index2074Part0 k
      else
        index2074Part1 k
    else
      if k < 66865 then
        index2074Part2 k
      else
        index2074Part3 k
  else
    if k < 87445 then
      if k < 77195 then
        index2074Part4 k
      else
        index2074Part5 k
    else
      if k < 92670 then
        index2074Part6 k
      else
        if k < 113270 then
          index2074Part7 k
        else
          index2074Part8 k

private theorem coverage :
    (rowList 20 7 4 0).all (fun r => (index2074 (200000 * weight 20 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index2074 {r : Row} (h : OnRow 20 7 4 0 r) :
    r ∈ index2074 (200000 * weight 20 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
