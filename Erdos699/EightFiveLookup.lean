module

public import Erdos699.EightFiveRows

/-!
# Lookup tables for possible remaining sections

The sixth row is indexed by its sum, the seventh by both elementary
sums. The two coverage proofs check every sorted tuple independently
of the construction of these tables. No injectivity of the key is needed.
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.FiveScan

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def sixth_1 (k : ℕ) : List Roots :=
  if k < 8 then
    if k < 4 then
      if k < 2 then
        if k = 1 then [⟨0,0,0,0,1⟩] else []
      else
        if k < 3 then
          if k = 2 then [⟨0,0,0,0,2⟩, ⟨0,0,0,1,1⟩] else []
        else
          if k = 3 then [⟨0,0,0,0,3⟩, ⟨0,0,0,1,2⟩, ⟨0,0,1,1,1⟩] else []
    else
      if k < 6 then
        if k < 5 then
          if k = 4 then [⟨0,0,0,0,4⟩, ⟨0,0,0,1,3⟩, ⟨0,0,0,2,2⟩, ⟨0,0,1,1,2⟩, ⟨0,1,1,1,1⟩] else []
        else
          if k = 5 then [⟨0,0,0,0,5⟩, ⟨0,0,0,1,4⟩, ⟨0,0,0,2,3⟩, ⟨0,0,1,1,3⟩, ⟨0,0,1,2,2⟩, ⟨0,1,1,1,2⟩] else []
      else
        if k < 7 then
          if k = 6 then [⟨0,0,0,0,6⟩, ⟨0,0,0,1,5⟩, ⟨0,0,0,2,4⟩, ⟨0,0,0,3,3⟩, ⟨0,0,1,1,4⟩, ⟨0,0,1,2,3⟩, ⟨0,0,2,2,2⟩, ⟨0,1,1,1,3⟩, ⟨0,1,1,2,2⟩, ⟨1,1,1,1,2⟩] else []
        else
          if k = 7 then [⟨0,0,0,1,6⟩, ⟨0,0,0,2,5⟩, ⟨0,0,0,3,4⟩, ⟨0,0,1,1,5⟩, ⟨0,0,1,2,4⟩, ⟨0,0,1,3,3⟩, ⟨0,0,2,2,3⟩, ⟨0,1,1,1,4⟩, ⟨0,1,1,2,3⟩, ⟨0,1,2,2,2⟩, ⟨1,1,1,1,3⟩, ⟨1,1,1,2,2⟩] else []
  else
    if k < 11 then
      if k < 9 then
        if k = 8 then [⟨0,0,0,2,6⟩, ⟨0,0,0,3,5⟩, ⟨0,0,0,4,4⟩, ⟨0,0,1,1,6⟩, ⟨0,0,1,2,5⟩, ⟨0,0,1,3,4⟩, ⟨0,0,2,2,4⟩, ⟨0,0,2,3,3⟩, ⟨0,1,1,1,5⟩, ⟨0,1,1,2,4⟩, ⟨0,1,1,3,3⟩, ⟨0,1,2,2,3⟩, ⟨0,2,2,2,2⟩, ⟨1,1,1,1,4⟩, ⟨1,1,1,2,3⟩, ⟨1,1,2,2,2⟩] else []
      else
        if k < 10 then
          if k = 9 then [⟨0,0,0,3,6⟩, ⟨0,0,0,4,5⟩, ⟨0,0,1,2,6⟩, ⟨0,0,1,3,5⟩, ⟨0,0,1,4,4⟩, ⟨0,0,2,2,5⟩, ⟨0,0,2,3,4⟩, ⟨0,0,3,3,3⟩, ⟨0,1,1,1,6⟩, ⟨0,1,1,2,5⟩, ⟨0,1,1,3,4⟩, ⟨0,1,2,2,4⟩, ⟨0,1,2,3,3⟩, ⟨0,2,2,2,3⟩, ⟨1,1,1,1,5⟩, ⟨1,1,1,2,4⟩, ⟨1,1,1,3,3⟩, ⟨1,1,2,2,3⟩, ⟨1,2,2,2,2⟩] else []
        else
          if k = 10 then [⟨0,0,0,4,6⟩, ⟨0,0,0,5,5⟩, ⟨0,0,1,3,6⟩, ⟨0,0,1,4,5⟩, ⟨0,0,2,2,6⟩, ⟨0,0,2,3,5⟩, ⟨0,0,2,4,4⟩, ⟨0,0,3,3,4⟩, ⟨0,1,1,2,6⟩, ⟨0,1,1,3,5⟩, ⟨0,1,1,4,4⟩, ⟨0,1,2,2,5⟩, ⟨0,1,2,3,4⟩, ⟨0,1,3,3,3⟩, ⟨0,2,2,2,4⟩, ⟨0,2,2,3,3⟩, ⟨1,1,1,1,6⟩, ⟨1,1,1,2,5⟩, ⟨1,1,1,3,4⟩, ⟨1,1,2,2,4⟩, ⟨1,1,2,3,3⟩, ⟨1,2,2,2,3⟩] else []
    else
      if k < 13 then
        if k < 12 then
          if k = 11 then [⟨0,0,0,5,6⟩, ⟨0,0,1,4,6⟩, ⟨0,0,1,5,5⟩, ⟨0,0,2,3,6⟩, ⟨0,0,2,4,5⟩, ⟨0,0,3,3,5⟩, ⟨0,0,3,4,4⟩, ⟨0,1,1,3,6⟩, ⟨0,1,1,4,5⟩, ⟨0,1,2,2,6⟩, ⟨0,1,2,3,5⟩, ⟨0,1,2,4,4⟩, ⟨0,1,3,3,4⟩, ⟨0,2,2,2,5⟩, ⟨0,2,2,3,4⟩, ⟨0,2,3,3,3⟩, ⟨1,1,1,2,6⟩, ⟨1,1,1,3,5⟩, ⟨1,1,1,4,4⟩, ⟨1,1,2,2,5⟩, ⟨1,1,2,3,4⟩, ⟨1,1,3,3,3⟩, ⟨1,2,2,2,4⟩, ⟨1,2,2,3,3⟩, ⟨2,2,2,2,3⟩] else []
        else
          if k = 12 then [⟨0,0,0,6,6⟩, ⟨0,0,1,5,6⟩, ⟨0,0,2,4,6⟩, ⟨0,0,2,5,5⟩, ⟨0,0,3,3,6⟩, ⟨0,0,3,4,5⟩, ⟨0,0,4,4,4⟩, ⟨0,1,1,4,6⟩, ⟨0,1,1,5,5⟩, ⟨0,1,2,3,6⟩, ⟨0,1,2,4,5⟩, ⟨0,1,3,3,5⟩, ⟨0,1,3,4,4⟩, ⟨0,2,2,2,6⟩, ⟨0,2,2,3,5⟩, ⟨0,2,2,4,4⟩, ⟨0,2,3,3,4⟩, ⟨0,3,3,3,3⟩, ⟨1,1,1,3,6⟩, ⟨1,1,1,4,5⟩, ⟨1,1,2,2,6⟩, ⟨1,1,2,3,5⟩, ⟨1,1,2,4,4⟩, ⟨1,1,3,3,4⟩, ⟨1,2,2,2,5⟩, ⟨1,2,2,3,4⟩, ⟨1,2,3,3,3⟩, ⟨2,2,2,2,4⟩, ⟨2,2,2,3,3⟩] else []
      else
        if k < 14 then
          if k = 13 then [⟨0,0,1,6,6⟩, ⟨0,0,2,5,6⟩, ⟨0,0,3,4,6⟩, ⟨0,0,3,5,5⟩, ⟨0,0,4,4,5⟩, ⟨0,1,1,5,6⟩, ⟨0,1,2,4,6⟩, ⟨0,1,2,5,5⟩, ⟨0,1,3,3,6⟩, ⟨0,1,3,4,5⟩, ⟨0,1,4,4,4⟩, ⟨0,2,2,3,6⟩, ⟨0,2,2,4,5⟩, ⟨0,2,3,3,5⟩, ⟨0,2,3,4,4⟩, ⟨0,3,3,3,4⟩, ⟨1,1,1,4,6⟩, ⟨1,1,1,5,5⟩, ⟨1,1,2,3,6⟩, ⟨1,1,2,4,5⟩, ⟨1,1,3,3,5⟩, ⟨1,1,3,4,4⟩, ⟨1,2,2,2,6⟩, ⟨1,2,2,3,5⟩, ⟨1,2,2,4,4⟩, ⟨1,2,3,3,4⟩, ⟨1,3,3,3,3⟩, ⟨2,2,2,2,5⟩, ⟨2,2,2,3,4⟩, ⟨2,2,3,3,3⟩] else []
        else
          if k = 14 then [⟨0,0,2,6,6⟩, ⟨0,0,3,5,6⟩, ⟨0,0,4,4,6⟩, ⟨0,0,4,5,5⟩, ⟨0,1,1,6,6⟩, ⟨0,1,2,5,6⟩, ⟨0,1,3,4,6⟩, ⟨0,1,3,5,5⟩, ⟨0,1,4,4,5⟩, ⟨0,2,2,4,6⟩, ⟨0,2,2,5,5⟩, ⟨0,2,3,3,6⟩, ⟨0,2,3,4,5⟩, ⟨0,2,4,4,4⟩, ⟨0,3,3,3,5⟩, ⟨0,3,3,4,4⟩, ⟨1,1,1,5,6⟩, ⟨1,1,2,4,6⟩, ⟨1,1,2,5,5⟩, ⟨1,1,3,3,6⟩, ⟨1,1,3,4,5⟩, ⟨1,1,4,4,4⟩, ⟨1,2,2,3,6⟩, ⟨1,2,2,4,5⟩, ⟨1,2,3,3,5⟩, ⟨1,2,3,4,4⟩, ⟨1,3,3,3,4⟩, ⟨2,2,2,2,6⟩, ⟨2,2,2,3,5⟩, ⟨2,2,2,4,4⟩, ⟨2,2,3,3,4⟩, ⟨2,3,3,3,3⟩] else []

def sixth_15 (k : ℕ) : List Roots :=
  if k < 22 then
    if k < 18 then
      if k < 16 then
        if k = 15 then [⟨0,0,3,6,6⟩, ⟨0,0,4,5,6⟩, ⟨0,0,5,5,5⟩, ⟨0,1,2,6,6⟩, ⟨0,1,3,5,6⟩, ⟨0,1,4,4,6⟩, ⟨0,1,4,5,5⟩, ⟨0,2,2,5,6⟩, ⟨0,2,3,4,6⟩, ⟨0,2,3,5,5⟩, ⟨0,2,4,4,5⟩, ⟨0,3,3,3,6⟩, ⟨0,3,3,4,5⟩, ⟨0,3,4,4,4⟩, ⟨1,1,1,6,6⟩, ⟨1,1,2,5,6⟩, ⟨1,1,3,4,6⟩, ⟨1,1,3,5,5⟩, ⟨1,1,4,4,5⟩, ⟨1,2,2,4,6⟩, ⟨1,2,2,5,5⟩, ⟨1,2,3,3,6⟩, ⟨1,2,3,4,5⟩, ⟨1,2,4,4,4⟩, ⟨1,3,3,3,5⟩, ⟨1,3,3,4,4⟩, ⟨2,2,2,3,6⟩, ⟨2,2,2,4,5⟩, ⟨2,2,3,3,5⟩, ⟨2,2,3,4,4⟩, ⟨2,3,3,3,4⟩] else []
      else
        if k < 17 then
          if k = 16 then [⟨0,0,4,6,6⟩, ⟨0,0,5,5,6⟩, ⟨0,1,3,6,6⟩, ⟨0,1,4,5,6⟩, ⟨0,1,5,5,5⟩, ⟨0,2,2,6,6⟩, ⟨0,2,3,5,6⟩, ⟨0,2,4,4,6⟩, ⟨0,2,4,5,5⟩, ⟨0,3,3,4,6⟩, ⟨0,3,3,5,5⟩, ⟨0,3,4,4,5⟩, ⟨0,4,4,4,4⟩, ⟨1,1,2,6,6⟩, ⟨1,1,3,5,6⟩, ⟨1,1,4,4,6⟩, ⟨1,1,4,5,5⟩, ⟨1,2,2,5,6⟩, ⟨1,2,3,4,6⟩, ⟨1,2,3,5,5⟩, ⟨1,2,4,4,5⟩, ⟨1,3,3,3,6⟩, ⟨1,3,3,4,5⟩, ⟨1,3,4,4,4⟩, ⟨2,2,2,4,6⟩, ⟨2,2,2,5,5⟩, ⟨2,2,3,3,6⟩, ⟨2,2,3,4,5⟩, ⟨2,2,4,4,4⟩, ⟨2,3,3,3,5⟩, ⟨2,3,3,4,4⟩, ⟨3,3,3,3,4⟩] else []
        else
          if k = 17 then [⟨0,0,5,6,6⟩, ⟨0,1,4,6,6⟩, ⟨0,1,5,5,6⟩, ⟨0,2,3,6,6⟩, ⟨0,2,4,5,6⟩, ⟨0,2,5,5,5⟩, ⟨0,3,3,5,6⟩, ⟨0,3,4,4,6⟩, ⟨0,3,4,5,5⟩, ⟨0,4,4,4,5⟩, ⟨1,1,3,6,6⟩, ⟨1,1,4,5,6⟩, ⟨1,1,5,5,5⟩, ⟨1,2,2,6,6⟩, ⟨1,2,3,5,6⟩, ⟨1,2,4,4,6⟩, ⟨1,2,4,5,5⟩, ⟨1,3,3,4,6⟩, ⟨1,3,3,5,5⟩, ⟨1,3,4,4,5⟩, ⟨1,4,4,4,4⟩, ⟨2,2,2,5,6⟩, ⟨2,2,3,4,6⟩, ⟨2,2,3,5,5⟩, ⟨2,2,4,4,5⟩, ⟨2,3,3,3,6⟩, ⟨2,3,3,4,5⟩, ⟨2,3,4,4,4⟩, ⟨3,3,3,3,5⟩, ⟨3,3,3,4,4⟩] else []
    else
      if k < 20 then
        if k < 19 then
          if k = 18 then [⟨0,0,6,6,6⟩, ⟨0,1,5,6,6⟩, ⟨0,2,4,6,6⟩, ⟨0,2,5,5,6⟩, ⟨0,3,3,6,6⟩, ⟨0,3,4,5,6⟩, ⟨0,3,5,5,5⟩, ⟨0,4,4,4,6⟩, ⟨0,4,4,5,5⟩, ⟨1,1,4,6,6⟩, ⟨1,1,5,5,6⟩, ⟨1,2,3,6,6⟩, ⟨1,2,4,5,6⟩, ⟨1,2,5,5,5⟩, ⟨1,3,3,5,6⟩, ⟨1,3,4,4,6⟩, ⟨1,3,4,5,5⟩, ⟨1,4,4,4,5⟩, ⟨2,2,2,6,6⟩, ⟨2,2,3,5,6⟩, ⟨2,2,4,4,6⟩, ⟨2,2,4,5,5⟩, ⟨2,3,3,4,6⟩, ⟨2,3,3,5,5⟩, ⟨2,3,4,4,5⟩, ⟨2,4,4,4,4⟩, ⟨3,3,3,3,6⟩, ⟨3,3,3,4,5⟩, ⟨3,3,4,4,4⟩] else []
        else
          if k = 19 then [⟨0,1,6,6,6⟩, ⟨0,2,5,6,6⟩, ⟨0,3,4,6,6⟩, ⟨0,3,5,5,6⟩, ⟨0,4,4,5,6⟩, ⟨0,4,5,5,5⟩, ⟨1,1,5,6,6⟩, ⟨1,2,4,6,6⟩, ⟨1,2,5,5,6⟩, ⟨1,3,3,6,6⟩, ⟨1,3,4,5,6⟩, ⟨1,3,5,5,5⟩, ⟨1,4,4,4,6⟩, ⟨1,4,4,5,5⟩, ⟨2,2,3,6,6⟩, ⟨2,2,4,5,6⟩, ⟨2,2,5,5,5⟩, ⟨2,3,3,5,6⟩, ⟨2,3,4,4,6⟩, ⟨2,3,4,5,5⟩, ⟨2,4,4,4,5⟩, ⟨3,3,3,4,6⟩, ⟨3,3,3,5,5⟩, ⟨3,3,4,4,5⟩, ⟨3,4,4,4,4⟩] else []
      else
        if k < 21 then
          if k = 20 then [⟨0,2,6,6,6⟩, ⟨0,3,5,6,6⟩, ⟨0,4,4,6,6⟩, ⟨0,4,5,5,6⟩, ⟨0,5,5,5,5⟩, ⟨1,1,6,6,6⟩, ⟨1,2,5,6,6⟩, ⟨1,3,4,6,6⟩, ⟨1,3,5,5,6⟩, ⟨1,4,4,5,6⟩, ⟨1,4,5,5,5⟩, ⟨2,2,4,6,6⟩, ⟨2,2,5,5,6⟩, ⟨2,3,3,6,6⟩, ⟨2,3,4,5,6⟩, ⟨2,3,5,5,5⟩, ⟨2,4,4,4,6⟩, ⟨2,4,4,5,5⟩, ⟨3,3,3,5,6⟩, ⟨3,3,4,4,6⟩, ⟨3,3,4,5,5⟩, ⟨3,4,4,4,5⟩] else []
        else
          if k = 21 then [⟨0,3,6,6,6⟩, ⟨0,4,5,6,6⟩, ⟨0,5,5,5,6⟩, ⟨1,2,6,6,6⟩, ⟨1,3,5,6,6⟩, ⟨1,4,4,6,6⟩, ⟨1,4,5,5,6⟩, ⟨1,5,5,5,5⟩, ⟨2,2,5,6,6⟩, ⟨2,3,4,6,6⟩, ⟨2,3,5,5,6⟩, ⟨2,4,4,5,6⟩, ⟨2,4,5,5,5⟩, ⟨3,3,3,6,6⟩, ⟨3,3,4,5,6⟩, ⟨3,3,5,5,5⟩, ⟨3,4,4,4,6⟩, ⟨3,4,4,5,5⟩, ⟨4,4,4,4,5⟩] else []
  else
    if k < 26 then
      if k < 24 then
        if k < 23 then
          if k = 22 then [⟨0,4,6,6,6⟩, ⟨0,5,5,6,6⟩, ⟨1,3,6,6,6⟩, ⟨1,4,5,6,6⟩, ⟨1,5,5,5,6⟩, ⟨2,2,6,6,6⟩, ⟨2,3,5,6,6⟩, ⟨2,4,4,6,6⟩, ⟨2,4,5,5,6⟩, ⟨2,5,5,5,5⟩, ⟨3,3,4,6,6⟩, ⟨3,3,5,5,6⟩, ⟨3,4,4,5,6⟩, ⟨3,4,5,5,5⟩, ⟨4,4,4,4,6⟩, ⟨4,4,4,5,5⟩] else []
        else
          if k = 23 then [⟨0,5,6,6,6⟩, ⟨1,4,6,6,6⟩, ⟨1,5,5,6,6⟩, ⟨2,3,6,6,6⟩, ⟨2,4,5,6,6⟩, ⟨2,5,5,5,6⟩, ⟨3,3,5,6,6⟩, ⟨3,4,4,6,6⟩, ⟨3,4,5,5,6⟩, ⟨3,5,5,5,5⟩, ⟨4,4,4,5,6⟩, ⟨4,4,5,5,5⟩] else []
      else
        if k < 25 then
          if k = 24 then [⟨0,6,6,6,6⟩, ⟨1,5,6,6,6⟩, ⟨2,4,6,6,6⟩, ⟨2,5,5,6,6⟩, ⟨3,3,6,6,6⟩, ⟨3,4,5,6,6⟩, ⟨3,5,5,5,6⟩, ⟨4,4,4,6,6⟩, ⟨4,4,5,5,6⟩, ⟨4,5,5,5,5⟩] else []
        else
          if k = 25 then [⟨1,6,6,6,6⟩, ⟨2,5,6,6,6⟩, ⟨3,4,6,6,6⟩, ⟨3,5,5,6,6⟩, ⟨4,4,5,6,6⟩, ⟨4,5,5,5,6⟩] else []
    else
      if k < 28 then
        if k < 27 then
          if k = 26 then [⟨2,6,6,6,6⟩, ⟨3,5,6,6,6⟩, ⟨4,4,6,6,6⟩, ⟨4,5,5,6,6⟩, ⟨5,5,5,5,6⟩] else []
        else
          if k = 27 then [⟨3,6,6,6,6⟩, ⟨4,5,6,6,6⟩, ⟨5,5,5,6,6⟩] else []
      else
        if k < 29 then
          if k = 28 then [⟨4,6,6,6,6⟩, ⟨5,5,6,6,6⟩] else []
        else
          if k = 29 then [⟨5,6,6,6,6⟩] else []

def sixth (k : ℕ) : List Roots :=
  (if k < 15 then sixth_1 k else sixth_15 k)

private theorem sixth_all :
    (rows 6).all (fun R => (sixth R.total).contains R) = true := by decide +kernel

theorem mem_sixth {R : Roots} (h : R.sorted 6) : R ∈ sixth R.total := by
  have hh := List.all_eq_true.mp sixth_all _ (mem_rows h)
  exact List.contains_iff_mem.mp hh

def seventh_500 (k : ℕ) : List Roots :=
  if k < 2003 then
    if k < 1500 then
      if k < 1000 then
        if k = 500 then [⟨0,0,0,0,1⟩] else []
      else
        if k < 1001 then
          if k = 1000 then [⟨0,0,0,0,2⟩] else []
        else
          if k = 1001 then [⟨0,0,0,1,1⟩] else []
    else
      if k < 1503 then
        if k < 1502 then
          if k = 1500 then [⟨0,0,0,0,3⟩] else []
        else
          if k = 1502 then [⟨0,0,0,1,2⟩] else []
      else
        if k < 2000 then
          if k = 1503 then [⟨0,0,1,1,1⟩] else []
        else
          if k = 2000 then [⟨0,0,0,0,4⟩] else []
  else
    if k < 2006 then
      if k < 2004 then
        if k = 2003 then [⟨0,0,0,1,3⟩] else []
      else
        if k < 2005 then
          if k = 2004 then [⟨0,0,0,2,2⟩] else []
        else
          if k = 2005 then [⟨0,0,1,1,2⟩] else []
    else
      if k < 2504 then
        if k < 2500 then
          if k = 2006 then [⟨0,1,1,1,1⟩] else []
        else
          if k = 2500 then [⟨0,0,0,0,5⟩] else []
      else
        if k < 2506 then
          if k = 2504 then [⟨0,0,0,1,4⟩] else []
        else
          if k = 2506 then [⟨0,0,0,2,3⟩] else []

def seventh_2507 (k : ℕ) : List Roots :=
  if k < 3011 then
    if k < 3000 then
      if k < 2508 then
        if k = 2507 then [⟨0,0,1,1,3⟩] else []
      else
        if k < 2509 then
          if k = 2508 then [⟨0,0,1,2,2⟩] else []
        else
          if k = 2509 then [⟨0,1,1,1,2⟩] else []
    else
      if k < 3008 then
        if k < 3005 then
          if k = 3000 then [⟨0,0,0,0,6⟩] else []
        else
          if k = 3005 then [⟨0,0,0,1,5⟩] else []
      else
        if k < 3009 then
          if k = 3008 then [⟨0,0,0,2,4⟩] else []
        else
          if k = 3009 then [⟨0,0,0,3,3⟩, ⟨0,0,1,1,4⟩] else []
  else
    if k < 3500 then
      if k < 3013 then
        if k < 3012 then
          if k = 3011 then [⟨0,0,1,2,3⟩] else []
        else
          if k = 3012 then [⟨0,0,2,2,2⟩, ⟨0,1,1,1,3⟩] else []
      else
        if k < 3014 then
          if k = 3013 then [⟨0,1,1,2,2⟩] else []
        else
          if k = 3014 then [⟨1,1,1,1,2⟩] else []
    else
      if k < 3510 then
        if k < 3506 then
          if k = 3500 then [⟨0,0,0,0,7⟩] else []
        else
          if k = 3506 then [⟨0,0,0,1,6⟩] else []
      else
        if k < 3511 then
          if k = 3510 then [⟨0,0,0,2,5⟩] else []
        else
          if k = 3511 then [⟨0,0,1,1,5⟩] else []

def seventh_3512 (k : ℕ) : List Roots :=
  if k < 4007 then
    if k < 3516 then
      if k < 3514 then
        if k = 3512 then [⟨0,0,0,3,4⟩] else []
      else
        if k < 3515 then
          if k = 3514 then [⟨0,0,1,2,4⟩] else []
        else
          if k = 3515 then [⟨0,0,1,3,3⟩, ⟨0,1,1,1,4⟩] else []
    else
      if k < 3518 then
        if k < 3517 then
          if k = 3516 then [⟨0,0,2,2,3⟩] else []
        else
          if k = 3517 then [⟨0,1,1,2,3⟩] else []
      else
        if k < 3519 then
          if k = 3518 then [⟨0,1,2,2,2⟩, ⟨1,1,1,1,3⟩] else []
        else
          if k = 3519 then [⟨1,1,1,2,2⟩] else []
  else
    if k < 4015 then
      if k < 4012 then
        if k = 4007 then [⟨0,0,0,1,7⟩] else []
      else
        if k < 4013 then
          if k = 4012 then [⟨0,0,0,2,6⟩] else []
        else
          if k = 4013 then [⟨0,0,1,1,6⟩] else []
    else
      if k < 4017 then
        if k < 4016 then
          if k = 4015 then [⟨0,0,0,3,5⟩] else []
        else
          if k = 4016 then [⟨0,0,0,4,4⟩] else []
      else
        if k < 4018 then
          if k = 4017 then [⟨0,0,1,2,5⟩] else []
        else
          if k = 4018 then [⟨0,1,1,1,5⟩] else []

def seventh_4019 (k : ℕ) : List Roots :=
  if k < 4514 then
    if k < 4022 then
      if k < 4020 then
        if k = 4019 then [⟨0,0,1,3,4⟩] else []
      else
        if k < 4021 then
          if k = 4020 then [⟨0,0,2,2,4⟩] else []
        else
          if k = 4021 then [⟨0,0,2,3,3⟩, ⟨0,1,1,2,4⟩] else []
    else
      if k < 4024 then
        if k < 4023 then
          if k = 4022 then [⟨0,1,1,3,3⟩, ⟨1,1,1,1,4⟩] else []
        else
          if k = 4023 then [⟨0,1,2,2,3⟩] else []
      else
        if k < 4025 then
          if k = 4024 then [⟨0,2,2,2,2⟩, ⟨1,1,1,2,3⟩] else []
        else
          if k = 4025 then [⟨1,1,2,2,2⟩] else []
  else
    if k < 4521 then
      if k < 4518 then
        if k < 4515 then
          if k = 4514 then [⟨0,0,0,2,7⟩] else []
        else
          if k = 4515 then [⟨0,0,1,1,7⟩] else []
      else
        if k < 4520 then
          if k = 4518 then [⟨0,0,0,3,6⟩] else []
        else
          if k = 4520 then [⟨0,0,0,4,5⟩, ⟨0,0,1,2,6⟩] else []
    else
      if k < 4524 then
        if k < 4523 then
          if k = 4521 then [⟨0,1,1,1,6⟩] else []
        else
          if k = 4523 then [⟨0,0,1,3,5⟩] else []
      else
        if k < 4525 then
          if k = 4524 then [⟨0,0,1,4,4⟩, ⟨0,0,2,2,5⟩] else []
        else
          if k = 4525 then [⟨0,1,1,2,5⟩] else []

def seventh_4526 (k : ℕ) : List Roots :=
  if k < 5021 then
    if k < 4529 then
      if k < 4527 then
        if k = 4526 then [⟨0,0,2,3,4⟩, ⟨1,1,1,1,5⟩] else []
      else
        if k < 4528 then
          if k = 4527 then [⟨0,0,3,3,3⟩, ⟨0,1,1,3,4⟩] else []
        else
          if k = 4528 then [⟨0,1,2,2,4⟩] else []
    else
      if k < 4531 then
        if k < 4530 then
          if k = 4529 then [⟨0,1,2,3,3⟩, ⟨1,1,1,2,4⟩] else []
        else
          if k = 4530 then [⟨0,2,2,2,3⟩, ⟨1,1,1,3,3⟩] else []
      else
        if k < 4532 then
          if k = 4531 then [⟨1,1,2,2,3⟩] else []
        else
          if k = 4532 then [⟨1,2,2,2,2⟩] else []
  else
    if k < 5025 then
      if k < 5023 then
        if k = 5021 then [⟨0,0,0,3,7⟩] else []
      else
        if k < 5024 then
          if k = 5023 then [⟨0,0,1,2,7⟩] else []
        else
          if k = 5024 then [⟨0,0,0,4,6⟩, ⟨0,1,1,1,7⟩] else []
    else
      if k < 5028 then
        if k < 5027 then
          if k = 5025 then [⟨0,0,0,5,5⟩] else []
        else
          if k = 5027 then [⟨0,0,1,3,6⟩] else []
      else
        if k < 5029 then
          if k = 5028 then [⟨0,0,2,2,6⟩] else []
        else
          if k = 5029 then [⟨0,0,1,4,5⟩, ⟨0,1,1,2,6⟩] else []

def seventh_5030 (k : ℕ) : List Roots :=
  if k < 5037 then
    if k < 5033 then
      if k < 5031 then
        if k = 5030 then [⟨1,1,1,1,6⟩] else []
      else
        if k < 5032 then
          if k = 5031 then [⟨0,0,2,3,5⟩] else []
        else
          if k = 5032 then [⟨0,0,2,4,4⟩, ⟨0,1,1,3,5⟩] else []
    else
      if k < 5035 then
        if k < 5034 then
          if k = 5033 then [⟨0,0,3,3,4⟩, ⟨0,1,1,4,4⟩, ⟨0,1,2,2,5⟩] else []
        else
          if k = 5034 then [⟨1,1,1,2,5⟩] else []
      else
        if k < 5036 then
          if k = 5035 then [⟨0,1,2,3,4⟩] else []
        else
          if k = 5036 then [⟨0,1,3,3,3⟩, ⟨0,2,2,2,4⟩, ⟨1,1,1,3,4⟩] else []
  else
    if k < 5530 then
      if k < 5039 then
        if k < 5038 then
          if k = 5037 then [⟨0,2,2,3,3⟩, ⟨1,1,2,2,4⟩] else []
        else
          if k = 5038 then [⟨1,1,2,3,3⟩] else []
      else
        if k < 5528 then
          if k = 5039 then [⟨1,2,2,2,3⟩] else []
        else
          if k = 5528 then [⟨0,0,0,4,7⟩] else []
    else
      if k < 5532 then
        if k < 5531 then
          if k = 5530 then [⟨0,0,0,5,6⟩] else []
        else
          if k = 5531 then [⟨0,0,1,3,7⟩] else []
      else
        if k < 5533 then
          if k = 5532 then [⟨0,0,2,2,7⟩] else []
        else
          if k = 5533 then [⟨0,1,1,2,7⟩] else []

def seventh_5534 (k : ℕ) : List Roots :=
  if k < 5541 then
    if k < 5537 then
      if k < 5535 then
        if k = 5534 then [⟨0,0,1,4,6⟩, ⟨1,1,1,1,7⟩] else []
      else
        if k < 5536 then
          if k = 5535 then [⟨0,0,1,5,5⟩] else []
        else
          if k = 5536 then [⟨0,0,2,3,6⟩] else []
    else
      if k < 5539 then
        if k < 5538 then
          if k = 5537 then [⟨0,1,1,3,6⟩] else []
        else
          if k = 5538 then [⟨0,0,2,4,5⟩, ⟨0,1,2,2,6⟩] else []
      else
        if k < 5540 then
          if k = 5539 then [⟨0,0,3,3,5⟩, ⟨0,1,1,4,5⟩, ⟨1,1,1,2,6⟩] else []
        else
          if k = 5540 then [⟨0,0,3,4,4⟩] else []
  else
    if k < 5544 then
      if k < 5542 then
        if k = 5541 then [⟨0,1,2,3,5⟩] else []
      else
        if k < 5543 then
          if k = 5542 then [⟨0,1,2,4,4⟩, ⟨0,2,2,2,5⟩, ⟨1,1,1,3,5⟩] else []
        else
          if k = 5543 then [⟨0,1,3,3,4⟩, ⟨1,1,1,4,4⟩, ⟨1,1,2,2,5⟩] else []
    else
      if k < 5546 then
        if k < 5545 then
          if k = 5544 then [⟨0,2,2,3,4⟩] else []
        else
          if k = 5545 then [⟨0,2,3,3,3⟩, ⟨1,1,2,3,4⟩] else []
      else
        if k < 5547 then
          if k = 5546 then [⟨1,1,3,3,3⟩, ⟨1,2,2,2,4⟩] else []
        else
          if k = 5547 then [⟨1,2,2,3,3⟩] else []

def seventh_5548 (k : ℕ) : List Roots :=
  if k < 6044 then
    if k < 6039 then
      if k < 6035 then
        if k = 5548 then [⟨2,2,2,2,3⟩] else []
      else
        if k < 6036 then
          if k = 6035 then [⟨0,0,0,5,7⟩] else []
        else
          if k = 6036 then [⟨0,0,0,6,6⟩] else []
    else
      if k < 6042 then
        if k < 6041 then
          if k = 6039 then [⟨0,0,1,4,7⟩] else []
        else
          if k = 6041 then [⟨0,0,1,5,6⟩, ⟨0,0,2,3,7⟩] else []
      else
        if k < 6043 then
          if k = 6042 then [⟨0,1,1,3,7⟩] else []
        else
          if k = 6043 then [⟨0,1,2,2,7⟩] else []
  else
    if k < 6048 then
      if k < 6046 then
        if k < 6045 then
          if k = 6044 then [⟨0,0,2,4,6⟩, ⟨1,1,1,2,7⟩] else []
        else
          if k = 6045 then [⟨0,0,2,5,5⟩, ⟨0,0,3,3,6⟩, ⟨0,1,1,4,6⟩] else []
      else
        if k < 6047 then
          if k = 6046 then [⟨0,1,1,5,5⟩] else []
        else
          if k = 6047 then [⟨0,0,3,4,5⟩, ⟨0,1,2,3,6⟩] else []
    else
      if k < 6050 then
        if k < 6049 then
          if k = 6048 then [⟨0,0,4,4,4⟩, ⟨0,2,2,2,6⟩, ⟨1,1,1,3,6⟩] else []
        else
          if k = 6049 then [⟨0,1,2,4,5⟩, ⟨1,1,2,2,6⟩] else []
      else
        if k < 6051 then
          if k = 6050 then [⟨0,1,3,3,5⟩, ⟨1,1,1,4,5⟩] else []
        else
          if k = 6051 then [⟨0,1,3,4,4⟩, ⟨0,2,2,3,5⟩] else []

def seventh_6052 (k : ℕ) : List Roots :=
  if k < 6547 then
    if k < 6055 then
      if k < 6053 then
        if k = 6052 then [⟨0,2,2,4,4⟩, ⟨1,1,2,3,5⟩] else []
      else
        if k < 6054 then
          if k = 6053 then [⟨0,2,3,3,4⟩, ⟨1,1,2,4,4⟩, ⟨1,2,2,2,5⟩] else []
        else
          if k = 6054 then [⟨0,3,3,3,3⟩, ⟨1,1,3,3,4⟩] else []
    else
      if k < 6057 then
        if k < 6056 then
          if k = 6055 then [⟨1,2,2,3,4⟩] else []
        else
          if k = 6056 then [⟨1,2,3,3,3⟩, ⟨2,2,2,2,4⟩] else []
      else
        if k < 6542 then
          if k = 6057 then [⟨2,2,2,3,3⟩] else []
        else
          if k = 6542 then [⟨0,0,0,6,7⟩] else []
  else
    if k < 6551 then
      if k < 6548 then
        if k = 6547 then [⟨0,0,1,5,7⟩] else []
      else
        if k < 6550 then
          if k = 6548 then [⟨0,0,1,6,6⟩] else []
        else
          if k = 6550 then [⟨0,0,2,4,7⟩] else []
    else
      if k < 6553 then
        if k < 6552 then
          if k = 6551 then [⟨0,0,3,3,7⟩, ⟨0,1,1,4,7⟩] else []
        else
          if k = 6552 then [⟨0,0,2,5,6⟩] else []
      else
        if k < 6554 then
          if k = 6553 then [⟨0,1,1,5,6⟩, ⟨0,1,2,3,7⟩] else []
        else
          if k = 6554 then [⟨0,0,3,4,6⟩, ⟨0,2,2,2,7⟩, ⟨1,1,1,3,7⟩] else []

def seventh_6555 (k : ℕ) : List Roots :=
  if k < 6562 then
    if k < 6558 then
      if k < 6556 then
        if k = 6555 then [⟨0,0,3,5,5⟩, ⟨1,1,2,2,7⟩] else []
      else
        if k < 6557 then
          if k = 6556 then [⟨0,0,4,4,5⟩, ⟨0,1,2,4,6⟩] else []
        else
          if k = 6557 then [⟨0,1,2,5,5⟩, ⟨0,1,3,3,6⟩, ⟨1,1,1,4,6⟩] else []
    else
      if k < 6560 then
        if k < 6559 then
          if k = 6558 then [⟨0,2,2,3,6⟩, ⟨1,1,1,5,5⟩] else []
        else
          if k = 6559 then [⟨0,1,3,4,5⟩, ⟨1,1,2,3,6⟩] else []
      else
        if k < 6561 then
          if k = 6560 then [⟨0,1,4,4,4⟩, ⟨0,2,2,4,5⟩, ⟨1,2,2,2,6⟩] else []
        else
          if k = 6561 then [⟨0,2,3,3,5⟩, ⟨1,1,2,4,5⟩] else []
  else
    if k < 6566 then
      if k < 6564 then
        if k < 6563 then
          if k = 6562 then [⟨0,2,3,4,4⟩, ⟨1,1,3,3,5⟩] else []
        else
          if k = 6563 then [⟨0,3,3,3,4⟩, ⟨1,1,3,4,4⟩, ⟨1,2,2,3,5⟩] else []
      else
        if k < 6565 then
          if k = 6564 then [⟨1,2,2,4,4⟩, ⟨2,2,2,2,5⟩] else []
        else
          if k = 6565 then [⟨1,2,3,3,4⟩] else []
    else
      if k < 7049 then
        if k < 6567 then
          if k = 6566 then [⟨1,3,3,3,3⟩, ⟨2,2,2,3,4⟩] else []
        else
          if k = 6567 then [⟨2,2,3,3,3⟩] else []
      else
        if k < 7055 then
          if k = 7049 then [⟨0,0,0,7,7⟩] else []
        else
          if k = 7055 then [⟨0,0,1,6,7⟩] else []

def seventh_7059 (k : ℕ) : List Roots :=
  if k < 7067 then
    if k < 7063 then
      if k < 7060 then
        if k = 7059 then [⟨0,0,2,5,7⟩] else []
      else
        if k < 7061 then
          if k = 7060 then [⟨0,0,2,6,6⟩, ⟨0,1,1,5,7⟩] else []
        else
          if k = 7061 then [⟨0,0,3,4,7⟩, ⟨0,1,1,6,6⟩] else []
    else
      if k < 7065 then
        if k < 7064 then
          if k = 7063 then [⟨0,0,3,5,6⟩, ⟨0,1,2,4,7⟩] else []
        else
          if k = 7064 then [⟨0,0,4,4,6⟩, ⟨0,1,3,3,7⟩, ⟨1,1,1,4,7⟩] else []
      else
        if k < 7066 then
          if k = 7065 then [⟨0,0,4,5,5⟩, ⟨0,1,2,5,6⟩, ⟨0,2,2,3,7⟩] else []
        else
          if k = 7066 then [⟨1,1,1,5,6⟩, ⟨1,1,2,3,7⟩] else []
  else
    if k < 7070 then
      if k < 7068 then
        if k = 7067 then [⟨0,1,3,4,6⟩, ⟨1,2,2,2,7⟩] else []
      else
        if k < 7069 then
          if k = 7068 then [⟨0,1,3,5,5⟩, ⟨0,2,2,4,6⟩] else []
        else
          if k = 7069 then [⟨0,1,4,4,5⟩, ⟨0,2,2,5,5⟩, ⟨0,2,3,3,6⟩, ⟨1,1,2,4,6⟩] else []
    else
      if k < 7072 then
        if k < 7071 then
          if k = 7070 then [⟨1,1,2,5,5⟩, ⟨1,1,3,3,6⟩] else []
        else
          if k = 7071 then [⟨0,2,3,4,5⟩, ⟨1,2,2,3,6⟩] else []
      else
        if k < 7073 then
          if k = 7072 then [⟨0,2,4,4,4⟩, ⟨0,3,3,3,5⟩, ⟨1,1,3,4,5⟩, ⟨2,2,2,2,6⟩] else []
        else
          if k = 7073 then [⟨0,3,3,4,4⟩, ⟨1,1,4,4,4⟩, ⟨1,2,2,4,5⟩] else []

def seventh_7074 (k : ℕ) : List Roots :=
  if k < 7569 then
    if k < 7077 then
      if k < 7075 then
        if k = 7074 then [⟨1,2,3,3,5⟩] else []
      else
        if k < 7076 then
          if k = 7075 then [⟨1,2,3,4,4⟩, ⟨2,2,2,3,5⟩] else []
        else
          if k = 7076 then [⟨1,3,3,3,4⟩, ⟨2,2,2,4,4⟩] else []
    else
      if k < 7563 then
        if k < 7078 then
          if k = 7077 then [⟨2,2,3,3,4⟩] else []
        else
          if k = 7078 then [⟨2,3,3,3,3⟩] else []
      else
        if k < 7568 then
          if k = 7563 then [⟨0,0,1,7,7⟩] else []
        else
          if k = 7568 then [⟨0,0,2,6,7⟩] else []
  else
    if k < 7574 then
      if k < 7572 then
        if k < 7571 then
          if k = 7569 then [⟨0,1,1,6,7⟩] else []
        else
          if k = 7571 then [⟨0,0,3,5,7⟩] else []
      else
        if k < 7573 then
          if k = 7572 then [⟨0,0,3,6,6⟩, ⟨0,0,4,4,7⟩] else []
        else
          if k = 7573 then [⟨0,1,2,5,7⟩] else []
    else
      if k < 7576 then
        if k < 7575 then
          if k = 7574 then [⟨0,0,4,5,6⟩, ⟨0,1,2,6,6⟩, ⟨1,1,1,5,7⟩] else []
        else
          if k = 7575 then [⟨0,0,5,5,5⟩, ⟨0,1,3,4,7⟩, ⟨1,1,1,6,6⟩] else []
      else
        if k < 7577 then
          if k = 7576 then [⟨0,2,2,4,7⟩] else []
        else
          if k = 7577 then [⟨0,1,3,5,6⟩, ⟨0,2,3,3,7⟩, ⟨1,1,2,4,7⟩] else []

def seventh_7578 (k : ℕ) : List Roots :=
  if k < 7585 then
    if k < 7581 then
      if k < 7579 then
        if k = 7578 then [⟨0,1,4,4,6⟩, ⟨0,2,2,5,6⟩, ⟨1,1,3,3,7⟩] else []
      else
        if k < 7580 then
          if k = 7579 then [⟨0,1,4,5,5⟩, ⟨1,1,2,5,6⟩, ⟨1,2,2,3,7⟩] else []
        else
          if k = 7580 then [⟨0,2,3,4,6⟩, ⟨2,2,2,2,7⟩] else []
    else
      if k < 7583 then
        if k < 7582 then
          if k = 7581 then [⟨0,2,3,5,5⟩, ⟨0,3,3,3,6⟩, ⟨1,1,3,4,6⟩] else []
        else
          if k = 7582 then [⟨0,2,4,4,5⟩, ⟨1,1,3,5,5⟩, ⟨1,2,2,4,6⟩] else []
      else
        if k < 7584 then
          if k = 7583 then [⟨0,3,3,4,5⟩, ⟨1,1,4,4,5⟩, ⟨1,2,2,5,5⟩, ⟨1,2,3,3,6⟩] else []
        else
          if k = 7584 then [⟨0,3,4,4,4⟩, ⟨2,2,2,3,6⟩] else []
  else
    if k < 7588 then
      if k < 7586 then
        if k = 7585 then [⟨1,2,3,4,5⟩] else []
      else
        if k < 7587 then
          if k = 7586 then [⟨1,2,4,4,4⟩, ⟨1,3,3,3,5⟩, ⟨2,2,2,4,5⟩] else []
        else
          if k = 7587 then [⟨1,3,3,4,4⟩, ⟨2,2,3,3,5⟩] else []
    else
      if k < 8077 then
        if k < 7589 then
          if k = 7588 then [⟨2,2,3,4,4⟩] else []
        else
          if k = 7589 then [⟨2,3,3,3,4⟩] else []
      else
        if k < 8078 then
          if k = 8077 then [⟨0,0,2,7,7⟩] else []
        else
          if k = 8078 then [⟨0,1,1,7,7⟩] else []

def seventh_8081 (k : ℕ) : List Roots :=
  if k < 8089 then
    if k < 8085 then
      if k < 8083 then
        if k = 8081 then [⟨0,0,3,6,7⟩] else []
      else
        if k < 8084 then
          if k = 8083 then [⟨0,0,4,5,7⟩, ⟨0,1,2,6,7⟩] else []
        else
          if k = 8084 then [⟨0,0,4,6,6⟩, ⟨1,1,1,6,7⟩] else []
    else
      if k < 8087 then
        if k < 8086 then
          if k = 8085 then [⟨0,0,5,5,6⟩] else []
        else
          if k = 8086 then [⟨0,1,3,5,7⟩] else []
      else
        if k < 8088 then
          if k = 8087 then [⟨0,1,3,6,6⟩, ⟨0,1,4,4,7⟩, ⟨0,2,2,5,7⟩] else []
        else
          if k = 8088 then [⟨0,2,2,6,6⟩, ⟨1,1,2,5,7⟩] else []
  else
    if k < 8093 then
      if k < 8091 then
        if k < 8090 then
          if k = 8089 then [⟨0,1,4,5,6⟩, ⟨0,2,3,4,7⟩, ⟨1,1,2,6,6⟩] else []
        else
          if k = 8090 then [⟨0,1,5,5,5⟩, ⟨0,3,3,3,7⟩, ⟨1,1,3,4,7⟩] else []
      else
        if k < 8092 then
          if k = 8091 then [⟨0,2,3,5,6⟩, ⟨1,2,2,4,7⟩] else []
        else
          if k = 8092 then [⟨0,2,4,4,6⟩, ⟨1,1,3,5,6⟩, ⟨1,2,3,3,7⟩] else []
    else
      if k < 8095 then
        if k < 8094 then
          if k = 8093 then [⟨0,2,4,5,5⟩, ⟨0,3,3,4,6⟩, ⟨1,1,4,4,6⟩, ⟨1,2,2,5,6⟩, ⟨2,2,2,3,7⟩] else []
        else
          if k = 8094 then [⟨0,3,3,5,5⟩, ⟨1,1,4,5,5⟩] else []
      else
        if k < 8096 then
          if k = 8095 then [⟨0,3,4,4,5⟩, ⟨1,2,3,4,6⟩] else []
        else
          if k = 8096 then [⟨0,4,4,4,4⟩, ⟨1,2,3,5,5⟩, ⟨1,3,3,3,6⟩, ⟨2,2,2,4,6⟩] else []

def seventh_8097 (k : ℕ) : List Roots :=
  if k < 8593 then
    if k < 8100 then
      if k < 8098 then
        if k = 8097 then [⟨1,2,4,4,5⟩, ⟨2,2,2,5,5⟩, ⟨2,2,3,3,6⟩] else []
      else
        if k < 8099 then
          if k = 8098 then [⟨1,3,3,4,5⟩] else []
        else
          if k = 8099 then [⟨1,3,4,4,4⟩, ⟨2,2,3,4,5⟩] else []
    else
      if k < 8102 then
        if k < 8101 then
          if k = 8100 then [⟨2,2,4,4,4⟩, ⟨2,3,3,3,5⟩] else []
        else
          if k = 8101 then [⟨2,3,3,4,4⟩] else []
      else
        if k < 8591 then
          if k = 8102 then [⟨3,3,3,3,4⟩] else []
        else
          if k = 8591 then [⟨0,0,3,7,7⟩] else []
  else
    if k < 8597 then
      if k < 8595 then
        if k < 8594 then
          if k = 8593 then [⟨0,1,2,7,7⟩] else []
        else
          if k = 8594 then [⟨0,0,4,6,7⟩, ⟨1,1,1,7,7⟩] else []
      else
        if k < 8596 then
          if k = 8595 then [⟨0,0,5,5,7⟩] else []
        else
          if k = 8596 then [⟨0,0,5,6,6⟩] else []
    else
      if k < 8599 then
        if k < 8598 then
          if k = 8597 then [⟨0,1,3,6,7⟩] else []
        else
          if k = 8598 then [⟨0,2,2,6,7⟩] else []
      else
        if k < 8600 then
          if k = 8599 then [⟨0,1,4,5,7⟩, ⟨1,1,2,6,7⟩] else []
        else
          if k = 8600 then [⟨0,1,4,6,6⟩] else []

def seventh_8601 (k : ℕ) : List Roots :=
  if k < 8608 then
    if k < 8604 then
      if k < 8602 then
        if k = 8601 then [⟨0,1,5,5,6⟩, ⟨0,2,3,5,7⟩] else []
      else
        if k < 8603 then
          if k = 8602 then [⟨0,2,3,6,6⟩, ⟨0,2,4,4,7⟩, ⟨1,1,3,5,7⟩] else []
        else
          if k = 8603 then [⟨0,3,3,4,7⟩, ⟨1,1,3,6,6⟩, ⟨1,1,4,4,7⟩, ⟨1,2,2,5,7⟩] else []
    else
      if k < 8606 then
        if k < 8605 then
          if k = 8604 then [⟨0,2,4,5,6⟩, ⟨1,2,2,6,6⟩] else []
        else
          if k = 8605 then [⟨0,2,5,5,5⟩, ⟨0,3,3,5,6⟩, ⟨1,1,4,5,6⟩, ⟨1,2,3,4,7⟩] else []
      else
        if k < 8607 then
          if k = 8606 then [⟨0,3,4,4,6⟩, ⟨1,1,5,5,5⟩, ⟨1,3,3,3,7⟩, ⟨2,2,2,4,7⟩] else []
        else
          if k = 8607 then [⟨0,3,4,5,5⟩, ⟨1,2,3,5,6⟩, ⟨2,2,3,3,7⟩] else []
  else
    if k < 8612 then
      if k < 8610 then
        if k < 8609 then
          if k = 8608 then [⟨0,4,4,4,5⟩, ⟨1,2,4,4,6⟩, ⟨2,2,2,5,6⟩] else []
        else
          if k = 8609 then [⟨1,2,4,5,5⟩, ⟨1,3,3,4,6⟩] else []
      else
        if k < 8611 then
          if k = 8610 then [⟨1,3,3,5,5⟩, ⟨2,2,3,4,6⟩] else []
        else
          if k = 8611 then [⟨1,3,4,4,5⟩, ⟨2,2,3,5,5⟩, ⟨2,3,3,3,6⟩] else []
    else
      if k < 8614 then
        if k < 8613 then
          if k = 8612 then [⟨1,4,4,4,4⟩, ⟨2,2,4,4,5⟩] else []
        else
          if k = 8613 then [⟨2,3,3,4,5⟩] else []
      else
        if k < 8615 then
          if k = 8614 then [⟨2,3,4,4,4⟩, ⟨3,3,3,3,5⟩] else []
        else
          if k = 8615 then [⟨3,3,3,4,4⟩] else []

def seventh_9105 (k : ℕ) : List Roots :=
  if k < 9113 then
    if k < 9109 then
      if k < 9107 then
        if k = 9105 then [⟨0,0,4,7,7⟩] else []
      else
        if k < 9108 then
          if k = 9107 then [⟨0,0,5,6,7⟩] else []
        else
          if k = 9108 then [⟨0,0,6,6,6⟩, ⟨0,1,3,7,7⟩] else []
    else
      if k < 9111 then
        if k < 9110 then
          if k = 9109 then [⟨0,2,2,7,7⟩] else []
        else
          if k = 9110 then [⟨1,1,2,7,7⟩] else []
      else
        if k < 9112 then
          if k = 9111 then [⟨0,1,4,6,7⟩] else []
        else
          if k = 9112 then [⟨0,1,5,5,7⟩] else []
  else
    if k < 9116 then
      if k < 9114 then
        if k = 9113 then [⟨0,1,5,6,6⟩, ⟨0,2,3,6,7⟩] else []
      else
        if k < 9115 then
          if k = 9114 then [⟨1,1,3,6,7⟩] else []
        else
          if k = 9115 then [⟨0,2,4,5,7⟩, ⟨1,2,2,6,7⟩] else []
    else
      if k < 9118 then
        if k < 9117 then
          if k = 9116 then [⟨0,2,4,6,6⟩, ⟨0,3,3,5,7⟩, ⟨1,1,4,5,7⟩] else []
        else
          if k = 9117 then [⟨0,2,5,5,6⟩, ⟨0,3,3,6,6⟩, ⟨0,3,4,4,7⟩, ⟨1,1,4,6,6⟩] else []
      else
        if k < 9119 then
          if k = 9118 then [⟨1,1,5,5,6⟩, ⟨1,2,3,5,7⟩] else []
        else
          if k = 9119 then [⟨0,3,4,5,6⟩, ⟨1,2,3,6,6⟩, ⟨1,2,4,4,7⟩, ⟨2,2,2,5,7⟩] else []

def seventh_9120 (k : ℕ) : List Roots :=
  if k < 9127 then
    if k < 9123 then
      if k < 9121 then
        if k = 9120 then [⟨0,3,5,5,5⟩, ⟨0,4,4,4,6⟩, ⟨1,3,3,4,7⟩, ⟨2,2,2,6,6⟩] else []
      else
        if k < 9122 then
          if k = 9121 then [⟨0,4,4,5,5⟩, ⟨1,2,4,5,6⟩, ⟨2,2,3,4,7⟩] else []
        else
          if k = 9122 then [⟨1,2,5,5,5⟩, ⟨1,3,3,5,6⟩, ⟨2,3,3,3,7⟩] else []
    else
      if k < 9125 then
        if k < 9124 then
          if k = 9123 then [⟨1,3,4,4,6⟩, ⟨2,2,3,5,6⟩] else []
        else
          if k = 9124 then [⟨1,3,4,5,5⟩, ⟨2,2,4,4,6⟩] else []
      else
        if k < 9126 then
          if k = 9125 then [⟨1,4,4,4,5⟩, ⟨2,2,4,5,5⟩, ⟨2,3,3,4,6⟩] else []
        else
          if k = 9126 then [⟨2,3,3,5,5⟩, ⟨3,3,3,3,6⟩] else []
  else
    if k < 9620 then
      if k < 9129 then
        if k < 9128 then
          if k = 9127 then [⟨2,3,4,4,5⟩] else []
        else
          if k = 9128 then [⟨2,4,4,4,4⟩, ⟨3,3,3,4,5⟩] else []
      else
        if k < 9619 then
          if k = 9129 then [⟨3,3,4,4,4⟩] else []
        else
          if k = 9619 then [⟨0,0,5,7,7⟩] else []
    else
      if k < 9625 then
        if k < 9623 then
          if k = 9620 then [⟨0,0,6,6,7⟩] else []
        else
          if k = 9623 then [⟨0,1,4,7,7⟩] else []
      else
        if k < 9626 then
          if k = 9625 then [⟨0,1,5,6,7⟩, ⟨0,2,3,7,7⟩] else []
        else
          if k = 9626 then [⟨0,1,6,6,6⟩, ⟨1,1,3,7,7⟩] else []

def seventh_9627 (k : ℕ) : List Roots :=
  if k < 9634 then
    if k < 9630 then
      if k < 9628 then
        if k = 9627 then [⟨1,2,2,7,7⟩] else []
      else
        if k < 9629 then
          if k = 9628 then [⟨0,2,4,6,7⟩] else []
        else
          if k = 9629 then [⟨0,2,5,5,7⟩, ⟨0,3,3,6,7⟩, ⟨1,1,4,6,7⟩] else []
    else
      if k < 9632 then
        if k < 9631 then
          if k = 9630 then [⟨0,2,5,6,6⟩, ⟨1,1,5,5,7⟩] else []
        else
          if k = 9631 then [⟨0,3,4,5,7⟩, ⟨1,1,5,6,6⟩, ⟨1,2,3,6,7⟩] else []
      else
        if k < 9633 then
          if k = 9632 then [⟨0,3,4,6,6⟩, ⟨0,4,4,4,7⟩, ⟨2,2,2,6,7⟩] else []
        else
          if k = 9633 then [⟨0,3,5,5,6⟩, ⟨1,2,4,5,7⟩] else []
  else
    if k < 9637 then
      if k < 9635 then
        if k = 9634 then [⟨0,4,4,5,6⟩, ⟨1,2,4,6,6⟩, ⟨1,3,3,5,7⟩] else []
      else
        if k < 9636 then
          if k = 9635 then [⟨0,4,5,5,5⟩, ⟨1,2,5,5,6⟩, ⟨1,3,3,6,6⟩, ⟨1,3,4,4,7⟩, ⟨2,2,3,5,7⟩] else []
        else
          if k = 9636 then [⟨2,2,3,6,6⟩, ⟨2,2,4,4,7⟩] else []
    else
      if k < 9639 then
        if k < 9638 then
          if k = 9637 then [⟨1,3,4,5,6⟩, ⟨2,3,3,4,7⟩] else []
        else
          if k = 9638 then [⟨1,3,5,5,5⟩, ⟨1,4,4,4,6⟩, ⟨2,2,4,5,6⟩, ⟨3,3,3,3,7⟩] else []
      else
        if k < 9640 then
          if k = 9639 then [⟨1,4,4,5,5⟩, ⟨2,2,5,5,5⟩, ⟨2,3,3,5,6⟩] else []
        else
          if k = 9640 then [⟨2,3,4,4,6⟩] else []

def seventh_9641 (k : ℕ) : List Roots :=
  if k < 10141 then
    if k < 9644 then
      if k < 9642 then
        if k = 9641 then [⟨2,3,4,5,5⟩, ⟨3,3,3,4,6⟩] else []
      else
        if k < 9643 then
          if k = 9642 then [⟨2,4,4,4,5⟩, ⟨3,3,3,5,5⟩] else []
        else
          if k = 9643 then [⟨3,3,4,4,5⟩] else []
    else
      if k < 10138 then
        if k < 10133 then
          if k = 9644 then [⟨3,4,4,4,4⟩] else []
        else
          if k = 10133 then [⟨0,0,6,7,7⟩] else []
      else
        if k < 10139 then
          if k = 10138 then [⟨0,1,5,7,7⟩] else []
        else
          if k = 10139 then [⟨0,1,6,6,7⟩] else []
  else
    if k < 10145 then
      if k < 10143 then
        if k < 10142 then
          if k = 10141 then [⟨0,2,4,7,7⟩] else []
        else
          if k = 10142 then [⟨0,3,3,7,7⟩, ⟨1,1,4,7,7⟩] else []
      else
        if k < 10144 then
          if k = 10143 then [⟨0,2,5,6,7⟩] else []
        else
          if k = 10144 then [⟨0,2,6,6,6⟩, ⟨1,1,5,6,7⟩, ⟨1,2,3,7,7⟩] else []
    else
      if k < 10147 then
        if k < 10146 then
          if k = 10145 then [⟨0,3,4,6,7⟩, ⟨1,1,6,6,6⟩, ⟨2,2,2,7,7⟩] else []
        else
          if k = 10146 then [⟨0,3,5,5,7⟩] else []
      else
        if k < 10148 then
          if k = 10147 then [⟨0,3,5,6,6⟩, ⟨0,4,4,5,7⟩, ⟨1,2,4,6,7⟩] else []
        else
          if k = 10148 then [⟨0,4,4,6,6⟩, ⟨1,2,5,5,7⟩, ⟨1,3,3,6,7⟩] else []

def seventh_10149 (k : ℕ) : List Roots :=
  if k < 10156 then
    if k < 10152 then
      if k < 10150 then
        if k = 10149 then [⟨0,4,5,5,6⟩, ⟨1,2,5,6,6⟩, ⟨2,2,3,6,7⟩] else []
      else
        if k < 10151 then
          if k = 10150 then [⟨0,5,5,5,5⟩, ⟨1,3,4,5,7⟩] else []
        else
          if k = 10151 then [⟨1,3,4,6,6⟩, ⟨1,4,4,4,7⟩, ⟨2,2,4,5,7⟩] else []
    else
      if k < 10154 then
        if k < 10153 then
          if k = 10152 then [⟨1,3,5,5,6⟩, ⟨2,2,4,6,6⟩, ⟨2,3,3,5,7⟩] else []
        else
          if k = 10153 then [⟨1,4,4,5,6⟩, ⟨2,2,5,5,6⟩, ⟨2,3,3,6,6⟩, ⟨2,3,4,4,7⟩] else []
      else
        if k < 10155 then
          if k = 10154 then [⟨1,4,5,5,5⟩, ⟨3,3,3,4,7⟩] else []
        else
          if k = 10155 then [⟨2,3,4,5,6⟩] else []
  else
    if k < 10159 then
      if k < 10157 then
        if k = 10156 then [⟨2,3,5,5,5⟩, ⟨2,4,4,4,6⟩, ⟨3,3,3,5,6⟩] else []
      else
        if k < 10158 then
          if k = 10157 then [⟨2,4,4,5,5⟩, ⟨3,3,4,4,6⟩] else []
        else
          if k = 10158 then [⟨3,3,4,5,5⟩] else []
    else
      if k < 10653 then
        if k < 10647 then
          if k = 10159 then [⟨3,4,4,4,5⟩] else []
        else
          if k = 10647 then [⟨0,0,7,7,7⟩] else []
      else
        if k < 10657 then
          if k = 10653 then [⟨0,1,6,7,7⟩] else []
        else
          if k = 10657 then [⟨0,2,5,7,7⟩] else []

def seventh_10658 (k : ℕ) : List Roots :=
  if k < 10666 then
    if k < 10662 then
      if k < 10659 then
        if k = 10658 then [⟨0,2,6,6,7⟩, ⟨1,1,5,7,7⟩] else []
      else
        if k < 10661 then
          if k = 10659 then [⟨0,3,4,7,7⟩, ⟨1,1,6,6,7⟩] else []
        else
          if k = 10661 then [⟨0,3,5,6,7⟩, ⟨1,2,4,7,7⟩] else []
    else
      if k < 10664 then
        if k < 10663 then
          if k = 10662 then [⟨0,3,6,6,6⟩, ⟨0,4,4,6,7⟩, ⟨1,3,3,7,7⟩] else []
        else
          if k = 10663 then [⟨0,4,5,5,7⟩, ⟨1,2,5,6,7⟩, ⟨2,2,3,7,7⟩] else []
      else
        if k < 10665 then
          if k = 10664 then [⟨0,4,5,6,6⟩, ⟨1,2,6,6,6⟩] else []
        else
          if k = 10665 then [⟨0,5,5,5,6⟩, ⟨1,3,4,6,7⟩] else []
  else
    if k < 10670 then
      if k < 10668 then
        if k < 10667 then
          if k = 10666 then [⟨1,3,5,5,7⟩, ⟨2,2,4,6,7⟩] else []
        else
          if k = 10667 then [⟨1,3,5,6,6⟩, ⟨1,4,4,5,7⟩, ⟨2,2,5,5,7⟩, ⟨2,3,3,6,7⟩] else []
      else
        if k < 10669 then
          if k = 10668 then [⟨1,4,4,6,6⟩, ⟨2,2,5,6,6⟩] else []
        else
          if k = 10669 then [⟨1,4,5,5,6⟩, ⟨2,3,4,5,7⟩] else []
    else
      if k < 10672 then
        if k < 10671 then
          if k = 10670 then [⟨1,5,5,5,5⟩, ⟨2,3,4,6,6⟩, ⟨2,4,4,4,7⟩, ⟨3,3,3,5,7⟩] else []
        else
          if k = 10671 then [⟨2,3,5,5,6⟩, ⟨3,3,3,6,6⟩, ⟨3,3,4,4,7⟩] else []
      else
        if k < 10673 then
          if k = 10672 then [⟨2,4,4,5,6⟩] else []
        else
          if k = 10673 then [⟨2,4,5,5,5⟩, ⟨3,3,4,5,6⟩] else []

def seventh_10674 (k : ℕ) : List Roots :=
  if k < 11177 then
    if k < 11168 then
      if k < 10675 then
        if k = 10674 then [⟨3,3,5,5,5⟩, ⟨3,4,4,4,6⟩] else []
      else
        if k < 10676 then
          if k = 10675 then [⟨3,4,4,5,5⟩] else []
        else
          if k = 10676 then [⟨4,4,4,4,5⟩] else []
    else
      if k < 11174 then
        if k < 11173 then
          if k = 11168 then [⟨0,1,7,7,7⟩] else []
        else
          if k = 11173 then [⟨0,2,6,7,7⟩] else []
      else
        if k < 11176 then
          if k = 11174 then [⟨1,1,6,7,7⟩] else []
        else
          if k = 11176 then [⟨0,3,5,7,7⟩] else []
  else
    if k < 11180 then
      if k < 11178 then
        if k = 11177 then [⟨0,3,6,6,7⟩, ⟨0,4,4,7,7⟩] else []
      else
        if k < 11179 then
          if k = 11178 then [⟨1,2,5,7,7⟩] else []
        else
          if k = 11179 then [⟨0,4,5,6,7⟩, ⟨1,2,6,6,7⟩] else []
    else
      if k < 11182 then
        if k < 11181 then
          if k = 11180 then [⟨0,4,6,6,6⟩, ⟨0,5,5,5,7⟩, ⟨1,3,4,7,7⟩] else []
        else
          if k = 11181 then [⟨0,5,5,6,6⟩, ⟨2,2,4,7,7⟩] else []
      else
        if k < 11183 then
          if k = 11182 then [⟨1,3,5,6,7⟩, ⟨2,3,3,7,7⟩] else []
        else
          if k = 11183 then [⟨1,3,6,6,6⟩, ⟨1,4,4,6,7⟩, ⟨2,2,5,6,7⟩] else []

def seventh_11184 (k : ℕ) : List Roots :=
  if k < 11191 then
    if k < 11187 then
      if k < 11185 then
        if k = 11184 then [⟨1,4,5,5,7⟩, ⟨2,2,6,6,6⟩] else []
      else
        if k < 11186 then
          if k = 11185 then [⟨1,4,5,6,6⟩, ⟨2,3,4,6,7⟩] else []
        else
          if k = 11186 then [⟨1,5,5,5,6⟩, ⟨2,3,5,5,7⟩, ⟨3,3,3,6,7⟩] else []
    else
      if k < 11189 then
        if k < 11188 then
          if k = 11187 then [⟨2,3,5,6,6⟩, ⟨2,4,4,5,7⟩] else []
        else
          if k = 11188 then [⟨2,4,4,6,6⟩, ⟨3,3,4,5,7⟩] else []
      else
        if k < 11190 then
          if k = 11189 then [⟨2,4,5,5,6⟩, ⟨3,3,4,6,6⟩, ⟨3,4,4,4,7⟩] else []
        else
          if k = 11190 then [⟨2,5,5,5,5⟩, ⟨3,3,5,5,6⟩] else []
  else
    if k < 11690 then
      if k < 11193 then
        if k < 11192 then
          if k = 11191 then [⟨3,4,4,5,6⟩] else []
        else
          if k = 11192 then [⟨3,4,5,5,5⟩, ⟨4,4,4,4,6⟩] else []
      else
        if k < 11689 then
          if k = 11193 then [⟨4,4,4,5,5⟩] else []
        else
          if k = 11689 then [⟨0,2,7,7,7⟩] else []
    else
      if k < 11695 then
        if k < 11693 then
          if k = 11690 then [⟨1,1,7,7,7⟩] else []
        else
          if k = 11693 then [⟨0,3,6,7,7⟩] else []
      else
        if k < 11696 then
          if k = 11695 then [⟨0,4,5,7,7⟩, ⟨1,2,6,7,7⟩] else []
        else
          if k = 11696 then [⟨0,4,6,6,7⟩] else []

def seventh_11697 (k : ℕ) : List Roots :=
  if k < 11704 then
    if k < 11700 then
      if k < 11698 then
        if k = 11697 then [⟨0,5,5,6,7⟩] else []
      else
        if k < 11699 then
          if k = 11698 then [⟨0,5,6,6,6⟩, ⟨1,3,5,7,7⟩] else []
        else
          if k = 11699 then [⟨1,3,6,6,7⟩, ⟨1,4,4,7,7⟩, ⟨2,2,5,7,7⟩] else []
    else
      if k < 11702 then
        if k < 11701 then
          if k = 11700 then [⟨2,2,6,6,7⟩] else []
        else
          if k = 11701 then [⟨1,4,5,6,7⟩, ⟨2,3,4,7,7⟩] else []
      else
        if k < 11703 then
          if k = 11702 then [⟨1,4,6,6,6⟩, ⟨1,5,5,5,7⟩, ⟨3,3,3,7,7⟩] else []
        else
          if k = 11703 then [⟨1,5,5,6,6⟩, ⟨2,3,5,6,7⟩] else []
  else
    if k < 11707 then
      if k < 11705 then
        if k = 11704 then [⟨2,3,6,6,6⟩, ⟨2,4,4,6,7⟩] else []
      else
        if k < 11706 then
          if k = 11705 then [⟨2,4,5,5,7⟩, ⟨3,3,4,6,7⟩] else []
        else
          if k = 11706 then [⟨2,4,5,6,6⟩, ⟨3,3,5,5,7⟩] else []
    else
      if k < 11709 then
        if k < 11708 then
          if k = 11707 then [⟨2,5,5,5,6⟩, ⟨3,3,5,6,6⟩, ⟨3,4,4,5,7⟩] else []
        else
          if k = 11708 then [⟨3,4,4,6,6⟩, ⟨4,4,4,4,7⟩] else []
      else
        if k < 11710 then
          if k = 11709 then [⟨3,4,5,5,6⟩] else []
        else
          if k = 11710 then [⟨3,5,5,5,5⟩, ⟨4,4,4,5,6⟩] else []

def seventh_11711 (k : ℕ) : List Roots :=
  if k < 12217 then
    if k < 12213 then
      if k < 12210 then
        if k = 11711 then [⟨4,4,5,5,5⟩] else []
      else
        if k < 12212 then
          if k = 12210 then [⟨0,3,7,7,7⟩] else []
        else
          if k = 12212 then [⟨1,2,7,7,7⟩] else []
    else
      if k < 12215 then
        if k < 12214 then
          if k = 12213 then [⟨0,4,6,7,7⟩] else []
        else
          if k = 12214 then [⟨0,5,5,7,7⟩] else []
      else
        if k < 12216 then
          if k = 12215 then [⟨0,5,6,6,7⟩] else []
        else
          if k = 12216 then [⟨0,6,6,6,6⟩, ⟨1,3,6,7,7⟩] else []
  else
    if k < 12221 then
      if k < 12219 then
        if k < 12218 then
          if k = 12217 then [⟨2,2,6,7,7⟩] else []
        else
          if k = 12218 then [⟨1,4,5,7,7⟩] else []
      else
        if k < 12220 then
          if k = 12219 then [⟨1,4,6,6,7⟩] else []
        else
          if k = 12220 then [⟨1,5,5,6,7⟩, ⟨2,3,5,7,7⟩] else []
    else
      if k < 12223 then
        if k < 12222 then
          if k = 12221 then [⟨1,5,6,6,6⟩, ⟨2,3,6,6,7⟩, ⟨2,4,4,7,7⟩] else []
        else
          if k = 12222 then [⟨3,3,4,7,7⟩] else []
      else
        if k < 12224 then
          if k = 12223 then [⟨2,4,5,6,7⟩] else []
        else
          if k = 12224 then [⟨2,4,6,6,6⟩, ⟨2,5,5,5,7⟩, ⟨3,3,5,6,7⟩] else []

def seventh_12225 (k : ℕ) : List Roots :=
  if k < 12733 then
    if k < 12228 then
      if k < 12226 then
        if k = 12225 then [⟨2,5,5,6,6⟩, ⟨3,3,6,6,6⟩, ⟨3,4,4,6,7⟩] else []
      else
        if k < 12227 then
          if k = 12226 then [⟨3,4,5,5,7⟩] else []
        else
          if k = 12227 then [⟨3,4,5,6,6⟩, ⟨4,4,4,5,7⟩] else []
    else
      if k < 12230 then
        if k < 12229 then
          if k = 12228 then [⟨3,5,5,5,6⟩, ⟨4,4,4,6,6⟩] else []
        else
          if k = 12229 then [⟨4,4,5,5,6⟩] else []
      else
        if k < 12731 then
          if k = 12230 then [⟨4,5,5,5,5⟩] else []
        else
          if k = 12731 then [⟨0,4,7,7,7⟩] else []
  else
    if k < 12737 then
      if k < 12734 then
        if k = 12733 then [⟨0,5,6,7,7⟩] else []
      else
        if k < 12735 then
          if k = 12734 then [⟨0,6,6,6,7⟩, ⟨1,3,7,7,7⟩] else []
        else
          if k = 12735 then [⟨2,2,7,7,7⟩] else []
    else
      if k < 12739 then
        if k < 12738 then
          if k = 12737 then [⟨1,4,6,7,7⟩] else []
        else
          if k = 12738 then [⟨1,5,5,7,7⟩] else []
      else
        if k < 12740 then
          if k = 12739 then [⟨1,5,6,6,7⟩, ⟨2,3,6,7,7⟩] else []
        else
          if k = 12740 then [⟨1,6,6,6,6⟩] else []

def seventh_12741 (k : ℕ) : List Roots :=
  if k < 12748 then
    if k < 12744 then
      if k < 12742 then
        if k = 12741 then [⟨2,4,5,7,7⟩] else []
      else
        if k < 12743 then
          if k = 12742 then [⟨2,4,6,6,7⟩, ⟨3,3,5,7,7⟩] else []
        else
          if k = 12743 then [⟨2,5,5,6,7⟩, ⟨3,3,6,6,7⟩, ⟨3,4,4,7,7⟩] else []
    else
      if k < 12746 then
        if k < 12745 then
          if k = 12744 then [⟨2,5,6,6,6⟩] else []
        else
          if k = 12745 then [⟨3,4,5,6,7⟩] else []
      else
        if k < 12747 then
          if k = 12746 then [⟨3,4,6,6,6⟩, ⟨3,5,5,5,7⟩, ⟨4,4,4,6,7⟩] else []
        else
          if k = 12747 then [⟨3,5,5,6,6⟩, ⟨4,4,5,5,7⟩] else []
  else
    if k < 13256 then
      if k < 13252 then
        if k < 12749 then
          if k = 12748 then [⟨4,4,5,6,6⟩] else []
        else
          if k = 12749 then [⟨4,5,5,5,6⟩] else []
      else
        if k < 13253 then
          if k = 13252 then [⟨0,5,7,7,7⟩] else []
        else
          if k = 13253 then [⟨0,6,6,7,7⟩] else []
    else
      if k < 13259 then
        if k < 13258 then
          if k = 13256 then [⟨1,4,7,7,7⟩] else []
        else
          if k = 13258 then [⟨1,5,6,7,7⟩, ⟨2,3,7,7,7⟩] else []
      else
        if k < 13261 then
          if k = 13259 then [⟨1,6,6,6,7⟩] else []
        else
          if k = 13261 then [⟨2,4,6,7,7⟩] else []

def seventh_13262 (k : ℕ) : List Roots :=
  if k < 13269 then
    if k < 13265 then
      if k < 13263 then
        if k = 13262 then [⟨2,5,5,7,7⟩, ⟨3,3,6,7,7⟩] else []
      else
        if k < 13264 then
          if k = 13263 then [⟨2,5,6,6,7⟩] else []
        else
          if k = 13264 then [⟨2,6,6,6,6⟩, ⟨3,4,5,7,7⟩] else []
    else
      if k < 13267 then
        if k < 13266 then
          if k = 13265 then [⟨3,4,6,6,7⟩, ⟨4,4,4,7,7⟩] else []
        else
          if k = 13266 then [⟨3,5,5,6,7⟩] else []
      else
        if k < 13268 then
          if k = 13267 then [⟨3,5,6,6,6⟩, ⟨4,4,5,6,7⟩] else []
        else
          if k = 13268 then [⟨4,4,6,6,6⟩, ⟨4,5,5,5,7⟩] else []
  else
    if k < 13778 then
      if k < 13270 then
        if k = 13269 then [⟨4,5,5,6,6⟩] else []
      else
        if k < 13773 then
          if k = 13270 then [⟨5,5,5,5,6⟩] else []
        else
          if k = 13773 then [⟨0,6,7,7,7⟩] else []
    else
      if k < 13781 then
        if k < 13779 then
          if k = 13778 then [⟨1,5,7,7,7⟩] else []
        else
          if k = 13779 then [⟨1,6,6,7,7⟩] else []
      else
        if k < 13782 then
          if k = 13781 then [⟨2,4,7,7,7⟩] else []
        else
          if k = 13782 then [⟨3,3,7,7,7⟩] else []

def seventh_13783 (k : ℕ) : List Roots :=
  if k < 13790 then
    if k < 13786 then
      if k < 13784 then
        if k = 13783 then [⟨2,5,6,7,7⟩] else []
      else
        if k < 13785 then
          if k = 13784 then [⟨2,6,6,6,7⟩] else []
        else
          if k = 13785 then [⟨3,4,6,7,7⟩] else []
    else
      if k < 13788 then
        if k < 13787 then
          if k = 13786 then [⟨3,5,5,7,7⟩] else []
        else
          if k = 13787 then [⟨3,5,6,6,7⟩, ⟨4,4,5,7,7⟩] else []
      else
        if k < 13789 then
          if k = 13788 then [⟨3,6,6,6,6⟩, ⟨4,4,6,6,7⟩] else []
        else
          if k = 13789 then [⟨4,5,5,6,7⟩] else []
  else
    if k < 14304 then
      if k < 14294 then
        if k < 13791 then
          if k = 13790 then [⟨4,5,6,6,6⟩, ⟨5,5,5,5,7⟩] else []
        else
          if k = 13791 then [⟨5,5,5,6,6⟩] else []
      else
        if k < 14300 then
          if k = 14294 then [⟨0,7,7,7,7⟩] else []
        else
          if k = 14300 then [⟨1,6,7,7,7⟩] else []
    else
      if k < 14306 then
        if k < 14305 then
          if k = 14304 then [⟨2,5,7,7,7⟩] else []
        else
          if k = 14305 then [⟨2,6,6,7,7⟩] else []
      else
        if k < 14308 then
          if k = 14306 then [⟨3,4,7,7,7⟩] else []
        else
          if k = 14308 then [⟨3,5,6,7,7⟩] else []

def seventh_14309 (k : ℕ) : List Roots :=
  if k < 14830 then
    if k < 14312 then
      if k < 14310 then
        if k = 14309 then [⟨3,6,6,6,7⟩, ⟨4,4,6,7,7⟩] else []
      else
        if k < 14311 then
          if k = 14310 then [⟨4,5,5,7,7⟩] else []
        else
          if k = 14311 then [⟨4,5,6,6,7⟩] else []
    else
      if k < 14822 then
        if k < 14313 then
          if k = 14312 then [⟨4,6,6,6,6⟩, ⟨5,5,5,6,7⟩] else []
        else
          if k = 14313 then [⟨5,5,6,6,6⟩] else []
      else
        if k < 14827 then
          if k = 14822 then [⟨1,7,7,7,7⟩] else []
        else
          if k = 14827 then [⟨2,6,7,7,7⟩] else []
  else
    if k < 14835 then
      if k < 14833 then
        if k < 14831 then
          if k = 14830 then [⟨3,5,7,7,7⟩] else []
        else
          if k = 14831 then [⟨3,6,6,7,7⟩, ⟨4,4,7,7,7⟩] else []
      else
        if k < 14834 then
          if k = 14833 then [⟨4,5,6,7,7⟩] else []
        else
          if k = 14834 then [⟨4,6,6,6,7⟩, ⟨5,5,5,7,7⟩] else []
    else
      if k < 15350 then
        if k < 14836 then
          if k = 14835 then [⟨5,5,6,6,7⟩] else []
        else
          if k = 14836 then [⟨5,6,6,6,6⟩] else []
      else
        if k < 15354 then
          if k = 15350 then [⟨2,7,7,7,7⟩] else []
        else
          if k = 15354 then [⟨3,6,7,7,7⟩] else []

def seventh_15356 (k : ℕ) : List Roots :=
  if k < 15883 then
    if k < 15359 then
      if k < 15357 then
        if k = 15356 then [⟨4,5,7,7,7⟩] else []
      else
        if k < 15358 then
          if k = 15357 then [⟨4,6,6,7,7⟩] else []
        else
          if k = 15358 then [⟨5,5,6,7,7⟩] else []
    else
      if k < 15881 then
        if k < 15878 then
          if k = 15359 then [⟨5,6,6,6,7⟩] else []
        else
          if k = 15878 then [⟨3,7,7,7,7⟩] else []
      else
        if k < 15882 then
          if k = 15881 then [⟨4,6,7,7,7⟩] else []
        else
          if k = 15882 then [⟨5,5,7,7,7⟩] else []
  else
    if k < 16409 then
      if k < 16406 then
        if k < 15884 then
          if k = 15883 then [⟨5,6,6,7,7⟩] else []
        else
          if k = 15884 then [⟨6,6,6,6,7⟩] else []
      else
        if k < 16408 then
          if k = 16406 then [⟨4,7,7,7,7⟩] else []
        else
          if k = 16408 then [⟨5,6,7,7,7⟩] else []
    else
      if k < 16935 then
        if k < 16934 then
          if k = 16409 then [⟨6,6,6,7,7⟩] else []
        else
          if k = 16934 then [⟨5,7,7,7,7⟩] else []
      else
        if k < 17462 then
          if k = 16935 then [⟨6,6,7,7,7⟩] else []
        else
          if k = 17462 then [⟨6,7,7,7,7⟩] else []

def seventh (k : ℕ) : List Roots :=
  (if k < 9105 then (if k < 6052 then (if k < 4526 then (if k < 3512 then (if k < 2507 then seventh_500 k else seventh_2507 k) else (if k < 4019 then seventh_3512 k else seventh_4019 k)) else (if k < 5534 then (if k < 5030 then seventh_4526 k else seventh_5030 k) else (if k < 5548 then seventh_5534 k else seventh_5548 k))) else (if k < 7578 then (if k < 7059 then (if k < 6555 then seventh_6052 k else seventh_6555 k) else (if k < 7074 then seventh_7059 k else seventh_7074 k)) else (if k < 8097 then (if k < 8081 then seventh_7578 k else seventh_8081 k) else (if k < 8601 then seventh_8097 k else seventh_8601 k)))) else (if k < 11697 then (if k < 10149 then (if k < 9627 then (if k < 9120 then seventh_9105 k else seventh_9120 k) else (if k < 9641 then seventh_9627 k else seventh_9641 k)) else (if k < 10674 then (if k < 10658 then seventh_10149 k else seventh_10658 k) else (if k < 11184 then seventh_10674 k else seventh_11184 k))) else (if k < 13262 then (if k < 12225 then (if k < 11711 then seventh_11697 k else seventh_11711 k) else (if k < 12741 then seventh_12225 k else seventh_12741 k)) else (if k < 14309 then (if k < 13783 then seventh_13262 k else seventh_13783 k) else (if k < 15356 then seventh_14309 k else seventh_15356 k)))))

private theorem seventh_all :
    (rows 7).all (fun R => (seventh (500*R.total+R.pair)).contains R) = true := by decide +kernel

theorem mem_seventh {R : Roots} (h : R.sorted 7) : R ∈ seventh (500*R.total+R.pair) := by
  have hh := List.all_eq_true.mp seventh_all _ (mem_rows h)
  exact List.contains_iff_mem.mp hh

end Erdos699.Peaks.Eight.Quint.FiveScan
