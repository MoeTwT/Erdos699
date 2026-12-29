module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 17, row 7 with 4 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1774Part0 (k : ℕ) : List Row :=
  if k < 28756 then
    if k < 26684 then
      if k < 25657 then
        if k = 24632 then [⟨5,4,4,4,0,0,0,0⟩] else []
      else
        if k = 25657 then [⟨4,5,4,4,0,0,0,0⟩] else []
    else
      if k < 27713 then
        if k = 26684 then [⟨4,4,5,4,0,0,0,0⟩] else []
      else
        if k = 27713 then [⟨4,4,4,5,0,0,0,0⟩] else []
  else
    if k < 30808 then
      if k < 29781 then
        if k = 28756 then [⟨5,4,4,0,4,0,0,0⟩] else []
      else
        if k = 29781 then [⟨4,5,4,0,4,0,0,0⟩] else []
    else
      if k < 32868 then
        if k = 30808 then [⟨4,4,5,0,4,0,0,0⟩] else []
      else
        if k = 32868 then [⟨4,4,4,0,5,0,0,0⟩] else []

def index1774Part1 (k : ℕ) : List Row :=
  if k < 34940 then
    if k < 33897 then
      if k < 32888 then
        if k = 32872 then [⟨5,4,0,4,4,0,0,0⟩] else []
      else
        if k = 32888 then [⟨5,4,4,0,0,4,0,0⟩] else []
    else
      if k < 33913 then
        if k = 33897 then [⟨4,5,0,4,4,0,0,0⟩] else []
      else
        if k = 33913 then [⟨4,5,4,0,0,4,0,0⟩] else []
  else
    if k < 36980 then
      if k < 35953 then
        if k = 34940 then [⟨4,4,5,0,0,4,0,0⟩] else []
      else
        if k = 35953 then [⟨4,4,0,5,4,0,0,0⟩] else []
    else
      if k < 36984 then
        if k = 36980 then [⟨5,0,4,4,4,0,0,0⟩] else []
      else
        if k = 36984 then [⟨4,4,0,4,5,0,0,0⟩] else []

def index1774Part2 (k : ℕ) : List Row :=
  if k < 38053 then
    if k < 38029 then
      if k < 37028 then
        if k = 37004 then [⟨5,4,0,4,0,4,0,0⟩] else []
      else
        if k = 37028 then [⟨5,4,4,0,0,0,4,0⟩] else []
    else
      if k < 38033 then
        if k = 38029 then [⟨4,5,0,4,0,4,0,0⟩] else []
      else
        if k = 38033 then [⟨4,4,4,0,0,5,0,0⟩] else []
  else
    if k < 39080 then
      if k < 39032 then
        if k = 38053 then [⟨4,5,4,0,0,0,4,0⟩] else []
      else
        if k = 39032 then [⟨4,0,5,4,4,0,0,0⟩] else []
    else
      if k < 40061 then
        if k = 39080 then [⟨4,4,5,0,0,0,4,0⟩] else []
      else
        if k = 40061 then [⟨4,0,4,5,4,0,0,0⟩] else []

def index1774Part3 (k : ℕ) : List Row :=
  if k < 41144 then
    if k < 41112 then
      if k < 41092 then
        if k = 40085 then [⟨4,4,0,5,0,4,0,0⟩] else []
      else
        if k = 41092 then [⟨4,0,4,4,5,0,0,0⟩] else []
    else
      if k < 41128 then
        if k = 41112 then [⟨5,0,4,4,0,4,0,0⟩] else []
      else
        if k = 41128 then [⟨5,4,0,0,4,4,0,0⟩] else []
  else
    if k < 42105 then
      if k < 41176 then
        if k = 41144 then [⟨5,4,0,4,0,0,4,0⟩] else []
      else
        if k = 41176 then [⟨5,4,4,0,0,0,0,4⟩] else []
    else
      if k < 42149 then
        if k = 42105 then [⟨0,5,4,4,4,0,0,0⟩] else []
      else
        if k = 42149 then [⟨4,4,0,4,0,5,0,0⟩] else []

def index1774Part4 (k : ℕ) : List Row :=
  if k < 43164 then
    if k < 42201 then
      if k < 42169 then
        if k = 42153 then [⟨4,5,0,0,4,4,0,0⟩] else []
      else
        if k = 42169 then [⟨4,5,0,4,0,0,4,0⟩] else []
    else
      if k < 43132 then
        if k = 42201 then [⟨4,5,4,0,0,0,0,4⟩] else []
      else
        if k = 43132 then [⟨0,4,5,4,4,0,0,0⟩] else []
  else
    if k < 43228 then
      if k < 43208 then
        if k = 43164 then [⟨4,0,5,4,0,4,0,0⟩] else []
      else
        if k = 43208 then [⟨4,4,4,0,0,0,5,0⟩] else []
    else
      if k < 44161 then
        if k = 43228 then [⟨4,4,5,0,0,0,0,4⟩] else []
      else
        if k = 44161 then [⟨0,4,4,5,4,0,0,0⟩] else []

def index1774Part5 (k : ℕ) : List Row :=
  if k < 45240 then
    if k < 45192 then
      if k < 44225 then
        if k = 44193 then [⟨4,0,4,5,0,4,0,0⟩] else []
      else
        if k = 44225 then [⟨4,4,0,5,0,0,4,0⟩] else []
    else
      if k < 45236 then
        if k = 45192 then [⟨0,4,4,4,5,0,0,0⟩] else []
      else
        if k = 45236 then [⟨5,0,4,0,4,4,0,0⟩] else []
  else
    if k < 45268 then
      if k < 45252 then
        if k = 45240 then [⟨4,4,0,0,5,4,0,0⟩] else []
      else
        if k = 45252 then [⟨5,0,4,4,0,0,4,0⟩] else []
    else
      if k < 45292 then
        if k = 45268 then [⟨5,4,0,0,4,0,4,0⟩] else []
      else
        if k = 45292 then [⟨5,4,0,4,0,0,0,4⟩] else []

def index1774Part6 (k : ℕ) : List Row :=
  if k < 46317 then
    if k < 46273 then
      if k < 46257 then
        if k = 46237 then [⟨0,5,4,4,0,4,0,0⟩] else []
      else
        if k = 46257 then [⟨4,0,4,4,0,5,0,0⟩] else []
    else
      if k < 46293 then
        if k = 46273 then [⟨4,4,0,0,4,5,0,0⟩] else []
      else
        if k = 46293 then [⟨4,5,0,0,4,0,4,0⟩] else []
  else
    if k < 47288 then
      if k < 47264 then
        if k = 46317 then [⟨4,5,0,4,0,0,0,4⟩] else []
      else
        if k = 47264 then [⟨0,4,5,4,0,4,0,0⟩] else []
    else
      if k < 47304 then
        if k = 47288 then [⟨4,0,5,0,4,4,0,0⟩] else []
      else
        if k = 47304 then [⟨4,0,5,4,0,0,4,0⟩] else []

def index1774Part7 (k : ℕ) : List Row :=
  if k < 48393 then
    if k < 48333 then
      if k < 48293 then
        if k = 47324 then [⟨4,4,0,4,0,0,5,0⟩] else []
      else
        if k = 48293 then [⟨0,4,4,5,0,4,0,0⟩] else []
    else
      if k < 48373 then
        if k = 48333 then [⟨4,0,4,5,0,0,4,0⟩] else []
      else
        if k = 48373 then [⟨4,4,0,5,0,0,0,4⟩] else []
  else
    if k < 49352 then
      if k < 49348 then
        if k = 48393 then [⟨4,4,4,0,0,0,0,5⟩] else []
      else
        if k = 49348 then [⟨4,0,4,0,5,4,0,0⟩] else []
    else
      if k < 49376 then
        if k = 49352 then [⟨5,0,0,4,4,4,0,0⟩] else []
      else
        if k = 49376 then [⟨5,0,4,0,4,0,4,0⟩] else []

def index1774Part8 (k : ℕ) : List Row :=
  if k < 50361 then
    if k < 49416 then
      if k < 49400 then
        if k = 49380 then [⟨4,4,0,0,5,0,4,0⟩] else []
      else
        if k = 49400 then [⟨5,0,4,4,0,0,0,4⟩,⟨5,4,0,0,0,4,4,0⟩] else []
    else
      if k < 50357 then
        if k = 49416 then [⟨5,4,0,0,4,0,0,4⟩] else []
      else
        if k = 50357 then [⟨0,4,4,4,0,5,0,0⟩] else []
  else
    if k < 50381 then
      if k < 50377 then
        if k = 50361 then [⟨0,5,4,0,4,4,0,0⟩] else []
      else
        if k = 50377 then [⟨0,5,4,4,0,0,4,0⟩] else []
    else
      if k < 50425 then
        if k = 50381 then [⟨4,0,4,0,4,5,0,0⟩] else []
      else
        if k = 50425 then [⟨4,5,0,0,0,4,4,0⟩] else []

def index1774Part9 (k : ℕ) : List Row :=
  if k < 51432 then
    if k < 51404 then
      if k < 51388 then
        if k = 50441 then [⟨4,5,0,0,4,0,0,4⟩] else []
      else
        if k = 51388 then [⟨0,4,5,0,4,4,0,0⟩] else []
    else
      if k < 51428 then
        if k = 51404 then [⟨0,4,5,4,0,0,4,0⟩] else []
      else
        if k = 51428 then [⟨4,0,5,0,4,0,4,0⟩] else []
  else
    if k < 51452 then
      if k < 51448 then
        if k = 51432 then [⟨4,0,4,4,0,0,5,0⟩] else []
      else
        if k = 51448 then [⟨4,4,0,0,4,0,5,0⟩] else []
    else
      if k < 52433 then
        if k = 51452 then [⟨4,0,5,4,0,0,0,4⟩] else []
      else
        if k = 52433 then [⟨0,4,4,5,0,0,4,0⟩,⟨4,0,0,5,4,4,0,0⟩] else []

def index1774Part10 (k : ℕ) : List Row :=
  if k < 53488 then
    if k < 53448 then
      if k < 52509 then
        if k = 52481 then [⟨4,0,4,5,0,0,0,4⟩] else []
      else
        if k = 52509 then [⟨4,4,0,4,0,0,0,5⟩] else []
    else
      if k < 53464 then
        if k = 53448 then [⟨0,4,4,0,5,4,0,0⟩] else []
      else
        if k = 53464 then [⟨4,0,0,4,5,4,0,0⟩] else []
  else
    if k < 53508 then
      if k < 53492 then
        if k = 53488 then [⟨4,0,4,0,5,0,4,0⟩] else []
      else
        if k = 53492 then [⟨5,0,0,4,4,0,4,0⟩] else []
    else
      if k < 53524 then
        if k = 53508 then [⟨5,0,4,0,0,4,4,0⟩] else []
      else
        if k = 53524 then [⟨5,0,4,0,4,0,0,4⟩] else []

def index1774Part11 (k : ℕ) : List Row :=
  if k < 54497 then
    if k < 54477 then
      if k < 53548 then
        if k = 53528 then [⟨4,4,0,0,5,0,0,4⟩] else []
      else
        if k = 53548 then [⟨5,4,0,0,0,4,0,4⟩] else []
    else
      if k < 54481 then
        if k = 54477 then [⟨0,5,0,4,4,4,0,0⟩] else []
      else
        if k = 54481 then [⟨0,4,4,0,4,5,0,0⟩] else []
  else
    if k < 54525 then
      if k < 54501 then
        if k = 54497 then [⟨4,0,0,4,4,5,0,0⟩] else []
      else
        if k = 54501 then [⟨0,5,4,0,4,0,4,0⟩] else []
    else
      if k < 54545 then
        if k = 54525 then [⟨0,5,4,4,0,0,0,4⟩] else []
      else
        if k = 54545 then [⟨4,4,0,0,0,5,4,0⟩] else []

def index1774Part12 (k : ℕ) : List Row :=
  if k < 55556 then
    if k < 55532 then
      if k < 55528 then
        if k = 54573 then [⟨4,5,0,0,0,4,0,4⟩] else []
      else
        if k = 55528 then [⟨0,4,5,0,4,0,4,0⟩] else []
    else
      if k < 55552 then
        if k = 55532 then [⟨0,4,4,4,0,0,5,0⟩] else []
      else
        if k = 55552 then [⟨0,4,5,4,0,0,0,4⟩] else []
  else
    if k < 55576 then
      if k < 55560 then
        if k = 55556 then [⟨4,0,4,0,4,0,5,0⟩] else []
      else
        if k = 55560 then [⟨4,0,5,0,0,4,4,0⟩] else []
    else
      if k < 55580 then
        if k = 55576 then [⟨4,0,5,0,4,0,0,4⟩] else []
      else
        if k = 55580 then [⟨4,4,0,0,0,4,5,0⟩] else []

def index1774Part13 (k : ℕ) : List Row :=
  if k < 56633 then
    if k < 56581 then
      if k < 56573 then
        if k = 56533 then [⟨0,4,0,5,4,4,0,0⟩] else []
      else
        if k = 56573 then [⟨4,0,0,5,4,0,4,0⟩] else []
    else
      if k < 56617 then
        if k = 56581 then [⟨0,4,4,5,0,0,0,4⟩] else []
      else
        if k = 56617 then [⟨4,0,4,4,0,0,0,5⟩] else []
  else
    if k < 57588 then
      if k < 57564 then
        if k = 56633 then [⟨4,4,0,0,4,0,0,5⟩] else []
      else
        if k = 57564 then [⟨0,4,0,4,5,4,0,0⟩] else []
    else
      if k < 57604 then
        if k = 57588 then [⟨0,4,4,0,5,0,4,0⟩] else []
      else
        if k = 57604 then [⟨4,0,0,4,5,0,4,0⟩] else []

def index1774Part14 (k : ℕ) : List Row :=
  if k < 57688 then
    if k < 57640 then
      if k < 57636 then
        if k = 57624 then [⟨5,0,0,4,0,4,4,0⟩] else []
      else
        if k = 57636 then [⟨4,0,4,0,5,0,0,4⟩] else []
    else
      if k < 57656 then
        if k = 57640 then [⟨5,0,0,4,4,0,0,4⟩] else []
      else
        if k = 57656 then [⟨5,0,4,0,0,4,0,4⟩] else []
  else
    if k < 58617 then
      if k < 58597 then
        if k = 57688 then [⟨5,4,0,0,0,0,4,4⟩] else []
      else
        if k = 58597 then [⟨0,4,0,4,4,5,0,0⟩] else []
    else
      if k < 58633 then
        if k = 58617 then [⟨0,5,0,4,4,0,4,0⟩] else []
      else
        if k = 58633 then [⟨0,5,4,0,0,4,4,0⟩] else []

def index1774Part15 (k : ℕ) : List Row :=
  if k < 59612 then
    if k < 58693 then
      if k < 58653 then
        if k = 58649 then [⟨0,5,4,0,4,0,0,4⟩] else []
      else
        if k = 58653 then [⟨4,0,4,0,0,5,4,0⟩] else []
    else
      if k < 58713 then
        if k = 58693 then [⟨4,4,0,0,0,5,0,4⟩] else []
      else
        if k = 58713 then [⟨4,5,0,0,0,0,4,4⟩] else []
  else
    if k < 59660 then
      if k < 59656 then
        if k = 59612 then [⟨0,0,5,4,4,4,0,0⟩] else []
      else
        if k = 59656 then [⟨0,4,4,0,4,0,5,0⟩] else []
    else
      if k < 59672 then
        if k = 59660 then [⟨0,4,5,0,0,4,4,0⟩] else []
      else
        if k = 59672 then [⟨4,0,0,4,4,0,5,0⟩] else []

def index1774Part16 (k : ℕ) : List Row :=
  if k < 60673 then
    if k < 59708 then
      if k < 59688 then
        if k = 59676 then [⟨0,4,5,0,4,0,0,4⟩] else []
      else
        if k = 59688 then [⟨4,0,4,0,0,4,5,0⟩] else []
    else
      if k < 60641 then
        if k = 59708 then [⟨4,0,5,0,0,4,0,4⟩] else []
      else
        if k = 60641 then [⟨0,0,4,5,4,4,0,0⟩] else []
  else
    if k < 60717 then
      if k < 60705 then
        if k = 60673 then [⟨0,4,0,5,4,0,4,0⟩] else []
      else
        if k = 60705 then [⟨4,0,0,5,0,4,4,0⟩] else []
    else
      if k < 60721 then
        if k = 60717 then [⟨0,4,4,4,0,0,0,5⟩] else []
      else
        if k = 60721 then [⟨4,0,0,5,4,0,0,4⟩] else []

def index1774Part17 (k : ℕ) : List Row :=
  if k < 61736 then
    if k < 61672 then
      if k < 60765 then
        if k = 60741 then [⟨4,0,4,0,4,0,0,5⟩] else []
      else
        if k = 60765 then [⟨4,4,0,0,0,4,0,5⟩] else []
    else
      if k < 61704 then
        if k = 61672 then [⟨0,0,4,4,5,4,0,0⟩] else []
      else
        if k = 61704 then [⟨0,4,0,4,5,0,4,0⟩] else []
  else
    if k < 61752 then
      if k < 61748 then
        if k = 61736 then [⟨0,4,4,0,5,0,0,4⟩] else []
      else
        if k = 61748 then [⟨5,0,0,0,4,4,4,0⟩] else []
    else
      if k < 61772 then
        if k = 61752 then [⟨4,0,0,4,5,0,0,4⟩] else []
      else
        if k = 61772 then [⟨5,0,0,4,0,4,0,4⟩] else []

def index1774Part18 (k : ℕ) : List Row :=
  if k < 62765 then
    if k < 62749 then
      if k < 62705 then
        if k = 61796 then [⟨5,0,4,0,0,0,4,4⟩] else []
      else
        if k = 62705 then [⟨0,0,4,4,4,5,0,0⟩] else []
    else
      if k < 62753 then
        if k = 62749 then [⟨0,5,0,4,0,4,4,0⟩] else []
      else
        if k = 62753 then [⟨0,4,4,0,0,5,4,0⟩] else []
  else
    if k < 62781 then
      if k < 62769 then
        if k = 62765 then [⟨0,5,0,4,4,0,0,4⟩] else []
      else
        if k = 62769 then [⟨4,0,0,4,0,5,4,0⟩] else []
    else
      if k < 62801 then
        if k = 62781 then [⟨0,5,4,0,0,4,0,4⟩] else []
      else
        if k = 62801 then [⟨4,0,4,0,0,5,0,4⟩] else []

def index1774Part19 (k : ℕ) : List Row :=
  if k < 63808 then
    if k < 63788 then
      if k < 63772 then
        if k = 63752 then [⟨0,0,5,4,4,0,4,0⟩] else []
      else
        if k = 63772 then [⟨0,4,0,4,4,0,5,0⟩] else []
    else
      if k < 63804 then
        if k = 63788 then [⟨0,4,4,0,0,4,5,0⟩] else []
      else
        if k = 63804 then [⟨4,0,0,4,0,4,5,0⟩] else []
  else
    if k < 63868 then
      if k < 63848 then
        if k = 63808 then [⟨0,4,5,0,0,4,0,4⟩] else []
      else
        if k = 63848 then [⟨4,0,5,0,0,0,4,4⟩] else []
    else
      if k < 64781 then
        if k = 63868 then [⟨4,4,0,0,0,0,5,4⟩] else []
      else
        if k = 64781 then [⟨0,0,4,5,4,0,4,0⟩] else []

def index1774Part20 (k : ℕ) : List Row :=
  if k < 64857 then
    if k < 64841 then
      if k < 64821 then
        if k = 64805 then [⟨0,4,0,5,0,4,4,0⟩] else []
      else
        if k = 64821 then [⟨0,4,0,5,4,0,0,4⟩] else []
    else
      if k < 64853 then
        if k = 64841 then [⟨0,4,4,0,4,0,0,5⟩] else []
      else
        if k = 64853 then [⟨4,0,0,5,0,4,0,4⟩] else []
  else
    if k < 64905 then
      if k < 64873 then
        if k = 64857 then [⟨4,0,0,4,4,0,0,5⟩] else []
      else
        if k = 64873 then [⟨4,0,4,0,0,4,0,5⟩] else []
    else
      if k < 65812 then
        if k = 64905 then [⟨4,4,0,0,0,0,4,5⟩] else []
      else
        if k = 65812 then [⟨0,0,4,4,5,0,4,0⟩] else []

def index1774Part21 (k : ℕ) : List Row :=
  if k < 66869 then
    if k < 65896 then
      if k < 65860 then
        if k = 65852 then [⟨0,4,0,4,5,0,0,4⟩] else []
      else
        if k = 65860 then [⟨4,0,0,0,5,4,4,0⟩] else []
    else
      if k < 65912 then
        if k = 65896 then [⟨5,0,0,0,4,4,0,4⟩] else []
      else
        if k = 65912 then [⟨5,0,0,4,0,0,4,4⟩] else []
  else
    if k < 66893 then
      if k < 66873 then
        if k = 66869 then [⟨0,4,0,4,0,5,4,0⟩] else []
      else
        if k = 66873 then [⟨0,5,0,0,4,4,4,0⟩] else []
    else
      if k < 66897 then
        if k = 66893 then [⟨4,0,0,0,4,5,4,0⟩] else []
      else
        if k = 66897 then [⟨0,5,0,4,0,4,0,4⟩] else []

def index1774Part22 (k : ℕ) : List Row :=
  if k < 67884 then
    if k < 66921 then
      if k < 66917 then
        if k = 66901 then [⟨0,4,4,0,0,5,0,4⟩] else []
      else
        if k = 66917 then [⟨4,0,0,4,0,5,0,4⟩] else []
    else
      if k < 67880 then
        if k = 66921 then [⟨0,5,4,0,0,0,4,4⟩] else []
      else
        if k = 67880 then [⟨0,0,4,4,4,0,5,0⟩] else []
  else
    if k < 67904 then
      if k < 67900 then
        if k = 67884 then [⟨0,0,5,4,0,4,4,0⟩] else []
      else
        if k = 67900 then [⟨0,0,5,4,4,0,0,4⟩] else []
    else
      if k < 67928 then
        if k = 67904 then [⟨0,4,0,4,0,4,5,0⟩] else []
      else
        if k = 67928 then [⟨4,0,0,0,4,4,5,0⟩] else []

def index1774Part23 (k : ℕ) : List Row :=
  if k < 68953 then
    if k < 68913 then
      if k < 67976 then
        if k = 67948 then [⟨0,4,5,0,0,0,4,4⟩] else []
      else
        if k = 67976 then [⟨4,0,4,0,0,0,5,4⟩] else []
    else
      if k < 68929 then
        if k = 68913 then [⟨0,0,4,5,0,4,4,0⟩] else []
      else
        if k = 68929 then [⟨0,0,4,5,4,0,0,4⟩] else []
  else
    if k < 68973 then
      if k < 68957 then
        if k = 68953 then [⟨0,4,0,5,0,4,0,4⟩] else []
      else
        if k = 68957 then [⟨0,4,0,4,4,0,0,5⟩] else []
    else
      if k < 68989 then
        if k = 68973 then [⟨0,4,4,0,0,4,0,5⟩] else []
      else
        if k = 68989 then [⟨4,0,0,4,0,4,0,5⟩] else []

def index1774Part24 (k : ℕ) : List Row :=
  if k < 70036 then
    if k < 69960 then
      if k < 69013 then
        if k = 68993 then [⟨4,0,0,5,0,0,4,4⟩] else []
      else
        if k = 69013 then [⟨4,0,4,0,0,0,4,5⟩] else []
    else
      if k < 70008 then
        if k = 69960 then [⟨0,0,4,4,5,0,0,4⟩,⟨0,4,0,0,5,4,4,0⟩] else []
      else
        if k = 70008 then [⟨4,0,0,0,5,4,0,4⟩] else []
  else
    if k < 70993 then
      if k < 70977 then
        if k = 70036 then [⟨5,0,0,0,4,0,4,4⟩] else []
      else
        if k = 70977 then [⟨0,0,4,4,0,5,4,0⟩] else []
    else
      if k < 71017 then
        if k = 70993 then [⟨0,4,0,0,4,5,4,0⟩] else []
      else
        if k = 71017 then [⟨0,4,0,4,0,5,0,4⟩] else []

def index1774Part25 (k : ℕ) : List Row :=
  if k < 72012 then
    if k < 71041 then
      if k < 71037 then
        if k = 71021 then [⟨0,5,0,0,4,4,0,4⟩] else []
      else
        if k = 71037 then [⟨0,5,0,4,0,0,4,4⟩] else []
    else
      if k < 72008 then
        if k = 71041 then [⟨4,0,0,0,4,5,0,4⟩] else []
      else
        if k = 72008 then [⟨0,0,5,0,4,4,4,0⟩] else []
  else
    if k < 72032 then
      if k < 72028 then
        if k = 72012 then [⟨0,0,4,4,0,4,5,0⟩] else []
      else
        if k = 72028 then [⟨0,4,0,0,4,4,5,0⟩] else []
    else
      if k < 72076 then
        if k = 72032 then [⟨0,0,5,4,0,4,0,4⟩] else []
      else
        if k = 72076 then [⟨0,4,4,0,0,0,5,4⟩] else []

def index1774Part26 (k : ℕ) : List Row :=
  if k < 73093 then
    if k < 73065 then
      if k < 73061 then
        if k = 72092 then [⟨4,0,0,4,0,0,5,4⟩] else []
      else
        if k = 73061 then [⟨0,0,4,5,0,4,0,4⟩] else []
    else
      if k < 73089 then
        if k = 73065 then [⟨0,0,4,4,4,0,0,5⟩] else []
      else
        if k = 73089 then [⟨0,4,0,4,0,4,0,5⟩] else []
  else
    if k < 73129 then
      if k < 73113 then
        if k = 73093 then [⟨0,4,0,5,0,0,4,4⟩] else []
      else
        if k = 73113 then [⟨0,4,4,0,0,0,4,5⟩,⟨4,0,0,0,4,4,0,5⟩] else []
    else
      if k < 74068 then
        if k = 73129 then [⟨4,0,0,4,0,0,4,5⟩] else []
      else
        if k = 74068 then [⟨0,0,4,0,5,4,4,0⟩] else []

def index1774Part27 (k : ℕ) : List Row :=
  if k < 75125 then
    if k < 74168 then
      if k < 74148 then
        if k = 74108 then [⟨0,4,0,0,5,4,0,4⟩] else []
      else
        if k = 74148 then [⟨4,0,0,0,5,0,4,4⟩] else []
    else
      if k < 75101 then
        if k = 74168 then [⟨5,0,0,0,0,4,4,4⟩] else []
      else
        if k = 75101 then [⟨0,0,4,0,4,5,4,0⟩] else []
  else
    if k < 75161 then
      if k < 75141 then
        if k = 75125 then [⟨0,0,4,4,0,5,0,4⟩] else []
      else
        if k = 75141 then [⟨0,4,0,0,4,5,0,4⟩] else []
    else
      if k < 76136 then
        if k = 75161 then [⟨0,5,0,0,4,0,4,4⟩] else []
      else
        if k = 76136 then [⟨0,0,4,0,4,4,5,0⟩] else []

def index1774Part28 (k : ℕ) : List Row :=
  if k < 77153 then
    if k < 76192 then
      if k < 76172 then
        if k = 76156 then [⟨0,0,5,0,4,4,0,4⟩] else []
      else
        if k = 76172 then [⟨0,0,5,4,0,0,4,4⟩] else []
    else
      if k < 76216 then
        if k = 76192 then [⟨0,4,0,4,0,0,5,4⟩] else []
      else
        if k = 76216 then [⟨4,0,0,0,4,0,5,4⟩] else []
  else
    if k < 77201 then
      if k < 77197 then
        if k = 77153 then [⟨0,0,0,5,4,4,4,0⟩] else []
      else
        if k = 77197 then [⟨0,0,4,4,0,4,0,5⟩] else []
    else
      if k < 77213 then
        if k = 77201 then [⟨0,0,4,5,0,0,4,4⟩] else []
      else
        if k = 77213 then [⟨0,4,0,0,4,4,0,5⟩] else []

def index1774Part29 (k : ℕ) : List Row :=
  if k < 78248 then
    if k < 78184 then
      if k < 77253 then
        if k = 77229 then [⟨0,4,0,4,0,0,4,5⟩] else []
      else
        if k = 77253 then [⟨4,0,0,0,4,0,4,5⟩] else []
    else
      if k < 78216 then
        if k = 78184 then [⟨0,0,0,4,5,4,4,0⟩] else []
      else
        if k = 78216 then [⟨0,0,4,0,5,4,0,4⟩] else []
  else
    if k < 79249 then
      if k < 79217 then
        if k = 78248 then [⟨0,4,0,0,5,0,4,4⟩] else []
      else
        if k = 79217 then [⟨0,0,0,4,4,5,4,0⟩] else []
    else
      if k < 79293 then
        if k = 79249 then [⟨0,0,4,0,4,5,0,4⟩] else []
      else
        if k = 79293 then [⟨0,5,0,0,0,4,4,4⟩] else []

def index1774Part30 (k : ℕ) : List Row :=
  if k < 80316 then
    if k < 80296 then
      if k < 80252 then
        if k = 79313 then [⟨4,0,0,0,0,5,4,4⟩] else []
      else
        if k = 80252 then [⟨0,0,0,4,4,4,5,0⟩] else []
    else
      if k < 80300 then
        if k = 80296 then [⟨0,0,5,0,4,0,4,4⟩] else []
      else
        if k = 80300 then [⟨0,0,4,4,0,0,5,4⟩] else []
  else
    if k < 81301 then
      if k < 80348 then
        if k = 80316 then [⟨0,4,0,0,4,0,5,4⟩] else []
      else
        if k = 80348 then [⟨4,0,0,0,0,4,5,4⟩] else []
    else
      if k < 81321 then
        if k = 81301 then [⟨0,0,0,5,4,4,0,4⟩] else []
      else
        if k = 81321 then [⟨0,0,4,0,4,4,0,5⟩] else []

def index1774Part31 (k : ℕ) : List Row :=
  if k < 82356 then
    if k < 81385 then
      if k < 81353 then
        if k = 81337 then [⟨0,0,4,4,0,0,4,5⟩] else []
      else
        if k = 81353 then [⟨0,4,0,0,4,0,4,5⟩] else []
    else
      if k < 82332 then
        if k = 81385 then [⟨4,0,0,0,0,4,4,5⟩] else []
      else
        if k = 82332 then [⟨0,0,0,4,5,4,0,4⟩] else []
  else
    if k < 83413 then
      if k < 83365 then
        if k = 82356 then [⟨0,0,4,0,5,0,4,4⟩] else []
      else
        if k = 83365 then [⟨0,0,0,4,4,5,0,4⟩] else []
    else
      if k < 84424 then
        if k = 83413 then [⟨0,4,0,0,0,5,4,4⟩] else []
      else
        if k = 84424 then [⟨0,0,4,0,4,0,5,4⟩] else []

def index1774Part32 (k : ℕ) : List Row :=
  if k < 85461 then
    if k < 85437 then
      if k < 84448 then
        if k = 84428 then [⟨0,0,5,0,0,4,4,4⟩] else []
      else
        if k = 84448 then [⟨0,4,0,0,0,4,5,4⟩] else []
    else
      if k < 85441 then
        if k = 85437 then [⟨0,0,0,4,4,4,0,5⟩] else []
      else
        if k = 85441 then [⟨0,0,0,5,4,0,4,4⟩] else []
  else
    if k < 86472 then
      if k < 85485 then
        if k = 85461 then [⟨0,0,4,0,4,0,4,5⟩] else []
      else
        if k = 85485 then [⟨0,4,0,0,0,4,4,5⟩] else []
    else
      if k < 87521 then
        if k = 86472 then [⟨0,0,0,4,5,0,4,4⟩] else []
      else
        if k = 87521 then [⟨0,0,4,0,0,5,4,4⟩] else []

def index1774Part33 (k : ℕ) : List Row :=
  if k < 89593 then
    if k < 89573 then
      if k < 88556 then
        if k = 88540 then [⟨0,0,0,4,4,0,5,4⟩] else []
      else
        if k = 88556 then [⟨0,0,4,0,0,4,5,4⟩] else []
    else
      if k < 89577 then
        if k = 89573 then [⟨0,0,0,5,0,4,4,4⟩] else []
      else
        if k = 89577 then [⟨0,0,0,4,4,0,4,5⟩] else []
  else
    if k < 92672 then
      if k < 91637 then
        if k = 89593 then [⟨0,0,4,0,0,4,4,5⟩] else []
      else
        if k = 91637 then [⟨0,0,0,4,0,5,4,4⟩] else []
    else
      if k < 93709 then
        if k = 92672 then [⟨0,0,0,4,0,4,5,4⟩] else []
      else
        if k = 93709 then [⟨0,0,0,4,0,4,4,5⟩] else []

def index1774Part34 (k : ℕ) : List Row :=
  if k < 96796 then
    if k < 95761 then
      if k = 94728 then [⟨0,0,0,0,5,4,4,4⟩] else []
    else
      if k = 95761 then [⟨0,0,0,0,4,5,4,4⟩] else []
  else
    if k < 97833 then
      if k = 96796 then [⟨0,0,0,0,4,4,5,4⟩] else []
    else
      if k = 97833 then [⟨0,0,0,0,4,4,4,5⟩] else []

def index1774 (k : ℕ) : List Row :=
  if k < 60741 then
    if k < 49380 then
      if k < 42153 then
        if k < 37004 then
          if k < 32872 then
            index1774Part0 k
          else
            index1774Part1 k
        else
          if k < 40085 then
            index1774Part2 k
          else
            index1774Part3 k
      else
        if k < 46237 then
          if k < 44193 then
            index1774Part4 k
          else
            index1774Part5 k
        else
          if k < 47324 then
            index1774Part6 k
          else
            index1774Part7 k
    else
      if k < 54573 then
        if k < 52481 then
          if k < 50441 then
            index1774Part8 k
          else
            index1774Part9 k
        else
          if k < 53528 then
            index1774Part10 k
          else
            index1774Part11 k
      else
        if k < 57624 then
          if k < 56533 then
            index1774Part12 k
          else
            index1774Part13 k
        else
          if k < 58649 then
            index1774Part14 k
          else
            if k < 59676 then
              index1774Part15 k
            else
              index1774Part16 k
  else
    if k < 72092 then
      if k < 65852 then
        if k < 63752 then
          if k < 61796 then
            index1774Part17 k
          else
            index1774Part18 k
        else
          if k < 64805 then
            index1774Part19 k
          else
            index1774Part20 k
      else
        if k < 67948 then
          if k < 66901 then
            index1774Part21 k
          else
            index1774Part22 k
        else
          if k < 68993 then
            index1774Part23 k
          else
            if k < 71021 then
              index1774Part24 k
            else
              index1774Part25 k
    else
      if k < 79313 then
        if k < 76156 then
          if k < 74108 then
            index1774Part26 k
          else
            index1774Part27 k
        else
          if k < 77229 then
            index1774Part28 k
          else
            index1774Part29 k
      else
        if k < 84428 then
          if k < 81337 then
            index1774Part30 k
          else
            index1774Part31 k
        else
          if k < 88540 then
            index1774Part32 k
          else
            if k < 94728 then
              index1774Part33 k
            else
              index1774Part34 k

private theorem coverage :
    (rowList 17 7 4 0).all (fun r => (index1774 (200000 * weight 17 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1774 {r : Row} (h : OnRow 17 7 4 0 r) :
    r ∈ index1774 (200000 * weight 17 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
