module

public import Erdos699.EightNonicRows

/-! # Lookup by loss and moments for nonic section 7 -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Nonic
open Wide

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def sevenPart0 (k : ℕ) : List Row :=
  if k < 7717 then
    if k < 7200 then
      if k < 6685 then
        if k = 6172 then [⟨3,2,2,2,0,0,0,0⟩] else []
      else
        if k = 6685 then [⟨2,3,2,2,0,0,0,0⟩] else []
    else
      if k < 7210 then
        if k = 7200 then [⟨2,2,3,2,0,0,0,0⟩] else []
      else
        if k = 7210 then [⟨3,2,2,0,2,0,0,0⟩] else []
  else
    if k < 8236 then
      if k < 7723 then
        if k = 7717 then [⟨2,2,2,3,0,0,0,0⟩] else []
      else
        if k = 7723 then [⟨2,3,2,0,2,0,0,0⟩] else []
    else
      if k < 8238 then
        if k = 8236 then [⟨2,2,2,2,1,0,0,0⟩] else []
      else
        if k = 8238 then [⟨2,2,3,0,2,0,0,0⟩] else []

def sevenPart1 (k : ℕ) : List Row :=
  if k < 8765 then
    if k < 8755 then
      if k < 8252 then
        if k = 8244 then [⟨3,2,0,2,2,0,0,0⟩] else []
      else
        if k = 8252 then [⟨3,2,2,0,0,2,0,0⟩] else []
    else
      if k < 8757 then
        if k = 8755 then [⟨2,2,2,1,2,0,0,0⟩] else []
      else
        if k = 8757 then [⟨2,3,0,2,2,0,0,0⟩,⟨2,2,2,2,0,1,0,0⟩] else []
  else
    if k < 9274 then
      if k < 9272 then
        if k = 8765 then [⟨2,3,2,0,0,2,0,0⟩] else []
      else
        if k = 9272 then [⟨2,2,1,2,2,0,0,0⟩] else []
    else
      if k < 9280 then
        if k = 9274 then [⟨3,0,2,2,2,0,0,0⟩,⟨2,2,2,0,3,0,0,0⟩] else []
      else
        if k = 9280 then [⟨2,2,3,0,0,2,0,0⟩,⟨2,2,2,2,0,0,1,0⟩] else []

def sevenPart2 (k : ℕ) : List Row :=
  if k < 9795 then
    if k < 9787 then
      if k < 9298 then
        if k = 9286 then [⟨3,2,0,2,0,2,0,0⟩] else []
      else
        if k = 9298 then [⟨3,2,2,0,0,0,2,0⟩] else []
    else
      if k < 9789 then
        if k = 9787 then [⟨2,1,2,2,2,0,0,0⟩] else []
      else
        if k = 9789 then [⟨2,2,0,3,2,0,0,0⟩] else []
  else
    if k < 9799 then
      if k < 9797 then
        if k = 9795 then [⟨2,2,2,0,2,1,0,0⟩] else []
      else
        if k = 9797 then [⟨2,2,2,1,0,2,0,0⟩] else []
    else
      if k < 9805 then
        if k = 9799 then [⟨2,3,0,2,0,2,0,0⟩] else []
      else
        if k = 9805 then [⟨2,2,2,2,0,0,0,1⟩] else []

def sevenPart3 (k : ℕ) : List Row :=
  if k < 10314 then
    if k < 10302 then
      if k < 10300 then
        if k = 9811 then [⟨2,3,2,0,0,0,2,0⟩] else []
      else
        if k = 10300 then [⟨1,2,2,2,2,0,0,0⟩] else []
    else
      if k < 10308 then
        if k = 10302 then [⟨2,0,3,2,2,0,0,0⟩] else []
      else
        if k = 10308 then [⟨2,2,0,2,3,0,0,0⟩] else []
  else
    if k < 10318 then
      if k < 10316 then
        if k = 10314 then [⟨2,2,1,2,0,2,0,0⟩] else []
      else
        if k = 10316 then [⟨3,0,2,2,0,2,0,0⟩,⟨2,2,2,0,1,2,0,0⟩] else []
    else
      if k < 10324 then
        if k = 10318 then [⟨2,2,2,0,2,0,1,0⟩] else []
      else
        if k = 10324 then [⟨3,2,0,0,2,2,0,0⟩] else []

def sevenPart4 (k : ℕ) : List Row :=
  if k < 10819 then
    if k < 10348 then
      if k < 10332 then
        if k = 10326 then [⟨2,2,3,0,0,0,2,0⟩] else []
      else
        if k = 10332 then [⟨3,2,0,2,0,0,2,0⟩] else []
    else
      if k < 10813 then
        if k = 10348 then [⟨3,2,2,0,0,0,0,2⟩] else []
      else
        if k = 10813 then [⟨0,3,2,2,2,0,0,0⟩] else []
  else
    if k < 10831 then
      if k < 10829 then
        if k = 10819 then [⟨2,0,2,3,2,0,0,0⟩] else []
      else
        if k = 10829 then [⟨2,2,0,2,2,1,0,0⟩,⟨2,1,2,2,0,2,0,0⟩] else []
    else
      if k < 10837 then
        if k = 10831 then [⟨2,2,0,3,0,2,0,0⟩] else []
      else
        if k = 10837 then [⟨2,3,0,0,2,2,0,0⟩,⟨2,2,2,0,0,3,0,0⟩] else []

def sevenPart5 (k : ℕ) : List Row :=
  if k < 11338 then
    if k < 10861 then
      if k < 10845 then
        if k = 10843 then [⟨2,2,2,1,0,0,2,0⟩,⟨2,2,2,0,2,0,0,1⟩] else []
      else
        if k = 10845 then [⟨2,3,0,2,0,0,2,0⟩] else []
    else
      if k < 11328 then
        if k = 10861 then [⟨2,3,2,0,0,0,0,2⟩] else []
      else
        if k = 11328 then [⟨0,2,3,2,2,0,0,0⟩] else []
  else
    if k < 11344 then
      if k < 11342 then
        if k = 11338 then [⟨2,0,2,2,3,0,0,0⟩] else []
      else
        if k = 11342 then [⟨1,2,2,2,0,2,0,0⟩] else []
    else
      if k < 11350 then
        if k = 11344 then [⟨2,0,3,2,0,2,0,0⟩] else []
      else
        if k = 11350 then [⟨2,2,0,2,1,2,0,0⟩] else []

def sevenPart6 (k : ℕ) : List Row :=
  if k < 11370 then
    if k < 11360 then
      if k < 11354 then
        if k = 11352 then [⟨2,2,1,0,2,2,0,0⟩,⟨2,2,0,2,2,0,1,0⟩] else []
      else
        if k = 11354 then [⟨3,0,2,0,2,2,0,0⟩] else []
    else
      if k < 11362 then
        if k = 11360 then [⟨2,2,2,0,0,2,1,0⟩,⟨2,2,1,2,0,0,2,0⟩] else []
      else
        if k = 11362 then [⟨3,0,2,2,0,0,2,0⟩,⟨2,2,2,0,1,0,2,0⟩] else []
  else
    if k < 11382 then
      if k < 11376 then
        if k = 11370 then [⟨3,2,0,0,2,0,2,0⟩] else []
      else
        if k = 11376 then [⟨2,2,3,0,0,0,0,2⟩] else []
    else
      if k < 11845 then
        if k = 11382 then [⟨3,2,0,2,0,0,0,2⟩] else []
      else
        if k = 11845 then [⟨0,2,2,3,2,0,0,0⟩] else []

def sevenPart7 (k : ℕ) : List Row :=
  if k < 11869 then
    if k < 11861 then
      if k < 11859 then
        if k = 11855 then [⟨0,3,2,2,0,2,0,0⟩] else []
      else
        if k = 11859 then [⟨2,0,2,2,2,1,0,0⟩] else []
    else
      if k < 11867 then
        if k = 11861 then [⟨2,0,2,3,0,2,0,0⟩] else []
      else
        if k = 11867 then [⟨2,1,2,0,2,2,0,0⟩] else []
  else
    if k < 11875 then
      if k < 11871 then
        if k = 11869 then [⟨2,2,0,1,2,2,0,0⟩] else []
      else
        if k = 11871 then [⟨2,2,0,2,0,3,0,0⟩] else []
    else
      if k < 11877 then
        if k = 11875 then [⟨2,1,2,2,0,0,2,0⟩] else []
      else
        if k = 11877 then [⟨2,2,0,3,0,0,2,0⟩,⟨2,2,0,2,2,0,0,1⟩] else []

def sevenPart8 (k : ℕ) : List Row :=
  if k < 12364 then
    if k < 11893 then
      if k < 11885 then
        if k = 11883 then [⟨2,3,0,0,2,0,2,0⟩,⟨2,2,2,0,0,1,2,0⟩] else []
      else
        if k = 11885 then [⟨2,2,2,0,0,2,0,1⟩] else []
    else
      if k < 11895 then
        if k = 11893 then [⟨2,2,2,1,0,0,0,2⟩] else []
      else
        if k = 11895 then [⟨2,3,0,2,0,0,0,2⟩] else []
  else
    if k < 12380 then
      if k < 12370 then
        if k = 12364 then [⟨0,2,2,2,3,0,0,0⟩] else []
      else
        if k = 12370 then [⟨0,2,3,2,0,2,0,0⟩] else []
    else
      if k < 12382 then
        if k = 12380 then [⟨2,0,2,2,1,2,0,0⟩,⟨1,2,2,0,2,2,0,0⟩] else []
      else
        if k = 12382 then [⟨2,0,3,0,2,2,0,0⟩,⟨2,0,2,2,2,0,1,0⟩] else []

def sevenPart9 (k : ℕ) : List Row :=
  if k < 12398 then
    if k < 12394 then
      if k < 12390 then
        if k = 12388 then [⟨3,0,0,2,2,2,0,0⟩,⟨2,2,0,0,3,2,0,0⟩,⟨1,2,2,2,0,0,2,0⟩] else []
      else
        if k = 12390 then [⟨2,0,3,2,0,0,2,0⟩] else []
    else
      if k < 12396 then
        if k = 12394 then [⟨2,2,0,2,0,2,1,0⟩] else []
      else
        if k = 12396 then [⟨2,2,0,2,1,0,2,0⟩] else []
  else
    if k < 12406 then
      if k < 12400 then
        if k = 12398 then [⟨2,2,1,0,2,0,2,0⟩] else []
      else
        if k = 12400 then [⟨3,0,2,0,2,0,2,0⟩] else []
    else
      if k < 12410 then
        if k = 12406 then [⟨2,2,2,0,0,0,3,0⟩] else []
      else
        if k = 12410 then [⟨2,2,1,2,0,0,0,2⟩] else []

def sevenPart10 (k : ℕ) : List Row :=
  if k < 12893 then
    if k < 12885 then
      if k < 12420 then
        if k = 12412 then [⟨3,2,0,0,0,2,2,0⟩,⟨3,0,2,2,0,0,0,2⟩,⟨2,2,2,0,1,0,0,2⟩] else []
      else
        if k = 12420 then [⟨3,2,0,0,2,0,0,2⟩] else []
    else
      if k < 12887 then
        if k = 12885 then [⟨0,2,2,2,2,1,0,0⟩] else []
      else
        if k = 12887 then [⟨0,2,2,3,0,2,0,0⟩] else []
  else
    if k < 12901 then
      if k < 12899 then
        if k = 12893 then [⟨0,3,2,0,2,2,0,0⟩] else []
      else
        if k = 12899 then [⟨2,0,2,1,2,2,0,0⟩] else []
    else
      if k < 12907 then
        if k = 12901 then [⟨2,1,0,2,2,2,0,0⟩,⟨2,0,2,2,0,3,0,0⟩,⟨0,3,2,2,0,0,2,0⟩] else []
      else
        if k = 12907 then [⟨2,0,2,3,0,0,2,0⟩,⟨2,0,2,2,2,0,0,1⟩] else []

def sevenPart11 (k : ℕ) : List Row :=
  if k < 12919 then
    if k < 12915 then
      if k < 12913 then
        if k = 12909 then [⟨2,2,0,0,2,3,0,0⟩] else []
      else
        if k = 12913 then [⟨2,1,2,0,2,0,2,0⟩] else []
    else
      if k < 12917 then
        if k = 12915 then [⟨2,2,0,1,2,0,2,0⟩] else []
      else
        if k = 12917 then [⟨2,2,0,2,0,1,2,0⟩] else []
  else
    if k < 12927 then
      if k < 12925 then
        if k = 12919 then [⟨2,2,0,2,0,2,0,1⟩] else []
      else
        if k = 12925 then [⟨2,3,0,0,0,2,2,0⟩,⟨2,1,2,2,0,0,0,2⟩] else []
    else
      if k < 12931 then
        if k = 12927 then [⟨2,2,0,3,0,0,0,2⟩] else []
      else
        if k = 12931 then [⟨2,2,2,0,0,0,2,1⟩] else []

def sevenPart12 (k : ℕ) : List Row :=
  if k < 13416 then
    if k < 13408 then
      if k < 13406 then
        if k = 12933 then [⟨2,3,0,0,2,0,0,2⟩,⟨2,2,2,0,0,1,0,2⟩] else []
      else
        if k = 13406 then [⟨0,2,2,2,1,2,0,0⟩] else []
    else
      if k < 13414 then
        if k = 13408 then [⟨0,2,3,0,2,2,0,0⟩,⟨0,2,2,2,2,0,1,0⟩] else []
      else
        if k = 13414 then [⟨1,2,0,2,2,2,0,0⟩] else []
  else
    if k < 13424 then
      if k < 13418 then
        if k = 13416 then [⟨2,0,1,2,2,2,0,0⟩,⟨0,2,3,2,0,0,2,0⟩] else []
      else
        if k = 13418 then [⟨2,0,2,0,3,2,0,0⟩] else []
    else
      if k < 13426 then
        if k = 13424 then [⟨2,0,2,2,0,2,1,0⟩] else []
      else
        if k = 13426 then [⟨2,0,2,2,1,0,2,0⟩,⟨1,2,2,0,2,0,2,0⟩] else []

def sevenPart13 (k : ℕ) : List Row :=
  if k < 13440 then
    if k < 13434 then
      if k < 13432 then
        if k = 13428 then [⟨2,0,3,0,2,0,2,0⟩] else []
      else
        if k = 13432 then [⟨2,2,0,0,2,2,1,0⟩] else []
    else
      if k < 13438 then
        if k = 13434 then [⟨3,0,0,2,2,0,2,0⟩,⟨2,2,0,0,3,0,2,0⟩] else []
      else
        if k = 13438 then [⟨1,2,2,2,0,0,0,2⟩] else []
  else
    if k < 13446 then
      if k < 13442 then
        if k = 13440 then [⟨2,2,1,0,0,2,2,0⟩,⟨2,2,0,2,0,0,3,0⟩,⟨2,0,3,2,0,0,0,2⟩] else []
      else
        if k = 13442 then [⟨3,0,2,0,0,2,2,0⟩] else []
    else
      if k < 13448 then
        if k = 13446 then [⟨2,2,0,2,1,0,0,2⟩] else []
      else
        if k = 13448 then [⟨2,2,1,0,2,0,0,2⟩] else []

def sevenPart14 (k : ℕ) : List Row :=
  if k < 13927 then
    if k < 13462 then
      if k < 13456 then
        if k = 13450 then [⟨3,0,2,0,2,0,0,2⟩] else []
      else
        if k = 13456 then [⟨2,2,2,0,0,0,1,2⟩] else []
    else
      if k < 13925 then
        if k = 13462 then [⟨3,2,0,0,0,2,0,2⟩] else []
      else
        if k = 13925 then [⟨0,2,2,1,2,2,0,0⟩] else []
  else
    if k < 13939 then
      if k < 13933 then
        if k = 13927 then [⟨0,3,0,2,2,2,0,0⟩,⟨0,2,2,2,0,3,0,0⟩] else []
      else
        if k = 13933 then [⟨2,0,0,3,2,2,0,0⟩,⟨0,2,2,3,0,0,2,0⟩,⟨0,2,2,2,2,0,0,1⟩] else []
    else
      if k < 13945 then
        if k = 13939 then [⟨2,0,2,0,2,3,0,0⟩,⟨0,3,2,0,2,0,2,0⟩] else []
      else
        if k = 13945 then [⟨2,0,2,1,2,0,2,0⟩] else []

def sevenPart15 (k : ℕ) : List Row :=
  if k < 13957 then
    if k < 13951 then
      if k < 13949 then
        if k = 13947 then [⟨2,1,0,2,2,0,2,0⟩,⟨2,0,2,2,0,1,2,0⟩] else []
      else
        if k = 13949 then [⟨2,0,2,2,0,2,0,1⟩] else []
    else
      if k < 13955 then
        if k = 13951 then [⟨0,3,2,2,0,0,0,2⟩] else []
      else
        if k = 13955 then [⟨2,2,0,0,2,1,2,0⟩,⟨2,1,2,0,0,2,2,0⟩] else []
  else
    if k < 13965 then
      if k < 13963 then
        if k = 13957 then [⟨2,2,0,1,0,2,2,0⟩,⟨2,2,0,0,2,2,0,1⟩,⟨2,0,2,3,0,0,0,2⟩] else []
      else
        if k = 13963 then [⟨2,1,2,0,2,0,0,2⟩] else []
    else
      if k < 13967 then
        if k = 13965 then [⟨2,2,0,2,0,0,2,1⟩,⟨2,2,0,1,2,0,0,2⟩] else []
      else
        if k = 13967 then [⟨2,2,0,2,0,1,0,2⟩] else []

def sevenPart16 (k : ℕ) : List Row :=
  if k < 14450 then
    if k < 14442 then
      if k < 13981 then
        if k = 13975 then [⟨2,3,0,0,0,2,0,2⟩] else []
      else
        if k = 13981 then [⟨2,2,2,0,0,0,0,3⟩] else []
    else
      if k < 14444 then
        if k = 14442 then [⟨0,2,1,2,2,2,0,0⟩] else []
      else
        if k = 14444 then [⟨1,0,2,2,2,2,0,0⟩,⟨0,2,2,0,3,2,0,0⟩] else []
  else
    if k < 14454 then
      if k < 14452 then
        if k = 14450 then [⟨0,2,2,2,0,2,1,0⟩] else []
      else
        if k = 14452 then [⟨2,0,0,2,3,2,0,0⟩,⟨0,2,2,2,1,0,2,0⟩] else []
    else
      if k < 14460 then
        if k = 14454 then [⟨0,2,3,0,2,0,2,0⟩] else []
      else
        if k = 14460 then [⟨1,2,0,2,2,0,2,0⟩] else []

def sevenPart17 (k : ℕ) : List Row :=
  if k < 14470 then
    if k < 14466 then
      if k < 14464 then
        if k = 14462 then [⟨2,0,2,0,2,2,1,0⟩,⟨2,0,1,2,2,0,2,0⟩] else []
      else
        if k = 14464 then [⟨2,0,2,0,3,0,2,0⟩] else []
    else
      if k < 14468 then
        if k = 14466 then [⟨0,2,3,2,0,0,0,2⟩] else []
      else
        if k = 14468 then [⟨1,2,2,0,0,2,2,0⟩] else []
  else
    if k < 14478 then
      if k < 14476 then
        if k = 14470 then [⟨2,0,3,0,0,2,2,0⟩,⟨2,0,2,2,0,0,3,0⟩] else []
      else
        if k = 14476 then [⟨3,0,0,2,0,2,2,0⟩,⟨2,2,0,0,1,2,2,0⟩,⟨2,0,2,2,1,0,0,2⟩,⟨1,2,2,0,2,0,0,2⟩] else []
    else
      if k < 14484 then
        if k = 14478 then [⟨2,2,0,0,2,0,3,0⟩,⟨2,0,3,0,2,0,0,2⟩] else []
      else
        if k = 14484 then [⟨3,0,0,2,2,0,0,2⟩,⟨2,2,0,0,3,0,0,2⟩] else []

def sevenPart18 (k : ℕ) : List Row :=
  if k < 14959 then
    if k < 14508 then
      if k < 14492 then
        if k = 14490 then [⟨2,2,1,0,0,2,0,2⟩,⟨2,2,0,2,0,0,1,2⟩] else []
      else
        if k = 14492 then [⟨3,0,2,0,0,2,0,2⟩] else []
    else
      if k < 14957 then
        if k = 14508 then [⟨3,2,0,0,0,0,2,2⟩] else []
      else
        if k = 14957 then [⟨0,1,2,2,2,2,0,0⟩] else []
  else
    if k < 14971 then
      if k < 14965 then
        if k = 14959 then [⟨0,2,0,3,2,2,0,0⟩] else []
      else
        if k = 14965 then [⟨0,2,2,0,2,3,0,0⟩] else []
    else
      if k < 14973 then
        if k = 14971 then [⟨0,2,2,1,2,0,2,0⟩] else []
      else
        if k = 14973 then [⟨2,0,0,2,2,3,0,0⟩,⟨0,3,0,2,2,0,2,0⟩,⟨0,2,2,2,0,1,2,0⟩] else []

def sevenPart19 (k : ℕ) : List Row :=
  if k < 14985 then
    if k < 14981 then
      if k < 14979 then
        if k = 14975 then [⟨0,2,2,2,0,2,0,1⟩] else []
      else
        if k = 14979 then [⟨2,0,0,3,2,0,2,0⟩] else []
    else
      if k < 14983 then
        if k = 14981 then [⟨0,3,2,0,0,2,2,0⟩] else []
      else
        if k = 14983 then [⟨0,2,2,3,0,0,0,2⟩] else []
  else
    if k < 14989 then
      if k < 14987 then
        if k = 14985 then [⟨2,0,2,0,2,1,2,0⟩] else []
      else
        if k = 14987 then [⟨2,0,2,1,0,2,2,0⟩,⟨2,0,2,0,2,2,0,1⟩] else []
    else
      if k < 14995 then
        if k = 14989 then [⟨2,1,0,2,0,2,2,0⟩,⟨0,3,2,0,2,0,0,2⟩] else []
      else
        if k = 14995 then [⟨2,0,2,2,0,0,2,1⟩,⟨2,0,2,1,2,0,0,2⟩] else []

def sevenPart20 (k : ℕ) : List Row :=
  if k < 15015 then
    if k < 15005 then
      if k < 15003 then
        if k = 14997 then [⟨2,2,0,0,0,3,2,0⟩,⟨2,1,0,2,2,0,0,2⟩,⟨2,0,2,2,0,1,0,2⟩] else []
      else
        if k = 15003 then [⟨2,2,0,0,2,0,2,1⟩] else []
    else
      if k < 15007 then
        if k = 15005 then [⟨2,2,0,0,2,1,0,2⟩,⟨2,1,2,0,0,2,0,2⟩] else []
      else
        if k = 15007 then [⟨2,2,0,1,0,2,0,2⟩] else []
  else
    if k < 15472 then
      if k < 15021 then
        if k = 15015 then [⟨2,2,0,2,0,0,0,3⟩] else []
      else
        if k = 15021 then [⟨2,3,0,0,0,0,2,2⟩] else []
    else
      if k < 15478 then
        if k = 15472 then [⟨0,0,3,2,2,2,0,0⟩] else []
      else
        if k = 15478 then [⟨0,2,0,2,3,2,0,0⟩] else []

def sevenPart21 (k : ℕ) : List Row :=
  if k < 15502 then
    if k < 15496 then
      if k < 15490 then
        if k = 15488 then [⟨0,2,2,0,2,2,1,0⟩,⟨0,2,1,2,2,0,2,0⟩] else []
      else
        if k = 15490 then [⟨1,0,2,2,2,0,2,0⟩,⟨0,2,2,0,3,0,2,0⟩] else []
    else
      if k < 15498 then
        if k = 15496 then [⟨2,0,0,2,2,2,1,0⟩,⟨0,2,3,0,0,2,2,0⟩,⟨0,2,2,2,0,0,3,0⟩] else []
      else
        if k = 15498 then [⟨2,0,0,2,3,0,2,0⟩] else []
  else
    if k < 15506 then
      if k < 15504 then
        if k = 15502 then [⟨1,2,0,2,0,2,2,0⟩,⟨0,2,2,2,1,0,0,2⟩] else []
      else
        if k = 15504 then [⟨2,0,1,2,0,2,2,0⟩,⟨0,2,3,0,2,0,0,2⟩] else []
    else
      if k < 15508 then
        if k = 15506 then [⟨2,0,2,0,1,2,2,0⟩] else []
      else
        if k = 15508 then [⟨2,0,2,0,2,0,3,0⟩] else []

def sevenPart22 (k : ℕ) : List Row :=
  if k < 15520 then
    if k < 15514 then
      if k < 15512 then
        if k = 15510 then [⟨1,2,0,2,2,0,0,2⟩] else []
      else
        if k = 15512 then [⟨2,0,1,2,2,0,0,2⟩] else []
    else
      if k < 15518 then
        if k = 15514 then [⟨3,0,0,0,2,2,2,0⟩,⟨2,0,2,0,3,0,0,2⟩] else []
      else
        if k = 15518 then [⟨1,2,2,0,0,2,0,2⟩] else []
  else
    if k < 15528 then
      if k < 15526 then
        if k = 15520 then [⟨2,2,0,0,0,2,3,0⟩,⟨2,0,3,0,0,2,0,2⟩,⟨2,0,2,2,0,0,1,2⟩] else []
      else
        if k = 15526 then [⟨3,0,0,2,0,2,0,2⟩,⟨2,2,0,0,1,2,0,2⟩] else []
    else
      if k < 15536 then
        if k = 15528 then [⟨2,2,0,0,2,0,1,2⟩] else []
      else
        if k = 15536 then [⟨2,2,1,0,0,0,2,2⟩] else []

def sevenPart23 (k : ℕ) : List Row :=
  if k < 16005 then
    if k < 15999 then
      if k < 15989 then
        if k = 15538 then [⟨3,0,2,0,0,0,2,2⟩] else []
      else
        if k = 15989 then [⟨0,0,2,3,2,2,0,0⟩] else []
    else
      if k < 16003 then
        if k = 15999 then [⟨0,2,0,2,2,3,0,0⟩] else []
      else
        if k = 16003 then [⟨0,1,2,2,2,0,2,0⟩] else []
  else
    if k < 16013 then
      if k < 16011 then
        if k = 16005 then [⟨0,2,0,3,2,0,2,0⟩] else []
      else
        if k = 16011 then [⟨0,2,2,0,2,1,2,0⟩] else []
    else
      if k < 16015 then
        if k = 16013 then [⟨0,2,2,1,0,2,2,0⟩,⟨0,2,2,0,2,2,0,1⟩] else []
      else
        if k = 16015 then [⟨0,3,0,2,0,2,2,0⟩] else []

def sevenPart24 (k : ℕ) : List Row :=
  if k < 16029 then
    if k < 16023 then
      if k < 16021 then
        if k = 16019 then [⟨2,0,0,2,2,1,2,0⟩] else []
      else
        if k = 16021 then [⟨2,0,0,3,0,2,2,0⟩,⟨2,0,0,2,2,2,0,1⟩,⟨0,2,2,2,0,0,2,1⟩,⟨0,2,2,1,2,0,0,2⟩] else []
    else
      if k < 16027 then
        if k = 16023 then [⟨0,3,0,2,2,0,0,2⟩,⟨0,2,2,2,0,1,0,2⟩] else []
      else
        if k = 16027 then [⟨2,1,0,0,2,2,2,0⟩,⟨2,0,2,0,0,3,2,0⟩] else []
  else
    if k < 16033 then
      if k < 16031 then
        if k = 16029 then [⟨2,0,0,3,2,0,0,2⟩] else []
      else
        if k = 16031 then [⟨0,3,2,0,0,2,0,2⟩] else []
    else
      if k < 16035 then
        if k = 16033 then [⟨2,0,2,0,2,0,2,1⟩] else []
      else
        if k = 16035 then [⟨2,0,2,0,2,1,0,2⟩] else []

def sevenPart25 (k : ℕ) : List Row :=
  if k < 16051 then
    if k < 16045 then
      if k < 16039 then
        if k = 16037 then [⟨2,0,2,1,0,2,0,2⟩] else []
      else
        if k = 16039 then [⟨2,1,0,2,0,2,0,2⟩] else []
    else
      if k < 16047 then
        if k = 16045 then [⟨2,2,0,0,0,2,2,1⟩,⟨2,0,2,2,0,0,0,3⟩] else []
      else
        if k = 16047 then [⟨2,2,0,0,0,3,0,2⟩] else []
  else
    if k < 16508 then
      if k < 16053 then
        if k = 16051 then [⟨2,1,2,0,0,0,2,2⟩] else []
      else
        if k = 16053 then [⟨2,2,0,1,0,0,2,2⟩,⟨2,2,0,0,2,0,0,3⟩] else []
    else
      if k < 16518 then
        if k = 16508 then [⟨0,0,2,2,3,2,0,0⟩] else []
      else
        if k = 16518 then [⟨0,0,3,2,2,0,2,0⟩] else []

def sevenPart26 (k : ℕ) : List Row :=
  if k < 16534 then
    if k < 16530 then
      if k < 16524 then
        if k = 16522 then [⟨0,2,0,2,2,2,1,0⟩] else []
      else
        if k = 16524 then [⟨0,2,0,2,3,0,2,0⟩] else []
    else
      if k < 16532 then
        if k = 16530 then [⟨0,2,1,2,0,2,2,0⟩] else []
      else
        if k = 16532 then [⟨1,0,2,2,0,2,2,0⟩,⟨0,2,2,0,1,2,2,0⟩] else []
  else
    if k < 16540 then
      if k < 16538 then
        if k = 16534 then [⟨0,2,2,0,2,0,3,0⟩] else []
      else
        if k = 16538 then [⟨0,2,1,2,2,0,0,2⟩] else []
    else
      if k < 16542 then
        if k = 16540 then [⟨2,0,0,2,1,2,2,0⟩,⟨1,2,0,0,2,2,2,0⟩,⟨1,0,2,2,2,0,0,2⟩,⟨0,2,2,0,3,0,0,2⟩] else []
      else
        if k = 16542 then [⟨2,0,1,0,2,2,2,0⟩,⟨2,0,0,2,2,0,3,0⟩] else []

def sevenPart27 (k : ℕ) : List Row :=
  if k < 16554 then
    if k < 16550 then
      if k < 16548 then
        if k = 16546 then [⟨0,2,3,0,0,2,0,2⟩,⟨0,2,2,2,0,0,1,2⟩] else []
      else
        if k = 16548 then [⟨2,0,0,2,3,0,0,2⟩] else []
    else
      if k < 16552 then
        if k = 16550 then [⟨2,0,2,0,0,2,3,0⟩] else []
      else
        if k = 16552 then [⟨1,2,0,2,0,2,0,2⟩] else []
  else
    if k < 16558 then
      if k < 16556 then
        if k = 16554 then [⟨2,0,1,2,0,2,0,2⟩] else []
      else
        if k = 16556 then [⟨2,0,2,0,1,2,0,2⟩] else []
    else
      if k < 16564 then
        if k = 16558 then [⟨2,0,2,0,2,0,1,2⟩] else []
      else
        if k = 16564 then [⟨3,0,0,0,2,2,0,2⟩,⟨1,2,2,0,0,0,2,2⟩] else []

def sevenPart28 (k : ℕ) : List Row :=
  if k < 17035 then
    if k < 16572 then
      if k < 16570 then
        if k = 16566 then [⟨2,0,3,0,0,0,2,2⟩] else []
      else
        if k = 16570 then [⟨2,2,0,0,0,2,1,2⟩] else []
    else
      if k < 17029 then
        if k = 16572 then [⟨3,0,0,2,0,0,2,2⟩,⟨2,2,0,0,1,0,2,2⟩] else []
      else
        if k = 17029 then [⟨0,0,2,2,2,3,0,0⟩] else []
  else
    if k < 17047 then
      if k < 17045 then
        if k = 17035 then [⟨0,0,2,3,2,0,2,0⟩] else []
      else
        if k = 17045 then [⟨0,2,0,2,2,1,2,0⟩,⟨0,1,2,2,0,2,2,0⟩] else []
    else
      if k < 17053 then
        if k = 17047 then [⟨0,2,0,3,0,2,2,0⟩,⟨0,2,0,2,2,2,0,1⟩] else []
      else
        if k = 17053 then [⟨0,3,0,0,2,2,2,0⟩,⟨0,2,2,0,0,3,2,0⟩,⟨0,1,2,2,2,0,0,2⟩] else []

def sevenPart29 (k : ℕ) : List Row :=
  if k < 17065 then
    if k < 17061 then
      if k < 17059 then
        if k = 17055 then [⟨0,2,0,3,2,0,0,2⟩] else []
      else
        if k = 17059 then [⟨2,0,0,1,2,2,2,0⟩,⟨0,2,2,0,2,0,2,1⟩] else []
    else
      if k < 17063 then
        if k = 17061 then [⟨2,0,0,2,0,3,2,0⟩,⟨0,2,2,0,2,1,0,2⟩] else []
      else
        if k = 17063 then [⟨0,2,2,1,0,2,0,2⟩] else []
  else
    if k < 17069 then
      if k < 17067 then
        if k = 17065 then [⟨0,3,0,2,0,2,0,2⟩] else []
      else
        if k = 17067 then [⟨2,0,0,2,2,0,2,1⟩] else []
    else
      if k < 17071 then
        if k = 17069 then [⟨2,0,0,2,2,1,0,2⟩] else []
      else
        if k = 17071 then [⟨2,0,0,3,0,2,0,2⟩,⟨0,2,2,2,0,0,0,3⟩] else []

def sevenPart30 (k : ℕ) : List Row :=
  if k < 17093 then
    if k < 17083 then
      if k < 17077 then
        if k = 17075 then [⟨2,0,2,0,0,2,2,1⟩] else []
      else
        if k = 17077 then [⟨2,1,0,0,2,2,0,2⟩,⟨2,0,2,0,0,3,0,2⟩,⟨0,3,2,0,0,0,2,2⟩] else []
    else
      if k < 17085 then
        if k = 17083 then [⟨2,0,2,1,0,0,2,2⟩,⟨2,0,2,0,2,0,0,3⟩] else []
      else
        if k = 17085 then [⟨2,1,0,2,0,0,2,2⟩] else []
  else
    if k < 17552 then
      if k < 17095 then
        if k = 17093 then [⟨2,2,0,0,0,1,2,2⟩] else []
      else
        if k = 17095 then [⟨2,2,0,0,0,2,0,3⟩] else []
    else
      if k < 17554 then
        if k = 17552 then [⟨0,0,2,2,2,2,1,0⟩] else []
      else
        if k = 17554 then [⟨0,0,2,2,3,0,2,0⟩] else []

def sevenPart31 (k : ℕ) : List Row :=
  if k < 17574 then
    if k < 17568 then
      if k < 17566 then
        if k = 17560 then [⟨0,0,3,2,0,2,2,0⟩] else []
      else
        if k = 17566 then [⟨0,2,0,2,1,2,2,0⟩] else []
    else
      if k < 17570 then
        if k = 17568 then [⟨0,2,1,0,2,2,2,0⟩,⟨0,2,0,2,2,0,3,0⟩,⟨0,0,3,2,2,0,0,2⟩] else []
      else
        if k = 17570 then [⟨1,0,2,0,2,2,2,0⟩] else []
  else
    if k < 17578 then
      if k < 17576 then
        if k = 17574 then [⟨0,2,0,2,3,0,0,2⟩] else []
      else
        if k = 17576 then [⟨0,2,2,0,0,2,3,0⟩] else []
    else
      if k < 17580 then
        if k = 17578 then [⟨2,0,0,0,3,2,2,0⟩] else []
      else
        if k = 17580 then [⟨0,2,1,2,0,2,0,2⟩] else []

def sevenPart32 (k : ℕ) : List Row :=
  if k < 17598 then
    if k < 17590 then
      if k < 17584 then
        if k = 17582 then [⟨1,0,2,2,0,2,0,2⟩,⟨0,2,2,0,1,2,0,2⟩] else []
      else
        if k = 17584 then [⟨2,0,0,2,0,2,3,0⟩,⟨0,2,2,0,2,0,1,2⟩] else []
    else
      if k < 17592 then
        if k = 17590 then [⟨2,0,0,2,1,2,0,2⟩,⟨1,2,0,0,2,2,0,2⟩] else []
      else
        if k = 17592 then [⟨2,0,1,0,2,2,0,2⟩,⟨2,0,0,2,2,0,1,2⟩,⟨0,2,3,0,0,0,2,2⟩] else []
  else
    if k < 17602 then
      if k < 17600 then
        if k = 17598 then [⟨1,2,0,2,0,0,2,2⟩] else []
      else
        if k = 17600 then [⟨2,0,2,0,0,2,1,2⟩,⟨2,0,1,2,0,0,2,2⟩] else []
    else
      if k < 17610 then
        if k = 17602 then [⟨2,0,2,0,1,0,2,2⟩] else []
      else
        if k = 17610 then [⟨3,0,0,0,2,0,2,2⟩] else []

def sevenPart33 (k : ℕ) : List Row :=
  if k < 18085 then
    if k < 18077 then
      if k < 18075 then
        if k = 17616 then [⟨2,2,0,0,0,0,3,2⟩] else []
      else
        if k = 18075 then [⟨0,0,2,2,2,1,2,0⟩] else []
    else
      if k < 18083 then
        if k = 18077 then [⟨0,0,2,3,0,2,2,0⟩,⟨0,0,2,2,2,2,0,1⟩] else []
      else
        if k = 18083 then [⟨0,1,2,0,2,2,2,0⟩] else []
  else
    if k < 18093 then
      if k < 18087 then
        if k = 18085 then [⟨0,2,0,1,2,2,2,0⟩,⟨0,0,2,3,2,0,0,2⟩] else []
      else
        if k = 18087 then [⟨0,2,0,2,0,3,2,0⟩] else []
    else
      if k < 18095 then
        if k = 18093 then [⟨0,2,0,2,2,0,2,1⟩] else []
      else
        if k = 18095 then [⟨0,2,0,2,2,1,0,2⟩,⟨0,1,2,2,0,2,0,2⟩] else []

def sevenPart34 (k : ℕ) : List Row :=
  if k < 18109 then
    if k < 18101 then
      if k < 18099 then
        if k = 18097 then [⟨0,2,0,3,0,2,0,2⟩] else []
      else
        if k = 18099 then [⟨2,0,0,0,2,3,2,0⟩] else []
    else
      if k < 18103 then
        if k = 18101 then [⟨0,2,2,0,0,2,2,1⟩] else []
      else
        if k = 18103 then [⟨0,3,0,0,2,2,0,2⟩,⟨0,2,2,0,0,3,0,2⟩] else []
  else
    if k < 18117 then
      if k < 18111 then
        if k = 18109 then [⟨2,0,0,2,0,2,2,1⟩,⟨2,0,0,1,2,2,0,2⟩,⟨0,2,2,1,0,0,2,2⟩,⟨0,2,2,0,2,0,0,3⟩] else []
      else
        if k = 18111 then [⟨2,0,0,2,0,3,0,2⟩,⟨0,3,0,2,0,0,2,2⟩] else []
    else
      if k < 18123 then
        if k = 18117 then [⟨2,0,0,3,0,0,2,2⟩,⟨2,0,0,2,2,0,0,3⟩] else []
      else
        if k = 18123 then [⟨2,1,0,0,2,0,2,2⟩,⟨2,0,2,0,0,1,2,2⟩] else []

def sevenPart35 (k : ℕ) : List Row :=
  if k < 18604 then
    if k < 18596 then
      if k < 18141 then
        if k = 18125 then [⟨2,0,2,0,0,2,0,3⟩] else []
      else
        if k = 18141 then [⟨2,2,0,0,0,0,2,3⟩] else []
    else
      if k < 18598 then
        if k = 18596 then [⟨0,0,2,2,1,2,2,0⟩] else []
      else
        if k = 18598 then [⟨0,0,3,0,2,2,2,0⟩,⟨0,0,2,2,2,0,3,0⟩] else []
  else
    if k < 18616 then
      if k < 18610 then
        if k = 18604 then [⟨1,0,0,2,2,2,2,0⟩,⟨0,2,0,0,3,2,2,0⟩,⟨0,0,2,2,3,0,0,2⟩] else []
      else
        if k = 18610 then [⟨0,2,0,2,0,2,3,0⟩,⟨0,0,3,2,0,2,0,2⟩] else []
    else
      if k < 18618 then
        if k = 18616 then [⟨0,2,0,2,1,2,0,2⟩] else []
      else
        if k = 18618 then [⟨0,2,1,0,2,2,0,2⟩,⟨0,2,0,2,2,0,1,2⟩] else []

def sevenPart36 (k : ℕ) : List Row :=
  if k < 18634 then
    if k < 18626 then
      if k < 18622 then
        if k = 18620 then [⟨1,0,2,0,2,2,0,2⟩] else []
      else
        if k = 18622 then [⟨2,0,0,0,2,2,3,0⟩] else []
    else
      if k < 18628 then
        if k = 18626 then [⟨0,2,2,0,0,2,1,2⟩,⟨0,2,1,2,0,0,2,2⟩] else []
      else
        if k = 18628 then [⟨2,0,0,0,3,2,0,2⟩,⟨1,0,2,2,0,0,2,2⟩,⟨0,2,2,0,1,0,2,2⟩] else []
  else
    if k < 18638 then
      if k < 18636 then
        if k = 18634 then [⟨2,0,0,2,0,2,1,2⟩] else []
      else
        if k = 18636 then [⟨2,0,0,2,1,0,2,2⟩,⟨1,2,0,0,2,0,2,2⟩] else []
    else
      if k < 18646 then
        if k = 18638 then [⟨2,0,1,0,2,0,2,2⟩] else []
      else
        if k = 18646 then [⟨2,0,2,0,0,0,3,2⟩] else []

def sevenPart37 (k : ℕ) : List Row :=
  if k < 19125 then
    if k < 19117 then
      if k < 19115 then
        if k = 18652 then [⟨3,0,0,0,0,2,2,2⟩] else []
      else
        if k = 19115 then [⟨0,0,2,1,2,2,2,0⟩] else []
    else
      if k < 19123 then
        if k = 19117 then [⟨0,1,0,2,2,2,2,0⟩,⟨0,0,2,2,0,3,2,0⟩] else []
      else
        if k = 19123 then [⟨0,0,2,2,2,0,2,1⟩] else []
  else
    if k < 19133 then
      if k < 19127 then
        if k = 19125 then [⟨0,2,0,0,2,3,2,0⟩,⟨0,0,2,2,2,1,0,2⟩] else []
      else
        if k = 19127 then [⟨0,0,2,3,0,2,0,2⟩] else []
    else
      if k < 19135 then
        if k = 19133 then [⟨0,1,2,0,2,2,0,2⟩] else []
      else
        if k = 19135 then [⟨0,2,0,2,0,2,2,1⟩,⟨0,2,0,1,2,2,0,2⟩] else []

def sevenPart38 (k : ℕ) : List Row :=
  if k < 19149 then
    if k < 19143 then
      if k < 19141 then
        if k = 19137 then [⟨0,2,0,2,0,3,0,2⟩] else []
      else
        if k = 19141 then [⟨0,1,2,2,0,0,2,2⟩] else []
    else
      if k < 19147 then
        if k = 19143 then [⟨0,2,0,3,0,0,2,2⟩,⟨0,2,0,2,2,0,0,3⟩] else []
      else
        if k = 19147 then [⟨2,0,0,0,2,2,2,1⟩] else []
  else
    if k < 19155 then
      if k < 19151 then
        if k = 19149 then [⟨2,0,0,0,2,3,0,2⟩,⟨0,3,0,0,2,0,2,2⟩,⟨0,2,2,0,0,1,2,2⟩] else []
      else
        if k = 19151 then [⟨0,2,2,0,0,2,0,3⟩] else []
    else
      if k < 19157 then
        if k = 19155 then [⟨2,0,0,1,2,0,2,2⟩] else []
      else
        if k = 19157 then [⟨2,0,0,2,0,1,2,2⟩] else []

def sevenPart39 (k : ℕ) : List Row :=
  if k < 19634 then
    if k < 19171 then
      if k < 19165 then
        if k = 19159 then [⟨2,0,0,2,0,2,0,3⟩] else []
      else
        if k = 19165 then [⟨2,1,0,0,0,2,2,2⟩] else []
    else
      if k < 19632 then
        if k = 19171 then [⟨2,0,2,0,0,0,2,3⟩] else []
      else
        if k = 19632 then [⟨0,0,1,2,2,2,2,0⟩] else []
  else
    if k < 19646 then
      if k < 19640 then
        if k = 19634 then [⟨0,0,2,0,3,2,2,0⟩] else []
      else
        if k = 19640 then [⟨0,0,2,2,0,2,3,0⟩] else []
    else
      if k < 19648 then
        if k = 19646 then [⟨0,0,2,2,1,2,0,2⟩] else []
      else
        if k = 19648 then [⟨0,2,0,0,2,2,3,0⟩,⟨0,0,3,0,2,2,0,2⟩,⟨0,0,2,2,2,0,1,2⟩] else []

def sevenPart40 (k : ℕ) : List Row :=
  if k < 19664 then
    if k < 19660 then
      if k < 19656 then
        if k = 19654 then [⟨1,0,0,2,2,2,0,2⟩,⟨0,2,0,0,3,2,0,2⟩] else []
      else
        if k = 19656 then [⟨0,0,3,2,0,0,2,2⟩] else []
    else
      if k < 19662 then
        if k = 19660 then [⟨0,2,0,2,0,2,1,2⟩] else []
      else
        if k = 19662 then [⟨0,2,0,2,1,0,2,2⟩] else []
  else
    if k < 19672 then
      if k < 19666 then
        if k = 19664 then [⟨0,2,1,0,2,0,2,2⟩] else []
      else
        if k = 19666 then [⟨1,0,2,0,2,0,2,2⟩] else []
    else
      if k < 19674 then
        if k = 19672 then [⟨2,0,0,0,2,2,1,2⟩,⟨0,2,2,0,0,0,3,2⟩] else []
      else
        if k = 19674 then [⟨2,0,0,0,3,0,2,2⟩] else []

def sevenPart41 (k : ℕ) : List Row :=
  if k < 20165 then
    if k < 20149 then
      if k < 19680 then
        if k = 19678 then [⟨1,2,0,0,0,2,2,2⟩] else []
      else
        if k = 19680 then [⟨2,0,1,0,0,2,2,2⟩,⟨2,0,0,2,0,0,3,2⟩] else []
    else
      if k < 20155 then
        if k = 20149 then [⟨0,0,0,3,2,2,2,0⟩] else []
      else
        if k = 20155 then [⟨0,0,2,0,2,3,2,0⟩] else []
  else
    if k < 20173 then
      if k < 20167 then
        if k = 20165 then [⟨0,0,2,2,0,2,2,1⟩,⟨0,0,2,1,2,2,0,2⟩] else []
      else
        if k = 20167 then [⟨0,1,0,2,2,2,0,2⟩,⟨0,0,2,2,0,3,0,2⟩] else []
    else
      if k < 20175 then
        if k = 20173 then [⟨0,2,0,0,2,2,2,1⟩,⟨0,0,2,3,0,0,2,2⟩,⟨0,0,2,2,2,0,0,3⟩] else []
      else
        if k = 20175 then [⟨0,2,0,0,2,3,0,2⟩] else []

def sevenPart42 (k : ℕ) : List Row :=
  if k < 20191 then
    if k < 20183 then
      if k < 20181 then
        if k = 20179 then [⟨0,1,2,0,2,0,2,2⟩] else []
      else
        if k = 20181 then [⟨0,2,0,1,2,0,2,2⟩] else []
    else
      if k < 20185 then
        if k = 20183 then [⟨0,2,0,2,0,1,2,2⟩] else []
      else
        if k = 20185 then [⟨0,2,0,2,0,2,0,3⟩] else []
  else
    if k < 20197 then
      if k < 20195 then
        if k = 20191 then [⟨0,3,0,0,0,2,2,2⟩] else []
      else
        if k = 20195 then [⟨2,0,0,0,2,1,2,2⟩] else []
    else
      if k < 20205 then
        if k = 20197 then [⟨2,0,0,1,0,2,2,2⟩,⟨2,0,0,0,2,2,0,3⟩,⟨0,2,2,0,0,0,2,3⟩] else []
      else
        if k = 20205 then [⟨2,0,0,2,0,0,2,3⟩] else []

def sevenPart43 (k : ℕ) : List Row :=
  if k < 20690 then
    if k < 20682 then
      if k < 20678 then
        if k = 20668 then [⟨0,0,0,2,3,2,2,0⟩] else []
      else
        if k = 20678 then [⟨0,0,2,0,2,2,3,0⟩] else []
    else
      if k < 20684 then
        if k = 20682 then [⟨0,0,1,2,2,2,0,2⟩] else []
      else
        if k = 20684 then [⟨0,0,2,0,3,2,0,2⟩] else []
  else
    if k < 20694 then
      if k < 20692 then
        if k = 20690 then [⟨0,0,2,2,0,2,1,2⟩] else []
      else
        if k = 20692 then [⟨0,0,2,2,1,0,2,2⟩] else []
    else
      if k < 20698 then
        if k = 20694 then [⟨0,0,3,0,2,0,2,2⟩] else []
      else
        if k = 20698 then [⟨0,2,0,0,2,2,1,2⟩] else []

def sevenPart44 (k : ℕ) : List Row :=
  if k < 20718 then
    if k < 20708 then
      if k < 20706 then
        if k = 20700 then [⟨1,0,0,2,2,0,2,2⟩,⟨0,2,0,0,3,0,2,2⟩] else []
      else
        if k = 20706 then [⟨0,2,1,0,0,2,2,2⟩,⟨0,2,0,2,0,0,3,2⟩] else []
    else
      if k < 20716 then
        if k = 20708 then [⟨1,0,2,0,0,2,2,2⟩] else []
      else
        if k = 20716 then [⟨2,0,0,0,1,2,2,2⟩] else []
  else
    if k < 21199 then
      if k < 21189 then
        if k = 20718 then [⟨2,0,0,0,2,0,3,2⟩] else []
      else
        if k = 21189 then [⟨0,0,0,2,2,3,2,0⟩] else []
    else
      if k < 21203 then
        if k = 21199 then [⟨0,0,0,3,2,2,0,2⟩] else []
      else
        if k = 21203 then [⟨0,0,2,0,2,2,2,1⟩] else []

def sevenPart45 (k : ℕ) : List Row :=
  if k < 21221 then
    if k < 21213 then
      if k < 21211 then
        if k = 21205 then [⟨0,0,2,0,2,3,0,2⟩] else []
      else
        if k = 21211 then [⟨0,0,2,1,2,0,2,2⟩] else []
    else
      if k < 21215 then
        if k = 21213 then [⟨0,1,0,2,2,0,2,2⟩,⟨0,0,2,2,0,1,2,2⟩] else []
      else
        if k = 21215 then [⟨0,0,2,2,0,2,0,3⟩] else []
  else
    if k < 21231 then
      if k < 21223 then
        if k = 21221 then [⟨0,2,0,0,2,1,2,2⟩,⟨0,1,2,0,0,2,2,2⟩] else []
      else
        if k = 21223 then [⟨0,2,0,1,0,2,2,2⟩,⟨0,2,0,0,2,2,0,3⟩] else []
    else
      if k < 21237 then
        if k = 21231 then [⟨0,2,0,2,0,0,2,3⟩] else []
      else
        if k = 21237 then [⟨2,0,0,0,0,3,2,2⟩] else []

def sevenPart46 (k : ℕ) : List Row :=
  if k < 21730 then
    if k < 21718 then
      if k < 21712 then
        if k = 21243 then [⟨2,0,0,0,2,0,2,3⟩] else []
      else
        if k = 21712 then [⟨0,0,0,2,2,2,3,0⟩] else []
    else
      if k < 21728 then
        if k = 21718 then [⟨0,0,0,2,3,2,0,2⟩] else []
      else
        if k = 21728 then [⟨0,0,2,0,2,2,1,2⟩,⟨0,0,1,2,2,0,2,2⟩] else []
  else
    if k < 21742 then
      if k < 21736 then
        if k = 21730 then [⟨0,0,2,0,3,0,2,2⟩] else []
      else
        if k = 21736 then [⟨0,0,3,0,0,2,2,2⟩,⟨0,0,2,2,0,0,3,2⟩] else []
    else
      if k < 21744 then
        if k = 21742 then [⟨1,0,0,2,0,2,2,2⟩,⟨0,2,0,0,1,2,2,2⟩] else []
      else
        if k = 21744 then [⟨0,2,0,0,2,0,3,2⟩] else []

def sevenPart47 (k : ℕ) : List Row :=
  if k < 22251 then
    if k < 22239 then
      if k < 22237 then
        if k = 21760 then [⟨2,0,0,0,0,2,3,2⟩] else []
      else
        if k = 22237 then [⟨0,0,0,2,2,2,2,1⟩] else []
    else
      if k < 22245 then
        if k = 22239 then [⟨0,0,0,2,2,3,0,2⟩] else []
      else
        if k = 22245 then [⟨0,0,0,3,2,0,2,2⟩] else []
  else
    if k < 22255 then
      if k < 22253 then
        if k = 22251 then [⟨0,0,2,0,2,1,2,2⟩] else []
      else
        if k = 22253 then [⟨0,0,2,1,0,2,2,2⟩,⟨0,0,2,0,2,2,0,3⟩] else []
    else
      if k < 22261 then
        if k = 22255 then [⟨0,1,0,2,0,2,2,2⟩] else []
      else
        if k = 22261 then [⟨0,0,2,2,0,0,2,3⟩] else []

def sevenPart48 (k : ℕ) : List Row :=
  if k < 22764 then
    if k < 22285 then
      if k < 22269 then
        if k = 22263 then [⟨0,2,0,0,0,3,2,2⟩] else []
      else
        if k = 22269 then [⟨0,2,0,0,2,0,2,3⟩] else []
    else
      if k < 22762 then
        if k = 22285 then [⟨2,0,0,0,0,2,2,3⟩] else []
      else
        if k = 22762 then [⟨0,0,0,2,2,2,1,2⟩] else []
  else
    if k < 22772 then
      if k < 22770 then
        if k = 22764 then [⟨0,0,0,2,3,0,2,2⟩] else []
      else
        if k = 22770 then [⟨0,0,1,2,0,2,2,2⟩] else []
    else
      if k < 22774 then
        if k = 22772 then [⟨0,0,2,0,1,2,2,2⟩] else []
      else
        if k = 22774 then [⟨0,0,2,0,2,0,3,2⟩] else []

def sevenPart49 (k : ℕ) : List Row :=
  if k < 23293 then
    if k < 23285 then
      if k < 22786 then
        if k = 22780 then [⟨1,0,0,0,2,2,2,2⟩] else []
      else
        if k = 22786 then [⟨0,2,0,0,0,2,3,2⟩] else []
    else
      if k < 23287 then
        if k = 23285 then [⟨0,0,0,2,2,1,2,2⟩] else []
      else
        if k = 23287 then [⟨0,0,0,3,0,2,2,2⟩,⟨0,0,0,2,2,2,0,3⟩] else []
  else
    if k < 23311 then
      if k < 23299 then
        if k = 23293 then [⟨0,1,0,0,2,2,2,2⟩,⟨0,0,2,0,0,3,2,2⟩] else []
      else
        if k = 23299 then [⟨0,0,2,0,2,0,2,3⟩] else []
    else
      if k < 23806 then
        if k = 23311 then [⟨0,2,0,0,0,2,2,3⟩] else []
      else
        if k = 23806 then [⟨0,0,0,2,1,2,2,2⟩] else []

def sevenPart50 (k : ℕ) : List Row :=
  if k < 24333 then
    if k < 24325 then
      if k < 23816 then
        if k = 23808 then [⟨0,0,1,0,2,2,2,2⟩,⟨0,0,0,2,2,0,3,2⟩] else []
      else
        if k = 23816 then [⟨0,0,2,0,0,2,3,2⟩] else []
    else
      if k < 24327 then
        if k = 24325 then [⟨0,0,0,1,2,2,2,2⟩] else []
      else
        if k = 24327 then [⟨0,0,0,2,0,3,2,2⟩] else []
  else
    if k < 24844 then
      if k < 24341 then
        if k = 24333 then [⟨0,0,0,2,2,0,2,3⟩] else []
      else
        if k = 24341 then [⟨0,0,2,0,0,2,2,3⟩] else []
    else
      if k < 24850 then
        if k = 24844 then [⟨0,0,0,0,3,2,2,2⟩] else []
      else
        if k = 24850 then [⟨0,0,0,2,0,2,3,2⟩] else []

def sevenPart51 (k : ℕ) : List Row :=
  if k < 103082 then
    if k < 25888 then
      if k < 25375 then
        if k = 25365 then [⟨0,0,0,0,2,3,2,2⟩] else []
      else
        if k = 25375 then [⟨0,0,0,2,0,2,2,3⟩] else []
    else
      if k < 26413 then
        if k = 25888 then [⟨0,0,0,0,2,2,3,2⟩] else []
      else
        if k = 26413 then [⟨0,0,0,0,2,2,2,3⟩] else []
  else
    if k < 104108 then
      if k < 103595 then
        if k = 103082 then [⟨5,2,2,0,0,0,0,0⟩] else []
      else
        if k = 103595 then [⟨4,3,2,0,0,0,0,0⟩] else []
    else
      if k < 104110 then
        if k = 104108 then [⟨3,4,2,0,0,0,0,0⟩] else []
      else
        if k = 104110 then [⟨4,2,3,0,0,0,0,0⟩] else []

def sevenPart52 (k : ℕ) : List Row :=
  if k < 104629 then
    if k < 104623 then
      if k < 104621 then
        if k = 104116 then [⟨5,2,0,2,0,0,0,0⟩] else []
      else
        if k = 104621 then [⟨2,5,2,0,0,0,0,0⟩] else []
    else
      if k < 104627 then
        if k = 104623 then [⟨3,3,3,0,0,0,0,0⟩] else []
      else
        if k = 104627 then [⟨4,2,2,1,0,0,0,0⟩] else []
  else
    if k < 105138 then
      if k < 105136 then
        if k = 104629 then [⟨4,3,0,2,0,0,0,0⟩] else []
      else
        if k = 105136 then [⟨2,4,3,0,0,0,0,0⟩] else []
    else
      if k < 105140 then
        if k = 105138 then [⟨3,2,4,0,0,0,0,0⟩] else []
      else
        if k = 105140 then [⟨3,3,2,1,0,0,0,0⟩] else []

def sevenPart53 (k : ℕ) : List Row :=
  if k < 105651 then
    if k < 105146 then
      if k < 105144 then
        if k = 105142 then [⟨3,4,0,2,0,0,0,0⟩] else []
      else
        if k = 105144 then [⟨4,2,1,2,0,0,0,0⟩] else []
    else
      if k < 105154 then
        if k = 105146 then [⟨5,0,2,2,0,0,0,0⟩,⟨4,2,2,0,1,0,0,0⟩] else []
      else
        if k = 105154 then [⟨5,2,0,0,2,0,0,0⟩] else []
  else
    if k < 105655 then
      if k < 105653 then
        if k = 105651 then [⟨2,3,4,0,0,0,0,0⟩] else []
      else
        if k = 105653 then [⟨2,4,2,1,0,0,0,0⟩] else []
    else
      if k < 105657 then
        if k = 105655 then [⟨3,2,3,1,0,0,0,0⟩,⟨2,5,0,2,0,0,0,0⟩] else []
      else
        if k = 105657 then [⟨3,3,1,2,0,0,0,0⟩] else []

def sevenPart54 (k : ℕ) : List Row :=
  if k < 106168 then
    if k < 105667 then
      if k < 105661 then
        if k = 105659 then [⟨4,1,2,2,0,0,0,0⟩,⟨3,3,2,0,1,0,0,0⟩] else []
      else
        if k = 105661 then [⟨4,2,0,3,0,0,0,0⟩] else []
    else
      if k < 106166 then
        if k = 105667 then [⟨4,3,0,0,2,0,0,0⟩,⟨4,2,2,0,0,1,0,0⟩] else []
      else
        if k = 106166 then [⟨2,2,5,0,0,0,0,0⟩] else []
  else
    if k < 106172 then
      if k < 106170 then
        if k = 106168 then [⟨2,3,3,1,0,0,0,0⟩] else []
      else
        if k = 106170 then [⟨2,4,1,2,0,0,0,0⟩] else []
    else
      if k < 106174 then
        if k = 106172 then [⟨2,4,2,0,1,0,0,0⟩] else []
      else
        if k = 106174 then [⟨4,0,3,2,0,0,0,0⟩,⟨3,3,0,3,0,0,0,0⟩,⟨3,2,3,0,1,0,0,0⟩] else []

def sevenPart55 (k : ℕ) : List Row :=
  if k < 106196 then
    if k < 106184 then
      if k < 106182 then
        if k = 106180 then [⟨4,2,0,2,1,0,0,0⟩,⟨3,4,0,0,2,0,0,0⟩,⟨3,3,2,0,0,1,0,0⟩] else []
      else
        if k = 106182 then [⟨4,2,1,0,2,0,0,0⟩] else []
    else
      if k < 106190 then
        if k = 106184 then [⟨5,0,2,0,2,0,0,0⟩] else []
      else
        if k = 106190 then [⟨4,2,2,0,0,0,1,0⟩] else []
  else
    if k < 106687 then
      if k < 106683 then
        if k = 106196 then [⟨5,2,0,0,0,2,0,0⟩] else []
      else
        if k = 106683 then [⟨2,2,4,1,0,0,0,0⟩] else []
    else
      if k < 106689 then
        if k = 106687 then [⟨3,1,3,2,0,0,0,0⟩,⟨2,4,0,3,0,0,0,0⟩,⟨2,3,3,0,1,0,0,0⟩] else []
      else
        if k = 106689 then [⟨3,2,1,3,0,0,0,0⟩] else []

def sevenPart56 (k : ℕ) : List Row :=
  if k < 106699 then
    if k < 106695 then
      if k < 106693 then
        if k = 106691 then [⟨4,0,2,3,0,0,0,0⟩,⟨3,2,2,1,1,0,0,0⟩] else []
      else
        if k = 106693 then [⟨3,3,0,2,1,0,0,0⟩,⟨2,5,0,0,2,0,0,0⟩,⟨2,4,2,0,0,1,0,0⟩] else []
    else
      if k < 106697 then
        if k = 106695 then [⟨3,3,1,0,2,0,0,0⟩,⟨3,2,3,0,0,1,0,0⟩] else []
      else
        if k = 106697 then [⟨4,1,2,0,2,0,0,0⟩] else []
  else
    if k < 106703 then
      if k < 106701 then
        if k = 106699 then [⟨4,2,0,1,2,0,0,0⟩] else []
      else
        if k = 106701 then [⟨4,2,0,2,0,1,0,0⟩] else []
    else
      if k < 106709 then
        if k = 106703 then [⟨3,3,2,0,0,0,1,0⟩] else []
      else
        if k = 106709 then [⟨4,3,0,0,0,2,0,0⟩] else []

def sevenPart57 (k : ℕ) : List Row :=
  if k < 107206 then
    if k < 107202 then
      if k < 107198 then
        if k = 106715 then [⟨4,2,2,0,0,0,0,1⟩] else []
      else
        if k = 107198 then [⟨1,4,2,2,0,0,0,0⟩] else []
    else
      if k < 107204 then
        if k = 107202 then [⟨3,0,4,2,0,0,0,0⟩,⟨2,3,1,3,0,0,0,0⟩,⟨2,2,4,0,1,0,0,0⟩] else []
      else
        if k = 107204 then [⟨3,1,2,3,0,0,0,0⟩,⟨2,3,2,1,1,0,0,0⟩] else []
  else
    if k < 107210 then
      if k < 107208 then
        if k = 107206 then [⟨3,2,0,4,0,0,0,0⟩,⟨2,4,0,2,1,0,0,0⟩] else []
      else
        if k = 107208 then [⟨3,2,1,2,1,0,0,0⟩,⟨2,4,1,0,2,0,0,0⟩,⟨2,3,3,0,0,1,0,0⟩] else []
    else
      if k < 107212 then
        if k = 107210 then [⟨4,0,2,2,1,0,0,0⟩] else []
      else
        if k = 107212 then [⟨4,0,3,0,2,0,0,0⟩,⟨3,3,0,1,2,0,0,0⟩,⟨3,2,2,1,0,1,0,0⟩] else []

def sevenPart58 (k : ℕ) : List Row :=
  if k < 107224 then
    if k < 107218 then
      if k < 107216 then
        if k = 107214 then [⟨3,3,0,2,0,1,0,0⟩] else []
      else
        if k = 107216 then [⟨2,4,2,0,0,0,1,0⟩] else []
    else
      if k < 107222 then
        if k = 107218 then [⟨5,0,0,2,2,0,0,0⟩,⟨4,2,0,0,3,0,0,0⟩,⟨3,2,3,0,0,0,1,0⟩] else []
      else
        if k = 107222 then [⟨3,4,0,0,0,2,0,0⟩] else []
  else
    if k < 107228 then
      if k < 107226 then
        if k = 107224 then [⟨4,2,1,0,0,2,0,0⟩,⟨4,2,0,2,0,0,1,0⟩] else []
      else
        if k = 107226 then [⟨5,0,2,0,0,2,0,0⟩] else []
    else
      if k < 107242 then
        if k = 107228 then [⟨3,3,2,0,0,0,0,1⟩] else []
      else
        if k = 107242 then [⟨5,2,0,0,0,0,2,0⟩] else []

def sevenPart59 (k : ℕ) : List Row :=
  if k < 107721 then
    if k < 107715 then
      if k < 107713 then
        if k = 107711 then [⟨0,5,2,2,0,0,0,0⟩] else []
      else
        if k = 107713 then [⟨1,3,3,2,0,0,0,0⟩] else []
    else
      if k < 107719 then
        if k = 107715 then [⟨2,1,4,2,0,0,0,0⟩] else []
      else
        if k = 107719 then [⟨3,0,3,3,0,0,0,0⟩,⟨2,3,0,4,0,0,0,0⟩,⟨2,2,3,1,1,0,0,0⟩] else []
  else
    if k < 107725 then
      if k < 107723 then
        if k = 107721 then [⟨2,3,1,2,1,0,0,0⟩] else []
      else
        if k = 107723 then [⟨3,1,2,2,1,0,0,0⟩,⟨2,2,4,0,0,1,0,0⟩] else []
    else
      if k < 107727 then
        if k = 107725 then [⟨3,2,0,3,1,0,0,0⟩,⟨3,1,3,0,2,0,0,0⟩,⟨2,4,0,1,2,0,0,0⟩,⟨2,3,2,1,0,1,0,0⟩] else []
      else
        if k = 107727 then [⟨3,2,1,1,2,0,0,0⟩,⟨2,4,0,2,0,1,0,0⟩] else []

def sevenPart60 (k : ℕ) : List Row :=
  if k < 107739 then
    if k < 107735 then
      if k < 107731 then
        if k = 107729 then [⟨4,0,2,1,2,0,0,0⟩,⟨3,2,1,2,0,1,0,0⟩] else []
      else
        if k = 107731 then [⟨4,1,0,2,2,0,0,0⟩,⟨3,3,0,0,3,0,0,0⟩,⟨4,0,2,2,0,1,0,0⟩,⟨3,2,2,0,1,1,0,0⟩,⟨2,3,3,0,0,0,1,0⟩] else []
    else
      if k < 107737 then
        if k = 107735 then [⟨2,5,0,0,0,2,0,0⟩,⟨3,2,2,1,0,0,1,0⟩] else []
      else
        if k = 107737 then [⟨3,3,1,0,0,2,0,0⟩,⟨3,3,0,2,0,0,1,0⟩] else []
  else
    if k < 107743 then
      if k < 107741 then
        if k = 107739 then [⟨4,2,0,0,2,1,0,0⟩,⟨4,1,2,0,0,2,0,0⟩] else []
      else
        if k = 107741 then [⟨4,2,0,1,0,2,0,0⟩,⟨2,4,2,0,0,0,0,1⟩] else []
    else
      if k < 107749 then
        if k = 107743 then [⟨3,2,3,0,0,0,0,1⟩] else []
      else
        if k = 107749 then [⟨4,2,0,2,0,0,0,1⟩] else []

def sevenPart61 (k : ℕ) : List Row :=
  if k < 108232 then
    if k < 108228 then
      if k < 108226 then
        if k = 107755 then [⟨4,3,0,0,0,0,2,0⟩] else []
      else
        if k = 108226 then [⟨0,4,3,2,0,0,0,0⟩] else []
    else
      if k < 108230 then
        if k = 108228 then [⟨1,2,4,2,0,0,0,0⟩] else []
      else
        if k = 108230 then [⟨2,0,5,2,0,0,0,0⟩,⟨1,3,2,3,0,0,0,0⟩] else []
  else
    if k < 108236 then
      if k < 108234 then
        if k = 108232 then [⟨2,1,3,3,0,0,0,0⟩] else []
      else
        if k = 108234 then [⟨2,2,1,4,0,0,0,0⟩] else []
    else
      if k < 108238 then
        if k = 108236 then [⟨3,0,2,4,0,0,0,0⟩,⟨1,4,2,0,2,0,0,0⟩] else []
      else
        if k = 108238 then [⟨3,0,3,2,1,0,0,0⟩,⟨2,3,0,3,1,0,0,0⟩] else []

def sevenPart62 (k : ℕ) : List Row :=
  if k < 108248 then
    if k < 108244 then
      if k < 108242 then
        if k = 108240 then [⟨3,0,4,0,2,0,0,0⟩,⟨2,3,1,1,2,0,0,0⟩,⟨2,2,3,1,0,1,0,0⟩] else []
      else
        if k = 108242 then [⟨3,1,2,1,2,0,0,0⟩,⟨2,3,1,2,0,1,0,0⟩] else []
    else
      if k < 108246 then
        if k = 108244 then [⟨2,4,0,0,3,0,0,0⟩,⟨3,1,2,2,0,1,0,0⟩,⟨2,3,2,0,1,1,0,0⟩] else []
      else
        if k = 108246 then [⟨4,0,1,2,2,0,0,0⟩,⟨3,2,1,0,3,0,0,0⟩,⟨3,2,0,3,0,1,0,0⟩,⟨2,2,4,0,0,0,1,0⟩] else []
  else
    if k < 108252 then
      if k < 108250 then
        if k = 108248 then [⟨4,0,2,0,3,0,0,0⟩,⟨2,3,2,1,0,0,1,0⟩] else []
      else
        if k = 108250 then [⟨2,4,1,0,0,2,0,0⟩,⟨2,4,0,2,0,0,1,0⟩] else []
    else
      if k < 108254 then
        if k = 108252 then [⟨3,3,0,0,2,1,0,0⟩,⟨3,2,1,2,0,0,1,0⟩] else []
      else
        if k = 108254 then [⟨4,0,3,0,0,2,0,0⟩,⟨3,3,0,1,0,2,0,0⟩,⟨4,0,2,2,0,0,1,0⟩,⟨3,2,2,0,1,0,1,0⟩] else []

def sevenPart63 (k : ℕ) : List Row :=
  if k < 108270 then
    if k < 108262 then
      if k < 108260 then
        if k = 108256 then [⟨2,3,3,0,0,0,0,1⟩] else []
      else
        if k = 108260 then [⟨5,0,0,2,0,2,0,0⟩,⟨4,2,0,0,1,2,0,0⟩,⟨3,2,2,1,0,0,0,1⟩] else []
    else
      if k < 108268 then
        if k = 108262 then [⟨4,2,0,0,2,0,1,0⟩,⟨3,3,0,2,0,0,0,1⟩] else []
      else
        if k = 108268 then [⟨3,4,0,0,0,0,2,0⟩] else []
  else
    if k < 108292 then
      if k < 108272 then
        if k = 108270 then [⟨4,2,1,0,0,0,2,0⟩] else []
      else
        if k = 108272 then [⟨5,0,2,0,0,0,2,0⟩] else []
    else
      if k < 108741 then
        if k = 108292 then [⟨5,2,0,0,0,0,0,2⟩] else []
      else
        if k = 108741 then [⟨0,3,4,2,0,0,0,0⟩] else []

def sevenPart64 (k : ℕ) : List Row :=
  if k < 108751 then
    if k < 108747 then
      if k < 108745 then
        if k = 108743 then [⟨0,4,2,3,0,0,0,0⟩] else []
      else
        if k = 108745 then [⟨1,2,3,3,0,0,0,0⟩] else []
    else
      if k < 108749 then
        if k = 108747 then [⟨2,0,4,3,0,0,0,0⟩] else []
      else
        if k = 108749 then [⟨2,1,2,4,0,0,0,0⟩,⟨1,3,2,2,1,0,0,0⟩,⟨0,5,2,0,2,0,0,0⟩] else []
  else
    if k < 108755 then
      if k < 108753 then
        if k = 108751 then [⟨2,2,0,5,0,0,0,0⟩,⟨2,1,3,2,1,0,0,0⟩,⟨1,3,3,0,2,0,0,0⟩] else []
      else
        if k = 108753 then [⟨2,2,1,3,1,0,0,0⟩,⟨2,1,4,0,2,0,0,0⟩] else []
    else
      if k < 108757 then
        if k = 108755 then [⟨3,0,2,3,1,0,0,0⟩] else []
      else
        if k = 108757 then [⟨3,0,3,1,2,0,0,0⟩] else []

def sevenPart65 (k : ℕ) : List Row :=
  if k < 108767 then
    if k < 108763 then
      if k < 108761 then
        if k = 108759 then [⟨3,1,1,2,2,0,0,0⟩,⟨2,3,1,0,3,0,0,0⟩,⟨3,0,3,2,0,1,0,0⟩,⟨2,3,0,3,0,1,0,0⟩,⟨2,2,3,0,1,1,0,0⟩] else []
      else
        if k = 108761 then [⟨3,1,2,0,3,0,0,0⟩] else []
    else
      if k < 108765 then
        if k = 108763 then [⟨4,0,0,3,2,0,0,0⟩,⟨3,2,0,1,3,0,0,0⟩,⟨2,2,3,1,0,0,1,0⟩] else []
      else
        if k = 108765 then [⟨3,2,0,2,1,1,0,0⟩,⟨2,4,0,0,2,1,0,0⟩,⟨2,3,1,2,0,0,1,0⟩] else []
  else
    if k < 108771 then
      if k < 108769 then
        if k = 108767 then [⟨3,2,1,0,2,1,0,0⟩,⟨3,1,3,0,0,2,0,0⟩,⟨2,4,0,1,0,2,0,0⟩,⟨3,1,2,2,0,0,1,0⟩,⟨2,3,2,0,1,0,1,0⟩] else []
      else
        if k = 108769 then [⟨4,0,2,0,2,1,0,0⟩,⟨3,2,1,1,0,2,0,0⟩,⟨3,2,0,3,0,0,1,0⟩] else []
    else
      if k < 108773 then
        if k = 108771 then [⟨4,0,2,1,0,2,0,0⟩,⟨2,2,4,0,0,0,0,1⟩] else []
      else
        if k = 108773 then [⟨4,1,0,2,0,2,0,0⟩,⟨3,3,0,0,1,2,0,0⟩,⟨2,3,2,1,0,0,0,1⟩] else []

def sevenPart66 (k : ℕ) : List Row :=
  if k < 108783 then
    if k < 108779 then
      if k < 108777 then
        if k = 108775 then [⟨3,3,0,0,2,0,1,0⟩,⟨3,2,2,0,0,1,1,0⟩,⟨2,4,0,2,0,0,0,1⟩] else []
      else
        if k = 108777 then [⟨3,2,1,2,0,0,0,1⟩] else []
    else
      if k < 108781 then
        if k = 108779 then [⟨4,0,2,2,0,0,0,1⟩,⟨3,2,2,0,1,0,0,1⟩] else []
      else
        if k = 108781 then [⟨4,2,0,0,0,3,0,0⟩,⟨2,5,0,0,0,0,2,0⟩] else []
  else
    if k < 108787 then
      if k < 108785 then
        if k = 108783 then [⟨3,3,1,0,0,0,2,0⟩] else []
      else
        if k = 108785 then [⟨4,1,2,0,0,0,2,0⟩] else []
    else
      if k < 108805 then
        if k = 108787 then [⟨4,2,0,1,0,0,2,0⟩,⟨4,2,0,0,2,0,0,1⟩] else []
      else
        if k = 108805 then [⟨4,3,0,0,0,0,0,2⟩] else []

def sevenPart67 (k : ℕ) : List Row :=
  if k < 109266 then
    if k < 109262 then
      if k < 109258 then
        if k = 109256 then [⟨0,2,5,2,0,0,0,0⟩] else []
      else
        if k = 109258 then [⟨0,3,3,3,0,0,0,0⟩] else []
    else
      if k < 109264 then
        if k = 109262 then [⟨1,2,2,4,0,0,0,0⟩,⟨0,4,2,2,1,0,0,0⟩] else []
      else
        if k = 109264 then [⟨2,0,3,4,0,0,0,0⟩,⟨1,2,3,2,1,0,0,0⟩,⟨0,4,3,0,2,0,0,0⟩] else []
  else
    if k < 109270 then
      if k < 109268 then
        if k = 109266 then [⟨2,0,4,2,1,0,0,0⟩,⟨1,2,4,0,2,0,0,0⟩] else []
      else
        if k = 109268 then [⟨2,1,2,3,1,0,0,0⟩,⟨2,0,5,0,2,0,0,0⟩,⟨1,3,2,1,2,0,0,0⟩] else []
    else
      if k < 109272 then
        if k = 109270 then [⟨2,2,0,4,1,0,0,0⟩,⟨2,1,3,1,2,0,0,0⟩,⟨1,4,0,2,2,0,0,0⟩,⟨1,3,2,2,0,1,0,0⟩] else []
      else
        if k = 109272 then [⟨2,1,3,2,0,1,0,0⟩] else []

def sevenPart68 (k : ℕ) : List Row :=
  if k < 109282 then
    if k < 109278 then
      if k < 109276 then
        if k = 109274 then [⟨2,2,1,3,0,1,0,0⟩] else []
      else
        if k = 109276 then [⟨3,1,0,3,2,0,0,0⟩,⟨3,0,3,0,3,0,0,0⟩,⟨2,3,0,1,3,0,0,0⟩,⟨3,0,2,3,0,1,0,0⟩] else []
    else
      if k < 109280 then
        if k = 109278 then [⟨2,3,0,2,1,1,0,0⟩,⟨1,4,2,0,0,2,0,0⟩] else []
      else
        if k = 109280 then [⟨2,3,1,0,2,1,0,0⟩] else []
  else
    if k < 109286 then
      if k < 109284 then
        if k = 109282 then [⟨4,0,0,2,3,0,0,0⟩,⟨3,2,0,0,4,0,0,0⟩,⟨3,1,2,0,2,1,0,0⟩,⟨3,0,4,0,0,2,0,0⟩,⟨2,3,1,1,0,2,0,0⟩,⟨3,0,3,2,0,0,1,0⟩,⟨2,3,0,3,0,0,1,0⟩,⟨2,2,3,0,1,0,1,0⟩] else []
      else
        if k = 109284 then [⟨3,2,0,1,2,1,0,0⟩,⟨3,1,2,1,0,2,0,0⟩] else []
    else
      if k < 109288 then
        if k = 109286 then [⟨2,4,0,0,1,2,0,0⟩] else []
      else
        if k = 109288 then [⟨4,0,1,2,0,2,0,0⟩,⟨3,2,1,0,1,2,0,0⟩,⟨3,2,0,2,1,0,1,0⟩,⟨2,4,0,0,2,0,1,0⟩,⟨2,3,2,0,0,1,1,0⟩,⟨2,2,3,1,0,0,0,1⟩] else []

def sevenPart69 (k : ℕ) : List Row :=
  if k < 109298 then
    if k < 109294 then
      if k < 109292 then
        if k = 109290 then [⟨4,0,2,0,1,2,0,0⟩,⟨3,2,1,0,2,0,1,0⟩,⟨2,3,1,2,0,0,0,1⟩] else []
      else
        if k = 109292 then [⟨4,0,2,0,2,0,1,0⟩,⟨3,1,2,2,0,0,0,1⟩,⟨2,3,2,0,1,0,0,1⟩] else []
    else
      if k < 109296 then
        if k = 109294 then [⟨3,3,0,0,0,3,0,0⟩,⟨3,2,0,3,0,0,0,1⟩] else []
      else
        if k = 109296 then [⟨2,4,1,0,0,0,2,0⟩] else []
  else
    if k < 109304 then
      if k < 109300 then
        if k = 109298 then [⟨5,0,0,0,2,2,0,0⟩] else []
      else
        if k = 109300 then [⟨4,0,3,0,0,0,2,0⟩,⟨3,3,0,1,0,0,2,0⟩,⟨3,3,0,0,2,0,0,1⟩,⟨3,2,2,0,0,1,0,1⟩] else []
    else
      if k < 109306 then
        if k = 109304 then [⟨4,2,0,0,0,2,1,0⟩] else []
      else
        if k = 109306 then [⟨5,0,0,2,0,0,2,0⟩,⟨4,2,0,0,1,0,2,0⟩] else []

def sevenPart70 (k : ℕ) : List Row :=
  if k < 109775 then
    if k < 109322 then
      if k < 109320 then
        if k = 109318 then [⟨3,4,0,0,0,0,0,2⟩] else []
      else
        if k = 109320 then [⟨4,2,1,0,0,0,0,2⟩] else []
    else
      if k < 109773 then
        if k = 109322 then [⟨5,0,2,0,0,0,0,2⟩] else []
      else
        if k = 109773 then [⟨0,2,4,3,0,0,0,0⟩] else []
  else
    if k < 109779 then
      if k < 109777 then
        if k = 109775 then [⟨0,3,2,4,0,0,0,0⟩] else []
      else
        if k = 109777 then [⟨0,3,3,2,1,0,0,0⟩] else []
    else
      if k < 109781 then
        if k = 109779 then [⟨0,3,4,0,2,0,0,0⟩] else []
      else
        if k = 109781 then [⟨2,0,2,5,0,0,0,0⟩,⟨1,2,2,3,1,0,0,0⟩,⟨0,4,2,1,2,0,0,0⟩] else []

def sevenPart71 (k : ℕ) : List Row :=
  if k < 109791 then
    if k < 109787 then
      if k < 109785 then
        if k = 109783 then [⟨2,0,3,3,1,0,0,0⟩,⟨1,2,3,1,2,0,0,0⟩,⟨0,5,0,2,2,0,0,0⟩,⟨0,4,2,2,0,1,0,0⟩] else []
      else
        if k = 109785 then [⟨2,0,4,1,2,0,0,0⟩,⟨1,3,1,2,2,0,0,0⟩,⟨1,2,3,2,0,1,0,0⟩] else []
    else
      if k < 109789 then
        if k = 109787 then [⟨1,3,2,0,3,0,0,0⟩,⟨2,0,4,2,0,1,0,0⟩] else []
      else
        if k = 109789 then [⟨2,1,3,0,3,0,0,0⟩,⟨2,1,2,3,0,1,0,0⟩] else []
  else
    if k < 109795 then
      if k < 109793 then
        if k = 109791 then [⟨3,0,1,3,2,0,0,0⟩,⟨2,2,1,1,3,0,0,0⟩,⟨2,2,0,4,0,1,0,0⟩,⟨0,5,2,0,0,2,0,0⟩] else []
      else
        if k = 109793 then [⟨3,0,2,1,3,0,0,0⟩,⟨1,3,3,0,0,2,0,0⟩,⟨1,3,2,2,0,0,1,0⟩] else []
    else
      if k < 109797 then
        if k = 109795 then [⟨3,1,0,2,3,0,0,0⟩,⟨2,3,0,0,4,0,0,0⟩,⟨3,0,2,2,1,1,0,0⟩,⟨2,1,4,0,0,2,0,0⟩,⟨2,1,3,2,0,0,1,0⟩] else []
      else
        if k = 109797 then [⟨3,0,3,0,2,1,0,0⟩,⟨2,3,0,1,2,1,0,0⟩,⟨2,2,1,3,0,0,1,0⟩] else []

def sevenPart72 (k : ℕ) : List Row :=
  if k < 109807 then
    if k < 109803 then
      if k < 109801 then
        if k = 109799 then [⟨3,0,3,1,0,2,0,0⟩,⟨3,0,2,3,0,0,1,0⟩] else []
      else
        if k = 109801 then [⟨3,1,1,2,0,2,0,0⟩,⟨2,3,1,0,1,2,0,0⟩,⟨2,3,0,2,1,0,1,0⟩] else []
    else
      if k < 109805 then
        if k = 109803 then [⟨4,0,0,2,2,1,0,0⟩,⟨3,2,0,0,3,1,0,0⟩,⟨3,1,2,0,1,2,0,0⟩,⟨2,3,1,0,2,0,1,0⟩,⟨2,2,3,0,0,1,1,0⟩] else []
      else
        if k = 109805 then [⟨4,0,0,3,0,2,0,0⟩,⟨3,2,0,1,1,2,0,0⟩,⟨3,1,2,0,2,0,1,0⟩] else []
  else
    if k < 109811 then
      if k < 109809 then
        if k = 109807 then [⟨2,4,0,0,0,3,0,0⟩,⟨3,2,0,1,2,0,1,0⟩,⟨3,0,3,2,0,0,0,1⟩,⟨2,3,0,3,0,0,0,1⟩,⟨2,2,3,0,1,0,0,1⟩] else []
      else
        if k = 109809 then [⟨3,2,1,0,0,3,0,0⟩,⟨3,2,0,2,0,1,1,0⟩] else []
    else
      if k < 109813 then
        if k = 109811 then [⟨4,1,0,0,2,2,0,0⟩,⟨4,0,2,0,0,3,0,0⟩] else []
      else
        if k = 109813 then [⟨3,1,3,0,0,0,2,0⟩,⟨2,4,0,1,0,0,2,0⟩,⟨3,2,0,2,1,0,0,1⟩,⟨2,4,0,0,2,0,0,1⟩,⟨2,3,2,0,0,1,0,1⟩] else []

def sevenPart73 (k : ℕ) : List Row :=
  if k < 109827 then
    if k < 109819 then
      if k < 109817 then
        if k = 109815 then [⟨3,2,1,1,0,0,2,0⟩,⟨3,2,1,0,2,0,0,1⟩] else []
      else
        if k = 109817 then [⟨3,3,0,0,0,2,1,0⟩,⟨4,0,2,1,0,0,2,0⟩,⟨4,0,2,0,2,0,0,1⟩] else []
    else
      if k < 109823 then
        if k = 109819 then [⟨4,1,0,2,0,0,2,0⟩,⟨3,3,0,0,1,0,2,0⟩] else []
      else
        if k = 109823 then [⟨3,2,2,0,0,0,1,1⟩] else []
  else
    if k < 109831 then
      if k < 109829 then
        if k = 109827 then [⟨4,2,0,0,0,1,2,0⟩] else []
      else
        if k = 109829 then [⟨4,2,0,0,0,2,0,1⟩] else []
    else
      if k < 109833 then
        if k = 109831 then [⟨2,5,0,0,0,0,0,2⟩] else []
      else
        if k = 109833 then [⟨3,3,1,0,0,0,0,2⟩] else []

def sevenPart74 (k : ℕ) : List Row :=
  if k < 110294 then
    if k < 110290 then
      if k < 109837 then
        if k = 109835 then [⟨4,1,2,0,0,0,0,2⟩] else []
      else
        if k = 109837 then [⟨4,2,0,1,0,0,0,2⟩] else []
    else
      if k < 110292 then
        if k = 110290 then [⟨0,2,3,4,0,0,0,0⟩] else []
      else
        if k = 110292 then [⟨0,2,4,2,1,0,0,0⟩] else []
  else
    if k < 110298 then
      if k < 110296 then
        if k = 110294 then [⟨0,3,2,3,1,0,0,0⟩,⟨0,2,5,0,2,0,0,0⟩] else []
      else
        if k = 110296 then [⟨0,3,3,1,2,0,0,0⟩] else []
    else
      if k < 110300 then
        if k = 110298 then [⟨0,4,1,2,2,0,0,0⟩,⟨0,3,3,2,0,1,0,0⟩] else []
      else
        if k = 110300 then [⟨2,0,2,4,1,0,0,0⟩,⟨0,4,2,0,3,0,0,0⟩] else []

def sevenPart75 (k : ℕ) : List Row :=
  if k < 110310 then
    if k < 110306 then
      if k < 110304 then
        if k = 110302 then [⟨1,3,0,3,2,0,0,0⟩,⟨1,2,3,0,3,0,0,0⟩,⟨1,2,2,3,0,1,0,0⟩] else []
      else
        if k = 110304 then [⟨2,1,1,3,2,0,0,0⟩,⟨2,0,4,0,3,0,0,0⟩,⟨2,0,3,3,0,1,0,0⟩] else []
    else
      if k < 110308 then
        if k = 110306 then [⟨2,1,2,1,3,0,0,0⟩,⟨0,4,3,0,0,2,0,0⟩,⟨0,4,2,2,0,0,1,0⟩] else []
      else
        if k = 110308 then [⟨3,0,0,4,2,0,0,0⟩,⟨1,3,2,0,2,1,0,0⟩,⟨1,2,4,0,0,2,0,0⟩,⟨1,2,3,2,0,0,1,0⟩] else []
  else
    if k < 110314 then
      if k < 110312 then
        if k = 110310 then [⟨3,0,1,2,3,0,0,0⟩,⟨2,2,1,0,4,0,0,0⟩,⟨2,2,0,3,1,1,0,0⟩,⟨2,1,3,0,2,1,0,0⟩,⟨2,0,5,0,0,2,0,0⟩,⟨1,3,2,1,0,2,0,0⟩,⟨2,0,4,2,0,0,1,0⟩] else []
      else
        if k = 110312 then [⟨3,0,2,0,4,0,0,0⟩,⟨2,1,3,1,0,2,0,0⟩,⟨1,4,0,2,0,2,0,0⟩,⟨2,1,2,3,0,0,1,0⟩] else []
    else
      if k < 110316 then
        if k = 110314 then [⟨3,0,2,1,2,1,0,0⟩,⟨2,2,0,4,0,0,1,0⟩] else []
      else
        if k = 110316 then [⟨3,1,0,2,2,1,0,0⟩,⟨2,3,0,0,3,1,0,0⟩] else []

def sevenPart76 (k : ℕ) : List Row :=
  if k < 110326 then
    if k < 110322 then
      if k < 110320 then
        if k = 110318 then [⟨3,1,0,3,0,2,0,0⟩,⟨3,0,3,0,1,2,0,0⟩,⟨2,3,0,1,1,2,0,0⟩,⟨3,0,2,2,1,0,1,0⟩,⟨1,3,2,2,0,0,0,1⟩] else []
      else
        if k = 110320 then [⟨3,0,3,0,2,0,1,0⟩,⟨2,3,0,1,2,0,1,0⟩,⟨2,1,3,2,0,0,0,1⟩] else []
    else
      if k < 110324 then
        if k = 110322 then [⟨2,3,1,0,0,3,0,0⟩,⟨2,3,0,2,0,1,1,0⟩,⟨2,2,1,3,0,0,0,1⟩] else []
      else
        if k = 110324 then [⟨4,0,0,2,1,2,0,0⟩,⟨3,1,2,0,0,3,0,0⟩,⟨1,4,2,0,0,0,2,0⟩,⟨3,0,2,3,0,0,0,1⟩] else []
  else
    if k < 110330 then
      if k < 110328 then
        if k = 110326 then [⟨4,0,1,0,2,2,0,0⟩,⟨3,2,0,1,0,3,0,0⟩,⟨4,0,0,2,2,0,1,0⟩,⟨3,2,0,0,3,0,1,0⟩,⟨2,3,0,2,1,0,0,1⟩] else []
      else
        if k = 110328 then [⟨3,0,4,0,0,0,2,0⟩,⟨2,3,1,1,0,0,2,0⟩,⟨2,3,1,0,2,0,0,1⟩,⟨2,2,3,0,0,1,0,1⟩] else []
    else
      if k < 110332 then
        if k = 110330 then [⟨2,4,0,0,0,2,1,0⟩,⟨3,1,2,1,0,0,2,0⟩,⟨3,1,2,0,2,0,0,1⟩] else []
      else
        if k = 110332 then [⟨3,2,1,0,0,2,1,0⟩,⟨2,4,0,0,1,0,2,0⟩,⟨3,2,0,1,2,0,0,1⟩] else []

def sevenPart77 (k : ℕ) : List Row :=
  if k < 110344 then
    if k < 110340 then
      if k < 110336 then
        if k = 110334 then [⟨4,0,2,0,0,2,1,0⟩,⟨4,0,1,2,0,0,2,0⟩,⟨3,2,1,0,1,0,2,0⟩,⟨3,2,0,2,0,1,0,1⟩] else []
      else
        if k = 110336 then [⟨4,0,2,0,1,0,2,0⟩,⟨2,3,2,0,0,0,1,1⟩] else []
    else
      if k < 110342 then
        if k = 110340 then [⟨3,3,0,0,0,1,2,0⟩] else []
      else
        if k = 110342 then [⟨3,3,0,0,0,2,0,1⟩] else []
  else
    if k < 110350 then
      if k < 110346 then
        if k = 110344 then [⟨5,0,0,0,2,0,2,0⟩] else []
      else
        if k = 110346 then [⟨2,4,1,0,0,0,0,2⟩] else []
    else
      if k < 110356 then
        if k = 110350 then [⟨4,2,0,0,0,0,3,0⟩,⟨4,0,3,0,0,0,0,2⟩,⟨3,3,0,1,0,0,0,2⟩] else []
      else
        if k = 110356 then [⟨5,0,0,2,0,0,0,2⟩,⟨4,2,0,0,1,0,0,2⟩] else []

def sevenPart78 (k : ℕ) : List Row :=
  if k < 110815 then
    if k < 110811 then
      if k < 110809 then
        if k = 110807 then [⟨0,2,2,5,0,0,0,0⟩] else []
      else
        if k = 110809 then [⟨0,2,3,3,1,0,0,0⟩] else []
    else
      if k < 110813 then
        if k = 110811 then [⟨0,2,4,1,2,0,0,0⟩] else []
      else
        if k = 110813 then [⟨0,2,4,2,0,1,0,0⟩] else []
  else
    if k < 110819 then
      if k < 110817 then
        if k = 110815 then [⟨1,1,3,2,2,0,0,0⟩,⟨0,4,0,3,2,0,0,0⟩,⟨0,3,3,0,3,0,0,0⟩,⟨0,3,2,3,0,1,0,0⟩] else []
      else
        if k = 110817 then [⟨1,2,1,3,2,0,0,0⟩] else []
    else
      if k < 110821 then
        if k = 110819 then [⟨1,2,2,1,3,0,0,0⟩] else []
      else
        if k = 110821 then [⟨2,1,0,4,2,0,0,0⟩,⟨2,0,3,1,3,0,0,0⟩,⟨1,3,0,2,3,0,0,0⟩,⟨2,0,2,4,0,1,0,0⟩,⟨0,4,2,0,2,1,0,0⟩,⟨0,3,4,0,0,2,0,0⟩,⟨0,3,3,2,0,0,1,0⟩] else []

def sevenPart79 (k : ℕ) : List Row :=
  if k < 110831 then
    if k < 110827 then
      if k < 110825 then
        if k = 110823 then [⟨2,1,1,2,3,0,0,0⟩,⟨2,0,3,2,1,1,0,0⟩,⟨1,2,3,0,2,1,0,0⟩,⟨0,4,2,1,0,2,0,0⟩] else []
      else
        if k = 110825 then [⟨2,1,2,0,4,0,0,0⟩,⟨2,0,4,0,2,1,0,0⟩,⟨1,2,3,1,0,2,0,0⟩,⟨0,5,0,2,0,2,0,0⟩,⟨1,2,2,3,0,0,1,0⟩] else []
    else
      if k < 110829 then
        if k = 110827 then [⟨3,0,0,3,3,0,0,0⟩,⟨2,2,0,1,4,0,0,0⟩,⟨2,0,4,1,0,2,0,0⟩,⟨1,3,1,2,0,2,0,0⟩,⟨2,0,3,3,0,0,1,0⟩] else []
      else
        if k = 110829 then [⟨1,3,2,0,1,2,0,0⟩] else []
  else
    if k < 110835 then
      if k < 110833 then
        if k = 110831 then [⟨3,0,1,2,2,1,0,0⟩,⟨2,2,1,0,3,1,0,0⟩,⟨2,1,3,0,1,2,0,0⟩,⟨1,3,2,0,2,0,1,0⟩,⟨0,4,2,2,0,0,0,1⟩] else []
      else
        if k = 110833 then [⟨3,0,2,0,3,1,0,0⟩,⟨3,0,1,3,0,2,0,0⟩,⟨2,2,0,3,1,0,1,0⟩,⟨2,1,3,0,2,0,1,0⟩,⟨1,2,3,2,0,0,0,1⟩] else []
    else
      if k < 110837 then
        if k = 110835 then [⟨3,0,2,1,1,2,0,0⟩,⟨2,0,4,2,0,0,0,1⟩] else []
      else
        if k = 110837 then [⟨3,1,0,2,1,2,0,0⟩,⟨3,0,2,1,2,0,1,0⟩,⟨0,5,2,0,0,0,2,0⟩,⟨2,1,2,3,0,0,0,1⟩] else []

def sevenPart80 (k : ℕ) : List Row :=
  if k < 110847 then
    if k < 110843 then
      if k < 110841 then
        if k = 110839 then [⟨3,1,1,0,2,2,0,0⟩,⟨3,0,3,0,0,3,0,0⟩,⟨2,3,0,1,0,3,0,0⟩,⟨3,1,0,2,2,0,1,0⟩,⟨2,3,0,0,3,0,1,0⟩,⟨3,0,2,2,0,1,1,0⟩,⟨1,3,3,0,0,0,2,0⟩,⟨2,2,0,4,0,0,0,1⟩] else []
      else
        if k = 110841 then [⟨2,1,4,0,0,0,2,0⟩] else []
    else
      if k < 110845 then
        if k = 110843 then [⟨4,0,0,1,2,2,0,0⟩,⟨3,0,2,2,1,0,0,1⟩] else []
      else
        if k = 110845 then [⟨4,0,0,2,0,3,0,0⟩,⟨3,2,0,0,1,3,0,0⟩,⟨2,3,1,0,0,2,1,0⟩,⟨3,0,3,1,0,0,2,0⟩,⟨3,0,3,0,2,0,0,1⟩,⟨2,3,0,1,2,0,0,1⟩] else []
  else
    if k < 110851 then
      if k < 110849 then
        if k = 110847 then [⟨3,2,0,0,2,1,1,0⟩,⟨3,1,2,0,0,2,1,0⟩,⟨3,1,1,2,0,0,2,0⟩,⟨2,3,1,0,1,0,2,0⟩,⟨2,3,0,2,0,1,0,1⟩] else []
      else
        if k = 110849 then [⟨3,2,0,1,0,2,1,0⟩,⟨3,1,2,0,1,0,2,0⟩] else []
    else
      if k < 110853 then
        if k = 110851 then [⟨4,0,0,3,0,0,2,0⟩,⟨3,2,0,1,1,0,2,0⟩,⟨4,0,0,2,2,0,0,1⟩,⟨3,2,0,0,3,0,0,1⟩,⟨2,2,3,0,0,0,1,1⟩] else []
      else
        if k = 110853 then [⟨2,4,0,0,0,1,2,0⟩] else []

def sevenPart81 (k : ℕ) : List Row :=
  if k < 110865 then
    if k < 110859 then
      if k < 110857 then
        if k = 110855 then [⟨3,2,1,0,0,1,2,0⟩,⟨2,4,0,0,0,2,0,1⟩] else []
      else
        if k = 110857 then [⟨4,1,0,0,2,0,2,0⟩,⟨4,0,2,0,0,1,2,0⟩,⟨3,2,1,0,0,2,0,1⟩,⟨3,2,0,2,0,0,1,1⟩] else []
    else
      if k < 110863 then
        if k = 110859 then [⟨4,0,2,0,0,2,0,1⟩] else []
      else
        if k = 110863 then [⟨3,3,0,0,0,0,3,0⟩,⟨3,1,3,0,0,0,0,2⟩,⟨2,4,0,1,0,0,0,2⟩] else []
  else
    if k < 110869 then
      if k < 110867 then
        if k = 110865 then [⟨3,2,1,1,0,0,0,2⟩] else []
      else
        if k = 110867 then [⟨4,0,2,1,0,0,0,2⟩] else []
    else
      if k < 110875 then
        if k = 110869 then [⟨4,1,0,2,0,0,0,2⟩,⟨3,3,0,0,1,0,0,2⟩] else []
      else
        if k = 110875 then [⟨4,2,0,0,0,0,2,1⟩] else []

def sevenPart82 (k : ℕ) : List Row :=
  if k < 111334 then
    if k < 111330 then
      if k < 111326 then
        if k = 110877 then [⟨4,2,0,0,0,1,0,2⟩] else []
      else
        if k = 111326 then [⟨0,2,2,4,1,0,0,0⟩] else []
    else
      if k < 111332 then
        if k = 111330 then [⟨1,0,4,2,2,0,0,0⟩,⟨0,3,1,3,2,0,0,0⟩,⟨0,2,4,0,3,0,0,0⟩,⟨0,2,3,3,0,1,0,0⟩] else []
      else
        if k = 111332 then [⟨1,1,2,3,2,0,0,0⟩,⟨0,3,2,1,3,0,0,0⟩] else []
  else
    if k < 111338 then
      if k < 111336 then
        if k = 111334 then [⟨1,2,0,4,2,0,0,0⟩,⟨0,4,0,2,3,0,0,0⟩,⟨0,3,2,2,1,1,0,0⟩] else []
      else
        if k = 111336 then [⟨2,0,1,4,2,0,0,0⟩,⟨1,2,1,2,3,0,0,0⟩,⟨0,3,3,0,2,1,0,0⟩,⟨0,2,5,0,0,2,0,0⟩,⟨0,2,4,2,0,0,1,0⟩] else []
    else
      if k < 111340 then
        if k = 111338 then [⟨1,2,2,0,4,0,0,0⟩,⟨0,3,3,1,0,2,0,0⟩,⟨0,3,2,3,0,0,1,0⟩] else []
      else
        if k = 111340 then [⟨2,1,0,3,3,0,0,0⟩,⟨2,0,3,0,4,0,0,0⟩,⟨2,0,2,3,1,1,0,0⟩,⟨0,4,1,2,0,2,0,0⟩] else []

def sevenPart83 (k : ℕ) : List Row :=
  if k < 111350 then
    if k < 111346 then
      if k < 111344 then
        if k = 111342 then [⟨2,0,3,1,2,1,0,0⟩,⟨1,3,0,2,2,1,0,0⟩,⟨0,4,2,0,1,2,0,0⟩] else []
      else
        if k = 111344 then [⟨1,3,0,3,0,2,0,0⟩,⟨1,2,3,0,1,2,0,0⟩,⟨2,0,2,4,0,0,1,0⟩,⟨0,4,2,0,2,0,1,0⟩] else []
    else
      if k < 111348 then
        if k = 111346 then [⟨3,0,0,2,4,0,0,0⟩,⟨2,2,0,0,5,0,0,0⟩,⟨2,1,2,0,3,1,0,0⟩,⟨2,1,1,3,0,2,0,0⟩,⟨2,0,4,0,1,2,0,0⟩,⟨2,0,3,2,1,0,1,0⟩,⟨1,2,3,0,2,0,1,0⟩,⟨0,3,3,2,0,0,0,1⟩] else []
      else
        if k = 111348 then [⟨3,0,0,3,2,1,0,0⟩,⟨2,2,0,1,3,1,0,0⟩,⟨2,0,4,0,2,0,1,0⟩] else []
  else
    if k < 111354 then
      if k < 111352 then
        if k = 111350 then [⟨3,0,0,4,0,2,0,0⟩,⟨1,4,0,0,2,2,0,0⟩,⟨1,3,2,0,0,3,0,0⟩,⟨1,2,2,3,0,0,0,1⟩] else []
      else
        if k = 111352 then [⟨3,0,1,2,1,2,0,0⟩,⟨2,1,3,0,0,3,0,0⟩,⟨0,4,3,0,0,0,2,0⟩,⟨2,0,3,3,0,0,0,1⟩] else []
    else
      if k < 111356 then
        if k = 111354 then [⟨2,2,1,1,0,3,0,0⟩,⟨3,0,1,2,2,0,1,0⟩,⟨2,2,1,0,3,0,1,0⟩,⟨2,2,0,3,0,1,1,0⟩,⟨1,2,4,0,0,0,2,0⟩] else []
      else
        if k = 111356 then [⟨3,1,0,1,2,2,0,0⟩,⟨3,0,2,1,0,3,0,0⟩,⟨3,0,2,0,3,0,1,0⟩,⟨2,0,5,0,0,0,2,0⟩,⟨1,3,2,1,0,0,2,0⟩,⟨1,3,2,0,2,0,0,1⟩] else []

def sevenPart84 (k : ℕ) : List Row :=
  if k < 111366 then
    if k < 111362 then
      if k < 111360 then
        if k = 111358 then [⟨3,1,0,2,0,3,0,0⟩,⟨2,3,0,0,1,3,0,0⟩,⟨2,1,3,1,0,0,2,0⟩,⟨1,4,0,2,0,0,2,0⟩,⟨2,2,0,3,1,0,0,1⟩,⟨2,1,3,0,2,0,0,1⟩] else []
      else
        if k = 111360 then [⟨2,3,0,0,2,1,1,0⟩] else []
    else
      if k < 111364 then
        if k = 111362 then [⟨4,0,0,0,3,2,0,0⟩,⟨3,0,3,0,0,2,1,0⟩,⟨2,3,0,1,0,2,1,0⟩,⟨3,0,2,1,2,0,0,1⟩] else []
      else
        if k = 111364 then [⟨3,1,0,3,0,0,2,0⟩,⟨3,0,3,0,1,0,2,0⟩,⟨2,3,0,1,1,0,2,0⟩,⟨3,1,0,2,2,0,0,1⟩,⟨2,3,0,0,3,0,0,1⟩,⟨3,0,2,2,0,1,0,1⟩] else []
  else
    if k < 111370 then
      if k < 111368 then
        if k = 111366 then [⟨3,2,0,0,0,4,0,0⟩] else []
      else
        if k = 111368 then [⟨4,0,0,2,0,2,1,0⟩,⟨3,2,0,0,1,2,1,0⟩,⟨2,3,1,0,0,1,2,0⟩] else []
    else
      if k < 111372 then
        if k = 111370 then [⟨4,0,0,2,1,0,2,0⟩,⟨3,1,2,0,0,1,2,0⟩,⟨2,3,1,0,0,2,0,1⟩,⟨2,3,0,2,0,0,1,1⟩] else []
      else
        if k = 111372 then [⟨4,0,1,0,2,0,2,0⟩,⟨3,2,0,1,0,1,2,0⟩,⟨3,2,0,0,2,1,0,1⟩,⟨3,1,2,0,0,2,0,1⟩] else []

def sevenPart85 (k : ℕ) : List Row :=
  if k < 111382 then
    if k < 111378 then
      if k < 111376 then
        if k = 111374 then [⟨3,2,0,1,0,2,0,1⟩,⟨1,4,2,0,0,0,0,2⟩] else []
      else
        if k = 111376 then [⟨2,4,0,0,0,0,3,0⟩] else []
    else
      if k < 111380 then
        if k = 111378 then [⟨3,2,1,0,0,0,3,0⟩,⟨3,0,4,0,0,0,0,2⟩,⟨2,3,1,1,0,0,0,2⟩] else []
      else
        if k = 111380 then [⟨4,0,2,0,0,0,3,0⟩,⟨3,1,2,1,0,0,0,2⟩] else []
  else
    if k < 111386 then
      if k < 111384 then
        if k = 111382 then [⟨2,4,0,0,1,0,0,2⟩] else []
      else
        if k = 111384 then [⟨4,0,1,2,0,0,0,2⟩,⟨3,2,1,0,1,0,0,2⟩] else []
    else
      if k < 111388 then
        if k = 111386 then [⟨5,0,0,0,0,2,2,0⟩,⟨4,0,2,0,1,0,0,2⟩] else []
      else
        if k = 111388 then [⟨3,3,0,0,0,0,2,1⟩] else []

def sevenPart86 (k : ℕ) : List Row :=
  if k < 111847 then
    if k < 111400 then
      if k < 111394 then
        if k = 111390 then [⟨3,3,0,0,0,1,0,2⟩] else []
      else
        if k = 111394 then [⟨5,0,0,0,2,0,0,2⟩] else []
    else
      if k < 111843 then
        if k = 111400 then [⟨4,2,0,0,0,0,1,2⟩] else []
      else
        if k = 111843 then [⟨0,1,4,2,2,0,0,0⟩] else []
  else
    if k < 111851 then
      if k < 111849 then
        if k = 111847 then [⟨1,0,3,3,2,0,0,0⟩,⟨0,3,0,4,2,0,0,0⟩,⟨0,2,3,1,3,0,0,0⟩,⟨0,2,2,4,0,1,0,0⟩] else []
      else
        if k = 111849 then [⟨0,3,1,2,3,0,0,0⟩,⟨0,2,3,2,1,1,0,0⟩] else []
    else
      if k < 111853 then
        if k = 111851 then [⟨1,1,2,2,3,0,0,0⟩,⟨0,3,2,0,4,0,0,0⟩,⟨0,2,4,0,2,1,0,0⟩] else []
      else
        if k = 111853 then [⟨2,0,0,5,2,0,0,0⟩,⟨1,2,0,3,3,0,0,0⟩,⟨0,3,2,1,2,1,0,0⟩,⟨0,2,4,1,0,2,0,0⟩,⟨0,2,3,3,0,0,1,0⟩] else []

def sevenPart87 (k : ℕ) : List Row :=
  if k < 111863 then
    if k < 111859 then
      if k < 111857 then
        if k = 111855 then [⟨2,0,1,3,3,0,0,0⟩,⟨0,4,0,2,2,1,0,0⟩] else []
      else
        if k = 111857 then [⟨2,0,2,1,4,0,0,0⟩,⟨1,1,3,2,0,2,0,0⟩,⟨0,4,0,3,0,2,0,0⟩,⟨0,3,3,0,1,2,0,0⟩,⟨0,3,2,2,1,0,1,0⟩] else []
    else
      if k < 111861 then
        if k = 111859 then [⟨2,1,0,2,4,0,0,0⟩,⟨1,2,2,0,3,1,0,0⟩,⟨1,2,1,3,0,2,0,0⟩,⟨0,3,3,0,2,0,1,0⟩] else []
      else
        if k = 111861 then [⟨2,1,0,3,2,1,0,0⟩,⟨2,0,3,0,3,1,0,0⟩,⟨0,2,4,2,0,0,0,1⟩] else []
  else
    if k < 111867 then
      if k < 111865 then
        if k = 111863 then [⟨2,1,0,4,0,2,0,0⟩,⟨2,0,3,1,1,2,0,0⟩,⟨1,3,0,2,1,2,0,0⟩,⟨0,5,0,0,2,2,0,0⟩,⟨0,4,2,0,0,3,0,0⟩,⟨2,0,2,3,1,0,1,0⟩,⟨0,3,2,3,0,0,0,1⟩] else []
      else
        if k = 111865 then [⟨1,3,1,0,2,2,0,0⟩,⟨1,2,3,0,0,3,0,0⟩,⟨2,0,3,1,2,0,1,0⟩,⟨1,3,0,2,2,0,1,0⟩] else []
    else
      if k < 111869 then
        if k = 111867 then [⟨3,0,0,2,3,1,0,0⟩,⟨2,2,0,0,4,1,0,0⟩,⟨2,0,4,0,0,3,0,0⟩,⟨2,0,3,2,0,1,1,0⟩,⟨0,3,4,0,0,0,2,0⟩] else []
      else
        if k = 111869 then [⟨3,0,0,3,1,2,0,0⟩,⟨2,1,2,1,0,3,0,0⟩,⟨2,1,2,0,3,0,1,0⟩,⟨0,4,2,1,0,0,2,0⟩,⟨2,0,2,4,0,0,0,1⟩,⟨0,4,2,0,2,0,0,1⟩] else []

def sevenPart88 (k : ℕ) : List Row :=
  if k < 111879 then
    if k < 111875 then
      if k < 111873 then
        if k = 111871 then [⟨3,0,1,1,2,2,0,0⟩,⟨3,0,0,3,2,0,1,0⟩,⟨2,2,0,1,3,0,1,0⟩,⟨1,2,3,1,0,0,2,0⟩,⟨0,5,0,2,0,0,2,0⟩,⟨2,0,3,2,1,0,0,1⟩,⟨1,2,3,0,2,0,0,1⟩] else []
      else
        if k = 111873 then [⟨3,0,1,2,0,3,0,0⟩,⟨2,2,1,0,1,3,0,0⟩,⟨1,3,2,0,0,2,1,0⟩,⟨2,0,4,1,0,0,2,0⟩,⟨1,3,1,2,0,0,2,0⟩,⟨2,0,4,0,2,0,0,1⟩] else []
    else
      if k < 111877 then
        if k = 111875 then [⟨3,1,0,0,3,2,0,0⟩,⟨3,0,2,0,1,3,0,0⟩,⟨2,1,3,0,0,2,1,0⟩,⟨1,3,2,0,1,0,2,0⟩] else []
      else
        if k = 111877 then [⟨3,0,2,0,2,1,1,0⟩,⟨2,1,3,0,1,0,2,0⟩] else []
  else
    if k < 111883 then
      if k < 111881 then
        if k = 111879 then [⟨2,3,0,0,0,4,0,0⟩,⟨3,0,2,1,0,2,1,0⟩,⟨3,0,1,3,0,0,2,0⟩,⟨3,0,1,2,2,0,0,1⟩,⟨2,2,1,0,3,0,0,1⟩,⟨2,2,0,3,0,1,0,1⟩] else []
      else
        if k = 111881 then [⟨3,1,0,2,0,2,1,0⟩,⟨2,3,0,0,1,2,1,0⟩,⟨3,0,2,1,1,0,2,0⟩,⟨3,0,2,0,3,0,0,1⟩] else []
    else
      if k < 111885 then
        if k = 111883 then [⟨4,0,0,0,2,3,0,0⟩,⟨3,1,0,2,1,0,2,0⟩] else []
      else
        if k = 111885 then [⟨3,1,1,0,2,0,2,0⟩,⟨3,0,3,0,0,1,2,0⟩,⟨2,3,0,1,0,1,2,0⟩,⟨2,3,0,0,2,1,0,1⟩] else []

def sevenPart89 (k : ℕ) : List Row :=
  if k < 111895 then
    if k < 111891 then
      if k < 111889 then
        if k = 111887 then [⟨3,0,3,0,0,2,0,1⟩,⟨2,3,0,1,0,2,0,1⟩,⟨3,0,2,2,0,0,1,1⟩,⟨0,5,2,0,0,0,0,2⟩] else []
      else
        if k = 111889 then [⟨3,2,0,0,0,3,1,0⟩,⟨4,0,0,1,2,0,2,0⟩,⟨1,3,3,0,0,0,0,2⟩] else []
    else
      if k < 111893 then
        if k = 111891 then [⟨4,0,0,2,0,1,2,0⟩,⟨3,2,0,0,1,1,2,0⟩,⟨2,3,1,0,0,0,3,0⟩,⟨2,1,4,0,0,0,0,2⟩] else []
      else
        if k = 111893 then [⟨3,1,2,0,0,0,3,0⟩,⟨4,0,0,2,0,2,0,1⟩,⟨3,2,0,0,1,2,0,1⟩] else []
  else
    if k < 111899 then
      if k < 111897 then
        if k = 111895 then [⟨3,2,0,1,0,0,3,0⟩,⟨3,2,0,0,2,0,1,1⟩,⟨3,0,3,1,0,0,0,2⟩] else []
      else
        if k = 111897 then [⟨3,1,1,2,0,0,0,2⟩,⟨2,3,1,0,1,0,0,2⟩] else []
    else
      if k < 111901 then
        if k = 111899 then [⟨4,1,0,0,0,2,2,0⟩,⟨3,1,2,0,1,0,0,2⟩] else []
      else
        if k = 111901 then [⟨2,4,0,0,0,0,2,1⟩,⟨4,0,0,3,0,0,0,2⟩,⟨3,2,0,1,1,0,0,2⟩] else []

def sevenPart90 (k : ℕ) : List Row :=
  if k < 111925 then
    if k < 111907 then
      if k < 111905 then
        if k = 111903 then [⟨3,2,1,0,0,0,2,1⟩,⟨2,4,0,0,0,1,0,2⟩] else []
      else
        if k = 111905 then [⟨4,0,2,0,0,0,2,1⟩,⟨3,2,1,0,0,1,0,2⟩] else []
    else
      if k < 111913 then
        if k = 111907 then [⟨4,1,0,0,2,0,0,2⟩,⟨4,0,2,0,0,1,0,2⟩] else []
      else
        if k = 111913 then [⟨3,3,0,0,0,0,1,2⟩] else []
  else
    if k < 112360 then
      if k < 112358 then
        if k = 111925 then [⟨4,2,0,0,0,0,0,3⟩] else []
      else
        if k = 112358 then [⟨0,0,5,2,2,0,0,0⟩] else []
    else
      if k < 112362 then
        if k = 112360 then [⟨0,1,3,3,2,0,0,0⟩] else []
      else
        if k = 112362 then [⟨0,2,1,4,2,0,0,0⟩] else []

def sevenPart91 (k : ℕ) : List Row :=
  if k < 112372 then
    if k < 112368 then
      if k < 112366 then
        if k = 112364 then [⟨1,0,2,4,2,0,0,0⟩] else []
      else
        if k = 112366 then [⟨1,0,3,2,3,0,0,0⟩,⟨0,3,0,3,3,0,0,0⟩,⟨0,2,3,0,4,0,0,0⟩,⟨0,2,2,3,1,1,0,0⟩] else []
    else
      if k < 112370 then
        if k = 112368 then [⟨0,2,3,1,2,1,0,0⟩] else []
      else
        if k = 112370 then [⟨0,3,1,2,2,1,0,0⟩,⟨0,2,2,4,0,0,1,0⟩] else []
  else
    if k < 112376 then
      if k < 112374 then
        if k = 112372 then [⟨2,0,0,4,3,0,0,0⟩,⟨1,2,0,2,4,0,0,0⟩,⟨0,3,2,0,3,1,0,0⟩,⟨1,0,4,2,0,2,0,0⟩,⟨0,3,1,3,0,2,0,0⟩,⟨0,2,4,0,1,2,0,0⟩,⟨0,2,3,2,1,0,1,0⟩] else []
      else
        if k = 112374 then [⟨2,0,1,2,4,0,0,0⟩,⟨1,2,0,3,2,1,0,0⟩,⟨1,1,2,3,0,2,0,0⟩,⟨0,3,2,1,1,2,0,0⟩,⟨0,2,4,0,2,0,1,0⟩] else []
    else
      if k < 112378 then
        if k = 112376 then [⟨2,0,2,0,5,0,0,0⟩,⟨2,0,1,3,2,1,0,0⟩,⟨1,2,0,4,0,2,0,0⟩,⟨0,4,0,2,1,2,0,0⟩,⟨0,3,2,1,2,0,1,0⟩] else []
      else
        if k = 112378 then [⟨2,0,2,1,3,1,0,0⟩,⟨2,0,1,4,0,2,0,0⟩,⟨0,4,1,0,2,2,0,0⟩,⟨0,3,3,0,0,3,0,0⟩,⟨0,4,0,2,2,0,1,0⟩,⟨0,3,2,2,0,1,1,0⟩,⟨0,2,3,3,0,0,0,1⟩] else []

def sevenPart92 (k : ℕ) : List Row :=
  if k < 112388 then
    if k < 112384 then
      if k < 112382 then
        if k = 112380 then [⟨2,1,0,2,3,1,0,0⟩] else []
      else
        if k = 112382 then [⟨2,1,0,3,1,2,0,0⟩,⟨1,3,0,1,2,2,0,0⟩,⟨1,2,2,1,0,3,0,0⟩,⟨1,2,2,0,3,0,1,0⟩,⟨0,2,5,0,0,0,2,0⟩,⟨0,3,2,2,1,0,0,1⟩] else []
    else
      if k < 112386 then
        if k = 112384 then [⟨2,0,3,1,0,3,0,0⟩,⟨1,3,0,2,0,3,0,0⟩,⟨2,1,0,3,2,0,1,0⟩,⟨2,0,3,0,3,0,1,0⟩,⟨2,0,2,3,0,1,1,0⟩,⟨0,3,3,1,0,0,2,0⟩,⟨0,3,3,0,2,0,0,1⟩] else []
      else
        if k = 112386 then [⟨2,1,1,2,0,3,0,0⟩,⟨0,4,2,0,0,2,1,0⟩,⟨0,4,1,2,0,0,2,0⟩] else []
  else
    if k < 112392 then
      if k < 112390 then
        if k = 112388 then [⟨2,1,2,0,1,3,0,0⟩,⟨1,2,3,0,0,2,1,0⟩,⟨0,4,2,0,1,0,2,0⟩,⟨2,0,2,3,1,0,0,1⟩] else []
      else
        if k = 112390 then [⟨3,0,1,0,3,2,0,0⟩,⟨3,0,0,3,0,3,0,0⟩,⟨2,2,0,1,1,3,0,0⟩,⟨3,0,0,2,3,0,1,0⟩,⟨2,2,0,0,4,0,1,0⟩,⟨2,0,4,0,0,2,1,0⟩,⟨1,3,0,3,0,0,2,0⟩,⟨1,2,3,0,1,0,2,0⟩,⟨2,0,3,1,2,0,0,1⟩,⟨1,3,0,2,2,0,0,1⟩] else []
    else
      if k < 112394 then
        if k = 112392 then [⟨2,1,1,3,0,0,2,0⟩,⟨2,0,4,0,1,0,2,0⟩,⟨2,0,3,2,0,1,0,1⟩] else []
      else
        if k = 112394 then [⟨2,2,1,0,0,4,0,0⟩,⟨2,1,2,0,3,0,0,1⟩] else []

def sevenPart93 (k : ℕ) : List Row :=
  if k < 112404 then
    if k < 112400 then
      if k < 112398 then
        if k = 112396 then [⟨3,1,0,0,2,3,0,0⟩,⟨3,0,2,0,0,4,0,0⟩,⟨3,0,1,2,0,2,1,0⟩,⟨3,0,0,4,0,0,2,0⟩,⟨1,4,0,0,2,0,2,0⟩,⟨1,3,2,0,0,1,2,0⟩,⟨3,0,0,3,2,0,0,1⟩,⟨2,2,0,1,3,0,0,1⟩] else []
      else
        if k = 112398 then [⟨3,0,2,0,1,2,1,0⟩,⟨3,0,1,2,1,0,2,0⟩,⟨2,1,3,0,0,1,2,0⟩,⟨1,3,2,0,0,2,0,1⟩] else []
    else
      if k < 112402 then
        if k = 112400 then [⟨2,1,3,0,0,2,0,1⟩] else []
      else
        if k = 112402 then [⟨2,3,0,0,0,3,1,0⟩,⟨3,1,0,1,2,0,2,0⟩,⟨3,0,2,1,0,1,2,0⟩,⟨3,0,2,0,2,1,0,1⟩,⟨2,2,0,3,0,0,1,1⟩,⟨0,4,3,0,0,0,0,2⟩] else []
  else
    if k < 112408 then
      if k < 112406 then
        if k = 112404 then [⟨3,1,0,2,0,1,2,0⟩,⟨2,3,0,0,1,1,2,0⟩,⟨3,0,2,1,0,2,0,1⟩,⟨1,2,4,0,0,0,0,2⟩] else []
      else
        if k = 112406 then [⟨4,0,0,0,2,2,1,0⟩,⟨3,1,0,2,0,2,0,1⟩,⟨2,3,0,0,1,2,0,1⟩,⟨2,0,5,0,0,0,0,2⟩,⟨1,3,2,1,0,0,0,2⟩] else []
    else
      if k < 112414 then
        if k = 112408 then [⟨4,0,0,0,3,0,2,0⟩,⟨3,0,3,0,0,0,3,0⟩,⟨2,3,0,1,0,0,3,0⟩,⟨2,3,0,0,2,0,1,1⟩,⟨2,1,3,1,0,0,0,2⟩,⟨1,4,0,2,0,0,0,2⟩] else []
      else
        if k = 112414 then [⟨4,0,1,0,0,2,2,0⟩,⟨4,0,0,2,0,0,3,0⟩,⟨3,2,0,0,1,0,3,0⟩,⟨3,2,0,0,0,3,0,1⟩,⟨3,1,0,3,0,0,0,2⟩,⟨3,0,3,0,1,0,0,2⟩,⟨2,3,0,1,1,0,0,2⟩] else []

def sevenPart94 (k : ℕ) : List Row :=
  if k < 112426 then
    if k < 112420 then
      if k < 112418 then
        if k = 112416 then [⟨2,3,1,0,0,0,2,1⟩] else []
      else
        if k = 112418 then [⟨3,1,2,0,0,0,2,1⟩,⟨2,3,1,0,0,1,0,2⟩] else []
    else
      if k < 112422 then
        if k = 112420 then [⟨3,2,0,1,0,0,2,1⟩,⟨4,0,0,2,1,0,0,2⟩,⟨3,1,2,0,0,1,0,2⟩] else []
      else
        if k = 112422 then [⟨4,0,1,0,2,0,0,2⟩,⟨3,2,0,1,0,1,0,2⟩] else []
  else
    if k < 112430 then
      if k < 112428 then
        if k = 112426 then [⟨2,4,0,0,0,0,1,2⟩] else []
      else
        if k = 112428 then [⟨3,2,1,0,0,0,1,2⟩] else []
    else
      if k < 112436 then
        if k = 112430 then [⟨4,0,2,0,0,0,1,2⟩] else []
      else
        if k = 112436 then [⟨5,0,0,0,0,2,0,2⟩] else []

def sevenPart95 (k : ℕ) : List Row :=
  if k < 112881 then
    if k < 112877 then
      if k < 112875 then
        if k = 112438 then [⟨3,3,0,0,0,0,0,3⟩] else []
      else
        if k = 112875 then [⟨0,0,4,3,2,0,0,0⟩] else []
    else
      if k < 112879 then
        if k = 112877 then [⟨0,1,2,4,2,0,0,0⟩] else []
      else
        if k = 112879 then [⟨0,2,0,5,2,0,0,0⟩,⟨0,1,3,2,3,0,0,0⟩] else []
  else
    if k < 112885 then
      if k < 112883 then
        if k = 112881 then [⟨0,2,1,3,3,0,0,0⟩] else []
      else
        if k = 112883 then [⟨1,0,2,3,3,0,0,0⟩,⟨0,2,2,1,4,0,0,0⟩] else []
    else
      if k < 112887 then
        if k = 112885 then [⟨0,3,0,2,4,0,0,0⟩,⟨0,1,4,2,0,2,0,0⟩] else []
      else
        if k = 112887 then [⟨1,0,3,2,2,1,0,0⟩,⟨0,3,0,3,2,1,0,0⟩,⟨0,2,3,0,3,1,0,0⟩] else []

def sevenPart96 (k : ℕ) : List Row :=
  if k < 112897 then
    if k < 112893 then
      if k < 112891 then
        if k = 112889 then [⟨1,0,3,3,0,2,0,0⟩,⟨0,3,0,4,0,2,0,0⟩,⟨0,2,3,1,1,2,0,0⟩,⟨0,2,2,3,1,0,1,0⟩] else []
      else
        if k = 112891 then [⟨2,0,0,3,4,0,0,0⟩,⟨0,3,1,2,1,2,0,0⟩,⟨0,2,3,1,2,0,1,0⟩] else []
    else
      if k < 112895 then
        if k = 112893 then [⟨2,0,0,4,2,1,0,0⟩,⟨1,2,0,2,3,1,0,0⟩,⟨0,2,4,0,0,3,0,0⟩,⟨0,3,1,2,2,0,1,0⟩,⟨0,2,3,2,0,1,1,0⟩] else []
      else
        if k = 112895 then [⟨2,0,1,2,3,1,0,0⟩,⟨2,0,0,5,0,2,0,0⟩,⟨1,2,0,3,1,2,0,0⟩,⟨1,1,3,0,2,2,0,0⟩,⟨0,4,0,1,2,2,0,0⟩,⟨0,3,2,1,0,3,0,0⟩,⟨0,3,2,0,3,0,1,0⟩,⟨0,2,2,4,0,0,0,1⟩] else []
  else
    if k < 112901 then
      if k < 112899 then
        if k = 112897 then [⟨2,0,2,0,4,1,0,0⟩,⟨2,0,1,3,1,2,0,0⟩,⟨0,4,0,2,0,3,0,0⟩,⟨1,2,0,3,2,0,1,0⟩,⟨0,2,3,2,1,0,0,1⟩] else []
      else
        if k = 112899 then [⟨1,2,1,2,0,3,0,0⟩,⟨2,0,1,3,2,0,1,0⟩,⟨0,2,4,1,0,0,2,0⟩,⟨0,2,4,0,2,0,0,1⟩] else []
    else
      if k < 112903 then
        if k = 112901 then [⟨1,3,0,0,3,2,0,0⟩,⟨1,2,2,0,1,3,0,0⟩,⟨2,0,2,1,3,0,1,0⟩,⟨0,3,3,0,0,2,1,0⟩,⟨0,3,2,1,2,0,0,1⟩] else []
      else
        if k = 112903 then [⟨2,1,1,0,3,2,0,0⟩,⟨2,1,0,3,0,3,0,0⟩,⟨2,0,3,0,1,3,0,0⟩,⟨2,1,0,2,3,0,1,0⟩,⟨1,1,3,2,0,0,2,0⟩,⟨0,4,0,3,0,0,2,0⟩,⟨0,3,3,0,1,0,2,0⟩,⟨0,4,0,2,2,0,0,1⟩,⟨0,3,2,2,0,1,0,1⟩] else []

def sevenPart97 (k : ℕ) : List Row :=
  if k < 112913 then
    if k < 112909 then
      if k < 112907 then
        if k = 112905 then [⟨2,0,3,0,2,1,1,0⟩,⟨1,2,1,3,0,0,2,0⟩] else []
      else
        if k = 112907 then [⟨3,0,0,1,3,2,0,0⟩,⟨2,0,3,1,0,2,1,0⟩,⟨1,3,0,2,0,2,1,0⟩,⟨1,2,2,0,3,0,0,1⟩] else []
    else
      if k < 112911 then
        if k = 112909 then [⟨3,0,0,2,1,3,0,0⟩,⟨2,1,2,0,0,4,0,0⟩,⟨2,1,0,4,0,0,2,0⟩,⟨2,0,3,1,1,0,2,0⟩,⟨1,3,0,2,1,0,2,0⟩,⟨0,5,0,0,2,0,2,0⟩,⟨0,4,2,0,0,1,2,0⟩,⟨2,1,0,3,2,0,0,1⟩,⟨2,0,3,0,3,0,0,1⟩,⟨2,0,2,3,0,1,0,1⟩] else []
      else
        if k = 112911 then [⟨3,0,1,0,2,3,0,0⟩,⟨2,2,0,1,0,4,0,0⟩,⟨3,0,0,2,2,1,1,0⟩,⟨2,2,0,0,3,1,1,0⟩,⟨1,3,1,0,2,0,2,0⟩,⟨1,2,3,0,0,1,2,0⟩,⟨0,4,2,0,0,2,0,1⟩] else []
  else
    if k < 112917 then
      if k < 112915 then
        if k = 112913 then [⟨3,0,0,3,0,2,1,0⟩,⟨2,0,4,0,0,1,2,0⟩,⟨1,2,3,0,0,2,0,1⟩] else []
      else
        if k = 112915 then [⟨3,0,0,3,1,0,2,0⟩,⟨3,0,0,2,3,0,0,1⟩,⟨2,2,0,0,4,0,0,1⟩,⟨2,0,4,0,0,2,0,1⟩,⟨2,0,3,2,0,0,1,1⟩] else []
    else
      if k < 112919 then
        if k = 112917 then [⟨2,2,1,0,0,3,1,0⟩,⟨3,0,1,1,2,0,2,0⟩,⟨0,3,4,0,0,0,0,2⟩] else []
      else
        if k = 112919 then [⟨3,1,0,0,2,2,1,0⟩,⟨3,0,2,0,0,3,1,0⟩,⟨3,0,1,2,0,1,2,0⟩,⟨1,3,2,0,0,0,3,0⟩,⟨0,4,2,1,0,0,0,2⟩] else []

def sevenPart98 (k : ℕ) : List Row :=
  if k < 112929 then
    if k < 112925 then
      if k < 112923 then
        if k = 112921 then [⟨3,1,0,0,3,0,2,0⟩,⟨3,0,2,0,1,1,2,0⟩,⟨2,1,3,0,0,0,3,0⟩,⟨3,0,1,2,0,2,0,1⟩,⟨1,2,3,1,0,0,0,2⟩,⟨0,5,0,2,0,0,0,2⟩] else []
      else
        if k = 112923 then [⟨2,2,1,1,0,0,3,0⟩,⟨3,0,2,0,1,2,0,1⟩,⟨2,0,4,1,0,0,0,2⟩,⟨1,3,1,2,0,0,0,2⟩] else []
    else
      if k < 112927 then
        if k = 112925 then [⟨3,0,2,1,0,0,3,0⟩,⟨3,0,2,0,2,0,1,1⟩,⟨1,3,2,0,1,0,0,2⟩] else []
      else
        if k = 112927 then [⟨3,1,1,0,0,2,2,0⟩,⟨3,1,0,2,0,0,3,0⟩,⟨2,3,0,0,1,0,3,0⟩,⟨2,3,0,0,0,3,0,1⟩,⟨2,1,3,0,1,0,0,2⟩] else []
  else
    if k < 112933 then
      if k < 112931 then
        if k = 112929 then [⟨4,0,0,0,2,1,2,0⟩,⟨3,0,1,3,0,0,0,2⟩] else []
      else
        if k = 112931 then [⟨4,0,0,1,0,2,2,0⟩,⟨4,0,0,0,2,2,0,1⟩,⟨3,0,2,1,1,0,0,2⟩] else []
    else
      if k < 112935 then
        if k = 112933 then [⟨3,0,3,0,0,0,2,1⟩,⟨2,3,0,1,0,0,2,1⟩,⟨3,1,0,2,1,0,0,2⟩] else []
      else
        if k = 112935 then [⟨3,2,0,0,0,1,3,0⟩,⟨3,1,1,0,2,0,0,2⟩,⟨3,0,3,0,0,1,0,2⟩,⟨2,3,0,1,0,1,0,2⟩] else []

def sevenPart99 (k : ℕ) : List Row :=
  if k < 112945 then
    if k < 112941 then
      if k < 112939 then
        if k = 112937 then [⟨3,2,0,0,0,2,1,1⟩] else []
      else
        if k = 112939 then [⟨4,0,0,2,0,0,2,1⟩,⟨3,2,0,0,1,0,2,1⟩,⟨4,0,0,1,2,0,0,2⟩] else []
    else
      if k < 112943 then
        if k = 112941 then [⟨4,0,0,2,0,1,0,2⟩,⟨3,2,0,0,1,1,0,2⟩,⟨2,3,1,0,0,0,1,2⟩] else []
      else
        if k = 112943 then [⟨3,1,2,0,0,0,1,2⟩] else []
  else
    if k < 112951 then
      if k < 112949 then
        if k = 112945 then [⟨3,2,0,1,0,0,1,2⟩] else []
      else
        if k = 112949 then [⟨4,1,0,0,0,2,0,2⟩] else []
    else
      if k < 112953 then
        if k = 112951 then [⟨2,4,0,0,0,0,0,3⟩] else []
      else
        if k = 112953 then [⟨3,2,1,0,0,0,0,3⟩] else []

def sevenPart100 (k : ℕ) : List Row :=
  if k < 113398 then
    if k < 113394 then
      if k < 113392 then
        if k = 112955 then [⟨4,0,2,0,0,0,0,3⟩] else []
      else
        if k = 113392 then [⟨0,0,3,4,2,0,0,0⟩] else []
    else
      if k < 113396 then
        if k = 113394 then [⟨0,0,4,2,3,0,0,0⟩] else []
      else
        if k = 113396 then [⟨0,1,2,3,3,0,0,0⟩] else []
  else
    if k < 113402 then
      if k < 113400 then
        if k = 113398 then [⟨0,2,0,4,3,0,0,0⟩] else []
      else
        if k = 113400 then [⟨0,2,1,2,4,0,0,0⟩,⟨0,1,3,2,2,1,0,0⟩,⟨0,0,5,2,0,2,0,0⟩] else []
    else
      if k < 113404 then
        if k = 113402 then [⟨1,0,2,2,4,0,0,0⟩,⟨0,2,2,0,5,0,0,0⟩,⟨0,2,1,3,2,1,0,0⟩,⟨0,1,3,3,0,2,0,0⟩] else []
      else
        if k = 113404 then [⟨1,0,2,3,2,1,0,0⟩,⟨0,2,2,1,3,1,0,0⟩,⟨0,2,1,4,0,2,0,0⟩] else []

def sevenPart101 (k : ℕ) : List Row :=
  if k < 113414 then
    if k < 113410 then
      if k < 113408 then
        if k = 113406 then [⟨0,3,0,2,3,1,0,0⟩,⟨1,0,2,4,0,2,0,0⟩] else []
      else
        if k = 113408 then [⟨1,0,3,2,1,2,0,0⟩,⟨0,3,0,3,1,2,0,0⟩] else []
    else
      if k < 113412 then
        if k = 113410 then [⟨2,0,0,2,5,0,0,0⟩,⟨1,0,4,0,2,2,0,0⟩,⟨0,3,1,1,2,2,0,0⟩,⟨0,2,3,1,0,3,0,0⟩,⟨1,0,3,2,2,0,1,0⟩,⟨0,3,0,3,2,0,1,0⟩,⟨0,2,3,0,3,0,1,0⟩,⟨0,2,2,3,0,1,1,0⟩] else []
      else
        if k = 113412 then [⟨2,0,0,3,3,1,0,0⟩,⟨0,3,1,2,0,3,0,0⟩] else []
  else
    if k < 113418 then
      if k < 113416 then
        if k = 113414 then [⟨2,0,0,4,1,2,0,0⟩,⟨0,4,0,0,3,2,0,0⟩,⟨1,1,2,2,0,3,0,0⟩,⟨0,3,2,0,1,3,0,0⟩,⟨0,2,2,3,1,0,0,1⟩] else []
      else
        if k = 113416 then [⟨1,2,1,0,3,2,0,0⟩,⟨1,2,0,3,0,3,0,0⟩,⟨2,0,0,4,2,0,1,0⟩,⟨1,2,0,2,3,0,1,0⟩,⟨0,3,2,0,2,1,1,0⟩,⟨0,2,4,0,0,2,1,0⟩,⟨0,2,3,1,2,0,0,1⟩] else []
    else
      if k < 113420 then
        if k = 113418 then [⟨2,0,1,3,0,3,0,0⟩,⟨2,0,1,2,3,0,1,0⟩,⟨0,3,2,1,0,2,1,0⟩,⟨1,0,4,2,0,0,2,0⟩,⟨0,3,1,3,0,0,2,0⟩,⟨0,2,4,0,1,0,2,0⟩,⟨0,3,1,2,2,0,0,1⟩,⟨0,2,3,2,0,1,0,1⟩] else []
      else
        if k = 113420 then [⟨2,1,0,1,3,2,0,0⟩,⟨2,0,2,1,1,3,0,0⟩,⟨2,0,2,0,4,0,1,0⟩,⟨0,4,0,2,0,2,1,0⟩,⟨1,1,2,3,0,0,2,0⟩,⟨0,3,2,1,1,0,2,0⟩,⟨0,3,2,0,3,0,0,1⟩] else []

def sevenPart102 (k : ℕ) : List Row :=
  if k < 113430 then
    if k < 113426 then
      if k < 113424 then
        if k = 113422 then [⟨2,1,0,2,1,3,0,0⟩,⟨1,3,0,0,2,3,0,0⟩,⟨1,2,2,0,0,4,0,0⟩,⟨1,2,0,4,0,0,2,0⟩,⟨0,4,0,2,1,0,2,0⟩,⟨1,2,0,3,2,0,0,1⟩] else []
      else
        if k = 113424 then [⟨2,1,1,0,2,3,0,0⟩,⟨2,0,3,0,0,4,0,0⟩,⟨2,0,1,4,0,0,2,0⟩,⟨0,4,1,0,2,0,2,0⟩,⟨0,3,3,0,0,1,2,0⟩,⟨2,0,1,3,2,0,0,1⟩] else []
    else
      if k < 113428 then
        if k = 113426 then [⟨3,0,0,0,4,2,0,0⟩,⟨2,1,0,3,0,2,1,0⟩,⟨2,0,3,0,1,2,1,0⟩,⟨2,0,2,1,3,0,0,1⟩,⟨0,3,3,0,0,2,0,1⟩,⟨0,3,2,2,0,0,1,1⟩] else []
      else
        if k = 113428 then [⟨3,0,0,1,2,3,0,0⟩,⟨2,1,0,3,1,0,2,0⟩,⟨1,3,0,1,2,0,2,0⟩,⟨2,1,0,2,3,0,0,1⟩] else []
  else
    if k < 113434 then
      if k < 113432 then
        if k = 113430 then [⟨3,0,0,2,0,4,0,0⟩,⟨2,2,0,0,1,4,0,0⟩,⟨2,0,3,1,0,1,2,0⟩,⟨1,3,0,2,0,1,2,0⟩,⟨2,0,3,0,2,1,0,1⟩] else []
      else
        if k = 113432 then [⟨3,0,0,2,1,2,1,0⟩,⟨2,1,2,0,0,3,1,0⟩,⟨0,4,2,0,0,0,3,0⟩,⟨2,0,3,1,0,2,0,1⟩,⟨1,3,0,2,0,2,0,1⟩,⟨2,0,2,3,0,0,1,1⟩,⟨0,2,5,0,0,0,0,2⟩] else []
    else
      if k < 113436 then
        if k = 113434 then [⟨3,0,1,0,2,2,1,0⟩,⟨2,2,0,1,0,3,1,0⟩,⟨1,2,3,0,0,0,3,0⟩,⟨0,3,3,1,0,0,0,2⟩] else []
      else
        if k = 113436 then [⟨3,0,1,0,3,0,2,0⟩,⟨3,0,0,3,0,1,2,0⟩,⟨2,0,4,0,0,0,3,0⟩,⟨3,0,0,2,2,1,0,1⟩,⟨2,2,0,0,3,1,0,1⟩,⟨0,4,1,2,0,0,0,2⟩] else []

def sevenPart103 (k : ℕ) : List Row :=
  if k < 113446 then
    if k < 113442 then
      if k < 113440 then
        if k = 113438 then [⟨1,4,0,0,0,2,2,0⟩,⟨2,1,2,1,0,0,3,0⟩,⟨3,0,0,3,0,2,0,1⟩,⟨0,4,2,0,1,0,0,2⟩] else []
      else
        if k = 113440 then [⟨1,3,0,3,0,0,0,2⟩,⟨1,2,3,0,1,0,0,2⟩] else []
    else
      if k < 113444 then
        if k = 113442 then [⟨3,1,0,0,2,1,2,0⟩,⟨3,0,1,2,0,0,3,0⟩,⟨2,2,1,0,1,0,3,0⟩,⟨2,2,1,0,0,3,0,1⟩,⟨2,1,1,3,0,0,0,2⟩,⟨2,0,4,0,1,0,0,2⟩] else []
      else
        if k = 113444 then [⟨3,1,0,1,0,2,2,0⟩,⟨3,0,2,0,1,0,3,0⟩,⟨3,1,0,0,2,2,0,1⟩,⟨3,0,2,0,0,3,0,1⟩,⟨1,3,2,0,0,0,2,1⟩] else []
  else
    if k < 113450 then
      if k < 113448 then
        if k = 113446 then [⟨2,1,3,0,0,0,2,1⟩,⟨3,0,0,4,0,0,0,2⟩,⟨1,4,0,0,2,0,0,2⟩,⟨1,3,2,0,0,1,0,2⟩] else []
      else
        if k = 113448 then [⟨2,3,0,0,0,1,3,0⟩,⟨3,0,1,2,1,0,0,2⟩,⟨2,1,3,0,0,1,0,2⟩] else []
    else
      if k < 113452 then
        if k = 113450 then [⟨4,0,0,0,1,2,2,0⟩,⟨2,3,0,0,0,2,1,1⟩,⟨3,0,2,1,0,0,2,1⟩] else []
      else
        if k = 113452 then [⟨4,0,0,0,2,0,3,0⟩,⟨3,1,0,2,0,0,2,1⟩,⟨2,3,0,0,1,0,2,1⟩,⟨3,1,0,1,2,0,0,2⟩,⟨3,0,2,1,0,1,0,2⟩] else []

def sevenPart104 (k : ℕ) : List Row :=
  if k < 113466 then
    if k < 113460 then
      if k < 113458 then
        if k = 113454 then [⟨3,1,0,2,0,1,0,2⟩,⟨2,3,0,0,1,1,0,2⟩] else []
      else
        if k = 113458 then [⟨3,2,0,0,0,0,4,0⟩,⟨4,0,0,0,3,0,0,2⟩,⟨3,0,3,0,0,0,1,2⟩,⟨2,3,0,1,0,0,1,2⟩] else []
    else
      if k < 113464 then
        if k = 113460 then [⟨3,2,0,0,0,1,2,1⟩] else []
      else
        if k = 113464 then [⟨4,0,1,0,0,2,0,2⟩,⟨4,0,0,2,0,0,1,2⟩,⟨3,2,0,0,1,0,1,2⟩] else []
  else
    if k < 113470 then
      if k < 113468 then
        if k = 113466 then [⟨2,3,1,0,0,0,0,3⟩] else []
      else
        if k = 113468 then [⟨3,1,2,0,0,0,0,3⟩] else []
    else
      if k < 113482 then
        if k = 113470 then [⟨3,2,0,1,0,0,0,3⟩] else []
      else
        if k = 113482 then [⟨5,0,0,0,0,0,2,2⟩] else []

def sevenPart105 (k : ℕ) : List Row :=
  if k < 113919 then
    if k < 113915 then
      if k < 113911 then
        if k = 113909 then [⟨0,0,2,5,2,0,0,0⟩] else []
      else
        if k = 113911 then [⟨0,0,3,3,3,0,0,0⟩] else []
    else
      if k < 113917 then
        if k = 113915 then [⟨0,1,2,2,4,0,0,0⟩,⟨0,0,4,2,2,1,0,0⟩] else []
      else
        if k = 113917 then [⟨0,2,0,3,4,0,0,0⟩,⟨0,1,2,3,2,1,0,0⟩,⟨0,0,4,3,0,2,0,0⟩] else []
  else
    if k < 113923 then
      if k < 113921 then
        if k = 113919 then [⟨0,2,0,4,2,1,0,0⟩,⟨0,1,2,4,0,2,0,0⟩] else []
      else
        if k = 113921 then [⟨0,2,1,2,3,1,0,0⟩,⟨0,2,0,5,0,2,0,0⟩,⟨0,1,3,2,1,2,0,0⟩] else []
    else
      if k < 113925 then
        if k = 113923 then [⟨1,0,2,2,3,1,0,0⟩,⟨0,2,2,0,4,1,0,0⟩,⟨0,2,1,3,1,2,0,0⟩,⟨0,1,4,0,2,2,0,0⟩,⟨0,1,3,2,2,0,1,0⟩] else []
      else
        if k = 113925 then [⟨1,0,2,3,1,2,0,0⟩,⟨0,2,1,3,2,0,1,0⟩] else []

def sevenPart106 (k : ℕ) : List Row :=
  if k < 113935 then
    if k < 113931 then
      if k < 113929 then
        if k = 113927 then [⟨1,0,3,1,2,2,0,0⟩,⟨1,0,2,3,2,0,1,0⟩,⟨0,2,2,1,3,0,1,0⟩] else []
      else
        if k = 113929 then [⟨0,3,1,0,3,2,0,0⟩,⟨1,0,3,2,0,3,0,0⟩,⟨0,3,0,3,0,3,0,0⟩,⟨0,2,3,0,1,3,0,0⟩,⟨0,3,0,2,3,0,1,0⟩] else []
    else
      if k < 113933 then
        if k = 113931 then [⟨2,0,0,2,4,1,0,0⟩,⟨1,1,2,0,3,2,0,0⟩,⟨0,2,3,0,2,1,1,0⟩,⟨0,1,4,2,0,0,2,0⟩] else []
      else
        if k = 113933 then [⟨1,2,0,1,3,2,0,0⟩,⟨0,2,3,1,0,2,1,0⟩] else []
  else
    if k < 113939 then
      if k < 113937 then
        if k = 113935 then [⟨2,0,1,1,3,2,0,0⟩,⟨2,0,0,4,0,3,0,0⟩,⟨1,2,0,2,1,3,0,0⟩,⟨0,4,0,0,2,3,0,0⟩,⟨0,3,2,0,0,4,0,0⟩,⟨2,0,0,3,3,0,1,0⟩,⟨0,3,1,2,0,2,1,0⟩,⟨1,0,3,3,0,0,2,0⟩,⟨0,3,0,4,0,0,2,0⟩,⟨0,2,3,1,1,0,2,0⟩,⟨1,0,3,2,2,0,0,1⟩,⟨0,3,0,3,2,0,0,1⟩,⟨0,2,3,0,3,0,0,1⟩,⟨0,2,2,3,0,1,0,1⟩] else []
      else
        if k = 113937 then [⟨2,0,1,2,1,3,0,0⟩,⟨1,2,1,0,2,3,0,0⟩,⟨0,3,2,0,1,2,1,0⟩,⟨0,3,1,2,1,0,2,0⟩] else []
    else
      if k < 113941 then
        if k = 113939 then [⟨2,1,0,0,4,2,0,0⟩,⟨1,2,0,3,0,2,1,0⟩,⟨0,2,4,0,0,1,2,0⟩] else []
      else
        if k = 113941 then [⟨2,1,0,1,2,3,0,0⟩,⟨2,0,2,1,0,4,0,0⟩,⟨2,0,2,0,3,1,1,0⟩,⟨2,0,1,3,0,2,1,0⟩,⟨2,0,0,5,0,0,2,0⟩,⟨1,2,0,3,1,0,2,0⟩,⟨1,1,3,0,2,0,2,0⟩,⟨0,4,0,1,2,0,2,0⟩,⟨0,3,2,1,0,1,2,0⟩,⟨2,0,0,4,2,0,0,1⟩,⟨1,2,0,2,3,0,0,1⟩,⟨0,3,2,0,2,1,0,1⟩,⟨0,2,4,0,0,2,0,1⟩,⟨0,2,3,2,0,0,1,1⟩] else []

def sevenPart107 (k : ℕ) : List Row :=
  if k < 113951 then
    if k < 113947 then
      if k < 113945 then
        if k = 113943 then [⟨2,1,0,2,0,4,0,0⟩,⟨2,0,1,3,1,0,2,0⟩,⟨0,4,0,2,0,1,2,0⟩,⟨2,0,1,2,3,0,0,1⟩,⟨0,3,2,1,0,2,0,1⟩] else []
      else
        if k = 113945 then [⟨1,3,0,0,2,2,1,0⟩,⟨1,2,2,0,0,3,1,0⟩,⟨2,0,2,0,4,0,0,1⟩,⟨0,4,0,2,0,2,0,1⟩] else []
    else
      if k < 113949 then
        if k = 113947 then [⟨3,0,0,0,3,3,0,0⟩,⟨2,0,3,0,0,3,1,0⟩,⟨1,3,0,0,3,0,2,0⟩,⟨0,3,3,0,0,0,3,0⟩] else []
      else
        if k = 113949 then [⟨2,1,1,0,3,0,2,0⟩,⟨2,1,0,3,0,1,2,0⟩,⟨2,0,3,0,1,1,2,0⟩,⟨0,2,4,1,0,0,0,2⟩] else []
  else
    if k < 113955 then
      if k < 113953 then
        if k = 113951 then [⟨2,2,0,0,0,5,0,0⟩,⟨3,0,0,1,2,2,1,0⟩,⟨0,5,0,0,0,2,2,0⟩,⟨1,2,2,1,0,0,3,0⟩,⟨2,1,0,3,0,2,0,1⟩,⟨2,0,3,0,1,2,0,1⟩] else []
      else
        if k = 113953 then [⟨3,0,0,2,0,3,1,0⟩,⟨2,2,0,0,1,3,1,0⟩,⟨3,0,0,1,3,0,2,0⟩,⟨1,3,1,0,0,2,2,0⟩,⟨2,0,3,1,0,0,3,0⟩,⟨1,3,0,2,0,0,3,0⟩,⟨2,0,3,0,2,0,1,1⟩,⟨1,1,3,2,0,0,0,2⟩,⟨0,4,0,3,0,0,0,2⟩,⟨0,3,3,0,1,0,0,2⟩] else []
    else
      if k < 113957 then
        if k = 113955 then [⟨3,0,0,2,1,1,2,0⟩,⟨2,1,1,2,0,0,3,0⟩,⟨1,2,1,3,0,0,0,2⟩] else []
      else
        if k = 113957 then [⟨3,0,1,0,2,1,2,0⟩,⟨2,1,2,0,1,0,3,0⟩,⟨3,0,0,2,1,2,0,1⟩,⟨2,1,2,0,0,3,0,1⟩,⟨0,4,2,0,0,0,2,1⟩] else []

def sevenPart108 (k : ℕ) : List Row :=
  if k < 113967 then
    if k < 113963 then
      if k < 113961 then
        if k = 113959 then [⟨3,0,1,1,0,2,2,0⟩,⟨3,0,0,3,0,0,3,0⟩,⟨2,2,0,1,1,0,3,0⟩,⟨3,0,1,0,2,2,0,1⟩,⟨2,2,0,1,0,3,0,1⟩,⟨3,0,0,2,2,0,1,1⟩,⟨2,2,0,0,3,0,1,1⟩,⟨1,2,3,0,0,0,2,1⟩,⟨2,1,0,4,0,0,0,2⟩,⟨2,0,3,1,1,0,0,2⟩,⟨1,3,0,2,1,0,0,2⟩,⟨0,5,0,0,2,0,0,2⟩,⟨0,4,2,0,0,1,0,2⟩] else []
      else
        if k = 113961 then [⟨2,0,4,0,0,0,2,1⟩,⟨1,3,1,0,2,0,0,2⟩,⟨1,2,3,0,0,1,0,2⟩] else []
    else
      if k < 113965 then
        if k = 113963 then [⟨3,1,0,0,1,2,2,0⟩,⟨2,2,1,0,0,1,3,0⟩,⟨2,0,4,0,0,1,0,2⟩] else []
      else
        if k = 113965 then [⟨3,1,0,0,2,0,3,0⟩,⟨3,0,2,0,0,1,3,0⟩,⟨3,0,0,3,1,0,0,2⟩] else []
  else
    if k < 113971 then
      if k < 113969 then
        if k = 113967 then [⟨3,0,2,0,0,2,1,1⟩,⟨3,0,1,2,0,0,2,1⟩,⟨3,0,1,1,2,0,0,2⟩] else []
      else
        if k = 113969 then [⟨3,0,2,0,1,0,2,1⟩,⟨3,0,1,2,0,1,0,2⟩,⟨1,3,2,0,0,0,1,2⟩] else []
    else
      if k < 113973 then
        if k = 113971 then [⟨4,0,0,0,0,3,2,0⟩,⟨2,3,0,0,0,0,4,0⟩,⟨3,1,0,0,3,0,0,2⟩,⟨3,0,2,0,1,1,0,2⟩,⟨2,1,3,0,0,0,1,2⟩] else []
      else
        if k = 113973 then [⟨2,3,0,0,0,1,2,1⟩] else []

def sevenPart109 (k : ℕ) : List Row :=
  if k < 113983 then
    if k < 113979 then
      if k < 113977 then
        if k = 113975 then [⟨3,0,2,1,0,0,1,2⟩] else []
      else
        if k = 113977 then [⟨4,0,0,0,2,0,2,1⟩,⟨3,1,1,0,0,2,0,2⟩,⟨3,1,0,2,0,0,1,2⟩,⟨2,3,0,0,1,0,1,2⟩] else []
    else
      if k < 113981 then
        if k = 113979 then [⟨4,0,0,0,2,1,0,2⟩] else []
      else
        if k = 113981 then [⟨4,0,0,1,0,2,0,2⟩] else []
  else
    if k < 113989 then
      if k < 113985 then
        if k = 113983 then [⟨3,2,0,0,0,0,3,1⟩,⟨3,0,3,0,0,0,0,3⟩,⟨2,3,0,1,0,0,0,3⟩] else []
      else
        if k = 113985 then [⟨3,2,0,0,0,1,1,2⟩] else []
    else
      if k < 113995 then
        if k = 113989 then [⟨4,0,0,2,0,0,0,3⟩,⟨3,2,0,0,1,0,0,3⟩] else []
      else
        if k = 113995 then [⟨4,1,0,0,0,0,2,2⟩] else []

def sevenPart110 (k : ℕ) : List Row :=
  if k < 114436 then
    if k < 114432 then
      if k < 114430 then
        if k = 114428 then [⟨0,0,2,4,3,0,0,0⟩] else []
      else
        if k = 114430 then [⟨0,0,3,2,4,0,0,0⟩] else []
    else
      if k < 114434 then
        if k = 114432 then [⟨0,0,3,3,2,1,0,0⟩] else []
      else
        if k = 114434 then [⟨0,0,3,4,0,2,0,0⟩] else []
  else
    if k < 114440 then
      if k < 114438 then
        if k = 114436 then [⟨0,2,0,2,5,0,0,0⟩,⟨0,1,2,2,3,1,0,0⟩,⟨0,0,4,2,1,2,0,0⟩] else []
      else
        if k = 114438 then [⟨0,2,0,3,3,1,0,0⟩,⟨0,1,2,3,1,2,0,0⟩,⟨0,0,5,0,2,2,0,0⟩,⟨0,0,4,2,2,0,1,0⟩] else []
    else
      if k < 114442 then
        if k = 114440 then [⟨0,2,0,4,1,2,0,0⟩,⟨0,1,3,1,2,2,0,0⟩,⟨0,1,2,3,2,0,1,0⟩] else []
      else
        if k = 114442 then [⟨0,1,3,2,0,3,0,0⟩,⟨0,2,0,4,2,0,1,0⟩] else []

def sevenPart111 (k : ℕ) : List Row :=
  if k < 114452 then
    if k < 114448 then
      if k < 114446 then
        if k = 114444 then [⟨0,2,1,3,0,3,0,0⟩,⟨0,2,1,2,3,0,1,0⟩] else []
      else
        if k = 114446 then [⟨1,1,0,3,2,2,0,0⟩,⟨1,0,3,0,3,2,0,0⟩,⟨0,3,0,1,3,2,0,0⟩,⟨1,0,2,3,0,3,0,0⟩,⟨0,2,2,1,1,3,0,0⟩,⟨1,0,2,2,3,0,1,0⟩,⟨0,2,2,0,4,0,1,0⟩,⟨0,0,5,2,0,0,2,0⟩] else []
    else
      if k < 114450 then
        if k = 114448 then [⟨0,3,0,2,1,3,0,0⟩,⟨0,1,3,3,0,0,2,0⟩,⟨0,1,3,2,2,0,0,1⟩] else []
      else
        if k = 114450 then [⟨0,3,1,0,2,3,0,0⟩,⟨0,2,3,0,0,4,0,0⟩,⟨0,3,0,2,2,1,1,0⟩,⟨0,2,1,4,0,0,2,0⟩,⟨0,2,1,3,2,0,0,1⟩] else []
  else
    if k < 114456 then
      if k < 114454 then
        if k = 114452 then [⟨1,2,0,0,4,2,0,0⟩,⟨1,1,2,0,2,3,0,0⟩,⟨1,0,3,2,0,2,1,0⟩,⟨0,3,0,3,0,2,1,0⟩,⟨0,2,3,0,1,2,1,0⟩,⟨1,0,2,4,0,0,2,0⟩,⟨1,0,2,3,2,0,0,1⟩,⟨0,2,2,1,3,0,0,1⟩] else []
      else
        if k = 114454 then [⟨2,0,1,0,4,2,0,0⟩,⟨2,0,0,3,1,3,0,0⟩,⟨1,2,0,1,2,3,0,0⟩,⟨2,0,0,2,4,0,1,0⟩,⟨1,0,3,2,1,0,2,0⟩,⟨0,3,0,3,1,0,2,0⟩,⟨0,3,0,2,3,0,0,1⟩] else []
    else
      if k < 114458 then
        if k = 114456 then [⟨2,0,1,1,2,3,0,0⟩,⟨1,2,0,2,0,4,0,0⟩,⟨2,0,0,3,2,1,1,0⟩,⟨1,0,4,0,2,0,2,0⟩,⟨0,3,1,1,2,0,2,0⟩,⟨0,2,3,1,0,1,2,0⟩,⟨0,2,3,0,2,1,0,1⟩] else []
      else
        if k = 114458 then [⟨2,0,1,2,0,4,0,0⟩,⟨2,0,0,4,0,2,1,0⟩,⟨0,4,0,0,2,2,1,0⟩,⟨0,3,2,0,0,3,1,0⟩,⟨0,3,1,2,0,1,2,0⟩,⟨0,2,3,1,0,2,0,1⟩,⟨0,2,2,3,0,0,1,1⟩] else []

def sevenPart112 (k : ℕ) : List Row :=
  if k < 114468 then
    if k < 114464 then
      if k < 114462 then
        if k = 114460 then [⟨2,1,0,0,3,3,0,0⟩,⟨2,0,2,0,1,4,0,0⟩,⟨2,0,0,4,1,0,2,0⟩,⟨0,4,0,0,3,0,2,0⟩,⟨0,3,2,0,1,1,2,0⟩,⟨2,0,0,3,3,0,0,1⟩,⟨0,3,1,2,0,2,0,1⟩] else []
      else
        if k = 114462 then [⟨1,2,1,0,3,0,2,0⟩,⟨1,2,0,3,0,1,2,0⟩,⟨0,2,4,0,0,0,3,0⟩,⟨0,3,2,0,1,2,0,1⟩] else []
    else
      if k < 114466 then
        if k = 114464 then [⟨2,0,2,1,0,3,1,0⟩,⟨2,0,1,3,0,1,2,0⟩,⟨0,3,2,1,0,0,3,0⟩,⟨1,2,0,3,0,2,0,1⟩,⟨0,3,2,0,2,0,1,1⟩] else []
      else
        if k = 114466 then [⟨2,1,0,2,0,3,1,0⟩,⟨2,1,0,1,3,0,2,0⟩,⟨0,4,1,0,0,2,2,0⟩,⟨0,4,0,2,0,0,3,0⟩,⟨2,0,2,0,3,1,0,1⟩,⟨2,0,1,3,0,2,0,1⟩] else []
  else
    if k < 114472 then
      if k < 114470 then
        if k = 114468 then [⟨3,0,0,0,2,4,0,0⟩,⟨1,3,0,0,2,1,2,0⟩,⟨1,2,1,2,0,0,3,0⟩,⟨1,0,4,2,0,0,0,2⟩,⟨0,3,1,3,0,0,0,2⟩,⟨0,2,4,0,1,0,0,2⟩] else []
      else
        if k = 114470 then [⟨3,0,0,0,3,2,1,0⟩,⟨1,3,0,1,0,2,2,0⟩,⟨1,2,2,0,1,0,3,0⟩,⟨1,3,0,0,2,2,0,1⟩,⟨1,2,2,0,0,3,0,1⟩,⟨1,1,2,3,0,0,0,2⟩,⟨0,3,2,1,1,0,0,2⟩] else []
    else
      if k < 114474 then
        if k = 114472 then [⟨3,0,0,0,4,0,2,0⟩,⟨2,1,0,3,0,0,3,0⟩,⟨2,0,3,0,1,0,3,0⟩,⟨2,0,3,0,0,3,0,1⟩,⟨0,3,3,0,0,0,2,1⟩,⟨1,2,0,4,0,0,0,2⟩,⟨0,4,0,2,1,0,0,2⟩] else []
      else
        if k = 114474 then [⟨2,2,0,0,0,4,1,0⟩,⟨3,0,0,1,2,1,2,0⟩,⟨2,0,1,4,0,0,0,2⟩,⟨0,4,1,0,2,0,0,2⟩,⟨0,3,3,0,0,1,0,2⟩] else []

def sevenPart113 (k : ℕ) : List Row :=
  if k < 114484 then
    if k < 114480 then
      if k < 114478 then
        if k = 114476 then [⟨3,0,0,1,2,2,0,1⟩] else []
      else
        if k = 114478 then [⟨3,0,1,0,1,2,2,0⟩,⟨3,0,0,2,1,0,3,0⟩,⟨2,1,2,0,0,1,3,0⟩,⟨3,0,0,2,0,3,0,1⟩,⟨2,2,0,0,1,3,0,1⟩,⟨2,0,3,1,0,0,2,1⟩,⟨1,3,0,2,0,0,2,1⟩,⟨2,1,0,3,1,0,0,2⟩,⟨1,3,0,1,2,0,0,2⟩] else []
    else
      if k < 114482 then
        if k = 114480 then [⟨3,0,1,0,2,0,3,0⟩,⟨2,2,0,1,0,1,3,0⟩,⟨2,0,3,1,0,1,0,2⟩,⟨1,3,0,2,0,1,0,2⟩] else []
      else
        if k = 114482 then [⟨0,4,2,0,0,0,1,2⟩] else []
  else
    if k < 114488 then
      if k < 114486 then
        if k = 114484 then [⟨3,1,0,0,0,3,2,0⟩,⟨3,0,0,3,0,0,2,1⟩,⟨1,2,3,0,0,0,1,2⟩] else []
      else
        if k = 114486 then [⟨2,2,1,0,0,0,4,0⟩,⟨3,0,1,0,3,0,0,2⟩,⟨3,0,0,3,0,1,0,2⟩,⟨2,0,4,0,0,0,1,2⟩] else []
    else
      if k < 114490 then
        if k = 114488 then [⟨3,0,2,0,0,0,4,0⟩,⟨1,4,0,0,0,2,0,2⟩] else []
      else
        if k = 114490 then [⟨3,1,0,0,2,0,2,1⟩,⟨3,0,2,0,0,1,2,1⟩] else []

def sevenPart114 (k : ℕ) : List Row :=
  if k < 114500 then
    if k < 114496 then
      if k < 114494 then
        if k = 114492 then [⟨3,1,0,0,2,1,0,2⟩,⟨3,0,1,2,0,0,1,2⟩] else []
      else
        if k = 114494 then [⟨4,0,0,0,0,2,3,0⟩,⟨3,1,0,1,0,2,0,2⟩,⟨3,0,2,0,1,0,1,2⟩,⟨1,3,2,0,0,0,0,3⟩] else []
    else
      if k < 114498 then
        if k = 114496 then [⟨2,3,0,0,0,0,3,1⟩,⟨2,1,3,0,0,0,0,3⟩] else []
      else
        if k = 114498 then [⟨2,3,0,0,0,1,1,2⟩,⟨2,2,1,1,0,0,0,3⟩] else []
  else
    if k < 114510 then
      if k < 114502 then
        if k = 114500 then [⟨4,0,0,0,1,2,0,2⟩,⟨3,0,2,1,0,0,0,3⟩] else []
      else
        if k = 114502 then [⟨4,0,0,0,2,0,1,2⟩,⟨3,1,0,2,0,0,0,3⟩,⟨2,3,0,0,1,0,0,3⟩] else []
    else
      if k < 114947 then
        if k = 114510 then [⟨4,0,1,0,0,0,2,2⟩,⟨3,2,0,0,0,1,0,3⟩] else []
      else
        if k = 114947 then [⟨0,0,2,3,4,0,0,0⟩] else []

def sevenPart115 (k : ℕ) : List Row :=
  if k < 114957 then
    if k < 114953 then
      if k < 114951 then
        if k = 114949 then [⟨0,0,2,4,2,1,0,0⟩] else []
      else
        if k = 114951 then [⟨0,0,3,2,3,1,0,0⟩,⟨0,0,2,5,0,2,0,0⟩] else []
    else
      if k < 114955 then
        if k = 114953 then [⟨0,0,3,3,1,2,0,0⟩] else []
      else
        if k = 114955 then [⟨0,0,4,1,2,2,0,0⟩,⟨0,0,3,3,2,0,1,0⟩] else []
  else
    if k < 114961 then
      if k < 114959 then
        if k = 114957 then [⟨0,2,0,2,4,1,0,0⟩,⟨0,0,4,2,0,3,0,0⟩] else []
      else
        if k = 114959 then [⟨0,1,3,0,3,2,0,0⟩,⟨0,1,2,3,0,3,0,0⟩,⟨0,1,2,2,3,0,1,0⟩] else []
    else
      if k < 114963 then
        if k = 114961 then [⟨1,0,1,3,2,2,0,0⟩,⟨0,2,1,1,3,2,0,0⟩,⟨0,2,0,4,0,3,0,0⟩,⟨0,2,0,3,3,0,1,0⟩] else []
      else
        if k = 114963 then [⟨1,0,2,1,3,2,0,0⟩,⟨0,2,1,2,1,3,0,0⟩,⟨0,0,4,3,0,0,2,0⟩,⟨0,0,4,2,2,0,0,1⟩] else []

def sevenPart116 (k : ℕ) : List Row :=
  if k < 114973 then
    if k < 114969 then
      if k < 114967 then
        if k = 114965 then [⟨1,1,0,2,3,2,0,0⟩,⟨0,3,0,0,4,2,0,0⟩,⟨1,0,2,2,1,3,0,0⟩,⟨0,1,3,2,0,2,1,0⟩,⟨0,1,2,4,0,0,2,0⟩,⟨0,1,2,3,2,0,0,1⟩] else []
      else
        if k = 114967 then [⟨1,0,3,0,2,3,0,0⟩,⟨0,3,0,1,2,3,0,0⟩,⟨0,2,2,1,0,4,0,0⟩,⟨0,2,2,0,3,1,1,0⟩,⟨0,2,1,3,0,2,1,0⟩,⟨0,2,0,5,0,0,2,0⟩,⟨0,1,3,2,1,0,2,0⟩,⟨0,2,0,4,2,0,0,1⟩] else []
    else
      if k < 114971 then
        if k = 114969 then [⟨0,3,0,2,0,4,0,0⟩,⟨1,0,2,3,0,2,1,0⟩,⟨0,2,1,3,1,0,2,0⟩,⟨0,1,4,0,2,0,2,0⟩,⟨0,2,1,2,3,0,0,1⟩] else []
      else
        if k = 114971 then [⟨2,0,0,1,4,2,0,0⟩,⟨0,3,0,2,1,2,1,0⟩,⟨1,0,2,3,1,0,2,0⟩,⟨1,0,2,2,3,0,0,1⟩,⟨0,2,2,0,4,0,0,1⟩] else []
  else
    if k < 114977 then
      if k < 114975 then
        if k = 114973 then [⟨1,2,0,0,3,3,0,0⟩,⟨0,3,1,0,2,2,1,0⟩,⟨0,2,3,0,0,3,1,0⟩,⟨1,0,3,1,2,0,2,0⟩] else []
      else
        if k = 114975 then [⟨2,0,1,0,3,3,0,0⟩,⟨2,0,0,3,0,4,0,0⟩,⟨2,0,0,2,3,1,1,0⟩,⟨0,3,1,0,3,0,2,0⟩,⟨1,0,3,2,0,1,2,0⟩,⟨0,3,0,3,0,1,2,0⟩,⟨0,2,3,0,1,1,2,0⟩,⟨0,3,0,2,2,1,0,1⟩] else []
    else
      if k < 114979 then
        if k = 114977 then [⟨2,0,0,3,1,2,1,0⟩,⟨1,1,2,0,3,0,2,0⟩,⟨1,0,3,2,0,2,0,1⟩,⟨0,3,0,3,0,2,0,1⟩,⟨0,2,3,0,1,2,0,1⟩] else []
      else
        if k = 114979 then [⟨1,2,0,2,0,3,1,0⟩,⟨1,2,0,1,3,0,2,0⟩,⟨0,2,3,1,0,0,3,0⟩,⟨2,0,0,2,4,0,0,1⟩,⟨0,2,3,0,2,0,1,1⟩] else []

def sevenPart117 (k : ℕ) : List Row :=
  if k < 114989 then
    if k < 114985 then
      if k < 114983 then
        if k = 114981 then [⟨2,1,0,0,2,4,0,0⟩,⟨2,0,2,0,0,5,0,0⟩,⟨2,0,1,2,0,3,1,0⟩,⟨2,0,1,1,3,0,2,0⟩,⟨2,0,0,4,0,1,2,0⟩,⟨0,4,0,0,2,1,2,0⟩,⟨0,3,1,2,0,0,3,0⟩,⟨2,0,0,3,2,1,0,1⟩,⟨0,1,4,2,0,0,0,2⟩] else []
      else
        if k = 114983 then [⟨2,1,0,0,3,2,1,0⟩,⟨2,0,2,0,1,3,1,0⟩,⟨1,1,3,0,0,2,2,0⟩,⟨0,4,0,1,0,2,2,0⟩,⟨1,1,2,2,0,0,3,0⟩,⟨0,3,2,0,1,0,3,0⟩,⟨2,0,0,4,0,2,0,1⟩,⟨0,4,0,0,2,2,0,1⟩,⟨0,3,2,0,0,3,0,1⟩] else []
    else
      if k < 114987 then
        if k = 114985 then [⟨2,1,0,0,4,0,2,0⟩,⟨1,2,0,3,0,0,3,0⟩,⟨1,0,3,3,0,0,0,2⟩,⟨0,3,0,4,0,0,0,2⟩,⟨0,2,3,1,1,0,0,2⟩] else []
      else
        if k = 114987 then [⟨2,0,1,3,0,0,3,0⟩,⟨0,2,4,0,0,0,2,1⟩,⟨0,3,1,2,1,0,0,2⟩] else []
  else
    if k < 114993 then
      if k < 114991 then
        if k = 114989 then [⟨1,3,0,0,1,2,2,0⟩,⟨2,0,2,1,1,0,3,0⟩,⟨2,0,2,1,0,3,0,1⟩,⟨2,0,2,0,3,0,1,1⟩,⟨0,3,2,1,0,0,2,1⟩,⟨0,2,4,0,0,1,0,2⟩] else []
      else
        if k = 114991 then [⟨3,0,0,0,2,3,1,0⟩,⟨2,1,0,2,1,0,3,0⟩,⟨1,3,0,0,2,0,3,0⟩,⟨1,2,2,0,0,1,3,0⟩,⟨2,1,0,2,0,3,0,1⟩,⟨0,4,0,2,0,0,2,1⟩,⟨2,0,0,5,0,0,0,2⟩,⟨1,2,0,3,1,0,0,2⟩,⟨1,1,3,0,2,0,0,2⟩,⟨0,4,0,1,2,0,0,2⟩,⟨0,3,2,1,0,1,0,2⟩] else []
    else
      if k < 114995 then
        if k = 114993 then [⟨3,0,0,0,3,1,2,0⟩,⟨2,1,1,0,2,0,3,0⟩,⟨2,0,3,0,0,1,3,0⟩,⟨2,0,1,3,1,0,0,2⟩,⟨0,4,0,2,0,1,0,2⟩] else []
      else
        if k = 114995 then [⟨3,0,0,1,1,2,2,0⟩,⟨3,0,0,0,3,2,0,1⟩,⟨2,0,3,0,0,2,1,1⟩] else []

def sevenPart118 (k : ℕ) : List Row :=
  if k < 115005 then
    if k < 115001 then
      if k < 114999 then
        if k = 114997 then [⟨3,0,0,1,2,0,3,0⟩,⟨2,1,0,3,0,0,2,1⟩,⟨2,0,3,0,1,0,2,1⟩,⟨1,3,0,0,3,0,0,2⟩,⟨0,3,3,0,0,0,1,2⟩] else []
      else
        if k = 114999 then [⟨3,0,1,0,0,3,2,0⟩,⟨3,0,0,2,0,1,3,0⟩,⟨2,2,0,0,1,1,3,0⟩,⟨2,2,0,0,0,4,0,1⟩,⟨2,1,1,0,3,0,0,2⟩,⟨2,1,0,3,0,1,0,2⟩,⟨2,0,3,0,1,1,0,2⟩] else []
    else
      if k < 115003 then
        if k = 115001 then [⟨2,1,2,0,0,0,4,0⟩,⟨3,0,0,2,0,2,1,1⟩,⟨0,5,0,0,0,2,0,2⟩] else []
      else
        if k = 115003 then [⟨2,2,0,1,0,0,4,0⟩,⟨3,0,0,2,1,0,2,1⟩,⟨3,0,0,1,3,0,0,2⟩,⟨1,3,1,0,0,2,0,2⟩,⟨2,0,3,1,0,0,1,2⟩,⟨1,3,0,2,0,0,1,2⟩] else []
  else
    if k < 115009 then
      if k < 115007 then
        if k = 115005 then [⟨3,0,1,0,2,0,2,1⟩,⟨3,0,0,2,1,1,0,2⟩] else []
      else
        if k = 115007 then [⟨3,1,0,0,0,2,3,0⟩,⟨3,0,1,0,2,1,0,2⟩,⟨0,4,2,0,0,0,0,3⟩] else []
    else
      if k < 115011 then
        if k = 115009 then [⟨3,0,1,1,0,2,0,2⟩,⟨3,0,0,3,0,0,1,2⟩,⟨1,2,3,0,0,0,0,3⟩] else []
      else
        if k = 115011 then [⟨2,2,1,0,0,0,3,1⟩,⟨2,0,4,0,0,0,0,3⟩] else []

def sevenPart119 (k : ℕ) : List Row :=
  if k < 115021 then
    if k < 115017 then
      if k < 115015 then
        if k = 115013 then [⟨3,0,2,0,0,0,3,1⟩,⟨3,1,0,0,1,2,0,2⟩,⟨2,1,2,1,0,0,0,3⟩] else []
      else
        if k = 115015 then [⟨3,1,0,0,2,0,1,2⟩,⟨3,0,2,0,0,1,1,2⟩] else []
    else
      if k < 115019 then
        if k = 115017 then [⟨3,0,1,2,0,0,0,3⟩,⟨2,2,1,0,1,0,0,3⟩] else []
      else
        if k = 115019 then [⟨4,0,0,0,0,2,2,1⟩,⟨3,0,2,0,1,0,0,3⟩] else []
  else
    if k < 115027 then
      if k < 115023 then
        if k = 115021 then [⟨4,0,0,0,0,3,0,2⟩] else []
      else
        if k = 115023 then [⟨3,1,1,0,0,0,2,2⟩,⟨2,3,0,0,0,1,0,3⟩] else []
    else
      if k < 115033 then
        if k = 115027 then [⟨4,0,0,1,0,0,2,2⟩,⟨4,0,0,0,2,0,0,3⟩] else []
      else
        if k = 115033 then [⟨3,2,0,0,0,0,1,3⟩] else []

def sevenPart120 (k : ℕ) : List Row :=
  if k < 115474 then
    if k < 115470 then
      if k < 115468 then
        if k = 115466 then [⟨0,0,2,2,5,0,0,0⟩] else []
      else
        if k = 115468 then [⟨0,0,2,3,3,1,0,0⟩] else []
    else
      if k < 115472 then
        if k = 115470 then [⟨0,0,2,4,1,2,0,0⟩] else []
      else
        if k = 115472 then [⟨0,0,2,4,2,0,1,0⟩] else []
  else
    if k < 115478 then
      if k < 115476 then
        if k = 115474 then [⟨0,1,1,3,2,2,0,0⟩,⟨0,0,4,0,3,2,0,0⟩,⟨0,0,3,3,0,3,0,0⟩,⟨0,0,3,2,3,0,1,0⟩] else []
      else
        if k = 115476 then [⟨0,1,2,1,3,2,0,0⟩] else []
    else
      if k < 115480 then
        if k = 115478 then [⟨1,0,0,4,2,2,0,0⟩,⟨0,1,2,2,1,3,0,0⟩] else []
      else
        if k = 115480 then [⟨1,0,1,2,3,2,0,0⟩,⟨0,2,1,0,4,2,0,0⟩,⟨0,2,0,3,1,3,0,0⟩,⟨0,1,3,0,2,3,0,0⟩,⟨0,2,0,2,4,0,1,0⟩,⟨0,0,4,2,0,2,1,0⟩,⟨0,0,3,4,0,0,2,0⟩,⟨0,0,3,3,2,0,0,1⟩] else []

def sevenPart121 (k : ℕ) : List Row :=
  if k < 115490 then
    if k < 115486 then
      if k < 115484 then
        if k = 115482 then [⟨1,0,2,0,4,2,0,0⟩,⟨0,2,1,1,2,3,0,0⟩,⟨0,2,0,3,2,1,1,0⟩,⟨0,1,2,3,0,2,1,0⟩,⟨0,0,4,2,1,0,2,0⟩] else []
      else
        if k = 115484 then [⟨1,0,2,1,2,3,0,0⟩,⟨0,2,1,2,0,4,0,0⟩,⟨0,2,0,4,0,2,1,0⟩,⟨0,1,2,3,1,0,2,0⟩,⟨0,0,5,0,2,0,2,0⟩,⟨0,1,2,2,3,0,0,1⟩] else []
    else
      if k < 115488 then
        if k = 115486 then [⟨1,1,0,2,2,3,0,0⟩,⟨0,3,0,0,3,3,0,0⟩,⟨1,0,2,2,0,4,0,0⟩,⟨0,2,2,0,1,4,0,0⟩,⟨0,2,0,4,1,0,2,0⟩,⟨0,1,3,1,2,0,2,0⟩,⟨0,2,0,3,3,0,0,1⟩] else []
      else
        if k = 115488 then [⟨0,1,3,2,0,1,2,0⟩] else []
  else
    if k < 115494 then
      if k < 115492 then
        if k = 115490 then [⟨2,0,0,0,5,2,0,0⟩,⟨1,0,3,0,2,2,1,0⟩,⟨0,3,0,1,2,2,1,0⟩,⟨0,2,2,1,0,3,1,0⟩,⟨0,2,1,3,0,1,2,0⟩,⟨0,1,3,2,0,2,0,1⟩] else []
      else
        if k = 115492 then [⟨2,0,0,1,3,3,0,0⟩,⟨0,3,0,2,0,3,1,0⟩,⟨1,1,0,3,2,0,2,0⟩,⟨1,0,3,0,3,0,2,0⟩,⟨0,3,0,1,3,0,2,0⟩,⟨1,0,2,3,0,1,2,0⟩,⟨0,2,2,0,3,1,0,1⟩,⟨0,2,1,3,0,2,0,1⟩] else []
    else
      if k < 115496 then
        if k = 115494 then [⟨2,0,0,2,1,4,0,0⟩,⟨1,2,0,0,2,4,0,0⟩,⟨0,3,0,2,1,1,2,0⟩,⟨1,0,2,3,0,2,0,1⟩] else []
      else
        if k = 115496 then [⟨2,0,1,0,2,4,0,0⟩,⟨1,2,0,0,3,2,1,0⟩,⟨0,3,1,0,2,1,2,0⟩,⟨0,3,0,2,1,2,0,1⟩,⟨0,0,5,2,0,0,0,2⟩] else []

def sevenPart122 (k : ℕ) : List Row :=
  if k < 115506 then
    if k < 115502 then
      if k < 115500 then
        if k = 115498 then [⟨2,0,1,0,3,2,1,0⟩,⟨2,0,0,3,0,3,1,0⟩,⟨1,2,0,0,4,0,2,0⟩,⟨1,0,4,0,0,2,2,0⟩,⟨0,3,1,1,0,2,2,0⟩,⟨1,0,3,2,0,0,3,0⟩,⟨0,3,0,3,0,0,3,0⟩,⟨0,2,3,0,1,0,3,0⟩,⟨0,3,1,0,2,2,0,1⟩,⟨0,2,3,0,0,3,0,1⟩,⟨0,3,0,2,2,0,1,1⟩,⟨0,1,3,3,0,0,0,2⟩] else []
      else
        if k = 115500 then [⟨2,0,1,0,4,0,2,0⟩,⟨2,0,0,3,1,1,2,0⟩,⟨2,0,0,2,3,1,0,1⟩,⟨0,2,1,4,0,0,0,2⟩] else []
    else
      if k < 115504 then
        if k = 115502 then [⟨0,4,0,0,1,2,2,0⟩,⟨2,0,0,3,1,2,0,1⟩,⟨1,0,2,4,0,0,0,2⟩] else []
      else
        if k = 115504 then [⟨2,1,0,0,2,3,1,0⟩,⟨2,0,2,0,0,4,1,0⟩,⟨2,0,0,4,0,0,3,0⟩,⟨1,2,0,2,1,0,3,0⟩,⟨0,4,0,0,2,0,3,0⟩,⟨0,3,2,0,0,1,3,0⟩,⟨1,2,0,2,0,3,0,1⟩,⟨2,0,0,3,2,0,1,1⟩,⟨0,2,3,1,0,0,2,1⟩,⟨1,0,3,2,1,0,0,2⟩,⟨0,3,0,3,1,0,0,2⟩] else []
  else
    if k < 115510 then
      if k < 115508 then
        if k = 115506 then [⟨2,1,0,0,3,1,2,0⟩,⟨2,0,1,2,1,0,3,0⟩,⟨1,2,1,0,2,0,3,0⟩,⟨2,0,1,2,0,3,0,1⟩,⟨0,3,2,0,0,2,1,1⟩,⟨0,3,1,2,0,0,2,1⟩,⟨1,0,4,0,2,0,0,2⟩,⟨0,3,1,1,2,0,0,2⟩,⟨0,2,3,1,0,1,0,2⟩] else []
      else
        if k = 115508 then [⟨2,1,0,0,3,2,0,1⟩,⟨2,0,2,0,1,3,0,1⟩,⟨0,3,2,0,1,0,2,1⟩,⟨0,3,1,2,0,1,0,2⟩] else []
    else
      if k < 115512 then
        if k = 115510 then [⟨1,3,0,0,0,3,2,0⟩,⟨2,1,0,1,2,0,3,0⟩,⟨2,0,2,1,0,1,3,0⟩,⟨1,2,0,3,0,0,2,1⟩,⟨2,0,0,4,1,0,0,2⟩,⟨0,4,0,0,3,0,0,2⟩,⟨0,3,2,0,1,1,0,2⟩] else []
      else
        if k = 115512 then [⟨2,1,1,0,0,3,2,0⟩,⟨2,1,0,2,0,1,3,0⟩,⟨2,0,1,3,0,0,2,1⟩,⟨1,2,1,0,3,0,0,2⟩,⟨1,2,0,3,0,1,0,2⟩,⟨0,2,4,0,0,0,1,2⟩] else []

def sevenPart123 (k : ℕ) : List Row :=
  if k < 115522 then
    if k < 115518 then
      if k < 115516 then
        if k = 115514 then [⟨1,2,2,0,0,0,4,0⟩,⟨2,0,1,3,0,1,0,2⟩,⟨0,3,2,1,0,0,1,2⟩] else []
      else
        if k = 115516 then [⟨3,0,0,1,0,3,2,0⟩,⟨3,0,0,0,3,0,3,0⟩,⟨2,0,3,0,0,0,4,0⟩,⟨3,0,0,0,2,3,0,1⟩,⟨1,3,0,0,2,0,2,1⟩,⟨2,1,0,1,3,0,0,2⟩,⟨0,4,1,0,0,2,0,2⟩,⟨0,4,0,2,0,0,1,2⟩] else []
    else
      if k < 115520 then
        if k = 115518 then [⟨2,0,3,0,0,1,2,1⟩,⟨1,3,0,0,2,1,0,2⟩] else []
      else
        if k = 115520 then [⟨1,3,0,1,0,2,0,2⟩] else []
  else
    if k < 115526 then
      if k < 115524 then
        if k = 115522 then [⟨3,0,1,0,0,2,3,0⟩,⟨3,0,0,2,0,0,4,0⟩,⟨2,2,0,0,1,0,4,0⟩,⟨2,2,0,0,0,3,1,1⟩,⟨3,0,0,1,2,0,2,1⟩,⟨3,0,0,0,4,0,0,2⟩,⟨2,1,0,3,0,0,1,2⟩,⟨2,0,3,0,1,0,1,2⟩,⟨0,3,3,0,0,0,0,3⟩] else []
      else
        if k = 115524 then [⟨3,0,0,2,0,1,2,1⟩,⟨3,0,0,1,2,1,0,2⟩] else []
    else
      if k < 115528 then
        if k = 115526 then [⟨2,1,2,0,0,0,3,1⟩,⟨1,2,2,1,0,0,0,3⟩] else []
      else
        if k = 115528 then [⟨2,2,0,1,0,0,3,1⟩,⟨3,0,1,0,1,2,0,2⟩,⟨3,0,0,2,1,0,1,2⟩,⟨2,0,3,1,0,0,0,3⟩,⟨1,3,0,2,0,0,0,3⟩] else []

def sevenPart124 (k : ℕ) : List Row :=
  if k < 115540 then
    if k < 115534 then
      if k < 115532 then
        if k = 115530 then [⟨3,0,1,0,2,0,1,2⟩,⟨2,1,1,2,0,0,0,3⟩] else []
      else
        if k = 115532 then [⟨3,1,0,0,0,2,2,1⟩,⟨2,1,2,0,1,0,0,3⟩] else []
    else
      if k < 115538 then
        if k = 115534 then [⟨3,1,0,0,0,3,0,2⟩,⟨1,4,0,0,0,0,2,2⟩,⟨3,0,0,3,0,0,0,3⟩,⟨2,2,0,1,1,0,0,3⟩] else []
      else
        if k = 115538 then [⟨2,2,1,0,0,1,0,3⟩] else []
  else
    if k < 115546 then
      if k < 115544 then
        if k = 115540 then [⟨3,1,0,1,0,0,2,2⟩,⟨3,1,0,0,2,0,0,3⟩,⟨3,0,2,0,0,1,0,3⟩] else []
      else
        if k = 115544 then [⟨4,0,0,0,0,2,1,2⟩] else []
    else
      if k < 115558 then
        if k = 115546 then [⟨4,0,0,0,1,0,2,2⟩,⟨2,3,0,0,0,0,1,3⟩] else []
      else
        if k = 115558 then [⟨3,2,0,0,0,0,0,4⟩] else []

def sevenPart125 (k : ℕ) : List Row :=
  if k < 115997 then
    if k < 115993 then
      if k < 115991 then
        if k = 115987 then [⟨0,0,2,2,4,1,0,0⟩] else []
      else
        if k = 115991 then [⟨0,1,0,4,2,2,0,0⟩,⟨0,0,3,1,3,2,0,0⟩,⟨0,0,2,4,0,3,0,0⟩,⟨0,0,2,3,3,0,1,0⟩] else []
    else
      if k < 115995 then
        if k = 115993 then [⟨0,1,1,2,3,2,0,0⟩,⟨0,0,3,2,1,3,0,0⟩] else []
      else
        if k = 115995 then [⟨0,1,2,0,4,2,0,0⟩,⟨0,0,4,0,2,3,0,0⟩,⟨0,0,3,2,2,1,1,0⟩] else []
  else
    if k < 116001 then
      if k < 115999 then
        if k = 115997 then [⟨1,0,0,3,3,2,0,0⟩,⟨0,2,0,1,4,2,0,0⟩,⟨0,1,2,1,2,3,0,0⟩,⟨0,0,3,3,0,2,1,0⟩,⟨0,0,2,5,0,0,2,0⟩,⟨0,0,2,4,2,0,0,1⟩] else []
      else
        if k = 115999 then [⟨0,1,2,2,0,4,0,0⟩,⟨0,0,3,3,1,0,2,0⟩,⟨0,0,3,2,3,0,0,1⟩] else []
    else
      if k < 116003 then
        if k = 116001 then [⟨1,0,1,2,2,3,0,0⟩,⟨0,2,1,0,3,3,0,0⟩,⟨0,2,0,3,0,4,0,0⟩,⟨0,2,0,2,3,1,1,0⟩,⟨0,0,4,1,2,0,2,0⟩] else []
      else
        if k = 116003 then [⟨1,0,2,0,3,3,0,0⟩,⟨0,2,0,3,1,2,1,0⟩,⟨0,1,3,0,2,2,1,0⟩,⟨0,0,4,2,0,1,2,0⟩] else []

def sevenPart126 (k : ℕ) : List Row :=
  if k < 116013 then
    if k < 116009 then
      if k < 116007 then
        if k = 116005 then [⟨0,1,3,0,3,0,2,0⟩,⟨0,1,2,3,0,1,2,0⟩,⟨0,2,0,2,4,0,0,1⟩,⟨0,0,4,2,0,2,0,1⟩] else []
      else
        if k = 116007 then [⟨0,3,0,0,2,4,0,0⟩,⟨0,2,2,0,0,5,0,0⟩,⟨0,2,1,2,0,3,1,0⟩,⟨1,0,1,3,2,0,2,0⟩,⟨0,2,1,1,3,0,2,0⟩,⟨0,2,0,4,0,1,2,0⟩,⟨0,2,0,3,2,1,0,1⟩,⟨0,1,2,3,0,2,0,1⟩] else []
    else
      if k < 116011 then
        if k = 116009 then [⟨0,3,0,0,3,2,1,0⟩,⟨1,0,2,2,0,3,1,0⟩,⟨0,2,2,0,1,3,1,0⟩,⟨1,0,2,1,3,0,2,0⟩,⟨0,2,0,4,0,2,0,1⟩] else []
      else
        if k = 116011 then [⟨2,0,0,0,4,3,0,0⟩,⟨1,1,0,2,3,0,2,0⟩,⟨0,3,0,0,4,0,2,0⟩,⟨0,1,4,0,0,2,2,0⟩,⟨0,1,3,2,0,0,3,0⟩] else []
  else
    if k < 116017 then
      if k < 116015 then
        if k = 116013 then [⟨2,0,0,1,2,4,0,0⟩,⟨1,0,3,0,2,1,2,0⟩,⟨0,3,0,1,2,1,2,0⟩,⟨0,2,1,3,0,0,3,0⟩,⟨0,0,4,3,0,0,0,2⟩] else []
      else
        if k = 116015 then [⟨2,0,0,2,0,5,0,0⟩,⟨2,0,0,1,3,2,1,0⟩,⟨1,0,3,1,0,2,2,0⟩,⟨1,0,2,3,0,0,3,0⟩,⟨0,2,2,1,1,0,3,0⟩,⟨1,0,3,0,2,2,0,1⟩,⟨0,3,0,1,2,2,0,1⟩,⟨0,2,2,1,0,3,0,1⟩,⟨0,2,2,0,3,0,1,1⟩,⟨0,1,2,4,0,0,0,2⟩] else []
    else
      if k < 116019 then
        if k = 116017 then [⟨2,0,0,2,1,3,1,0⟩,⟨1,2,0,0,2,3,1,0⟩,⟨2,0,0,1,4,0,2,0⟩,⟨0,3,1,0,1,2,2,0⟩,⟨0,3,0,2,1,0,3,0⟩,⟨0,3,0,2,0,3,0,1⟩,⟨0,2,0,5,0,0,0,2⟩,⟨0,1,3,2,1,0,0,2⟩] else []
      else
        if k = 116019 then [⟨2,0,1,0,2,3,1,0⟩,⟨1,2,0,0,3,1,2,0⟩,⟨0,3,1,0,2,0,3,0⟩,⟨0,2,3,0,0,1,3,0⟩,⟨0,2,1,3,1,0,0,2⟩,⟨0,1,4,0,2,0,0,2⟩] else []

def sevenPart127 (k : ℕ) : List Row :=
  if k < 116029 then
    if k < 116025 then
      if k < 116023 then
        if k = 116021 then [⟨2,0,1,0,3,1,2,0⟩,⟨1,1,2,0,2,0,3,0⟩,⟨1,2,0,0,3,2,0,1⟩,⟨0,2,3,0,0,2,1,1⟩,⟨1,0,2,3,1,0,0,2⟩] else []
      else
        if k = 116023 then [⟨0,4,0,0,0,3,2,0⟩,⟨2,0,0,3,1,0,3,0⟩,⟨1,2,0,1,2,0,3,0⟩,⟨2,0,1,0,3,2,0,1⟩,⟨2,0,0,3,0,3,0,1⟩,⟨2,0,0,2,3,0,1,1⟩,⟨1,0,3,2,0,0,2,1⟩,⟨0,3,0,3,0,0,2,1⟩,⟨0,2,3,0,1,0,2,1⟩,⟨1,0,3,1,2,0,0,2⟩] else []
    else
      if k < 116027 then
        if k = 116025 then [⟨1,2,1,0,0,3,2,0⟩,⟨2,0,1,1,2,0,3,0⟩,⟨1,2,0,2,0,1,3,0⟩,⟨0,3,1,0,3,0,0,2⟩,⟨1,0,3,2,0,1,0,2⟩,⟨0,3,0,3,0,1,0,2⟩,⟨0,2,3,0,1,1,0,2⟩] else []
      else
        if k = 116027 then [⟨2,0,1,2,0,1,3,0⟩,⟨0,3,2,0,0,0,4,0⟩,⟨1,1,2,0,3,0,0,2⟩] else []
  else
    if k < 116033 then
      if k < 116031 then
        if k = 116029 then [⟨2,1,0,1,0,3,2,0⟩,⟨2,1,0,0,3,0,3,0⟩,⟨2,0,2,0,1,1,3,0⟩,⟨2,1,0,0,2,3,0,1⟩,⟨2,0,2,0,0,4,0,1⟩,⟨2,0,0,4,0,0,2,1⟩,⟨0,4,0,0,2,0,2,1⟩,⟨0,3,2,0,0,1,2,1⟩,⟨1,2,0,1,3,0,0,2⟩,⟨0,2,3,1,0,0,1,2⟩] else []
      else
        if k = 116031 then [⟨2,0,1,1,3,0,0,2⟩,⟨2,0,0,4,0,1,0,2⟩,⟨0,4,0,0,2,1,0,2⟩,⟨0,3,1,2,0,0,1,2⟩] else []
    else
      if k < 116035 then
        if k = 116033 then [⟨1,3,0,0,0,2,3,0⟩,⟨2,0,2,1,0,0,4,0⟩,⟨1,1,3,0,0,2,0,2⟩,⟨0,4,0,1,0,2,0,2⟩,⟨0,3,2,0,1,0,1,2⟩] else []
      else
        if k = 116035 then [⟨3,0,0,0,1,3,2,0⟩,⟨2,1,1,0,0,2,3,0⟩,⟨2,1,0,2,0,0,4,0⟩,⟨2,1,0,0,4,0,0,2⟩,⟨1,2,0,3,0,0,1,2⟩] else []

def sevenPart128 (k : ℕ) : List Row :=
  if k < 116045 then
    if k < 116041 then
      if k < 116039 then
        if k = 116037 then [⟨3,0,0,0,2,1,3,0⟩,⟨2,0,1,3,0,0,1,2⟩,⟨0,2,4,0,0,0,0,3⟩] else []
      else
        if k = 116039 then [⟨3,0,0,1,0,2,3,0⟩,⟨3,0,0,0,2,2,1,1⟩,⟨1,2,2,0,0,0,3,1⟩,⟨1,3,0,0,1,2,0,2⟩,⟨0,3,2,1,0,0,0,3⟩] else []
    else
      if k < 116043 then
        if k = 116041 then [⟨3,0,0,0,3,0,2,1⟩,⟨2,0,3,0,0,0,3,1⟩,⟨1,3,0,0,2,0,1,2⟩,⟨0,4,0,2,0,0,0,3⟩] else []
      else
        if k = 116043 then [⟨2,2,0,0,0,1,4,0⟩,⟨3,0,0,0,3,1,0,2⟩,⟨2,0,3,0,0,1,1,2⟩,⟨1,2,1,2,0,0,0,3⟩] else []
  else
    if k < 116049 then
      if k < 116047 then
        if k = 116045 then [⟨3,0,0,1,1,2,0,2⟩,⟨1,2,2,0,1,0,0,3⟩] else []
      else
        if k = 116047 then [⟨3,0,1,0,0,2,2,1⟩,⟨3,0,0,2,0,0,3,1⟩,⟨2,2,0,0,1,0,3,1⟩,⟨3,0,0,1,2,0,1,2⟩,⟨0,5,0,0,0,0,2,2⟩,⟨2,1,0,3,0,0,0,3⟩,⟨2,0,3,0,1,0,0,3⟩] else []
    else
      if k < 116053 then
        if k = 116049 then [⟨3,0,1,0,0,3,0,2⟩,⟨3,0,0,2,0,1,1,2⟩,⟨1,3,1,0,0,0,2,2⟩] else []
      else
        if k = 116053 then [⟨3,0,0,2,1,0,0,3⟩,⟨2,1,2,0,0,1,0,3⟩] else []

def sevenPart129 (k : ℕ) : List Row :=
  if k < 116063 then
    if k < 116059 then
      if k < 116057 then
        if k = 116055 then [⟨3,0,1,1,0,0,2,2⟩,⟨3,0,1,0,2,0,0,3⟩,⟨2,2,0,1,0,1,0,3⟩] else []
      else
        if k = 116057 then [⟨3,1,0,0,0,2,1,2⟩] else []
    else
      if k < 116061 then
        if k = 116059 then [⟨3,1,0,0,1,0,2,2⟩] else []
      else
        if k = 116061 then [⟨2,2,1,0,0,0,1,3⟩] else []
  else
    if k < 116069 then
      if k < 116067 then
        if k = 116063 then [⟨3,0,2,0,0,0,1,3⟩] else []
      else
        if k = 116067 then [⟨4,0,0,0,0,1,2,2⟩] else []
    else
      if k < 116071 then
        if k = 116069 then [⟨4,0,0,0,0,2,0,3⟩] else []
      else
        if k = 116071 then [⟨2,3,0,0,0,0,0,4⟩] else []

def sevenPart130 (k : ℕ) : List Row :=
  if k < 116516 then
    if k < 116512 then
      if k < 116510 then
        if k = 116506 then [⟨0,0,1,4,2,2,0,0⟩] else []
      else
        if k = 116510 then [⟨0,1,0,3,3,2,0,0⟩,⟨0,0,3,0,4,2,0,0⟩,⟨0,0,2,3,1,3,0,0⟩,⟨0,0,2,2,4,0,1,0⟩] else []
    else
      if k < 116514 then
        if k = 116512 then [⟨0,0,3,1,2,3,0,0⟩,⟨0,0,2,3,2,1,1,0⟩] else []
      else
        if k = 116514 then [⟨0,1,1,2,2,3,0,0⟩,⟨0,0,3,2,0,4,0,0⟩,⟨0,0,2,4,0,2,1,0⟩] else []
  else
    if k < 116520 then
      if k < 116518 then
        if k = 116516 then [⟨1,0,0,2,4,2,0,0⟩,⟨0,2,0,0,5,2,0,0⟩,⟨0,1,2,0,3,3,0,0⟩,⟨0,0,3,2,1,2,1,0⟩,⟨0,0,2,4,1,0,2,0⟩,⟨0,0,2,3,3,0,0,1⟩] else []
      else
        if k = 116518 then [⟨1,0,0,3,2,3,0,0⟩,⟨0,2,0,1,3,3,0,0⟩,⟨0,0,4,0,2,2,1,0⟩] else []
    else
      if k < 116522 then
        if k = 116520 then [⟨0,2,0,2,1,4,0,0⟩,⟨0,1,1,3,2,0,2,0⟩,⟨0,0,4,0,3,0,2,0⟩,⟨0,0,3,3,0,1,2,0⟩,⟨0,0,3,2,2,1,0,1⟩] else []
      else
        if k = 116522 then [⟨0,2,1,0,2,4,0,0⟩,⟨0,1,2,2,0,3,1,0⟩,⟨0,1,2,1,3,0,2,0⟩,⟨0,0,3,3,0,2,0,1⟩] else []

def sevenPart131 (k : ℕ) : List Row :=
  if k < 116532 then
    if k < 116528 then
      if k < 116526 then
        if k = 116524 then [⟨1,0,2,0,2,4,0,0⟩,⟨0,2,1,0,3,2,1,0⟩,⟨0,2,0,3,0,3,1,0⟩,⟨1,0,0,4,2,0,2,0⟩] else []
      else
        if k = 116526 then [⟨1,0,2,0,3,2,1,0⟩,⟨1,0,1,2,3,0,2,0⟩,⟨0,2,1,0,4,0,2,0⟩,⟨0,2,0,3,1,1,2,0⟩,⟨0,1,3,0,2,1,2,0⟩,⟨0,0,5,0,0,2,2,0⟩,⟨0,0,4,2,0,0,3,0⟩,⟨0,2,0,2,3,1,0,1⟩] else []
    else
      if k < 116530 then
        if k = 116528 then [⟨1,0,2,0,4,0,2,0⟩,⟨0,1,3,1,0,2,2,0⟩,⟨0,1,2,3,0,0,3,0⟩,⟨0,2,0,3,1,2,0,1⟩,⟨0,1,3,0,2,2,0,1⟩] else []
      else
        if k = 116530 then [⟨0,3,0,0,2,3,1,0⟩,⟨0,2,2,0,0,4,1,0⟩,⟨0,2,0,4,0,0,3,0⟩,⟨0,2,0,3,2,0,1,1⟩,⟨0,0,3,4,0,0,0,2⟩] else []
  else
    if k < 116536 then
      if k < 116534 then
        if k = 116532 then [⟨2,0,0,0,3,4,0,0⟩,⟨0,3,0,0,3,1,2,0⟩,⟨0,2,1,2,1,0,3,0⟩,⟨0,2,1,2,0,3,0,1⟩,⟨0,0,4,2,1,0,0,2⟩] else []
      else
        if k = 116534 then [⟨2,0,0,0,4,2,1,0⟩,⟨1,1,0,3,0,2,2,0⟩,⟨1,0,3,0,1,2,2,0⟩,⟨0,3,0,1,1,2,2,0⟩,⟨1,0,2,2,1,0,3,0⟩,⟨0,3,0,0,3,2,0,1⟩,⟨1,0,2,2,0,3,0,1⟩,⟨0,2,2,0,1,3,0,1⟩,⟨0,1,2,3,1,0,0,2⟩,⟨0,0,5,0,2,0,0,2⟩] else []
    else
      if k < 116538 then
        if k = 116536 then [⟨2,0,0,1,2,3,1,0⟩,⟨2,0,0,0,5,0,2,0⟩,⟨1,0,3,0,2,0,3,0⟩,⟨0,3,0,1,2,0,3,0⟩,⟨0,2,2,1,0,1,3,0⟩,⟨0,1,3,2,0,0,2,1⟩,⟨0,2,0,4,1,0,0,2⟩,⟨0,1,3,1,2,0,0,2⟩] else []
      else
        if k = 116538 then [⟨2,0,0,2,0,4,1,0⟩,⟨2,0,0,1,3,1,2,0⟩,⟨0,3,1,0,0,3,2,0⟩,⟨0,3,0,2,0,1,3,0⟩,⟨0,2,1,3,0,0,2,1⟩,⟨0,1,3,2,0,1,0,2⟩] else []

def sevenPart132 (k : ℕ) : List Row :=
  if k < 116548 then
    if k < 116544 then
      if k < 116542 then
        if k = 116540 then [⟨1,1,2,0,0,3,2,0⟩,⟨2,0,0,1,3,2,0,1⟩,⟨0,3,0,2,0,2,1,1⟩,⟨1,0,2,3,0,0,2,1⟩,⟨0,2,1,3,0,1,0,2⟩] else []
      else
        if k = 116542 then [⟨1,2,0,1,0,3,2,0⟩,⟨1,2,0,0,3,0,3,0⟩,⟨0,2,3,0,0,0,4,0⟩,⟨2,0,0,2,1,3,0,1⟩,⟨1,2,0,0,2,3,0,1⟩,⟨0,3,0,2,1,0,2,1⟩,⟨1,1,0,3,2,0,0,2⟩,⟨1,0,3,0,3,0,0,2⟩,⟨0,3,0,1,3,0,0,2⟩,⟨1,0,2,3,0,1,0,2⟩] else []
    else
      if k < 116546 then
        if k = 116544 then [⟨2,0,1,1,0,3,2,0⟩,⟨2,0,1,0,3,0,3,0⟩,⟨2,0,0,3,0,1,3,0⟩,⟨2,0,1,0,2,3,0,1⟩,⟨0,3,1,0,2,0,2,1⟩,⟨0,2,3,0,0,1,2,1⟩,⟨0,3,0,2,1,1,0,2⟩] else []
      else
        if k = 116546 then [⟨0,4,0,0,0,2,3,0⟩,⟨2,0,0,3,0,2,1,1⟩,⟨0,3,1,0,2,1,0,2⟩] else []
  else
    if k < 116552 then
      if k < 116550 then
        if k = 116548 then [⟨2,1,0,0,1,3,2,0⟩,⟨1,2,1,0,0,2,3,0⟩,⟨1,2,0,2,0,0,4,0⟩,⟨2,0,0,3,1,0,2,1⟩,⟨1,2,0,0,4,0,0,2⟩,⟨1,0,4,0,0,2,0,2⟩,⟨0,3,1,1,0,2,0,2⟩,⟨1,0,3,2,0,0,1,2⟩,⟨0,3,0,3,0,0,1,2⟩,⟨0,2,3,0,1,0,1,2⟩] else []
      else
        if k = 116550 then [⟨2,1,0,0,2,1,3,0⟩,⟨2,0,1,2,0,0,4,0⟩,⟨2,0,1,0,4,0,0,2⟩,⟨2,0,0,3,1,1,0,2⟩] else []
    else
      if k < 116554 then
        if k = 116552 then [⟨2,1,0,1,0,2,3,0⟩,⟨2,0,2,0,1,0,4,0⟩,⟨2,0,2,0,0,3,1,1⟩,⟨0,3,2,0,0,0,3,1⟩,⟨0,4,0,0,1,2,0,2⟩] else []
      else
        if k = 116554 then [⟨2,1,0,0,3,0,2,1⟩,⟨2,0,0,4,0,0,1,2⟩,⟨0,4,0,0,2,0,1,2⟩,⟨0,3,2,0,0,1,1,2⟩,⟨0,2,3,1,0,0,0,3⟩] else []

def sevenPart133 (k : ℕ) : List Row :=
  if k < 116564 then
    if k < 116560 then
      if k < 116558 then
        if k = 116556 then [⟨3,0,0,0,0,4,2,0⟩,⟨2,1,0,0,3,1,0,2⟩,⟨0,3,1,2,0,0,0,3⟩] else []
      else
        if k = 116558 then [⟨3,0,0,0,1,2,3,0⟩,⟨1,3,0,0,0,2,2,1⟩,⟨2,0,2,1,0,0,3,1⟩,⟨1,1,2,2,0,0,0,3⟩,⟨0,3,2,0,1,0,0,3⟩] else []
    else
      if k < 116562 then
        if k = 116560 then [⟨3,0,0,0,2,0,4,0⟩,⟨2,1,0,2,0,0,3,1⟩,⟨1,3,0,0,0,3,0,2⟩,⟨1,2,0,3,0,0,0,3⟩] else []
      else
        if k = 116562 then [⟨3,0,0,0,2,1,2,1⟩,⟨2,1,1,0,0,3,0,2⟩,⟨0,4,1,0,0,0,2,2⟩,⟨2,0,1,3,0,0,0,3⟩] else []
  else
    if k < 116568 then
      if k < 116566 then
        if k = 116564 then [⟨3,0,0,1,0,2,2,1⟩,⟨2,0,2,1,1,0,0,3⟩] else []
      else
        if k = 116566 then [⟨2,2,0,0,0,0,5,0⟩,⟨3,0,0,1,0,3,0,2⟩,⟨3,0,0,0,3,0,1,2⟩,⟨1,3,0,1,0,0,2,2⟩,⟨2,1,0,2,1,0,0,3⟩,⟨1,3,0,0,2,0,0,3⟩,⟨1,2,2,0,0,1,0,3⟩] else []
    else
      if k < 116572 then
        if k = 116568 then [⟨2,2,0,0,0,1,3,1⟩,⟨2,1,1,0,2,0,0,3⟩,⟨2,0,3,0,0,1,0,3⟩] else []
      else
        if k = 116572 then [⟨3,0,1,0,0,2,1,2⟩,⟨3,0,0,1,2,0,0,3⟩] else []

def sevenPart134 (k : ℕ) : List Row :=
  if k < 116582 then
    if k < 116578 then
      if k < 116576 then
        if k = 116574 then [⟨3,0,1,0,1,0,2,2⟩,⟨3,0,0,2,0,1,0,3⟩,⟨2,2,0,0,1,1,0,3⟩] else []
      else
        if k = 116576 then [⟨2,1,2,0,0,0,1,3⟩] else []
    else
      if k < 116580 then
        if k = 116578 then [⟨2,2,0,1,0,0,1,3⟩] else []
      else
        if k = 116580 then [⟨3,1,0,0,0,1,2,2⟩] else []
  else
    if k < 116588 then
      if k < 116586 then
        if k = 116582 then [⟨3,1,0,0,0,2,0,3⟩] else []
      else
        if k = 116586 then [⟨2,2,1,0,0,0,0,4⟩] else []
    else
      if k < 116590 then
        if k = 116588 then [⟨3,0,2,0,0,0,0,4⟩] else []
      else
        if k = 116590 then [⟨4,0,0,0,0,0,3,2⟩] else []

def sevenPart135 (k : ℕ) : List Row :=
  if k < 117031 then
    if k < 117027 then
      if k < 117025 then
        if k = 117023 then [⟨0,0,0,5,2,2,0,0⟩] else []
      else
        if k = 117025 then [⟨0,0,1,3,3,2,0,0⟩] else []
    else
      if k < 117029 then
        if k = 117027 then [⟨0,0,2,1,4,2,0,0⟩] else []
      else
        if k = 117029 then [⟨0,1,0,2,4,2,0,0⟩] else []
  else
    if k < 117035 then
      if k < 117033 then
        if k = 117031 then [⟨0,1,0,3,2,3,0,0⟩,⟨0,0,3,0,3,3,0,0⟩,⟨0,0,2,3,0,4,0,0⟩,⟨0,0,2,2,3,1,1,0⟩] else []
      else
        if k = 117033 then [⟨0,0,2,3,1,2,1,0⟩] else []
    else
      if k < 117037 then
        if k = 117035 then [⟨0,0,3,1,2,2,1,0⟩,⟨0,0,2,2,4,0,0,1⟩] else []
      else
        if k = 117037 then [⟨1,0,0,2,3,3,0,0⟩,⟨0,2,0,0,4,3,0,0⟩,⟨0,1,2,0,2,4,0,0⟩,⟨0,0,3,2,0,3,1,0⟩,⟨0,1,0,4,2,0,2,0⟩,⟨0,0,3,1,3,0,2,0⟩,⟨0,0,2,4,0,1,2,0⟩,⟨0,0,2,3,2,1,0,1⟩] else []

def sevenPart136 (k : ℕ) : List Row :=
  if k < 117047 then
    if k < 117043 then
      if k < 117041 then
        if k = 117039 then [⟨0,2,0,1,2,4,0,0⟩,⟨0,1,2,0,3,2,1,0⟩,⟨0,1,1,2,3,0,2,0⟩,⟨0,0,3,2,1,1,2,0⟩,⟨0,0,2,4,0,2,0,1⟩] else []
      else
        if k = 117041 then [⟨0,2,0,2,0,5,0,0⟩,⟨1,0,0,3,2,2,1,0⟩,⟨0,2,0,1,3,2,1,0⟩,⟨0,1,2,0,4,0,2,0⟩,⟨0,0,4,0,2,1,2,0⟩,⟨0,0,3,2,1,2,0,1⟩] else []
    else
      if k < 117045 then
        if k = 117043 then [⟨0,2,0,2,1,3,1,0⟩,⟨1,0,0,3,3,0,2,0⟩,⟨0,2,0,1,4,0,2,0⟩,⟨0,0,4,1,0,2,2,0⟩,⟨0,0,3,3,0,0,3,0⟩,⟨0,0,4,0,2,2,0,1⟩,⟨0,0,3,2,2,0,1,1⟩] else []
      else
        if k = 117045 then [⟨0,2,1,0,2,3,1,0⟩] else []
  else
    if k < 117051 then
      if k < 117049 then
        if k = 117047 then [⟨1,0,2,0,2,3,1,0⟩,⟨0,2,1,0,3,1,2,0⟩,⟨0,1,3,0,1,2,2,0⟩,⟨0,1,2,2,1,0,3,0⟩,⟨0,1,2,2,0,3,0,1⟩,⟨0,0,2,5,0,0,0,2⟩] else []
      else
        if k = 117049 then [⟨1,0,2,0,3,1,2,0⟩,⟨1,0,1,3,0,2,2,0⟩,⟨0,2,0,3,1,0,3,0⟩,⟨0,1,3,0,2,0,3,0⟩,⟨0,2,1,0,3,2,0,1⟩,⟨0,2,0,3,0,3,0,1⟩,⟨0,2,0,2,3,0,1,1⟩,⟨0,0,3,3,1,0,0,2⟩] else []
    else
      if k < 117053 then
        if k = 117051 then [⟨0,2,1,1,2,0,3,0⟩,⟨1,0,2,0,3,2,0,1⟩,⟨0,0,4,2,0,0,2,1⟩,⟨0,0,4,1,2,0,0,2⟩] else []
      else
        if k = 117053 then [⟨2,0,0,0,2,5,0,0⟩,⟨1,0,2,1,2,0,3,0⟩,⟨0,2,1,2,0,1,3,0⟩,⟨0,1,2,3,0,0,2,1⟩,⟨0,0,4,2,0,1,0,2⟩] else []

def sevenPart137 (k : ℕ) : List Row :=
  if k < 117063 then
    if k < 117059 then
      if k < 117057 then
        if k = 117055 then [⟨2,0,0,0,3,3,1,0⟩,⟨1,0,3,0,0,3,2,0⟩,⟨0,3,0,1,0,3,2,0⟩,⟨1,1,0,2,2,0,3,0⟩,⟨0,3,0,0,3,0,3,0⟩,⟨1,0,2,2,0,1,3,0⟩,⟨0,2,2,0,1,1,3,0⟩,⟨0,3,0,0,2,3,0,1⟩,⟨0,2,2,0,0,4,0,1⟩,⟨0,2,0,4,0,0,2,1⟩,⟨0,1,3,0,3,0,0,2⟩,⟨0,1,2,3,0,1,0,2⟩] else []
      else
        if k = 117057 then [⟨2,0,0,0,4,1,2,0⟩,⟨1,0,1,3,2,0,0,2⟩,⟨0,2,1,1,3,0,0,2⟩,⟨0,2,0,4,0,1,0,2⟩] else []
    else
      if k < 117061 then
        if k = 117059 then [⟨0,2,2,1,0,0,4,0⟩,⟨2,0,0,0,4,2,0,1⟩,⟨1,0,2,1,3,0,0,2⟩] else []
      else
        if k = 117061 then [⟨1,2,0,0,1,3,2,0⟩,⟨2,0,0,1,3,0,3,0⟩,⟨0,3,1,0,0,2,3,0⟩,⟨0,3,0,2,0,0,4,0⟩,⟨2,0,0,1,2,3,0,1⟩,⟨1,0,3,0,2,0,2,1⟩,⟨0,3,0,1,2,0,2,1⟩,⟨1,1,0,2,3,0,0,2⟩,⟨0,3,0,0,4,0,0,2⟩,⟨0,1,4,0,0,2,0,2⟩,⟨0,1,3,2,0,0,1,2⟩] else []
  else
    if k < 117067 then
      if k < 117065 then
        if k = 117063 then [⟨2,0,1,0,1,3,2,0⟩,⟨2,0,0,2,1,1,3,0⟩,⟨1,2,0,0,2,1,3,0⟩,⟨1,1,2,0,0,2,3,0⟩,⟨2,0,0,2,0,4,0,1⟩,⟨0,3,0,2,0,1,2,1⟩,⟨1,0,3,0,2,1,0,2⟩,⟨0,3,0,1,2,1,0,2⟩,⟨0,2,1,3,0,0,1,2⟩] else []
      else
        if k = 117065 then [⟨2,0,1,0,2,1,3,0⟩,⟨1,2,0,1,0,2,3,0⟩,⟨1,0,3,1,0,2,0,2⟩,⟨1,0,2,3,0,0,1,2⟩] else []
    else
      if k < 117069 then
        if k = 117067 then [⟨2,0,1,1,0,2,3,0⟩,⟨2,0,0,3,0,0,4,0⟩,⟨1,2,0,0,3,0,2,1⟩,⟨0,2,3,0,0,0,3,1⟩,⟨2,0,0,1,4,0,0,2⟩,⟨0,3,1,0,1,2,0,2⟩,⟨0,3,0,2,1,0,1,2⟩] else []
      else
        if k = 117069 then [⟨2,1,0,0,0,4,2,0⟩,⟨2,0,1,0,3,0,2,1⟩,⟨2,0,0,3,0,1,2,1⟩,⟨1,2,0,0,3,1,0,2⟩,⟨0,3,1,0,2,0,1,2⟩,⟨0,2,3,0,0,1,1,2⟩] else []

def sevenPart138 (k : ℕ) : List Row :=
  if k < 117079 then
    if k < 117075 then
      if k < 117073 then
        if k = 117071 then [⟨2,1,0,0,1,2,3,0⟩,⟨0,4,0,0,0,2,2,1⟩,⟨2,0,1,0,3,1,0,2⟩] else []
      else
        if k = 117073 then [⟨2,1,0,0,2,0,4,0⟩,⟨2,0,2,0,0,1,4,0⟩,⟨1,2,0,2,0,0,3,1⟩,⟨0,4,0,0,0,3,0,2⟩,⟨2,0,0,3,1,0,1,2⟩,⟨1,0,3,2,0,0,0,3⟩,⟨0,3,0,3,0,0,0,3⟩,⟨0,2,3,0,1,0,0,3⟩] else []
    else
      if k < 117077 then
        if k = 117075 then [⟨2,0,1,2,0,0,3,1⟩,⟨1,2,1,0,0,3,0,2⟩] else []
      else
        if k = 117077 then [⟨2,0,2,0,1,0,3,1⟩] else []
  else
    if k < 117083 then
      if k < 117081 then
        if k = 117079 then [⟨3,0,0,0,0,3,3,0⟩,⟨2,1,0,1,0,3,0,2⟩,⟨2,1,0,0,3,0,1,2⟩,⟨1,1,3,0,0,0,2,2⟩,⟨0,4,0,1,0,0,2,2⟩,⟨2,0,0,4,0,0,0,3⟩,⟨1,2,0,2,1,0,0,3⟩,⟨0,4,0,0,2,0,0,3⟩,⟨0,3,2,0,0,1,0,3⟩] else []
      else
        if k = 117081 then [⟨2,0,1,2,1,0,0,3⟩,⟨1,2,1,0,2,0,0,3⟩] else []
    else
      if k < 117085 then
        if k = 117083 then [⟨3,0,0,0,1,2,2,1⟩,⟨1,3,0,0,0,2,1,2⟩] else []
      else
        if k = 117085 then [⟨3,0,0,0,2,0,3,1⟩,⟨3,0,0,0,1,3,0,2⟩,⟨1,3,0,0,1,0,2,2⟩,⟨2,1,0,1,2,0,0,3⟩,⟨2,0,2,1,0,1,0,3⟩] else []

def sevenPart139 (k : ℕ) : List Row :=
  if k < 117097 then
    if k < 117091 then
      if k < 117089 then
        if k = 117087 then [⟨3,0,0,0,2,1,1,2⟩,⟨2,1,0,2,0,1,0,3⟩] else []
      else
        if k = 117089 then [⟨3,0,0,1,0,2,1,2⟩,⟨1,2,2,0,0,0,1,3⟩] else []
    else
      if k < 117095 then
        if k = 117091 then [⟨2,2,0,0,0,0,4,1⟩,⟨3,0,0,1,1,0,2,2⟩,⟨3,0,0,0,3,0,0,3⟩,⟨2,0,3,0,0,0,1,3⟩] else []
      else
        if k = 117095 then [⟨3,0,1,0,0,1,2,2⟩] else []
  else
    if k < 117103 then
      if k < 117101 then
        if k = 117097 then [⟨3,0,1,0,0,2,0,3⟩,⟨3,0,0,2,0,0,1,3⟩,⟨2,2,0,0,1,0,1,3⟩] else []
      else
        if k = 117101 then [⟨2,1,2,0,0,0,0,4⟩] else []
    else
      if k < 117115 then
        if k = 117103 then [⟨3,1,0,0,0,0,3,2⟩,⟨2,2,0,1,0,0,0,4⟩] else []
      else
        if k = 117115 then [⟨4,0,0,0,0,0,2,3⟩] else []

def sevenPart140 (k : ℕ) : List Row :=
  if k < 117550 then
    if k < 117546 then
      if k < 117544 then
        if k = 117542 then [⟨0,0,0,4,3,2,0,0⟩] else []
      else
        if k = 117544 then [⟨0,0,1,2,4,2,0,0⟩] else []
    else
      if k < 117548 then
        if k = 117546 then [⟨0,0,2,0,5,2,0,0⟩,⟨0,0,1,3,2,3,0,0⟩] else []
      else
        if k = 117548 then [⟨0,0,2,1,3,3,0,0⟩] else []
  else
    if k < 117554 then
      if k < 117552 then
        if k = 117550 then [⟨0,1,0,2,3,3,0,0⟩,⟨0,0,2,2,1,4,0,0⟩] else []
      else
        if k = 117552 then [⟨0,0,3,0,2,4,0,0⟩,⟨0,0,1,4,2,0,2,0⟩] else []
    else
      if k < 117556 then
        if k = 117554 then [⟨0,1,0,3,2,2,1,0⟩,⟨0,0,3,0,3,2,1,0⟩,⟨0,0,2,3,0,3,1,0⟩] else []
      else
        if k = 117556 then [⟨0,1,0,3,3,0,2,0⟩,⟨0,0,3,0,4,0,2,0⟩,⟨0,0,2,3,1,1,2,0⟩,⟨0,0,2,2,3,1,0,1⟩] else []

def sevenPart141 (k : ℕ) : List Row :=
  if k < 117566 then
    if k < 117562 then
      if k < 117560 then
        if k = 117558 then [⟨1,0,0,2,2,4,0,0⟩,⟨0,2,0,0,3,4,0,0⟩,⟨0,0,3,1,2,1,2,0⟩,⟨0,0,2,3,1,2,0,1⟩] else []
      else
        if k = 117560 then [⟨1,0,0,2,3,2,1,0⟩,⟨0,2,0,0,4,2,1,0⟩,⟨0,1,2,0,2,3,1,0⟩,⟨0,0,2,4,0,0,3,0⟩,⟨0,0,3,1,2,2,0,1⟩,⟨0,0,2,3,2,0,1,1⟩] else []
    else
      if k < 117564 then
        if k = 117562 then [⟨0,2,0,1,2,3,1,0⟩,⟨1,0,0,2,4,0,2,0⟩,⟨0,2,0,0,5,0,2,0⟩,⟨0,1,2,0,3,1,2,0⟩,⟨0,1,1,3,0,2,2,0⟩,⟨0,0,4,0,1,2,2,0⟩,⟨0,0,3,2,1,0,3,0⟩,⟨0,0,3,2,0,3,0,1⟩] else []
      else
        if k = 117564 then [⟨0,2,0,2,0,4,1,0⟩,⟨1,0,0,3,2,1,2,0⟩,⟨0,2,0,1,3,1,2,0⟩,⟨0,0,4,0,2,0,3,0⟩,⟨0,1,2,0,3,2,0,1⟩] else []
  else
    if k < 117570 then
      if k < 117568 then
        if k = 117566 then [⟨1,0,0,4,0,2,2,0⟩,⟨0,1,2,1,2,0,3,0⟩,⟨1,0,0,3,2,2,0,1⟩,⟨0,2,0,1,3,2,0,1⟩,⟨0,0,2,4,1,0,0,2⟩] else []
      else
        if k = 117568 then [⟨0,1,3,0,0,3,2,0⟩,⟨0,1,2,2,0,1,3,0⟩,⟨0,2,0,2,1,3,0,1⟩,⟨0,0,3,3,0,0,2,1⟩] else []
    else
      if k < 117572 then
        if k = 117570 then [⟨0,2,1,1,0,3,2,0⟩,⟨1,0,1,2,2,0,3,0⟩,⟨0,2,1,0,3,0,3,0⟩,⟨0,2,0,3,0,1,3,0⟩,⟨0,2,1,0,2,3,0,1⟩,⟨0,1,1,3,2,0,0,2⟩,⟨0,0,4,0,3,0,0,2⟩,⟨0,0,3,3,0,1,0,2⟩] else []
      else
        if k = 117572 then [⟨1,0,2,1,0,3,2,0⟩,⟨1,0,2,0,3,0,3,0⟩,⟨1,0,2,0,2,3,0,1⟩,⟨0,2,0,3,0,2,1,1⟩,⟨0,1,2,1,3,0,0,2⟩] else []

def sevenPart142 (k : ℕ) : List Row :=
  if k < 117582 then
    if k < 117578 then
      if k < 117576 then
        if k = 117574 then [⟨1,1,0,2,0,3,2,0⟩,⟨0,3,0,0,1,3,2,0⟩,⟨0,2,0,3,1,0,2,1⟩,⟨0,1,3,0,2,0,2,1⟩,⟨1,0,0,4,2,0,0,2⟩] else []
      else
        if k = 117576 then [⟨2,0,0,0,2,4,1,0⟩,⟨0,3,0,0,2,1,3,0⟩,⟨0,2,1,2,0,0,4,0⟩,⟨1,0,1,2,3,0,0,2⟩,⟨0,2,1,0,4,0,0,2⟩,⟨0,2,0,3,1,1,0,2⟩,⟨0,1,3,0,2,1,0,2⟩,⟨0,0,5,0,0,2,0,2⟩,⟨0,0,4,2,0,0,1,2⟩] else []
    else
      if k < 117580 then
        if k = 117578 then [⟨1,0,3,0,0,2,3,0⟩,⟨0,3,0,1,0,2,3,0⟩,⟨1,0,2,2,0,0,4,0⟩,⟨0,2,2,0,1,0,4,0⟩,⟨0,3,0,0,2,2,1,1⟩,⟨0,2,2,0,0,3,1,1⟩,⟨1,0,2,0,4,0,0,2⟩,⟨0,1,3,1,0,2,0,2⟩,⟨0,1,2,3,0,0,1,2⟩] else []
      else
        if k = 117580 then [⟨2,0,0,1,1,3,2,0⟩,⟨2,0,0,0,4,0,3,0⟩,⟨2,0,0,0,3,3,0,1⟩,⟨0,3,0,0,3,0,2,1⟩,⟨0,2,0,4,0,0,1,2⟩] else []
  else
    if k < 117586 then
      if k < 117584 then
        if k = 117582 then [⟨1,2,0,0,0,4,2,0⟩,⟨2,0,0,1,2,1,3,0⟩,⟨0,3,0,0,3,1,0,2⟩] else []
      else
        if k = 117584 then [⟨2,0,1,0,0,4,2,0⟩,⟨1,2,0,0,1,2,3,0⟩,⟨0,2,2,1,0,0,3,1⟩,⟨1,1,0,3,0,2,0,2⟩,⟨1,0,3,0,1,2,0,2⟩,⟨0,3,0,1,1,2,0,2⟩] else []
    else
      if k < 117588 then
        if k = 117586 then [⟨2,0,1,0,1,2,3,0⟩,⟨2,0,0,2,1,0,4,0⟩,⟨1,2,0,0,2,0,4,0⟩,⟨2,0,0,2,0,3,1,1⟩,⟨2,0,0,1,3,0,2,1⟩,⟨0,3,1,0,0,2,2,1⟩,⟨0,3,0,2,0,0,3,1⟩,⟨2,0,0,0,5,0,0,2⟩,⟨1,0,3,0,2,0,1,2⟩,⟨0,3,0,1,2,0,1,2⟩,⟨0,1,3,2,0,0,0,3⟩] else []
      else
        if k = 117588 then [⟨2,0,1,0,2,0,4,0⟩,⟨2,0,0,1,3,1,0,2⟩,⟨0,3,1,0,0,3,0,2⟩,⟨0,3,0,2,0,1,1,2⟩,⟨0,2,1,3,0,0,0,3⟩] else []

def sevenPart143 (k : ℕ) : List Row :=
  if k < 117598 then
    if k < 117594 then
      if k < 117592 then
        if k = 117590 then [⟨1,1,2,0,0,3,0,2⟩,⟨1,0,2,3,0,0,0,3⟩,⟨0,2,2,1,1,0,0,3⟩] else []
      else
        if k = 117592 then [⟨2,1,0,0,0,3,3,0⟩,⟨2,0,0,3,0,0,3,1⟩,⟨1,2,0,1,0,3,0,2⟩,⟨1,2,0,0,3,0,1,2⟩,⟨0,3,0,2,1,0,0,3⟩] else []
    else
      if k < 117596 then
        if k = 117594 then [⟨2,0,1,1,0,3,0,2⟩,⟨2,0,1,0,3,0,1,2⟩,⟨2,0,0,3,0,1,1,2⟩,⟨1,0,4,0,0,0,2,2⟩,⟨0,3,1,1,0,0,2,2⟩,⟨0,3,1,0,2,0,0,3⟩,⟨0,2,3,0,0,1,0,3⟩] else []
      else
        if k = 117596 then [⟨2,0,2,0,0,0,5,0⟩,⟨0,4,0,0,0,2,1,2⟩,⟨1,1,2,0,2,0,0,3⟩] else []
  else
    if k < 117602 then
      if k < 117600 then
        if k = 117598 then [⟨2,1,0,0,2,0,3,1⟩,⟨2,0,2,0,0,1,3,1⟩,⟨2,1,0,0,1,3,0,2⟩,⟨0,4,0,0,1,0,2,2⟩,⟨2,0,0,3,1,0,0,3⟩,⟨1,2,0,1,2,0,0,3⟩] else []
      else
        if k = 117600 then [⟨2,0,1,1,2,0,0,3⟩,⟨1,2,0,2,0,1,0,3⟩] else []
    else
      if k < 117604 then
        if k = 117602 then [⟨3,0,0,0,0,2,4,0⟩,⟨2,0,1,2,0,1,0,3⟩,⟨0,3,2,0,0,0,1,3⟩] else []
      else
        if k = 117604 then [⟨3,0,0,0,0,3,2,1⟩,⟨2,1,0,0,3,0,0,3⟩,⟨2,0,2,0,1,1,0,3⟩] else []

def sevenPart144 (k : ℕ) : List Row :=
  if k < 117614 then
    if k < 117610 then
      if k < 117608 then
        if k = 117606 then [⟨3,0,0,0,0,4,0,2⟩,⟨1,3,0,0,0,1,2,2⟩] else []
      else
        if k = 117608 then [⟨3,0,0,0,1,2,1,2⟩,⟨1,3,0,0,0,2,0,3⟩,⟨2,0,2,1,0,0,1,3⟩] else []
    else
      if k < 117612 then
        if k = 117610 then [⟨2,1,1,0,0,2,0,3⟩,⟨2,1,0,2,0,0,1,3⟩] else []
      else
        if k = 117612 then [⟨3,0,0,1,0,1,2,2⟩,⟨3,0,0,0,2,1,0,3⟩] else []
  else
    if k < 117618 then
      if k < 117616 then
        if k = 117614 then [⟨3,0,0,1,0,2,0,3⟩,⟨1,2,2,0,0,0,0,4⟩] else []
      else
        if k = 117616 then [⟨2,0,3,0,0,0,0,4⟩] else []
    else
      if k < 117622 then
        if k = 117618 then [⟨3,0,1,0,0,0,3,2⟩,⟨2,2,0,0,0,1,1,3⟩] else []
      else
        if k = 117622 then [⟨3,0,0,2,0,0,0,4⟩,⟨2,2,0,0,1,0,0,4⟩] else []

def sevenPart145 (k : ℕ) : List Row :=
  if k < 118067 then
    if k < 118063 then
      if k < 118061 then
        if k = 117628 then [⟨3,1,0,0,0,0,2,3⟩] else []
      else
        if k = 118061 then [⟨0,0,0,3,4,2,0,0⟩] else []
    else
      if k < 118065 then
        if k = 118063 then [⟨0,0,0,4,2,3,0,0⟩] else []
      else
        if k = 118065 then [⟨0,0,1,2,3,3,0,0⟩] else []
  else
    if k < 118071 then
      if k < 118069 then
        if k = 118067 then [⟨0,0,2,0,4,3,0,0⟩] else []
      else
        if k = 118069 then [⟨0,0,2,1,2,4,0,0⟩,⟨0,0,1,3,2,2,1,0⟩,⟨0,0,0,5,2,0,2,0⟩] else []
    else
      if k < 118073 then
        if k = 118071 then [⟨0,1,0,2,2,4,0,0⟩,⟨0,0,2,2,0,5,0,0⟩,⟨0,0,2,1,3,2,1,0⟩,⟨0,0,1,3,3,0,2,0⟩] else []
      else
        if k = 118073 then [⟨0,1,0,2,3,2,1,0⟩,⟨0,0,2,2,1,3,1,0⟩,⟨0,0,2,1,4,0,2,0⟩] else []

def sevenPart146 (k : ℕ) : List Row :=
  if k < 118083 then
    if k < 118079 then
      if k < 118077 then
        if k = 118075 then [⟨0,0,3,0,2,3,1,0⟩,⟨0,1,0,2,4,0,2,0⟩] else []
      else
        if k = 118077 then [⟨0,1,0,3,2,1,2,0⟩,⟨0,0,3,0,3,1,2,0⟩] else []
    else
      if k < 118081 then
        if k = 118079 then [⟨0,2,0,0,2,5,0,0⟩,⟨0,1,0,4,0,2,2,0⟩,⟨0,0,3,1,1,2,2,0⟩,⟨0,0,2,3,1,0,3,0⟩,⟨0,1,0,3,2,2,0,1⟩,⟨0,0,3,0,3,2,0,1⟩,⟨0,0,2,3,0,3,0,1⟩,⟨0,0,2,2,3,0,1,1⟩] else []
      else
        if k = 118081 then [⟨1,0,0,2,2,3,1,0⟩,⟨0,2,0,0,3,3,1,0⟩,⟨0,0,3,1,2,0,3,0⟩] else []
  else
    if k < 118087 then
      if k < 118085 then
        if k = 118083 then [⟨1,0,0,2,3,1,2,0⟩,⟨0,2,0,0,4,1,2,0⟩,⟨0,0,4,0,0,3,2,0⟩,⟨0,1,1,2,2,0,3,0⟩,⟨0,0,3,2,0,1,3,0⟩] else []
      else
        if k = 118085 then [⟨1,0,0,3,1,2,2,0⟩,⟨0,1,2,1,0,3,2,0⟩,⟨0,1,2,0,3,0,3,0⟩,⟨1,0,0,2,3,2,0,1⟩,⟨0,2,0,0,4,2,0,1⟩,⟨0,1,2,0,2,3,0,1⟩,⟨0,0,3,2,0,2,1,1⟩,⟨0,0,2,4,0,0,2,1⟩] else []
    else
      if k < 118089 then
        if k = 118087 then [⟨1,0,0,3,2,0,3,0⟩,⟨0,2,0,1,3,0,3,0⟩,⟨0,2,0,1,2,3,0,1⟩,⟨0,0,3,2,1,0,2,1⟩,⟨0,1,0,4,2,0,0,2⟩,⟨0,0,3,1,3,0,0,2⟩,⟨0,0,2,4,0,1,0,2⟩] else []
      else
        if k = 118089 then [⟨1,0,1,2,0,3,2,0⟩,⟨0,2,1,0,1,3,2,0⟩,⟨0,2,0,2,1,1,3,0⟩,⟨0,2,0,2,0,4,0,1⟩,⟨0,0,4,0,2,0,2,1⟩,⟨0,1,1,2,3,0,0,2⟩,⟨0,0,3,2,1,1,0,2⟩] else []

def sevenPart147 (k : ℕ) : List Row :=
  if k < 118099 then
    if k < 118095 then
      if k < 118093 then
        if k = 118091 then [⟨1,1,0,0,3,2,2,0⟩,⟨1,0,2,0,1,3,2,0⟩,⟨0,2,1,0,2,1,3,0⟩,⟨0,1,3,0,0,2,3,0⟩,⟨0,1,2,2,0,0,4,0⟩,⟨0,1,2,0,4,0,0,2⟩,⟨0,0,4,0,2,1,0,2⟩] else []
      else
        if k = 118093 then [⟨1,0,2,0,2,1,3,0⟩,⟨0,2,1,1,0,2,3,0⟩,⟨0,2,0,3,0,0,4,0⟩,⟨1,0,0,3,3,0,0,2⟩,⟨0,2,0,1,4,0,0,2⟩,⟨0,0,4,1,0,2,0,2⟩,⟨0,0,3,3,0,0,1,2⟩] else []
    else
      if k < 118097 then
        if k = 118095 then [⟨0,3,0,0,0,4,2,0⟩,⟨1,0,2,1,0,2,3,0⟩,⟨0,2,1,0,3,0,2,1⟩,⟨0,2,0,3,0,1,2,1⟩] else []
      else
        if k = 118097 then [⟨1,1,0,2,0,2,3,0⟩,⟨0,3,0,0,1,2,3,0⟩,⟨1,0,2,0,3,0,2,1⟩,⟨0,2,1,0,3,1,0,2⟩,⟨0,1,3,0,1,2,0,2⟩] else []
  else
    if k < 118103 then
      if k < 118101 then
        if k = 118099 then [⟨0,3,0,0,2,0,4,0⟩,⟨0,2,2,0,0,1,4,0⟩,⟨1,0,2,0,3,1,0,2⟩,⟨1,0,1,3,0,2,0,2⟩,⟨0,2,0,3,1,0,1,2⟩,⟨0,1,3,0,2,0,1,2⟩] else []
      else
        if k = 118101 then [⟨2,0,0,1,0,4,2,0⟩,⟨2,0,0,0,3,1,3,0⟩,⟨2,0,0,0,2,4,0,1⟩,⟨0,3,0,0,2,1,2,1⟩,⟨0,2,1,2,0,0,3,1⟩,⟨0,0,4,2,0,0,0,3⟩] else []
    else
      if k < 118105 then
        if k = 118103 then [⟨2,0,0,1,1,2,3,0⟩,⟨2,0,0,0,3,2,1,1⟩,⟨1,0,3,0,0,2,2,1⟩,⟨0,3,0,1,0,2,2,1⟩,⟨1,0,2,2,0,0,3,1⟩,⟨0,2,2,0,1,0,3,1⟩,⟨0,1,2,3,0,0,0,3⟩] else []
      else
        if k = 118105 then [⟨1,2,0,0,0,3,3,0⟩,⟨2,0,0,1,2,0,4,0⟩,⟨2,0,0,0,4,0,2,1⟩,⟨1,0,3,0,0,3,0,2⟩,⟨0,3,0,1,0,3,0,2⟩,⟨0,3,0,0,3,0,1,2⟩,⟨0,2,0,4,0,0,0,3⟩] else []

def sevenPart148 (k : ℕ) : List Row :=
  if k < 118115 then
    if k < 118111 then
      if k < 118109 then
        if k = 118107 then [⟨2,0,1,0,0,3,3,0⟩,⟨2,0,0,2,0,1,4,0⟩,⟨2,0,0,0,4,1,0,2⟩,⟨0,1,4,0,0,0,2,2⟩,⟨0,2,1,2,1,0,0,3⟩] else []
      else
        if k = 118109 then [⟨1,0,2,2,1,0,0,3⟩] else []
    else
      if k < 118113 then
        if k = 118111 then [⟨2,0,0,2,1,0,3,1⟩,⟨1,2,0,0,2,0,3,1⟩,⟨1,2,0,0,1,3,0,2⟩,⟨2,0,0,1,3,0,1,2⟩,⟨0,3,1,0,0,2,1,2⟩,⟨1,0,3,1,0,0,2,2⟩,⟨1,0,3,0,2,0,0,3⟩,⟨0,3,0,1,2,0,0,3⟩,⟨0,2,2,1,0,1,0,3⟩] else []
      else
        if k = 118113 then [⟨2,0,1,0,2,0,3,1⟩,⟨2,0,1,0,1,3,0,2⟩,⟨0,3,1,0,1,0,2,2⟩,⟨0,3,0,2,0,1,0,3⟩] else []
  else
    if k < 118119 then
      if k < 118117 then
        if k = 118115 then [⟨2,1,0,0,0,2,4,0⟩] else []
      else
        if k = 118117 then [⟨2,1,0,0,0,3,2,1⟩,⟨1,2,0,0,3,0,0,3⟩,⟨0,2,3,0,0,0,1,3⟩] else []
    else
      if k < 118121 then
        if k = 118119 then [⟨2,1,0,0,0,4,0,2⟩,⟨0,4,0,0,0,1,2,2⟩,⟨2,0,1,0,3,0,0,3⟩,⟨2,0,0,3,0,1,0,3⟩] else []
      else
        if k = 118121 then [⟨2,0,2,0,0,0,4,1⟩,⟨0,4,0,0,0,2,0,3⟩] else []

def sevenPart149 (k : ℕ) : List Row :=
  if k < 118131 then
    if k < 118127 then
      if k < 118125 then
        if k = 118123 then [⟨1,2,1,0,0,2,0,3⟩,⟨1,2,0,2,0,0,1,3⟩] else []
      else
        if k = 118125 then [⟨2,1,0,0,2,1,0,3⟩,⟨2,0,1,2,0,0,1,3⟩] else []
    else
      if k < 118129 then
        if k = 118127 then [⟨3,0,0,0,0,2,3,1⟩,⟨2,1,0,1,0,2,0,3⟩,⟨2,0,2,0,1,0,1,3⟩,⟨0,3,2,0,0,0,0,4⟩] else []
      else
        if k = 118129 then [⟨3,0,0,0,0,3,1,2⟩,⟨1,3,0,0,0,0,3,2⟩] else []
  else
    if k < 118135 then
      if k < 118133 then
        if k = 118131 then [⟨3,0,0,0,1,1,2,2⟩,⟨2,1,1,0,0,0,3,2⟩] else []
      else
        if k = 118133 then [⟨3,0,0,0,1,2,0,3⟩,⟨2,0,2,1,0,0,0,4⟩] else []
    else
      if k < 118143 then
        if k = 118135 then [⟨3,0,0,1,0,0,3,2⟩,⟨3,0,0,0,2,0,1,3⟩,⟨2,1,0,2,0,0,0,4⟩] else []
      else
        if k = 118143 then [⟨3,0,1,0,0,0,2,3⟩,⟨2,2,0,0,0,1,0,4⟩] else []

def sevenPart150 (k : ℕ) : List Row :=
  if k < 118590 then
    if k < 118586 then
      if k < 118582 then
        if k = 118580 then [⟨0,0,0,2,5,2,0,0⟩] else []
      else
        if k = 118582 then [⟨0,0,0,3,3,3,0,0⟩] else []
    else
      if k < 118588 then
        if k = 118586 then [⟨0,0,1,2,2,4,0,0⟩,⟨0,0,0,4,2,2,1,0⟩] else []
      else
        if k = 118588 then [⟨0,0,2,0,3,4,0,0⟩,⟨0,0,1,2,3,2,1,0⟩,⟨0,0,0,4,3,0,2,0⟩] else []
  else
    if k < 118594 then
      if k < 118592 then
        if k = 118590 then [⟨0,0,2,0,4,2,1,0⟩,⟨0,0,1,2,4,0,2,0⟩] else []
      else
        if k = 118592 then [⟨0,0,2,1,2,3,1,0⟩,⟨0,0,2,0,5,0,2,0⟩,⟨0,0,1,3,2,1,2,0⟩] else []
    else
      if k < 118596 then
        if k = 118594 then [⟨0,1,0,2,2,3,1,0⟩,⟨0,0,2,2,0,4,1,0⟩,⟨0,0,2,1,3,1,2,0⟩,⟨0,0,1,4,0,2,2,0⟩,⟨0,0,1,3,2,2,0,1⟩] else []
      else
        if k = 118596 then [⟨0,1,0,2,3,1,2,0⟩,⟨0,0,2,1,3,2,0,1⟩] else []

def sevenPart151 (k : ℕ) : List Row :=
  if k < 118606 then
    if k < 118602 then
      if k < 118600 then
        if k = 118598 then [⟨0,1,0,3,1,2,2,0⟩,⟨0,1,0,2,3,2,0,1⟩,⟨0,0,2,2,1,3,0,1⟩] else []
      else
        if k = 118600 then [⟨0,0,3,1,0,3,2,0⟩,⟨0,1,0,3,2,0,3,0⟩,⟨0,0,3,0,3,0,3,0⟩,⟨0,0,2,3,0,1,3,0⟩,⟨0,0,3,0,2,3,0,1⟩] else []
    else
      if k < 118604 then
        if k = 118602 then [⟨0,2,0,0,2,4,1,0⟩,⟨0,1,1,2,0,3,2,0⟩,⟨0,0,2,3,0,2,1,1⟩,⟨0,0,1,4,2,0,0,2⟩] else []
      else
        if k = 118604 then [⟨0,1,2,0,1,3,2,0⟩,⟨0,0,2,3,1,0,2,1⟩] else []
  else
    if k < 118610 then
      if k < 118608 then
        if k = 118606 then [⟨1,0,1,0,3,2,2,0⟩,⟨1,0,0,3,0,3,2,0⟩,⟨0,2,0,1,1,3,2,0⟩,⟨1,0,0,2,3,0,3,0⟩,⟨0,2,0,0,4,0,3,0⟩,⟨0,1,2,0,2,1,3,0⟩,⟨0,0,4,0,0,2,3,0⟩,⟨0,0,3,2,0,0,4,0⟩,⟨1,0,0,2,2,3,0,1⟩,⟨0,2,0,0,3,3,0,1⟩,⟨0,0,3,1,2,0,2,1⟩,⟨0,1,0,3,3,0,0,2⟩,⟨0,0,3,0,4,0,0,2⟩,⟨0,0,2,3,1,1,0,2⟩] else []
      else
        if k = 118608 then [⟨0,2,0,1,2,1,3,0⟩,⟨0,1,2,1,0,2,3,0⟩,⟨0,0,3,2,0,1,2,1⟩,⟨0,0,3,1,2,1,0,2⟩] else []
    else
      if k < 118612 then
        if k = 118610 then [⟨0,2,1,0,0,4,2,0⟩,⟨0,1,2,0,3,0,2,1⟩,⟨0,0,2,4,0,0,1,2⟩] else []
      else
        if k = 118612 then [⟨1,1,0,0,2,3,2,0⟩,⟨1,0,2,0,0,4,2,0⟩,⟨1,0,1,2,0,2,3,0⟩,⟨0,2,1,0,1,2,3,0⟩,⟨0,2,0,2,1,0,4,0⟩,⟨0,2,0,2,0,3,1,1⟩,⟨1,0,0,3,2,0,2,1⟩,⟨0,2,0,1,3,0,2,1⟩,⟨1,0,0,2,4,0,0,2⟩,⟨0,2,0,0,5,0,0,2⟩,⟨0,1,2,0,3,1,0,2⟩,⟨0,1,1,3,0,2,0,2⟩,⟨0,0,4,0,1,2,0,2⟩,⟨0,0,3,2,1,0,1,2⟩] else []

def sevenPart152 (k : ℕ) : List Row :=
  if k < 118622 then
    if k < 118618 then
      if k < 118616 then
        if k = 118614 then [⟨1,0,2,0,1,2,3,0⟩,⟨0,2,1,0,2,0,4,0⟩,⟨1,0,0,3,2,1,0,2⟩,⟨0,2,0,1,3,1,0,2⟩,⟨0,0,4,0,2,0,1,2⟩] else []
      else
        if k = 118616 then [⟨1,0,2,0,2,0,4,0⟩,⟨0,1,3,0,0,2,2,1⟩,⟨0,1,2,2,0,0,3,1⟩,⟨1,0,0,4,0,2,0,2⟩] else []
    else
      if k < 118620 then
        if k = 118618 then [⟨0,3,0,0,0,3,3,0⟩,⟨0,2,0,3,0,0,3,1⟩,⟨0,1,3,0,0,3,0,2⟩,⟨0,0,3,3,0,0,0,3⟩] else []
      else
        if k = 118620 then [⟨2,0,0,0,1,4,2,0⟩,⟨0,2,1,1,0,3,0,2⟩,⟨0,2,1,0,3,0,1,2⟩,⟨0,2,0,3,0,1,1,2⟩] else []
  else
    if k < 118626 then
      if k < 118624 then
        if k = 118622 then [⟨0,2,2,0,0,0,5,0⟩,⟨0,3,0,0,1,2,2,1⟩,⟨1,0,2,1,0,3,0,2⟩,⟨1,0,2,0,3,0,1,2⟩,⟨0,0,5,0,0,0,2,2⟩,⟨0,1,2,2,1,0,0,3⟩] else []
      else
        if k = 118624 then [⟨2,0,0,1,0,3,3,0⟩,⟨2,0,0,0,3,0,4,0⟩,⟨2,0,0,0,2,3,1,1⟩,⟨0,3,0,0,2,0,3,1⟩,⟨0,2,2,0,0,1,3,1⟩,⟨1,1,0,2,0,3,0,2⟩,⟨0,3,0,0,1,3,0,2⟩,⟨0,1,3,1,0,0,2,2⟩,⟨0,2,0,3,1,0,0,3⟩,⟨0,1,3,0,2,0,0,3⟩] else []
    else
      if k < 118628 then
        if k = 118626 then [⟨2,0,0,0,3,1,2,1⟩,⟨0,3,0,0,2,1,1,2⟩,⟨0,2,1,1,2,0,0,3⟩] else []
      else
        if k = 118628 then [⟨1,2,0,0,0,2,4,0⟩,⟨1,0,3,0,0,2,1,2⟩,⟨0,3,0,1,0,2,1,2⟩,⟨1,0,2,1,2,0,0,3⟩,⟨0,2,1,2,0,1,0,3⟩] else []

def sevenPart153 (k : ℕ) : List Row :=
  if k < 118638 then
    if k < 118634 then
      if k < 118632 then
        if k = 118630 then [⟨2,0,1,0,0,2,4,0⟩,⟨2,0,0,2,0,0,5,0⟩,⟨1,2,0,0,0,3,2,1⟩,⟨2,0,0,1,2,0,3,1⟩,⟨2,0,0,1,1,3,0,2⟩,⟨2,0,0,0,4,0,1,2⟩,⟨1,1,0,3,0,0,2,2⟩,⟨1,0,3,0,1,0,2,2⟩,⟨0,3,0,1,1,0,2,2⟩,⟨1,1,0,2,2,0,0,3⟩,⟨0,3,0,0,3,0,0,3⟩,⟨1,0,2,2,0,1,0,3⟩,⟨0,2,2,0,1,1,0,3⟩] else []
      else
        if k = 118632 then [⟨2,0,1,0,0,3,2,1⟩,⟨2,0,0,2,0,1,3,1⟩,⟨1,2,0,0,0,4,0,2⟩] else []
    else
      if k < 118636 then
        if k = 118634 then [⟨2,0,1,0,0,4,0,2⟩,⟨0,3,1,0,0,1,2,2⟩,⟨0,2,2,1,0,0,1,3⟩] else []
      else
        if k = 118636 then [⟨2,0,0,1,3,0,0,3⟩,⟨0,3,1,0,0,2,0,3⟩,⟨0,3,0,2,0,0,1,3⟩] else []
  else
    if k < 118642 then
      if k < 118640 then
        if k = 118638 then [⟨2,0,0,2,1,1,0,3⟩,⟨1,2,0,0,2,1,0,3⟩,⟨1,1,2,0,0,2,0,3⟩] else []
      else
        if k = 118640 then [⟨2,1,0,0,0,2,3,1⟩,⟨2,0,1,0,2,1,0,3⟩,⟨1,2,0,1,0,2,0,3⟩] else []
    else
      if k < 118644 then
        if k = 118642 then [⟨2,1,0,0,0,3,1,2⟩,⟨0,4,0,0,0,0,3,2⟩,⟨2,0,1,1,0,2,0,3⟩,⟨2,0,0,3,0,0,1,3⟩,⟨0,2,3,0,0,0,0,4⟩] else []
      else
        if k = 118644 then [⟨1,2,1,0,0,0,3,2⟩] else []

def sevenPart154 (k : ℕ) : List Row :=
  if k < 118654 then
    if k < 118650 then
      if k < 118648 then
        if k = 118646 then [⟨2,1,0,0,1,2,0,3⟩] else []
      else
        if k = 118648 then [⟨2,1,0,1,0,0,3,2⟩,⟨2,1,0,0,2,0,1,3⟩,⟨2,0,2,0,0,1,1,3⟩,⟨1,2,0,2,0,0,0,4⟩] else []
    else
      if k < 118652 then
        if k = 118650 then [⟨2,0,1,2,0,0,0,4⟩] else []
      else
        if k = 118652 then [⟨2,0,2,0,1,0,0,4⟩] else []
  else
    if k < 118660 then
      if k < 118656 then
        if k = 118654 then [⟨3,0,0,0,1,0,3,2⟩,⟨3,0,0,0,0,3,0,3⟩,⟨1,3,0,0,0,0,2,3⟩] else []
      else
        if k = 118656 then [⟨2,1,1,0,0,0,2,3⟩] else []
    else
      if k < 118666 then
        if k = 118660 then [⟨3,0,0,1,0,0,2,3⟩,⟨3,0,0,0,2,0,0,4⟩] else []
      else
        if k = 118666 then [⟨2,2,0,0,0,0,1,4⟩] else []

def sevenPart155 (k : ℕ) : List Row :=
  if k < 119109 then
    if k < 119105 then
      if k < 119103 then
        if k = 119101 then [⟨0,0,0,2,4,3,0,0⟩] else []
      else
        if k = 119103 then [⟨0,0,0,3,2,4,0,0⟩] else []
    else
      if k < 119107 then
        if k = 119105 then [⟨0,0,0,3,3,2,1,0⟩] else []
      else
        if k = 119107 then [⟨0,0,0,3,4,0,2,0⟩] else []
  else
    if k < 119113 then
      if k < 119111 then
        if k = 119109 then [⟨0,0,2,0,2,5,0,0⟩,⟨0,0,1,2,2,3,1,0⟩,⟨0,0,0,4,2,1,2,0⟩] else []
      else
        if k = 119111 then [⟨0,0,2,0,3,3,1,0⟩,⟨0,0,1,2,3,1,2,0⟩,⟨0,0,0,5,0,2,2,0⟩,⟨0,0,0,4,2,2,0,1⟩] else []
    else
      if k < 119115 then
        if k = 119113 then [⟨0,0,2,0,4,1,2,0⟩,⟨0,0,1,3,1,2,2,0⟩,⟨0,0,1,2,3,2,0,1⟩] else []
      else
        if k = 119115 then [⟨0,0,1,3,2,0,3,0⟩,⟨0,0,2,0,4,2,0,1⟩] else []

def sevenPart156 (k : ℕ) : List Row :=
  if k < 119125 then
    if k < 119121 then
      if k < 119119 then
        if k = 119117 then [⟨0,0,2,1,3,0,3,0⟩,⟨0,0,2,1,2,3,0,1⟩] else []
      else
        if k = 119119 then [⟨0,1,1,0,3,2,2,0⟩,⟨0,1,0,3,0,3,2,0⟩,⟨0,0,3,0,1,3,2,0⟩,⟨0,1,0,2,3,0,3,0⟩,⟨0,0,2,2,1,1,3,0⟩,⟨0,1,0,2,2,3,0,1⟩,⟨0,0,2,2,0,4,0,1⟩,⟨0,0,0,5,2,0,0,2⟩] else []
    else
      if k < 119123 then
        if k = 119121 then [⟨0,0,3,0,2,1,3,0⟩,⟨0,0,1,3,3,0,0,2⟩] else []
      else
        if k = 119123 then [⟨1,0,0,1,3,2,2,0⟩,⟨0,0,3,1,0,2,3,0⟩,⟨0,0,2,3,0,0,4,0⟩,⟨0,0,3,0,2,2,1,1⟩,⟨0,0,2,1,4,0,0,2⟩] else []
  else
    if k < 119129 then
      if k < 119127 then
        if k = 119125 then [⟨1,0,0,2,1,3,2,0⟩,⟨0,1,2,0,0,4,2,0⟩,⟨0,1,1,2,0,2,3,0⟩,⟨0,1,0,3,2,0,2,1⟩,⟨0,0,3,0,3,0,2,1⟩,⟨0,0,2,3,0,1,2,1⟩,⟨0,1,0,2,4,0,0,2⟩] else []
      else
        if k = 119127 then [⟨1,0,1,0,2,3,2,0⟩,⟨0,2,0,1,0,4,2,0⟩,⟨1,0,0,2,2,1,3,0⟩,⟨0,2,0,0,3,1,3,0⟩,⟨0,1,2,0,1,2,3,0⟩,⟨0,2,0,0,2,4,0,1⟩,⟨0,1,0,3,2,1,0,2⟩,⟨0,0,3,0,3,1,0,2⟩] else []
    else
      if k < 119131 then
        if k = 119129 then [⟨1,0,0,3,0,2,3,0⟩,⟨0,2,0,1,1,2,3,0⟩,⟨0,1,2,0,2,0,4,0⟩,⟨0,2,0,0,3,2,1,1⟩,⟨0,1,0,4,0,2,0,2⟩,⟨0,0,3,1,1,2,0,2⟩,⟨0,0,2,3,1,0,1,2⟩] else []
      else
        if k = 119131 then [⟨0,2,0,1,2,0,4,0⟩,⟨1,0,0,2,3,0,2,1⟩,⟨0,2,0,0,4,0,2,1⟩,⟨0,0,4,0,0,2,2,1⟩,⟨0,0,3,2,0,0,3,1⟩,⟨0,0,3,1,2,0,1,2⟩] else []

def sevenPart157 (k : ℕ) : List Row :=
  if k < 119141 then
    if k < 119137 then
      if k < 119135 then
        if k = 119133 then [⟨0,2,1,0,0,3,3,0⟩,⟨0,2,0,2,0,1,4,0⟩,⟨1,0,0,2,3,1,0,2⟩,⟨0,2,0,0,4,1,0,2⟩,⟨0,0,4,0,0,3,0,2⟩,⟨0,0,3,2,0,1,1,2⟩] else []
      else
        if k = 119135 then [⟨1,1,0,0,2,2,3,0⟩,⟨1,0,2,0,0,3,3,0⟩,⟨1,0,0,3,1,2,0,2⟩,⟨0,1,2,1,0,3,0,2⟩,⟨0,1,2,0,3,0,1,2⟩,⟨0,0,2,4,0,0,0,3⟩] else []
    else
      if k < 119139 then
        if k = 119137 then [⟨0,2,0,2,1,0,3,1⟩,⟨1,0,0,3,2,0,1,2⟩,⟨0,2,0,1,3,0,1,2⟩,⟨0,0,3,2,1,0,0,3⟩] else []
      else
        if k = 119139 then [⟨0,2,1,0,2,0,3,1⟩,⟨1,0,1,2,0,3,0,2⟩,⟨0,2,1,0,1,3,0,2⟩,⟨0,0,4,1,0,0,2,2⟩,⟨0,0,4,0,2,0,0,3⟩] else []
  else
    if k < 119145 then
      if k < 119143 then
        if k = 119141 then [⟨2,0,0,0,0,5,2,0⟩,⟨0,3,0,0,0,2,4,0⟩,⟨1,0,2,0,2,0,3,1⟩,⟨1,1,0,0,3,2,0,2⟩,⟨1,0,2,0,1,3,0,2⟩,⟨0,1,3,0,0,2,1,2⟩,⟨0,1,2,1,2,0,0,3⟩] else []
      else
        if k = 119143 then [⟨2,0,0,0,1,3,3,0⟩,⟨0,3,0,0,0,3,2,1⟩,⟨0,1,3,0,1,0,2,2⟩,⟨0,1,2,2,0,1,0,3⟩] else []
    else
      if k < 119147 then
        if k = 119145 then [⟨2,0,0,0,2,1,4,0⟩,⟨0,3,0,0,0,4,0,2⟩,⟨1,0,1,3,0,0,2,2⟩,⟨1,0,1,2,2,0,0,3⟩,⟨0,2,1,0,3,0,0,3⟩,⟨0,2,0,3,0,1,0,3⟩] else []
      else
        if k = 119147 then [⟨2,0,0,1,0,2,4,0⟩,⟨0,2,2,0,0,0,4,1⟩,⟨0,3,0,0,1,2,1,2⟩,⟨1,0,2,0,3,0,0,3⟩] else []

def sevenPart158 (k : ℕ) : List Row :=
  if k < 119157 then
    if k < 119153 then
      if k < 119151 then
        if k = 119149 then [⟨2,0,0,1,0,3,2,1⟩,⟨2,0,0,0,3,0,3,1⟩] else []
      else
        if k = 119151 then [⟨2,0,0,1,0,4,0,2⟩,⟨2,0,0,0,3,1,1,2⟩,⟨1,0,3,0,0,1,2,2⟩,⟨0,3,0,1,0,1,2,2⟩,⟨0,3,0,0,2,1,0,3⟩,⟨0,2,1,2,0,0,1,3⟩] else []
    else
      if k < 119155 then
        if k = 119153 then [⟨1,2,0,0,0,2,3,1⟩,⟨1,0,3,0,0,2,0,3⟩,⟨0,3,0,1,0,2,0,3⟩,⟨1,0,2,2,0,0,1,3⟩,⟨0,2,2,0,1,0,1,3⟩] else []
      else
        if k = 119155 then [⟨2,0,1,0,0,2,3,1⟩,⟨2,0,0,2,0,0,4,1⟩,⟨1,2,0,0,0,3,1,2⟩,⟨2,0,0,0,4,0,0,3⟩] else []
  else
    if k < 119161 then
      if k < 119159 then
        if k = 119157 then [⟨2,0,1,0,0,3,1,2⟩,⟨0,3,1,0,0,0,3,2⟩,⟨2,0,0,1,2,1,0,3⟩] else []
      else
        if k = 119159 then [⟨1,1,2,0,0,0,3,2⟩,⟨1,2,0,0,1,2,0,3⟩,⟨0,2,2,1,0,0,0,4⟩] else []
    else
      if k < 119163 then
        if k = 119161 then [⟨1,2,0,1,0,0,3,2⟩,⟨2,0,1,0,1,2,0,3⟩,⟨2,0,0,2,1,0,1,3⟩,⟨1,2,0,0,2,0,1,3⟩,⟨0,3,0,2,0,0,0,4⟩] else []
      else
        if k = 119163 then [⟨2,0,1,1,0,0,3,2⟩,⟨2,0,1,0,2,0,1,3⟩] else []

def sevenPart159 (k : ℕ) : List Row :=
  if k < 119177 then
    if k < 119173 then
      if k < 119169 then
        if k = 119167 then [⟨2,1,0,0,1,0,3,2⟩,⟨2,1,0,0,0,3,0,3⟩,⟨0,4,0,0,0,0,2,3⟩,⟨2,0,0,3,0,0,0,4⟩] else []
      else
        if k = 119169 then [⟨1,2,1,0,0,0,2,3⟩] else []
    else
      if k < 119175 then
        if k = 119173 then [⟨2,1,0,1,0,0,2,3⟩,⟨2,1,0,0,2,0,0,4⟩,⟨2,0,2,0,0,1,0,4⟩] else []
      else
        if k = 119175 then [⟨3,0,0,0,0,1,3,2⟩] else []
  else
    if k < 119191 then
      if k < 119179 then
        if k = 119177 then [⟨3,0,0,0,0,2,1,3⟩] else []
      else
        if k = 119179 then [⟨3,0,0,0,1,0,2,3⟩] else []
    else
      if k < 119622 then
        if k = 119191 then [⟨2,2,0,0,0,0,0,5⟩] else []
      else
        if k = 119622 then [⟨0,0,0,2,3,4,0,0⟩] else []

def sevenPart160 (k : ℕ) : List Row :=
  if k < 119632 then
    if k < 119628 then
      if k < 119626 then
        if k = 119624 then [⟨0,0,0,2,4,2,1,0⟩] else []
      else
        if k = 119626 then [⟨0,0,0,3,2,3,1,0⟩,⟨0,0,0,2,5,0,2,0⟩] else []
    else
      if k < 119630 then
        if k = 119628 then [⟨0,0,0,3,3,1,2,0⟩] else []
      else
        if k = 119630 then [⟨0,0,0,4,1,2,2,0⟩,⟨0,0,0,3,3,2,0,1⟩] else []
  else
    if k < 119636 then
      if k < 119634 then
        if k = 119632 then [⟨0,0,2,0,2,4,1,0⟩,⟨0,0,0,4,2,0,3,0⟩] else []
      else
        if k = 119634 then [⟨0,0,1,3,0,3,2,0⟩,⟨0,0,1,2,3,0,3,0⟩,⟨0,0,1,2,2,3,0,1⟩] else []
    else
      if k < 119638 then
        if k = 119636 then [⟨0,1,0,1,3,2,2,0⟩,⟨0,0,2,1,1,3,2,0⟩,⟨0,0,2,0,4,0,3,0⟩,⟨0,0,2,0,3,3,0,1⟩] else []
      else
        if k = 119638 then [⟨0,1,0,2,1,3,2,0⟩,⟨0,0,2,1,2,1,3,0⟩,⟨0,0,0,4,3,0,0,2⟩] else []

def sevenPart161 (k : ℕ) : List Row :=
  if k < 119648 then
    if k < 119644 then
      if k < 119642 then
        if k = 119640 then [⟨0,1,1,0,2,3,2,0⟩,⟨0,0,3,0,0,4,2,0⟩,⟨0,1,0,2,2,1,3,0⟩,⟨0,0,1,3,2,0,2,1⟩,⟨0,0,1,2,4,0,0,2⟩] else []
      else
        if k = 119642 then [⟨1,0,0,0,4,2,2,0⟩,⟨0,1,0,3,0,2,3,0⟩,⟨0,0,3,0,1,2,3,0⟩,⟨0,0,2,2,1,0,4,0⟩,⟨0,0,2,2,0,3,1,1⟩,⟨0,0,2,1,3,0,2,1⟩,⟨0,0,2,0,5,0,0,2⟩,⟨0,0,1,3,2,1,0,2⟩] else []
    else
      if k < 119646 then
        if k = 119644 then [⟨1,0,0,1,2,3,2,0⟩,⟨0,0,3,0,2,0,4,0⟩,⟨0,1,0,2,3,0,2,1⟩,⟨0,0,2,1,3,1,0,2⟩,⟨0,0,1,4,0,2,0,2⟩] else []
      else
        if k = 119646 then [⟨1,0,0,2,0,4,2,0⟩,⟨0,2,0,0,1,4,2,0⟩,⟨0,0,3,0,2,1,2,1⟩,⟨0,1,0,2,3,1,0,2⟩] else []
  else
    if k < 119652 then
      if k < 119650 then
        if k = 119648 then [⟨1,0,0,2,1,2,3,0⟩,⟨0,1,2,0,0,3,3,0⟩,⟨0,0,3,1,0,2,2,1⟩,⟨0,0,2,3,0,0,3,1⟩,⟨0,1,0,3,1,2,0,2⟩] else []
      else
        if k = 119650 then [⟨1,0,1,0,2,2,3,0⟩,⟨0,2,0,1,0,3,3,0⟩,⟨1,0,0,2,2,0,4,0⟩,⟨0,2,0,0,3,0,4,0⟩,⟨0,2,0,0,2,3,1,1⟩,⟨0,0,3,1,0,3,0,2⟩,⟨0,1,0,3,2,0,1,2⟩,⟨0,0,3,0,3,0,1,2⟩,⟨0,0,2,3,0,1,1,2⟩] else []
    else
      if k < 119654 then
        if k = 119652 then [⟨0,2,0,0,3,1,2,1⟩,⟨0,1,1,2,0,3,0,2⟩] else []
      else
        if k = 119654 then [⟨1,0,0,3,0,2,2,1⟩,⟨0,1,2,0,2,0,3,1⟩,⟨0,1,2,0,1,3,0,2⟩,⟨0,0,2,3,1,0,0,3⟩] else []

def sevenPart162 (k : ℕ) : List Row :=
  if k < 119664 then
    if k < 119660 then
      if k < 119658 then
        if k = 119656 then [⟨0,2,1,0,0,2,4,0⟩,⟨0,2,0,2,0,0,5,0⟩,⟨0,2,0,1,2,0,3,1⟩,⟨1,0,1,0,3,2,0,2⟩,⟨1,0,0,3,0,3,0,2⟩,⟨0,2,0,1,1,3,0,2⟩,⟨1,0,0,2,3,0,1,2⟩,⟨0,2,0,0,4,0,1,2⟩,⟨0,0,4,0,0,2,1,2⟩,⟨0,0,3,1,2,0,0,3⟩] else []
      else
        if k = 119658 then [⟨1,0,2,0,0,2,4,0⟩,⟨0,2,1,0,0,3,2,1⟩,⟨0,2,0,2,0,1,3,1⟩,⟨0,1,1,3,0,0,2,2⟩,⟨0,0,4,0,1,0,2,2⟩,⟨0,1,1,2,2,0,0,3⟩,⟨0,0,3,2,0,1,0,3⟩] else []
    else
      if k < 119662 then
        if k = 119660 then [⟨1,0,2,0,0,3,2,1⟩,⟨0,2,1,0,0,4,0,2⟩,⟨0,1,2,0,3,0,0,3⟩] else []
      else
        if k = 119662 then [⟨1,1,0,0,2,3,0,2⟩,⟨1,0,2,0,0,4,0,2⟩,⟨1,0,0,4,0,0,2,2⟩,⟨1,0,0,3,2,0,0,3⟩,⟨0,2,0,1,3,0,0,3⟩] else []
  else
    if k < 119668 then
      if k < 119666 then
        if k = 119664 then [⟨2,0,0,0,0,4,3,0⟩,⟨0,1,3,0,0,1,2,2⟩,⟨0,2,0,2,1,1,0,3⟩] else []
      else
        if k = 119666 then [⟨2,0,0,0,1,2,4,0⟩,⟨0,3,0,0,0,2,3,1⟩,⟨0,2,1,0,2,1,0,3⟩,⟨0,1,3,0,0,2,0,3⟩,⟨0,1,2,2,0,0,1,3⟩] else []
    else
      if k < 119670 then
        if k = 119668 then [⟨2,0,0,0,2,0,5,0⟩,⟨2,0,0,0,1,3,2,1⟩,⟨0,3,0,0,0,3,1,2⟩,⟨1,0,2,0,2,1,0,3⟩,⟨0,2,1,1,0,2,0,3⟩,⟨0,2,0,3,0,0,1,3⟩] else []
      else
        if k = 119670 then [⟨2,0,0,0,2,1,3,1⟩,⟨2,0,0,0,1,4,0,2⟩,⟨0,3,0,0,1,1,2,2⟩,⟨1,0,2,1,0,2,0,3⟩] else []

def sevenPart163 (k : ℕ) : List Row :=
  if k < 119680 then
    if k < 119676 then
      if k < 119674 then
        if k = 119672 then [⟨2,0,0,1,0,2,3,1⟩,⟨1,1,0,2,0,2,0,3⟩,⟨0,3,0,0,1,2,0,3⟩] else []
      else
        if k = 119674 then [⟨2,0,0,1,0,3,1,2⟩,⟨1,0,3,0,0,0,3,2⟩,⟨0,3,0,1,0,0,3,2⟩,⟨0,3,0,0,2,0,1,3⟩,⟨0,2,2,0,0,1,1,3⟩] else []
    else
      if k < 119678 then
        if k = 119676 then [⟨2,0,0,0,3,1,0,3⟩,⟨0,2,1,2,0,0,0,4⟩] else []
      else
        if k = 119678 then [⟨2,0,0,1,1,2,0,3⟩,⟨1,0,2,2,0,0,0,4⟩,⟨0,2,2,0,1,0,0,4⟩] else []
  else
    if k < 119684 then
      if k < 119682 then
        if k = 119680 then [⟨1,2,0,0,1,0,3,2⟩,⟨1,2,0,0,0,3,0,3⟩,⟨2,0,0,1,2,0,1,3⟩] else []
      else
        if k = 119682 then [⟨2,0,1,0,1,0,3,2⟩,⟨2,0,1,0,0,3,0,3⟩,⟨2,0,0,2,0,1,1,3⟩,⟨0,3,1,0,0,0,2,3⟩] else []
    else
      if k < 119686 then
        if k = 119684 then [⟨1,1,2,0,0,0,2,3⟩] else []
      else
        if k = 119686 then [⟨1,2,0,1,0,0,2,3⟩,⟨2,0,0,2,1,0,0,4⟩,⟨1,2,0,0,2,0,0,4⟩] else []

def sevenPart164 (k : ℕ) : List Row :=
  if k < 119698 then
    if k < 119692 then
      if k < 119690 then
        if k = 119688 then [⟨2,1,0,0,0,1,3,2⟩,⟨2,0,1,1,0,0,2,3⟩,⟨2,0,1,0,2,0,0,4⟩] else []
      else
        if k = 119690 then [⟨2,1,0,0,0,2,1,3⟩] else []
    else
      if k < 119696 then
        if k = 119692 then [⟨2,1,0,0,1,0,2,3⟩] else []
      else
        if k = 119696 then [⟨2,0,2,0,0,0,1,4⟩] else []
  else
    if k < 119702 then
      if k < 119700 then
        if k = 119698 then [⟨3,0,0,0,0,0,4,2⟩] else []
      else
        if k = 119700 then [⟨3,0,0,0,0,1,2,3⟩] else []
    else
      if k < 120143 then
        if k = 119702 then [⟨3,0,0,0,0,2,0,4⟩] else []
      else
        if k = 120143 then [⟨0,0,0,2,2,5,0,0⟩] else []

def sevenPart165 (k : ℕ) : List Row :=
  if k < 120153 then
    if k < 120149 then
      if k < 120147 then
        if k = 120145 then [⟨0,0,0,2,3,3,1,0⟩] else []
      else
        if k = 120147 then [⟨0,0,0,2,4,1,2,0⟩] else []
    else
      if k < 120151 then
        if k = 120149 then [⟨0,0,0,2,4,2,0,1⟩] else []
      else
        if k = 120151 then [⟨0,0,1,1,3,2,2,0⟩,⟨0,0,0,4,0,3,2,0⟩,⟨0,0,0,3,3,0,3,0⟩,⟨0,0,0,3,2,3,0,1⟩] else []
  else
    if k < 120157 then
      if k < 120155 then
        if k = 120153 then [⟨0,0,1,2,1,3,2,0⟩] else []
      else
        if k = 120155 then [⟨0,1,0,0,4,2,2,0⟩,⟨0,0,1,2,2,1,3,0⟩] else []
    else
      if k < 120159 then
        if k = 120157 then [⟨0,1,0,1,2,3,2,0⟩,⟨0,0,2,1,0,4,2,0⟩,⟨0,0,2,0,3,1,3,0⟩,⟨0,0,1,3,0,2,3,0⟩,⟨0,0,2,0,2,4,0,1⟩,⟨0,0,0,4,2,0,2,1⟩,⟨0,0,0,3,4,0,0,2⟩] else []
      else
        if k = 120159 then [⟨0,1,0,2,0,4,2,0⟩,⟨0,0,2,1,1,2,3,0⟩,⟨0,0,2,0,3,2,1,1⟩,⟨0,0,1,2,3,0,2,1⟩,⟨0,0,0,4,2,1,0,2⟩] else []

def sevenPart166 (k : ℕ) : List Row :=
  if k < 120169 then
    if k < 120165 then
      if k < 120163 then
        if k = 120161 then [⟨0,1,0,2,1,2,3,0⟩,⟨0,0,2,1,2,0,4,0⟩,⟨0,0,2,0,4,0,2,1⟩,⟨0,0,1,2,3,1,0,2⟩,⟨0,0,0,5,0,2,0,2⟩] else []
      else
        if k = 120163 then [⟨1,0,0,0,3,3,2,0⟩,⟨0,1,1,0,2,2,3,0⟩,⟨0,0,3,0,0,3,3,0⟩,⟨0,1,0,2,2,0,4,0⟩,⟨0,0,2,2,0,1,4,0⟩,⟨0,0,2,0,4,1,0,2⟩,⟨0,0,1,3,1,2,0,2⟩] else []
    else
      if k < 120167 then
        if k = 120165 then [⟨0,0,1,3,2,0,1,2⟩] else []
      else
        if k = 120167 then [⟨0,2,0,0,0,5,2,0⟩,⟨1,0,0,1,2,2,3,0⟩,⟨0,1,0,3,0,2,2,1⟩,⟨0,0,3,0,1,2,2,1⟩,⟨0,0,2,2,1,0,3,1⟩,⟨0,0,2,1,3,0,1,2⟩] else []
  else
    if k < 120173 then
      if k < 120171 then
        if k = 120169 then [⟨1,0,0,2,0,3,3,0⟩,⟨0,2,0,0,1,3,3,0⟩,⟨0,0,3,0,2,0,3,1⟩,⟨0,1,1,0,3,2,0,2⟩,⟨0,1,0,3,0,3,0,2⟩,⟨0,0,3,0,1,3,0,2⟩,⟨0,1,0,2,3,0,1,2⟩] else []
      else
        if k = 120171 then [⟨0,2,0,0,2,1,4,0⟩,⟨0,1,2,0,0,2,4,0⟩,⟨0,0,3,0,2,1,1,2⟩] else []
    else
      if k < 120175 then
        if k = 120173 then [⟨0,2,0,1,0,2,4,0⟩,⟨0,1,2,0,0,3,2,1⟩,⟨1,0,0,1,3,2,0,2⟩,⟨0,0,3,1,0,2,1,2⟩] else []
      else
        if k = 120175 then [⟨0,2,0,1,0,3,2,1⟩,⟨1,0,0,2,2,0,3,1⟩,⟨0,2,0,0,3,0,3,1⟩,⟨1,0,0,2,1,3,0,2⟩,⟨0,1,2,0,0,4,0,2⟩,⟨0,1,0,4,0,0,2,2⟩,⟨0,0,3,1,1,0,2,2⟩,⟨0,1,0,3,2,0,0,3⟩,⟨0,0,3,0,3,0,0,3⟩,⟨0,0,2,3,0,1,0,3⟩] else []

def sevenPart167 (k : ℕ) : List Row :=
  if k < 120185 then
    if k < 120181 then
      if k < 120179 then
        if k = 120177 then [⟨1,0,1,0,2,3,0,2⟩,⟨0,2,0,1,0,4,0,2⟩,⟨0,2,0,0,3,1,1,2⟩] else []
      else
        if k = 120179 then [⟨1,0,0,3,0,2,1,2⟩,⟨0,0,4,0,0,1,2,2⟩] else []
    else
      if k < 120183 then
        if k = 120181 then [⟨0,2,1,0,0,2,3,1⟩,⟨0,2,0,2,0,0,4,1⟩,⟨1,0,0,3,1,0,2,2⟩,⟨1,0,0,2,3,0,0,3⟩,⟨0,2,0,0,4,0,0,3⟩,⟨0,1,2,0,2,1,0,3⟩,⟨0,0,4,0,0,2,0,3⟩,⟨0,0,3,2,0,0,1,3⟩] else []
      else
        if k = 120183 then [⟨1,0,2,0,0,2,3,1⟩,⟨0,2,1,0,0,3,1,2⟩,⟨0,2,0,1,2,1,0,3⟩,⟨0,1,2,1,0,2,0,3⟩] else []
  else
    if k < 120189 then
      if k < 120187 then
        if k = 120185 then [⟨1,0,2,0,0,3,1,2⟩] else []
      else
        if k = 120187 then [⟨2,0,0,0,0,3,4,0⟩,⟨1,1,0,0,3,0,2,2⟩,⟨0,1,3,0,0,0,3,2⟩,⟨1,0,1,2,0,2,0,3⟩,⟨0,2,1,0,1,2,0,3⟩,⟨0,2,0,2,1,0,1,3⟩] else []
    else
      if k < 120191 then
        if k = 120189 then [⟨2,0,0,0,0,4,2,1⟩,⟨0,2,1,1,0,0,3,2⟩,⟨1,0,2,0,1,2,0,3⟩,⟨0,2,1,0,2,0,1,3⟩] else []
      else
        if k = 120191 then [⟨2,0,0,0,1,2,3,1⟩,⟨2,0,0,0,0,5,0,2⟩,⟨1,0,2,1,0,0,3,2⟩,⟨1,0,2,0,2,0,1,3⟩,⟨0,1,2,2,0,0,0,4⟩] else []

def sevenPart168 (k : ℕ) : List Row :=
  if k < 120205 then
    if k < 120201 then
      if k < 120199 then
        if k = 120193 then [⟨2,0,0,0,2,0,4,1⟩,⟨2,0,0,0,1,3,1,2⟩,⟨1,1,0,2,0,0,3,2⟩,⟨0,3,0,0,1,0,3,2⟩,⟨0,3,0,0,0,3,0,3⟩,⟨0,2,0,3,0,0,0,4⟩] else []
      else
        if k = 120199 then [⟨2,0,0,1,1,0,3,2⟩,⟨2,0,0,1,0,3,0,3⟩,⟨2,0,0,0,3,0,1,3⟩,⟨1,0,3,0,0,0,2,3⟩,⟨0,3,0,1,0,0,2,3⟩,⟨0,3,0,0,2,0,0,4⟩,⟨0,2,2,0,0,1,0,4⟩] else []
    else
      if k < 120203 then
        if k = 120201 then [⟨1,2,0,0,0,1,3,2⟩] else []
      else
        if k = 120203 then [⟨2,0,1,0,0,1,3,2⟩,⟨1,2,0,0,0,2,1,3⟩] else []
  else
    if k < 120211 then
      if k < 120207 then
        if k = 120205 then [⟨2,0,1,0,0,2,1,3⟩,⟨1,2,0,0,1,0,2,3⟩,⟨2,0,0,1,2,0,0,4⟩] else []
      else
        if k = 120207 then [⟨2,0,1,0,1,0,2,3⟩,⟨2,0,0,2,0,1,0,4⟩] else []
    else
      if k < 120213 then
        if k = 120211 then [⟨2,1,0,0,0,0,4,2⟩] else []
      else
        if k = 120213 then [⟨2,1,0,0,0,1,2,3⟩] else []

def sevenPart169 (k : ℕ) : List Row :=
  if k < 120670 then
    if k < 120223 then
      if k < 120221 then
        if k = 120215 then [⟨2,1,0,0,0,2,0,4⟩] else []
      else
        if k = 120221 then [⟨2,0,2,0,0,0,0,5⟩] else []
    else
      if k < 120666 then
        if k = 120223 then [⟨3,0,0,0,0,0,3,3⟩] else []
      else
        if k = 120666 then [⟨0,0,0,2,2,4,1,0⟩] else []
  else
    if k < 120674 then
      if k < 120672 then
        if k = 120670 then [⟨0,0,1,0,4,2,2,0⟩,⟨0,0,0,3,1,3,2,0⟩,⟨0,0,0,2,4,0,3,0⟩,⟨0,0,0,2,3,3,0,1⟩] else []
      else
        if k = 120672 then [⟨0,0,1,1,2,3,2,0⟩,⟨0,0,0,3,2,1,3,0⟩] else []
    else
      if k < 120676 then
        if k = 120674 then [⟨0,0,1,2,0,4,2,0⟩,⟨0,0,0,4,0,2,3,0⟩,⟨0,0,0,3,2,2,1,1⟩] else []
      else
        if k = 120676 then [⟨0,1,0,0,3,3,2,0⟩,⟨0,0,2,0,1,4,2,0⟩,⟨0,0,1,2,1,2,3,0⟩,⟨0,0,0,3,3,0,2,1⟩,⟨0,0,0,2,5,0,0,2⟩] else []

def sevenPart170 (k : ℕ) : List Row :=
  if k < 120686 then
    if k < 120682 then
      if k < 120680 then
        if k = 120678 then [⟨0,0,1,2,2,0,4,0⟩,⟨0,0,0,3,3,1,0,2⟩] else []
      else
        if k = 120680 then [⟨0,1,0,1,2,2,3,0⟩,⟨0,0,2,1,0,3,3,0⟩,⟨0,0,2,0,3,0,4,0⟩,⟨0,0,2,0,2,3,1,1⟩,⟨0,0,0,4,1,2,0,2⟩] else []
    else
      if k < 120684 then
        if k = 120682 then [⟨0,1,0,2,0,3,3,0⟩,⟨0,0,2,0,3,1,2,1⟩,⟨0,0,1,3,0,2,2,1⟩,⟨0,0,0,4,2,0,1,2⟩] else []
      else
        if k = 120684 then [⟨1,0,0,0,2,4,2,0⟩,⟨0,0,1,3,0,3,0,2⟩,⟨0,0,1,2,3,0,1,2⟩] else []
  else
    if k < 120690 then
      if k < 120688 then
        if k = 120686 then [⟨1,0,0,0,3,2,3,0⟩,⟨0,0,3,0,0,2,4,0⟩,⟨0,0,2,2,0,0,5,0⟩,⟨0,0,2,1,2,0,3,1⟩,⟨0,1,0,1,3,2,0,2⟩,⟨0,0,2,1,1,3,0,2⟩,⟨0,0,2,0,4,0,1,2⟩] else []
      else
        if k = 120688 then [⟨0,0,3,0,0,3,2,1⟩,⟨0,1,0,2,2,0,3,1⟩,⟨0,0,2,2,0,1,3,1⟩,⟨0,1,0,2,1,3,0,2⟩] else []
    else
      if k < 120692 then
        if k = 120690 then [⟨0,2,0,0,0,4,3,0⟩,⟨0,1,1,0,2,3,0,2⟩,⟨0,0,3,0,0,4,0,2⟩,⟨0,0,1,4,0,0,2,2⟩,⟨0,0,1,3,2,0,0,3⟩] else []
      else
        if k = 120692 then [⟨1,0,0,2,0,2,4,0⟩,⟨0,2,0,0,1,2,4,0⟩,⟨1,0,0,0,4,2,0,2⟩,⟨0,1,0,3,0,2,1,2⟩,⟨0,0,3,0,1,2,1,2⟩,⟨0,0,2,1,3,0,0,3⟩] else []

def sevenPart171 (k : ℕ) : List Row :=
  if k < 120702 then
    if k < 120698 then
      if k < 120696 then
        if k = 120694 then [⟨0,2,0,0,2,0,5,0⟩,⟨1,0,0,2,0,3,2,1⟩,⟨0,2,0,0,1,3,2,1⟩,⟨1,0,0,1,2,3,0,2⟩,⟨0,1,0,3,1,0,2,2⟩,⟨0,1,0,2,3,0,0,3⟩,⟨0,0,2,2,1,1,0,3⟩] else []
      else
        if k = 120696 then [⟨0,2,0,0,2,1,3,1⟩,⟨0,1,2,0,0,2,3,1⟩,⟨1,0,0,2,0,4,0,2⟩,⟨0,2,0,0,1,4,0,2⟩,⟨0,0,3,1,0,1,2,2⟩,⟨0,0,3,0,2,1,0,3⟩] else []
    else
      if k < 120700 then
        if k = 120698 then [⟨0,2,0,1,0,2,3,1⟩,⟨0,1,2,0,0,3,1,2⟩,⟨0,0,3,1,0,2,0,3⟩,⟨0,0,2,3,0,0,1,3⟩] else []
      else
        if k = 120700 then [⟨0,2,0,1,0,3,1,2⟩,⟨0,1,1,2,0,2,0,3⟩] else []
  else
    if k < 120706 then
      if k < 120704 then
        if k = 120702 then [⟨1,0,1,0,3,0,2,2⟩,⟨1,0,0,3,0,1,2,2⟩,⟨0,0,4,0,0,0,3,2⟩,⟨1,0,0,2,2,1,0,3⟩,⟨0,2,0,0,3,1,0,3⟩,⟨0,1,2,0,1,2,0,3⟩] else []
      else
        if k = 120704 then [⟨0,1,2,1,0,0,3,2⟩,⟨1,0,0,3,0,2,0,3⟩,⟨0,2,0,1,1,2,0,3⟩,⟨0,1,2,0,2,0,1,3⟩] else []
    else
      if k < 120708 then
        if k = 120706 then [⟨0,2,0,1,2,0,1,3⟩,⟨0,0,3,2,0,0,0,4⟩] else []
      else
        if k = 120708 then [⟨1,0,1,2,0,0,3,2⟩,⟨0,2,1,0,1,0,3,2⟩,⟨0,2,1,0,0,3,0,3⟩,⟨0,2,0,2,0,1,1,3⟩] else []

def sevenPart172 (k : ℕ) : List Row :=
  if k < 120718 then
    if k < 120714 then
      if k < 120712 then
        if k = 120710 then [⟨2,0,0,0,0,2,5,0⟩,⟨1,0,2,0,1,0,3,2⟩,⟨1,1,0,0,2,2,0,3⟩,⟨1,0,2,0,0,3,0,3⟩] else []
      else
        if k = 120712 then [⟨2,0,0,0,0,3,3,1⟩,⟨0,1,3,0,0,0,2,3⟩,⟨0,2,0,2,1,0,0,4⟩] else []
    else
      if k < 120716 then
        if k = 120714 then [⟨2,0,0,0,0,4,1,2⟩,⟨0,3,0,0,0,1,3,2⟩,⟨0,2,1,1,0,0,2,3⟩,⟨0,2,1,0,2,0,0,4⟩] else []
      else
        if k = 120716 then [⟨0,3,0,0,0,2,1,3⟩,⟨1,0,2,1,0,0,2,3⟩,⟨1,0,2,0,2,0,0,4⟩] else []
  else
    if k < 120722 then
      if k < 120720 then
        if k = 120718 then [⟨2,0,0,0,1,3,0,3⟩,⟨1,1,0,2,0,0,2,3⟩,⟨0,3,0,0,1,0,2,3⟩] else []
      else
        if k = 120720 then [⟨2,0,0,1,0,1,3,2⟩,⟨2,0,0,0,2,1,1,3⟩] else []
    else
      if k < 120724 then
        if k = 120722 then [⟨2,0,0,1,0,2,1,3⟩,⟨0,2,2,0,0,0,1,4⟩] else []
      else
        if k = 120724 then [⟨1,2,0,0,0,0,4,2⟩,⟨2,0,0,1,1,0,2,3⟩,⟨2,0,0,0,3,0,0,4⟩] else []

def sevenPart173 (k : ℕ) : List Row :=
  if k < 120748 then
    if k < 120730 then
      if k < 120728 then
        if k = 120726 then [⟨2,0,1,0,0,0,4,2⟩,⟨1,2,0,0,0,1,2,3⟩] else []
      else
        if k = 120728 then [⟨2,0,1,0,0,1,2,3⟩,⟨1,2,0,0,0,2,0,4⟩] else []
    else
      if k < 120736 then
        if k = 120730 then [⟨2,0,1,0,0,2,0,4⟩,⟨2,0,0,2,0,0,1,4⟩] else []
      else
        if k = 120736 then [⟨2,1,0,0,0,0,3,3⟩] else []
  else
    if k < 121191 then
      if k < 121187 then
        if k = 120748 then [⟨3,0,0,0,0,0,2,4⟩] else []
      else
        if k = 121187 then [⟨0,0,0,1,4,2,2,0⟩] else []
    else
      if k < 121193 then
        if k = 121191 then [⟨0,0,1,0,3,3,2,0⟩,⟨0,0,0,3,0,4,2,0⟩,⟨0,0,0,2,3,1,3,0⟩,⟨0,0,0,2,2,4,0,1⟩] else []
      else
        if k = 121193 then [⟨0,0,0,3,1,2,3,0⟩,⟨0,0,0,2,3,2,1,1⟩] else []

def sevenPart174 (k : ℕ) : List Row :=
  if k < 121203 then
    if k < 121199 then
      if k < 121197 then
        if k = 121195 then [⟨0,0,1,1,2,2,3,0⟩,⟨0,0,0,3,2,0,4,0⟩,⟨0,0,0,2,4,0,2,1⟩] else []
      else
        if k = 121197 then [⟨0,1,0,0,2,4,2,0⟩,⟨0,0,2,0,0,5,2,0⟩,⟨0,0,1,2,0,3,3,0⟩,⟨0,0,0,3,2,1,2,1⟩,⟨0,0,0,2,4,1,0,2⟩] else []
    else
      if k < 121201 then
        if k = 121199 then [⟨0,1,0,0,3,2,3,0⟩,⟨0,0,2,0,1,3,3,0⟩,⟨0,0,0,4,0,2,2,1⟩] else []
      else
        if k = 121201 then [⟨0,0,2,0,2,1,4,0⟩,⟨0,0,1,1,3,2,0,2⟩,⟨0,0,0,4,0,3,0,2⟩,⟨0,0,0,3,3,0,1,2⟩] else []
  else
    if k < 121207 then
      if k < 121205 then
        if k = 121203 then [⟨0,0,2,1,0,2,4,0⟩,⟨0,0,1,2,2,0,3,1⟩,⟨0,0,1,2,1,3,0,2⟩] else []
      else
        if k = 121205 then [⟨0,1,0,2,0,2,4,0⟩,⟨0,0,2,1,0,3,2,1⟩,⟨0,0,2,0,3,0,3,1⟩,⟨0,1,0,0,4,2,0,2⟩] else []
    else
      if k < 121209 then
        if k = 121207 then [⟨1,0,0,0,2,3,3,0⟩,⟨0,1,0,2,0,3,2,1⟩,⟨0,1,0,1,2,3,0,2⟩,⟨0,0,2,1,0,4,0,2⟩,⟨0,0,2,0,3,1,1,2⟩,⟨0,0,1,3,0,2,1,2⟩,⟨0,0,0,5,0,0,2,2⟩,⟨0,0,0,4,2,0,0,3⟩] else []
      else
        if k = 121209 then [⟨0,1,0,2,0,4,0,2⟩,⟨0,0,1,3,1,0,2,2⟩,⟨0,0,1,2,3,0,0,3⟩] else []

def sevenPart175 (k : ℕ) : List Row :=
  if k < 121219 then
    if k < 121215 then
      if k < 121213 then
        if k = 121211 then [⟨1,0,0,0,3,2,2,1⟩,⟨0,0,3,0,0,2,3,1⟩,⟨0,0,2,2,0,0,4,1⟩,⟨0,0,2,0,4,0,0,3⟩] else []
      else
        if k = 121213 then [⟨0,2,0,0,0,3,4,0⟩,⟨1,0,0,0,3,3,0,2⟩,⟨0,0,3,0,0,3,1,2⟩,⟨0,0,2,1,2,1,0,3⟩] else []
    else
      if k < 121217 then
        if k = 121215 then [⟨0,2,0,0,0,4,2,1⟩,⟨0,1,1,0,3,0,2,2⟩,⟨0,1,0,3,0,1,2,2⟩,⟨0,0,3,0,1,1,2,2⟩,⟨0,1,0,2,2,1,0,3⟩] else []
      else
        if k = 121217 then [⟨1,0,0,2,0,2,3,1⟩,⟨0,2,0,0,1,2,3,1⟩,⟨0,2,0,0,0,5,0,2⟩,⟨0,1,0,3,0,2,0,3⟩,⟨0,0,3,0,1,2,0,3⟩,⟨0,0,2,2,1,0,1,3⟩] else []
  else
    if k < 121223 then
      if k < 121221 then
        if k = 121219 then [⟨0,2,0,0,2,0,4,1⟩,⟨1,0,0,2,0,3,1,2⟩,⟨0,2,0,0,1,3,1,2⟩,⟨1,0,0,1,3,0,2,2⟩,⟨0,0,3,1,0,0,3,2⟩,⟨0,0,3,0,2,0,1,3⟩] else []
      else
        if k = 121221 then [⟨0,1,1,2,0,0,3,2⟩] else []
    else
      if k < 121225 then
        if k = 121223 then [⟨0,1,2,0,1,0,3,2⟩,⟨1,0,0,2,1,2,0,3⟩,⟨0,1,2,0,0,3,0,3⟩,⟨0,0,2,3,0,0,0,4⟩] else []
      else
        if k = 121225 then [⟨1,0,0,3,0,0,3,2⟩,⟨0,2,0,1,1,0,3,2⟩,⟨1,0,1,0,2,2,0,3⟩,⟨0,2,0,1,0,3,0,3⟩,⟨1,0,0,2,2,0,1,3⟩,⟨0,2,0,0,3,0,1,3⟩] else []

def sevenPart176 (k : ℕ) : List Row :=
  if k < 121235 then
    if k < 121231 then
      if k < 121229 then
        if k = 121227 then [⟨0,0,4,0,0,0,2,3⟩] else []
      else
        if k = 121229 then [⟨0,2,1,0,0,1,3,2⟩,⟨0,1,2,1,0,0,2,3⟩,⟨0,1,2,0,2,0,0,4⟩] else []
    else
      if k < 121233 then
        if k = 121231 then [⟨1,1,0,0,2,0,3,2⟩,⟨1,0,2,0,0,1,3,2⟩,⟨0,2,1,0,0,2,1,3⟩,⟨0,2,0,1,2,0,0,4⟩] else []
      else
        if k = 121233 then [⟨1,0,2,0,0,2,1,3⟩,⟨1,0,1,2,0,0,2,3⟩,⟨0,2,1,0,1,0,2,3⟩,⟨0,2,0,2,0,1,0,4⟩] else []
  else
    if k < 121239 then
      if k < 121237 then
        if k = 121235 then [⟨2,0,0,0,0,2,4,1⟩,⟨1,0,2,0,1,0,2,3⟩] else []
      else
        if k = 121237 then [⟨0,3,0,0,0,0,4,2⟩] else []
    else
      if k < 121241 then
        if k = 121239 then [⟨2,0,0,0,1,1,3,2⟩,⟨2,0,0,0,0,4,0,3⟩,⟨0,3,0,0,0,1,2,3⟩] else []
      else
        if k = 121241 then [⟨2,0,0,0,1,2,1,3⟩,⟨0,3,0,0,0,2,0,4⟩] else []

def sevenPart177 (k : ℕ) : List Row :=
  if k < 121251 then
    if k < 121247 then
      if k < 121245 then
        if k = 121243 then [⟨2,0,0,1,0,0,4,2⟩] else []
      else
        if k = 121245 then [⟨2,0,0,1,0,1,2,3⟩,⟨2,0,0,0,2,1,0,4⟩] else []
    else
      if k < 121249 then
        if k = 121247 then [⟨2,0,0,1,0,2,0,4⟩,⟨0,2,2,0,0,0,0,5⟩] else []
      else
        if k = 121249 then [⟨1,2,0,0,0,0,3,3⟩] else []
  else
    if k < 121261 then
      if k < 121255 then
        if k = 121251 then [⟨2,0,1,0,0,0,3,3⟩] else []
      else
        if k = 121255 then [⟨2,0,0,2,0,0,0,5⟩] else []
    else
      if k < 121706 then
        if k = 121261 then [⟨2,1,0,0,0,0,2,4⟩] else []
      else
        if k = 121706 then [⟨0,0,0,0,5,2,2,0⟩] else []

def sevenPart178 (k : ℕ) : List Row :=
  if k < 121716 then
    if k < 121712 then
      if k < 121710 then
        if k = 121708 then [⟨0,0,0,1,3,3,2,0⟩] else []
      else
        if k = 121710 then [⟨0,0,0,2,1,4,2,0⟩] else []
    else
      if k < 121714 then
        if k = 121712 then [⟨0,0,1,0,2,4,2,0⟩] else []
      else
        if k = 121714 then [⟨0,0,1,0,3,2,3,0⟩,⟨0,0,0,3,0,3,3,0⟩,⟨0,0,0,2,3,0,4,0⟩,⟨0,0,0,2,2,3,1,1⟩] else []
  else
    if k < 121720 then
      if k < 121718 then
        if k = 121716 then [⟨0,0,0,2,3,1,2,1⟩] else []
      else
        if k = 121718 then [⟨0,0,0,3,1,2,2,1⟩] else []
    else
      if k < 121722 then
        if k = 121720 then [⟨0,1,0,0,2,3,3,0⟩,⟨0,0,2,0,0,4,3,0⟩,⟨0,0,1,2,0,2,4,0⟩,⟨0,0,0,3,2,0,3,1⟩,⟨0,0,1,0,4,2,0,2⟩,⟨0,0,0,3,1,3,0,2⟩,⟨0,0,0,2,4,0,1,2⟩] else []
      else
        if k = 121722 then [⟨0,0,2,0,1,2,4,0⟩,⟨0,0,1,2,0,3,2,1⟩,⟨0,0,1,1,2,3,0,2⟩,⟨0,0,0,3,2,1,1,2⟩] else []

def sevenPart179 (k : ℕ) : List Row :=
  if k < 121732 then
    if k < 121728 then
      if k < 121726 then
        if k = 121724 then [⟨0,0,2,0,2,0,5,0⟩,⟨0,1,0,0,3,2,2,1⟩,⟨0,0,2,0,1,3,2,1⟩,⟨0,0,1,2,0,4,0,2⟩,⟨0,0,0,4,0,2,1,2⟩] else []
      else
        if k = 121726 then [⟨0,0,2,0,2,1,3,1⟩,⟨0,1,0,0,3,3,0,2⟩,⟨0,0,2,0,1,4,0,2⟩,⟨0,0,0,4,1,0,2,2⟩,⟨0,0,0,3,3,0,0,3⟩] else []
    else
      if k < 121730 then
        if k = 121728 then [⟨0,0,2,1,0,2,3,1⟩] else []
      else
        if k = 121730 then [⟨1,0,0,0,2,2,4,0⟩,⟨0,1,0,2,0,2,3,1⟩,⟨0,0,2,1,0,3,1,2⟩,⟨0,0,1,3,0,1,2,2⟩,⟨0,0,1,2,2,1,0,3⟩] else []
  else
    if k < 121736 then
      if k < 121734 then
        if k = 121732 then [⟨1,0,0,0,2,3,2,1⟩,⟨0,1,0,2,0,3,1,2⟩,⟨0,1,0,1,3,0,2,2⟩,⟨0,0,2,0,3,1,0,3⟩,⟨0,0,1,3,0,2,0,3⟩] else []
      else
        if k = 121734 then [⟨1,0,0,0,2,4,0,2⟩,⟨0,0,2,1,1,2,0,3⟩] else []
    else
      if k < 121738 then
        if k = 121736 then [⟨0,2,0,0,0,2,5,0⟩,⟨1,0,0,0,3,2,1,2⟩,⟨0,1,0,2,1,2,0,3⟩,⟨0,0,2,1,2,0,1,3⟩] else []
      else
        if k = 121738 then [⟨0,2,0,0,0,3,3,1⟩,⟨1,0,0,0,4,0,2,2⟩,⟨0,1,0,3,0,0,3,2⟩,⟨0,0,3,0,1,0,3,2⟩,⟨0,1,1,0,2,2,0,3⟩,⟨0,0,3,0,0,3,0,3⟩,⟨0,1,0,2,2,0,1,3⟩,⟨0,0,2,2,0,1,1,3⟩] else []

def sevenPart180 (k : ℕ) : List Row :=
  if k < 121748 then
    if k < 121744 then
      if k < 121742 then
        if k = 121740 then [⟨0,2,0,0,0,4,1,2⟩] else []
      else
        if k = 121742 then [⟨1,0,0,1,2,2,0,3⟩,⟨0,0,2,2,1,0,0,4⟩] else []
    else
      if k < 121746 then
        if k = 121744 then [⟨1,0,0,2,1,0,3,2⟩,⟨0,1,2,0,0,1,3,2⟩,⟨1,0,0,2,0,3,0,3⟩,⟨0,2,0,0,1,3,0,3⟩,⟨0,0,3,1,0,0,2,3⟩,⟨0,0,3,0,2,0,0,4⟩] else []
      else
        if k = 121746 then [⟨1,0,1,0,2,0,3,2⟩,⟨0,2,0,1,0,1,3,2⟩,⟨0,2,0,0,2,1,1,3⟩,⟨0,1,2,0,0,2,1,3⟩,⟨0,1,1,2,0,0,2,3⟩] else []
  else
    if k < 121752 then
      if k < 121750 then
        if k = 121748 then [⟨0,2,0,1,0,2,1,3⟩,⟨0,1,2,0,1,0,2,3⟩] else []
      else
        if k = 121750 then [⟨1,1,0,0,0,3,2,2⟩,⟨1,0,0,3,0,0,2,3⟩,⟨0,2,0,1,1,0,2,3⟩,⟨1,0,0,2,2,0,0,4⟩,⟨0,2,0,0,3,0,0,4⟩] else []
    else
      if k < 121754 then
        if k = 121752 then [⟨0,2,1,0,0,0,4,2⟩] else []
      else
        if k = 121754 then [⟨1,0,2,0,0,0,4,2⟩,⟨0,2,1,0,0,1,2,3⟩] else []

def sevenPart181 (k : ℕ) : List Row :=
  if k < 121766 then
    if k < 121762 then
      if k < 121758 then
        if k = 121756 then [⟨1,1,0,0,2,0,2,3⟩,⟨1,0,2,0,0,1,2,3⟩,⟨0,2,1,0,0,2,0,4⟩,⟨0,2,0,2,0,0,1,4⟩] else []
      else
        if k = 121758 then [⟨1,0,2,0,0,2,0,4⟩] else []
    else
      if k < 121764 then
        if k = 121762 then [⟨2,0,0,0,1,0,4,2⟩,⟨2,0,0,0,0,3,1,3⟩,⟨0,3,0,0,0,0,3,3⟩] else []
      else
        if k = 121764 then [⟨2,0,0,0,1,1,2,3⟩] else []
  else
    if k < 121774 then
      if k < 121768 then
        if k = 121766 then [⟨2,0,0,0,1,2,0,4⟩] else []
      else
        if k = 121768 then [⟨2,0,0,1,0,0,3,3⟩,⟨2,0,0,0,2,0,1,4⟩] else []
    else
      if k < 121776 then
        if k = 121774 then [⟨1,2,0,0,0,0,2,4⟩] else []
      else
        if k = 121776 then [⟨2,0,1,0,0,0,2,4⟩] else []

def sevenPart182 (k : ℕ) : List Row :=
  if k < 122235 then
    if k < 122231 then
      if k < 122229 then
        if k = 122227 then [⟨0,0,0,0,4,3,2,0⟩] else []
      else
        if k = 122229 then [⟨0,0,0,1,2,4,2,0⟩] else []
    else
      if k < 122233 then
        if k = 122231 then [⟨0,0,0,2,0,5,2,0⟩,⟨0,0,0,1,3,2,3,0⟩] else []
      else
        if k = 122233 then [⟨0,0,0,2,1,3,3,0⟩] else []
  else
    if k < 122239 then
      if k < 122237 then
        if k = 122235 then [⟨0,0,1,0,2,3,3,0⟩,⟨0,0,0,2,2,1,4,0⟩] else []
      else
        if k = 122237 then [⟨0,0,0,3,0,2,4,0⟩,⟨0,0,0,1,4,2,0,2⟩] else []
    else
      if k < 122241 then
        if k = 122239 then [⟨0,0,1,0,3,2,2,1⟩,⟨0,0,0,3,0,3,2,1⟩,⟨0,0,0,2,3,0,3,1⟩] else []
      else
        if k = 122241 then [⟨0,0,1,0,3,3,0,2⟩,⟨0,0,0,3,0,4,0,2⟩,⟨0,0,0,2,3,1,1,2⟩] else []

def sevenPart183 (k : ℕ) : List Row :=
  if k < 122251 then
    if k < 122247 then
      if k < 122245 then
        if k = 122243 then [⟨0,1,0,0,2,2,4,0⟩,⟨0,0,2,0,0,3,4,0⟩,⟨0,0,0,3,1,2,1,2⟩] else []
      else
        if k = 122245 then [⟨0,1,0,0,2,3,2,1⟩,⟨0,0,2,0,0,4,2,1⟩,⟨0,0,1,2,0,2,3,1⟩,⟨0,0,0,2,4,0,0,3⟩] else []
    else
      if k < 122249 then
        if k = 122247 then [⟨0,0,2,0,1,2,3,1⟩,⟨0,1,0,0,2,4,0,2⟩,⟨0,0,2,0,0,5,0,2⟩,⟨0,0,1,2,0,3,1,2⟩,⟨0,0,1,1,3,0,2,2⟩,⟨0,0,0,4,0,1,2,2⟩,⟨0,0,0,3,2,1,0,3⟩] else []
      else
        if k = 122249 then [⟨0,0,2,0,2,0,4,1⟩,⟨0,1,0,0,3,2,1,2⟩,⟨0,0,2,0,1,3,1,2⟩,⟨0,0,0,4,0,2,0,3⟩] else []
  else
    if k < 122255 then
      if k < 122253 then
        if k = 122251 then [⟨0,1,0,0,4,0,2,2⟩,⟨0,0,1,2,1,2,0,3⟩] else []
      else
        if k = 122253 then [⟨0,0,1,3,0,0,3,2⟩,⟨0,0,1,2,2,0,1,3⟩] else []
    else
      if k < 122257 then
        if k = 122255 then [⟨1,0,0,0,2,2,3,1⟩,⟨0,0,2,1,1,0,3,2⟩,⟨0,1,0,1,2,2,0,3⟩,⟨0,0,2,1,0,3,0,3⟩,⟨0,0,2,0,3,0,1,3⟩] else []
      else
        if k = 122257 then [⟨1,0,0,0,2,3,1,2⟩,⟨0,1,0,2,1,0,3,2⟩,⟨0,1,0,2,0,3,0,3⟩] else []

def sevenPart184 (k : ℕ) : List Row :=
  if k < 122267 then
    if k < 122263 then
      if k < 122261 then
        if k = 122259 then [⟨1,0,0,0,3,1,2,2⟩,⟨0,1,1,0,2,0,3,2⟩,⟨0,0,3,0,0,1,3,2⟩] else []
      else
        if k = 122261 then [⟨0,2,0,0,0,2,4,1⟩,⟨1,0,0,0,3,2,0,3⟩,⟨0,0,3,0,0,2,1,3⟩,⟨0,0,2,1,2,0,0,4⟩] else []
    else
      if k < 122265 then
        if k = 122263 then [⟨1,0,0,1,2,0,3,2⟩,⟨0,1,0,3,0,0,2,3⟩,⟨0,0,3,0,1,0,2,3⟩,⟨0,1,0,2,2,0,0,4⟩,⟨0,0,2,2,0,1,0,4⟩] else []
      else
        if k = 122265 then [⟨1,0,1,0,0,3,2,2⟩,⟨1,0,0,2,0,1,3,2⟩,⟨0,2,0,0,1,1,3,2⟩,⟨0,2,0,0,0,4,0,3⟩] else []
  else
    if k < 122271 then
      if k < 122269 then
        if k = 122267 then [⟨0,1,2,0,0,0,4,2⟩,⟨1,0,0,2,0,2,1,3⟩,⟨0,2,0,0,1,2,1,3⟩] else []
      else
        if k = 122269 then [⟨0,2,0,1,0,0,4,2⟩,⟨1,0,0,2,1,0,2,3⟩,⟨0,1,2,0,0,1,2,3⟩] else []
    else
      if k < 122273 then
        if k = 122271 then [⟨1,0,1,0,2,0,2,3⟩,⟨0,2,0,1,0,1,2,3⟩,⟨0,2,0,0,2,1,0,4⟩,⟨0,1,2,0,0,2,0,4⟩] else []
      else
        if k = 122273 then [⟨1,1,0,0,0,2,3,2⟩,⟨0,2,0,1,0,2,0,4⟩] else []

def sevenPart185 (k : ℕ) : List Row :=
  if k < 122287 then
    if k < 122281 then
      if k < 122279 then
        if k = 122277 then [⟨0,2,1,0,0,0,3,3⟩] else []
      else
        if k = 122279 then [⟨1,0,2,0,0,0,3,3⟩] else []
    else
      if k < 122283 then
        if k = 122281 then [⟨0,2,0,2,0,0,0,5⟩] else []
      else
        if k = 122283 then [⟨2,0,0,0,0,1,4,2⟩] else []
  else
    if k < 122748 then
      if k < 122293 then
        if k = 122287 then [⟨2,0,0,0,1,0,3,3⟩,⟨2,0,0,0,0,3,0,4⟩,⟨0,3,0,0,0,0,2,4⟩] else []
      else
        if k = 122293 then [⟨2,0,0,1,0,0,2,4⟩,⟨2,0,0,0,2,0,0,5⟩] else []
    else
      if k < 122750 then
        if k = 122748 then [⟨0,0,0,0,3,4,2,0⟩] else []
      else
        if k = 122750 then [⟨0,0,0,0,4,2,3,0⟩] else []

def sevenPart186 (k : ℕ) : List Row :=
  if k < 122760 then
    if k < 122756 then
      if k < 122754 then
        if k = 122752 then [⟨0,0,0,1,2,3,3,0⟩] else []
      else
        if k = 122754 then [⟨0,0,0,2,0,4,3,0⟩] else []
    else
      if k < 122758 then
        if k = 122756 then [⟨0,0,0,2,1,2,4,0⟩,⟨0,0,0,1,3,2,2,1⟩,⟨0,0,0,0,5,2,0,2⟩] else []
      else
        if k = 122758 then [⟨0,0,1,0,2,2,4,0⟩,⟨0,0,0,2,2,0,5,0⟩,⟨0,0,0,2,1,3,2,1⟩,⟨0,0,0,1,3,3,0,2⟩] else []
  else
    if k < 122764 then
      if k < 122762 then
        if k = 122760 then [⟨0,0,1,0,2,3,2,1⟩,⟨0,0,0,2,2,1,3,1⟩,⟨0,0,0,2,1,4,0,2⟩] else []
      else
        if k = 122762 then [⟨0,0,0,3,0,2,3,1⟩,⟨0,0,1,0,2,4,0,2⟩] else []
    else
      if k < 122766 then
        if k = 122764 then [⟨0,0,1,0,3,2,1,2⟩,⟨0,0,0,3,0,3,1,2⟩] else []
      else
        if k = 122766 then [⟨0,0,2,0,0,2,5,0⟩,⟨0,0,1,0,4,0,2,2⟩,⟨0,0,0,3,1,1,2,2⟩,⟨0,0,0,2,3,1,0,3⟩] else []

def sevenPart187 (k : ℕ) : List Row :=
  if k < 122776 then
    if k < 122772 then
      if k < 122770 then
        if k = 122768 then [⟨0,1,0,0,2,2,3,1⟩,⟨0,0,2,0,0,3,3,1⟩,⟨0,0,0,3,1,2,0,3⟩] else []
      else
        if k = 122770 then [⟨0,1,0,0,2,3,1,2⟩,⟨0,0,2,0,0,4,1,2⟩,⟨0,0,0,4,0,0,3,2⟩,⟨0,0,1,1,2,2,0,3⟩,⟨0,0,0,3,2,0,1,3⟩] else []
    else
      if k < 122774 then
        if k = 122772 then [⟨0,1,0,0,3,1,2,2⟩,⟨0,0,1,2,1,0,3,2⟩,⟨0,0,1,2,0,3,0,3⟩] else []
      else
        if k = 122774 then [⟨0,1,0,0,3,2,0,3⟩,⟨0,0,2,0,1,3,0,3⟩] else []
  else
    if k < 122780 then
      if k < 122778 then
        if k = 122776 then [⟨0,1,0,1,2,0,3,2⟩,⟨0,0,2,1,0,1,3,2⟩,⟨0,0,2,0,2,1,1,3⟩] else []
      else
        if k = 122778 then [⟨0,1,1,0,0,3,2,2⟩,⟨0,1,0,2,0,1,3,2⟩,⟨0,0,2,1,0,2,1,3⟩,⟨0,0,1,3,0,0,2,3⟩,⟨0,0,1,2,2,0,0,4⟩] else []
    else
      if k < 122782 then
        if k = 122780 then [⟨0,1,0,2,0,2,1,3⟩,⟨0,0,2,1,1,0,2,3⟩,⟨0,0,2,0,3,0,0,4⟩] else []
      else
        if k = 122782 then [⟨1,0,0,1,0,3,2,2⟩,⟨1,0,0,0,3,0,3,2⟩,⟨0,0,3,0,0,0,4,2⟩,⟨1,0,0,0,2,3,0,3⟩,⟨0,1,0,2,1,0,2,3⟩] else []

def sevenPart188 (k : ℕ) : List Row :=
  if k < 122792 then
    if k < 122788 then
      if k < 122786 then
        if k = 122784 then [⟨0,1,1,0,2,0,2,3⟩,⟨0,0,3,0,0,1,2,3⟩] else []
      else
        if k = 122786 then [⟨0,0,3,0,0,2,0,4⟩,⟨0,0,2,2,0,0,1,4⟩] else []
    else
      if k < 122790 then
        if k = 122788 then [⟨1,0,1,0,0,2,3,2⟩,⟨1,0,0,2,0,0,4,2⟩,⟨0,2,0,0,1,0,4,2⟩,⟨0,2,0,0,0,3,1,3⟩,⟨1,0,0,1,2,0,2,3⟩] else []
      else
        if k = 122790 then [⟨1,0,0,2,0,1,2,3⟩,⟨0,2,0,0,1,1,2,3⟩] else []
  else
    if k < 122798 then
      if k < 122794 then
        if k = 122792 then [⟨0,1,2,0,0,0,3,3⟩,⟨1,0,0,2,0,2,0,4⟩,⟨0,2,0,0,1,2,0,4⟩] else []
      else
        if k = 122794 then [⟨0,2,0,1,0,0,3,3⟩,⟨0,2,0,0,2,0,1,4⟩] else []
    else
      if k < 122802 then
        if k = 122798 then [⟨1,1,0,0,0,2,2,3⟩] else []
      else
        if k = 122802 then [⟨0,2,1,0,0,0,2,4⟩] else []

def sevenPart189 (k : ℕ) : List Row :=
  if k < 122812 then
    if k < 122808 then
      if k < 122806 then
        if k = 122804 then [⟨1,0,2,0,0,0,2,4⟩] else []
      else
        if k = 122806 then [⟨2,0,0,0,0,0,5,2⟩] else []
    else
      if k < 122810 then
        if k = 122808 then [⟨2,0,0,0,0,1,3,3⟩] else []
      else
        if k = 122810 then [⟨2,0,0,0,0,2,1,4⟩] else []
  else
    if k < 123271 then
      if k < 123269 then
        if k = 122812 then [⟨2,0,0,0,1,0,2,4⟩] else []
      else
        if k = 123269 then [⟨0,0,0,0,2,5,2,0⟩] else []
    else
      if k < 123275 then
        if k = 123271 then [⟨0,0,0,0,3,3,3,0⟩] else []
      else
        if k = 123275 then [⟨0,0,0,1,2,2,4,0⟩,⟨0,0,0,0,4,2,2,1⟩] else []

def sevenPart190 (k : ℕ) : List Row :=
  if k < 123285 then
    if k < 123281 then
      if k < 123279 then
        if k = 123277 then [⟨0,0,0,2,0,3,4,0⟩,⟨0,0,0,1,2,3,2,1⟩,⟨0,0,0,0,4,3,0,2⟩] else []
      else
        if k = 123279 then [⟨0,0,0,2,0,4,2,1⟩,⟨0,0,0,1,2,4,0,2⟩] else []
    else
      if k < 123283 then
        if k = 123281 then [⟨0,0,0,2,1,2,3,1⟩,⟨0,0,0,2,0,5,0,2⟩,⟨0,0,0,1,3,2,1,2⟩] else []
      else
        if k = 123283 then [⟨0,0,1,0,2,2,3,1⟩,⟨0,0,0,2,2,0,4,1⟩,⟨0,0,0,2,1,3,1,2⟩,⟨0,0,0,1,4,0,2,2⟩] else []
  else
    if k < 123289 then
      if k < 123287 then
        if k = 123285 then [⟨0,0,1,0,2,3,1,2⟩] else []
      else
        if k = 123287 then [⟨0,0,1,0,3,1,2,2⟩] else []
    else
      if k < 123291 then
        if k = 123289 then [⟨0,0,0,3,1,0,3,2⟩,⟨0,0,1,0,3,2,0,3⟩,⟨0,0,0,3,0,3,0,3⟩,⟨0,0,0,2,3,0,1,3⟩] else []
      else
        if k = 123291 then [⟨0,0,2,0,0,2,4,1⟩,⟨0,0,1,1,2,0,3,2⟩] else []

def sevenPart191 (k : ℕ) : List Row :=
  if k < 123301 then
    if k < 123297 then
      if k < 123295 then
        if k = 123293 then [⟨0,0,1,2,0,1,3,2⟩] else []
      else
        if k = 123295 then [⟨0,1,0,1,0,3,2,2⟩,⟨0,1,0,0,3,0,3,2⟩,⟨0,0,2,0,1,1,3,2⟩,⟨0,1,0,0,2,3,0,3⟩,⟨0,0,2,0,0,4,0,3⟩,⟨0,0,1,2,0,2,1,3⟩,⟨0,0,0,4,0,0,2,3⟩,⟨0,0,0,3,2,0,0,4⟩] else []
    else
      if k < 123299 then
        if k = 123297 then [⟨0,0,2,0,1,2,1,3⟩,⟨0,0,1,2,1,0,2,3⟩] else []
      else
        if k = 123299 then [⟨0,0,2,1,0,0,4,2⟩] else []
  else
    if k < 123305 then
      if k < 123303 then
        if k = 123301 then [⟨1,0,0,0,1,3,2,2⟩,⟨0,1,1,0,0,2,3,2⟩,⟨0,1,0,2,0,0,4,2⟩,⟨0,1,0,1,2,0,2,3⟩,⟨0,0,2,1,0,1,2,3⟩,⟨0,0,2,0,2,1,0,4⟩] else []
      else
        if k = 123303 then [⟨1,0,0,0,2,1,3,2⟩,⟨0,1,0,2,0,1,2,3⟩,⟨0,0,2,1,0,2,0,4⟩] else []
    else
      if k < 123307 then
        if k = 123305 then [⟨1,0,0,1,0,2,3,2⟩,⟨1,0,0,0,2,2,1,3⟩,⟨0,1,0,2,0,2,0,4⟩] else []
      else
        if k = 123307 then [⟨1,0,0,0,3,0,2,3⟩,⟨0,0,3,0,0,0,3,3⟩] else []

def sevenPart192 (k : ℕ) : List Row :=
  if k < 123319 then
    if k < 123313 then
      if k < 123311 then
        if k = 123309 then [⟨0,2,0,0,0,1,4,2⟩] else []
      else
        if k = 123311 then [⟨0,0,2,2,0,0,0,5⟩] else []
    else
      if k < 123317 then
        if k = 123313 then [⟨1,0,1,0,0,2,2,3⟩,⟨1,0,0,2,0,0,3,3⟩,⟨0,2,0,0,1,0,3,3⟩,⟨0,2,0,0,0,3,0,4⟩] else []
      else
        if k = 123317 then [⟨0,1,2,0,0,0,2,4⟩] else []
  else
    if k < 123333 then
      if k < 123331 then
        if k = 123319 then [⟨0,2,0,1,0,0,2,4⟩,⟨0,2,0,0,2,0,0,5⟩] else []
      else
        if k = 123331 then [⟨2,0,0,0,0,0,4,3⟩] else []
    else
      if k < 123335 then
        if k = 123333 then [⟨2,0,0,0,0,1,2,4⟩] else []
      else
        if k = 123335 then [⟨2,0,0,0,0,2,0,5⟩] else []

def sevenPart193 (k : ℕ) : List Row :=
  if k < 123800 then
    if k < 123796 then
      if k < 123794 then
        if k = 123792 then [⟨0,0,0,0,2,4,3,0⟩] else []
      else
        if k = 123794 then [⟨0,0,0,0,3,2,4,0⟩] else []
    else
      if k < 123798 then
        if k = 123796 then [⟨0,0,0,0,3,3,2,1⟩] else []
      else
        if k = 123798 then [⟨0,0,0,0,3,4,0,2⟩] else []
  else
    if k < 123804 then
      if k < 123802 then
        if k = 123800 then [⟨0,0,0,2,0,2,5,0⟩,⟨0,0,0,1,2,2,3,1⟩,⟨0,0,0,0,4,2,1,2⟩] else []
      else
        if k = 123802 then [⟨0,0,0,2,0,3,3,1⟩,⟨0,0,0,1,2,3,1,2⟩,⟨0,0,0,0,5,0,2,2⟩] else []
    else
      if k < 123806 then
        if k = 123804 then [⟨0,0,0,2,0,4,1,2⟩,⟨0,0,0,1,3,1,2,2⟩] else []
      else
        if k = 123806 then [⟨0,0,0,1,3,2,0,3⟩] else []

def sevenPart194 (k : ℕ) : List Row :=
  if k < 123816 then
    if k < 123812 then
      if k < 123810 then
        if k = 123808 then [⟨0,0,0,2,1,3,0,3⟩] else []
      else
        if k = 123810 then [⟨0,0,1,1,0,3,2,2⟩,⟨0,0,1,0,3,0,3,2⟩,⟨0,0,0,3,0,1,3,2⟩,⟨0,0,1,0,2,3,0,3⟩,⟨0,0,0,2,2,1,1,3⟩] else []
    else
      if k < 123814 then
        if k = 123812 then [⟨0,0,0,3,0,2,1,3⟩] else []
      else
        if k = 123814 then [⟨0,1,0,0,1,3,2,2⟩,⟨0,0,0,3,1,0,2,3⟩,⟨0,0,0,2,3,0,0,4⟩] else []
  else
    if k < 123820 then
      if k < 123818 then
        if k = 123816 then [⟨0,1,0,0,2,1,3,2⟩,⟨0,0,1,2,0,0,4,2⟩,⟨0,0,1,1,2,0,2,3⟩] else []
      else
        if k = 123818 then [⟨0,1,0,1,0,2,3,2⟩,⟨0,0,2,0,1,0,4,2⟩,⟨0,1,0,0,2,2,1,3⟩,⟨0,0,2,0,0,3,1,3⟩,⟨0,0,1,2,0,1,2,3⟩] else []
    else
      if k < 123822 then
        if k = 123820 then [⟨0,1,0,0,3,0,2,3⟩,⟨0,0,2,0,1,1,2,3⟩,⟨0,0,1,2,0,2,0,4⟩] else []
      else
        if k = 123822 then [⟨1,0,0,0,0,4,2,2⟩,⟨0,0,2,0,1,2,0,4⟩] else []

def sevenPart195 (k : ℕ) : List Row :=
  if k < 123832 then
    if k < 123828 then
      if k < 123826 then
        if k = 123824 then [⟨1,0,0,0,1,2,3,2⟩,⟨0,0,2,1,0,0,3,3⟩,⟨0,0,2,0,2,0,1,4⟩] else []
      else
        if k = 123826 then [⟨1,0,0,0,2,0,4,2⟩,⟨0,1,1,0,0,2,2,3⟩,⟨0,1,0,2,0,0,3,3⟩] else []
    else
      if k < 123830 then
        if k = 123828 then [⟨1,0,0,0,2,1,2,3⟩] else []
      else
        if k = 123830 then [⟨1,0,0,1,0,2,2,3⟩,⟨1,0,0,0,2,2,0,4⟩] else []
  else
    if k < 123836 then
      if k < 123834 then
        if k = 123832 then [⟨0,2,0,0,0,0,5,2⟩,⟨0,0,3,0,0,0,2,4⟩] else []
      else
        if k = 123834 then [⟨0,2,0,0,0,1,3,3⟩] else []
    else
      if k < 123838 then
        if k = 123836 then [⟨0,2,0,0,0,2,1,4⟩] else []
      else
        if k = 123838 then [⟨1,0,0,2,0,0,2,4⟩,⟨0,2,0,0,1,0,2,4⟩] else []

def sevenPart196 (k : ℕ) : List Row :=
  if k < 124321 then
    if k < 124317 then
      if k < 124315 then
        if k = 123856 then [⟨2,0,0,0,0,0,3,4⟩] else []
      else
        if k = 124315 then [⟨0,0,0,0,2,3,4,0⟩] else []
    else
      if k < 124319 then
        if k = 124317 then [⟨0,0,0,0,2,4,2,1⟩] else []
      else
        if k = 124319 then [⟨0,0,0,0,3,2,3,1⟩,⟨0,0,0,0,2,5,0,2⟩] else []
  else
    if k < 124325 then
      if k < 124323 then
        if k = 124321 then [⟨0,0,0,0,3,3,1,2⟩] else []
      else
        if k = 124323 then [⟨0,0,0,0,4,1,2,2⟩] else []
    else
      if k < 124327 then
        if k = 124325 then [⟨0,0,0,2,0,2,4,1⟩,⟨0,0,0,0,4,2,0,3⟩] else []
      else
        if k = 124327 then [⟨0,0,0,1,3,0,3,2⟩,⟨0,0,0,1,2,3,0,3⟩] else []

def sevenPart197 (k : ℕ) : List Row :=
  if k < 124337 then
    if k < 124333 then
      if k < 124331 then
        if k = 124329 then [⟨0,0,1,0,1,3,2,2⟩,⟨0,0,0,2,1,1,3,2⟩,⟨0,0,0,2,0,4,0,3⟩] else []
      else
        if k = 124331 then [⟨0,0,1,0,2,1,3,2⟩,⟨0,0,0,2,1,2,1,3⟩] else []
    else
      if k < 124335 then
        if k = 124333 then [⟨0,0,1,1,0,2,3,2⟩,⟨0,0,0,3,0,0,4,2⟩,⟨0,0,1,0,2,2,1,3⟩] else []
      else
        if k = 124335 then [⟨0,1,0,0,0,4,2,2⟩,⟨0,0,1,0,3,0,2,3⟩,⟨0,0,0,3,0,1,2,3⟩,⟨0,0,0,2,2,1,0,4⟩] else []
  else
    if k < 124341 then
      if k < 124339 then
        if k = 124337 then [⟨0,1,0,0,1,2,3,2⟩,⟨0,0,0,3,0,2,0,4⟩] else []
      else
        if k = 124339 then [⟨0,1,0,0,2,0,4,2⟩,⟨0,0,2,0,0,1,4,2⟩] else []
    else
      if k < 124343 then
        if k = 124341 then [⟨0,1,0,0,2,1,2,3⟩,⟨0,0,1,2,0,0,3,3⟩] else []
      else
        if k = 124343 then [⟨0,1,0,1,0,2,2,3⟩,⟨0,0,2,0,1,0,3,3⟩,⟨0,1,0,0,2,2,0,4⟩,⟨0,0,2,0,0,3,0,4⟩] else []

def sevenPart198 (k : ℕ) : List Row :=
  if k < 124359 then
    if k < 124351 then
      if k < 124349 then
        if k = 124345 then [⟨1,0,0,0,0,3,3,2⟩] else []
      else
        if k = 124349 then [⟨1,0,0,0,1,2,2,3⟩,⟨0,0,2,1,0,0,2,4⟩,⟨0,0,2,0,2,0,0,5⟩] else []
    else
      if k < 124357 then
        if k = 124351 then [⟨1,0,0,0,2,0,3,3⟩,⟨0,1,0,2,0,0,2,4⟩] else []
      else
        if k = 124357 then [⟨0,2,0,0,0,0,4,3⟩] else []
  else
    if k < 124381 then
      if k < 124361 then
        if k = 124359 then [⟨0,2,0,0,0,1,2,4⟩] else []
      else
        if k = 124361 then [⟨0,2,0,0,0,2,0,5⟩] else []
    else
      if k < 124838 then
        if k = 124381 then [⟨2,0,0,0,0,0,2,5⟩] else []
      else
        if k = 124838 then [⟨0,0,0,0,2,2,5,0⟩] else []

def sevenPart199 (k : ℕ) : List Row :=
  if k < 124850 then
    if k < 124846 then
      if k < 124842 then
        if k = 124840 then [⟨0,0,0,0,2,3,3,1⟩] else []
      else
        if k = 124842 then [⟨0,0,0,0,2,4,1,2⟩] else []
    else
      if k < 124848 then
        if k = 124846 then [⟨0,0,0,1,1,3,2,2⟩,⟨0,0,0,0,4,0,3,2⟩,⟨0,0,0,0,3,3,0,3⟩] else []
      else
        if k = 124848 then [⟨0,0,0,1,2,1,3,2⟩] else []
  else
    if k < 124854 then
      if k < 124852 then
        if k = 124850 then [⟨0,0,1,0,0,4,2,2⟩,⟨0,0,0,1,2,2,1,3⟩] else []
      else
        if k = 124852 then [⟨0,0,1,0,1,2,3,2⟩,⟨0,0,0,2,1,0,4,2⟩,⟨0,0,0,2,0,3,1,3⟩,⟨0,0,0,1,3,0,2,3⟩] else []
    else
      if k < 124856 then
        if k = 124854 then [⟨0,0,1,0,2,0,4,2⟩,⟨0,0,0,2,1,1,2,3⟩] else []
      else
        if k = 124856 then [⟨0,0,1,0,2,1,2,3⟩,⟨0,0,0,2,1,2,0,4⟩] else []

def sevenPart200 (k : ℕ) : List Row :=
  if k < 124868 then
    if k < 124864 then
      if k < 124862 then
        if k = 124858 then [⟨0,1,0,0,0,3,3,2⟩,⟨0,0,1,1,0,2,2,3⟩,⟨0,0,0,3,0,0,3,3⟩,⟨0,0,1,0,2,2,0,4⟩,⟨0,0,0,2,2,0,1,4⟩] else []
      else
        if k = 124862 then [⟨0,0,2,0,0,0,5,2⟩,⟨0,1,0,0,1,2,2,3⟩] else []
    else
      if k < 124866 then
        if k = 124864 then [⟨0,1,0,0,2,0,3,3⟩,⟨0,0,2,0,0,1,3,3⟩] else []
      else
        if k = 124866 then [⟨0,0,2,0,0,2,1,4⟩,⟨0,0,1,2,0,0,2,4⟩] else []
  else
    if k < 124876 then
      if k < 124870 then
        if k = 124868 then [⟨1,0,0,0,0,2,4,2⟩,⟨0,0,2,0,1,0,2,4⟩] else []
      else
        if k = 124870 then [⟨1,0,0,0,0,3,2,3⟩] else []
    else
      if k < 124882 then
        if k = 124876 then [⟨1,0,0,0,2,0,2,4⟩] else []
      else
        if k = 124882 then [⟨0,2,0,0,0,0,3,4⟩] else []

def sevenPart201 (k : ℕ) : List Row :=
  if k < 125373 then
    if k < 125369 then
      if k < 125367 then
        if k = 125363 then [⟨0,0,0,0,2,2,4,1⟩] else []
      else
        if k = 125367 then [⟨0,0,0,1,0,4,2,2⟩,⟨0,0,0,0,3,1,3,2⟩,⟨0,0,0,0,2,4,0,3⟩] else []
    else
      if k < 125371 then
        if k = 125369 then [⟨0,0,0,1,1,2,3,2⟩,⟨0,0,0,0,3,2,1,3⟩] else []
      else
        if k = 125371 then [⟨0,0,0,1,2,0,4,2⟩,⟨0,0,0,0,4,0,2,3⟩] else []
  else
    if k < 125377 then
      if k < 125375 then
        if k = 125373 then [⟨0,0,1,0,0,3,3,2⟩,⟨0,0,0,2,0,1,4,2⟩,⟨0,0,0,1,2,1,2,3⟩] else []
      else
        if k = 125375 then [⟨0,0,0,1,2,2,0,4⟩] else []
    else
      if k < 125379 then
        if k = 125377 then [⟨0,0,1,0,1,2,2,3⟩,⟨0,0,0,2,1,0,3,3⟩,⟨0,0,0,2,0,3,0,4⟩] else []
      else
        if k = 125379 then [⟨0,0,1,0,2,0,3,3⟩] else []

def sevenPart202 (k : ℕ) : List Row :=
  if k < 125391 then
    if k < 125387 then
      if k < 125383 then
        if k = 125381 then [⟨0,1,0,0,0,2,4,2⟩] else []
      else
        if k = 125383 then [⟨0,1,0,0,0,3,2,3⟩,⟨0,0,0,3,0,0,2,4⟩,⟨0,0,0,2,2,0,0,5⟩] else []
    else
      if k < 125389 then
        if k = 125387 then [⟨0,0,2,0,0,0,4,3⟩] else []
      else
        if k = 125389 then [⟨0,1,0,0,2,0,2,4⟩,⟨0,0,2,0,0,1,2,4⟩] else []
  else
    if k < 125407 then
      if k < 125393 then
        if k = 125391 then [⟨0,0,2,0,0,2,0,5⟩] else []
      else
        if k = 125393 then [⟨1,0,0,0,0,2,3,3⟩] else []
    else
      if k < 125886 then
        if k = 125407 then [⟨0,2,0,0,0,0,2,5⟩] else []
      else
        if k = 125886 then [⟨0,0,0,0,1,4,2,2⟩] else []

def sevenPart203 (k : ℕ) : List Row :=
  if k < 125898 then
    if k < 125894 then
      if k < 125892 then
        if k = 125890 then [⟨0,0,0,1,0,3,3,2⟩,⟨0,0,0,0,3,0,4,2⟩,⟨0,0,0,0,2,3,1,3⟩] else []
      else
        if k = 125892 then [⟨0,0,0,0,3,1,2,3⟩] else []
    else
      if k < 125896 then
        if k = 125894 then [⟨0,0,0,1,1,2,2,3⟩,⟨0,0,0,0,3,2,0,4⟩] else []
      else
        if k = 125896 then [⟨0,0,1,0,0,2,4,2⟩,⟨0,0,0,2,0,0,5,2⟩,⟨0,0,0,1,2,0,3,3⟩] else []
  else
    if k < 125902 then
      if k < 125900 then
        if k = 125898 then [⟨0,0,1,0,0,3,2,3⟩,⟨0,0,0,2,0,1,3,3⟩] else []
      else
        if k = 125900 then [⟨0,0,0,2,0,2,1,4⟩] else []
    else
      if k < 125904 then
        if k = 125902 then [⟨0,0,0,2,1,0,2,4⟩] else []
      else
        if k = 125904 then [⟨0,0,1,0,2,0,2,4⟩] else []

def sevenPart204 (k : ℕ) : List Row :=
  if k < 126409 then
    if k < 125918 then
      if k < 125912 then
        if k = 125906 then [⟨0,1,0,0,0,2,3,3⟩] else []
      else
        if k = 125912 then [⟨0,0,2,0,0,0,3,4⟩] else []
    else
      if k < 126407 then
        if k = 125918 then [⟨1,0,0,0,0,2,2,4⟩] else []
      else
        if k = 126407 then [⟨0,0,0,0,0,5,2,2⟩] else []
  else
    if k < 126413 then
      if k < 126411 then
        if k = 126409 then [⟨0,0,0,0,1,3,3,2⟩] else []
      else
        if k = 126411 then [⟨0,0,0,0,2,1,4,2⟩] else []
    else
      if k < 126415 then
        if k = 126413 then [⟨0,0,0,1,0,2,4,2⟩] else []
      else
        if k = 126415 then [⟨0,0,0,1,0,3,2,3⟩,⟨0,0,0,0,3,0,3,3⟩,⟨0,0,0,0,2,3,0,4⟩] else []

def sevenPart205 (k : ℕ) : List Row :=
  if k < 126437 then
    if k < 126425 then
      if k < 126423 then
        if k = 126421 then [⟨0,0,1,0,0,2,3,3⟩,⟨0,0,0,2,0,0,4,3⟩,⟨0,0,0,1,2,0,2,4⟩] else []
      else
        if k = 126423 then [⟨0,0,0,2,0,1,2,4⟩] else []
    else
      if k < 126431 then
        if k = 126425 then [⟨0,0,0,2,0,2,0,5⟩] else []
      else
        if k = 126431 then [⟨0,1,0,0,0,2,2,4⟩] else []
  else
    if k < 126932 then
      if k < 126930 then
        if k = 126437 then [⟨0,0,2,0,0,0,2,5⟩] else []
      else
        if k = 126930 then [⟨0,0,0,0,0,4,3,2⟩] else []
    else
      if k < 126934 then
        if k = 126932 then [⟨0,0,0,0,1,2,4,2⟩] else []
      else
        if k = 126934 then [⟨0,0,0,0,2,0,5,2⟩,⟨0,0,0,0,1,3,2,3⟩] else []

def sevenPart206 (k : ℕ) : List Row :=
  if k < 127453 then
    if k < 126940 then
      if k < 126938 then
        if k = 126936 then [⟨0,0,0,0,2,1,3,3⟩] else []
      else
        if k = 126938 then [⟨0,0,0,1,0,2,3,3⟩,⟨0,0,0,0,2,2,1,4⟩] else []
    else
      if k < 126946 then
        if k = 126940 then [⟨0,0,0,0,3,0,2,4⟩] else []
      else
        if k = 126946 then [⟨0,0,1,0,0,2,2,4⟩,⟨0,0,0,2,0,0,3,4⟩] else []
  else
    if k < 127457 then
      if k < 127455 then
        if k = 127453 then [⟨0,0,0,0,0,3,4,2⟩] else []
      else
        if k = 127455 then [⟨0,0,0,0,0,4,2,3⟩] else []
    else
      if k < 127459 then
        if k = 127457 then [⟨0,0,0,0,1,2,3,3⟩] else []
      else
        if k = 127459 then [⟨0,0,0,0,2,0,4,3⟩] else []

def sevenPart207 (k : ℕ) : List Row :=
  if k < 127978 then
    if k < 127471 then
      if k < 127463 then
        if k = 127461 then [⟨0,0,0,0,2,1,2,4⟩] else []
      else
        if k = 127463 then [⟨0,0,0,1,0,2,2,4⟩,⟨0,0,0,0,2,2,0,5⟩] else []
    else
      if k < 127976 then
        if k = 127471 then [⟨0,0,0,2,0,0,2,5⟩] else []
      else
        if k = 127976 then [⟨0,0,0,0,0,2,5,2⟩] else []
  else
    if k < 127984 then
      if k < 127982 then
        if k = 127978 then [⟨0,0,0,0,0,3,3,3⟩] else []
      else
        if k = 127982 then [⟨0,0,0,0,1,2,2,4⟩] else []
    else
      if k < 128501 then
        if k = 127984 then [⟨0,0,0,0,2,0,3,4⟩] else []
      else
        if k = 128501 then [⟨0,0,0,0,0,2,4,3⟩] else []

def sevenPart208 (k : ℕ) : List Row :=
  if k < 129026 then
    if k < 128509 then
      if k = 128503 then [⟨0,0,0,0,0,3,2,4⟩] else []
    else
      if k = 128509 then [⟨0,0,0,0,2,0,2,5⟩] else []
  else
    if k < 129551 then
      if k = 129026 then [⟨0,0,0,0,0,2,3,4⟩] else []
    else
      if k = 129551 then [⟨0,0,0,0,0,2,2,5⟩] else []

def seven (k : ℕ) : List Row :=
  if k < 113454 then
    if k < 104116 then
      if k < 16522 then
        if k < 13428 then
          if k < 11352 then
            if k < 9811 then
              if k < 8244 then
                sevenPart0 k
              else
                if k < 9286 then
                  sevenPart1 k
                else
                  sevenPart2 k
            else
              if k < 10326 then
                sevenPart3 k
              else
                if k < 10843 then
                  sevenPart4 k
                else
                  sevenPart5 k
          else
            if k < 12388 then
              if k < 11855 then
                sevenPart6 k
              else
                if k < 11883 then
                  sevenPart7 k
                else
                  sevenPart8 k
            else
              if k < 12909 then
                if k < 12412 then
                  sevenPart9 k
                else
                  sevenPart10 k
              else
                if k < 12933 then
                  sevenPart11 k
                else
                  sevenPart12 k
        else
          if k < 14975 then
            if k < 13975 then
              if k < 13450 then
                sevenPart13 k
              else
                if k < 13947 then
                  sevenPart14 k
                else
                  sevenPart15 k
            else
              if k < 14462 then
                sevenPart16 k
              else
                if k < 14490 then
                  sevenPart17 k
                else
                  sevenPart18 k
          else
            if k < 15510 then
              if k < 14997 then
                sevenPart19 k
              else
                if k < 15488 then
                  sevenPart20 k
                else
                  sevenPart21 k
            else
              if k < 16019 then
                if k < 15538 then
                  sevenPart22 k
                else
                  sevenPart23 k
              else
                if k < 16037 then
                  sevenPart24 k
                else
                  sevenPart25 k
      else
        if k < 19159 then
          if k < 17582 then
            if k < 17055 then
              if k < 16546 then
                sevenPart26 k
              else
                if k < 16566 then
                  sevenPart27 k
                else
                  sevenPart28 k
            else
              if k < 17075 then
                sevenPart29 k
              else
                if k < 17560 then
                  sevenPart30 k
                else
                  sevenPart31 k
          else
            if k < 18125 then
              if k < 17616 then
                sevenPart32 k
              else
                if k < 18097 then
                  sevenPart33 k
                else
                  sevenPart34 k
            else
              if k < 18652 then
                if k < 18620 then
                  sevenPart35 k
                else
                  sevenPart36 k
              else
                if k < 19137 then
                  sevenPart37 k
                else
                  sevenPart38 k
        else
          if k < 21205 then
            if k < 20179 then
              if k < 19654 then
                sevenPart39 k
              else
                if k < 19678 then
                  sevenPart40 k
                else
                  sevenPart41 k
            else
              if k < 20668 then
                sevenPart42 k
              else
                if k < 20700 then
                  sevenPart43 k
                else
                  sevenPart44 k
          else
            if k < 22263 then
              if k < 21243 then
                sevenPart45 k
              else
                if k < 21760 then
                  sevenPart46 k
                else
                  sevenPart47 k
            else
              if k < 23808 then
                if k < 22780 then
                  sevenPart48 k
                else
                  sevenPart49 k
              else
                if k < 25365 then
                  sevenPart50 k
                else
                  sevenPart51 k
    else
      if k < 110807 then
        if k < 108759 then
          if k < 107214 then
            if k < 106180 then
              if k < 105142 then
                sevenPart52 k
              else
                if k < 105659 then
                  sevenPart53 k
                else
                  sevenPart54 k
            else
              if k < 106691 then
                sevenPart55 k
              else
                if k < 106715 then
                  sevenPart56 k
                else
                  sevenPart57 k
          else
            if k < 107755 then
              if k < 107711 then
                sevenPart58 k
              else
                if k < 107729 then
                  sevenPart59 k
                else
                  sevenPart60 k
            else
              if k < 108256 then
                if k < 108240 then
                  sevenPart61 k
                else
                  sevenPart62 k
              else
                if k < 108743 then
                  sevenPart63 k
                else
                  sevenPart64 k
        else
          if k < 109783 then
            if k < 109274 then
              if k < 108775 then
                sevenPart65 k
              else
                if k < 109256 then
                  sevenPart66 k
                else
                  sevenPart67 k
            else
              if k < 109290 then
                sevenPart68 k
              else
                if k < 109318 then
                  sevenPart69 k
                else
                  sevenPart70 k
          else
            if k < 109835 then
              if k < 109799 then
                sevenPart71 k
              else
                if k < 109815 then
                  sevenPart72 k
                else
                  sevenPart73 k
            else
              if k < 110318 then
                if k < 110302 then
                  sevenPart74 k
                else
                  sevenPart75 k
              else
                if k < 110334 then
                  sevenPart76 k
                else
                  sevenPart77 k
      else
        if k < 112364 then
          if k < 111358 then
            if k < 110855 then
              if k < 110823 then
                sevenPart78 k
              else
                if k < 110839 then
                  sevenPart79 k
                else
                  sevenPart80 k
            else
              if k < 110877 then
                sevenPart81 k
              else
                if k < 111342 then
                  sevenPart82 k
                else
                  sevenPart83 k
          else
            if k < 111855 then
              if k < 111374 then
                sevenPart84 k
              else
                if k < 111390 then
                  sevenPart85 k
                else
                  sevenPart86 k
            else
              if k < 111887 then
                if k < 111871 then
                  sevenPart87 k
                else
                  sevenPart88 k
              else
                if k < 111903 then
                  sevenPart89 k
                else
                  sevenPart90 k
        else
          if k < 112905 then
            if k < 112416 then
              if k < 112380 then
                sevenPart91 k
              else
                if k < 112396 then
                  sevenPart92 k
                else
                  sevenPart93 k
            else
              if k < 112438 then
                sevenPart94 k
              else
                if k < 112889 then
                  sevenPart95 k
                else
                  sevenPart96 k
          else
            if k < 112955 then
              if k < 112921 then
                sevenPart97 k
              else
                if k < 112937 then
                  sevenPart98 k
                else
                  sevenPart99 k
            else
              if k < 113422 then
                if k < 113406 then
                  sevenPart100 k
                else
                  sevenPart101 k
              else
                if k < 113438 then
                  sevenPart102 k
                else
                  sevenPart103 k
  else
    if k < 119117 then
      if k < 116506 then
        if k < 114981 then
          if k < 114428 then
            if k < 113943 then
              if k < 113909 then
                sevenPart104 k
              else
                if k < 113927 then
                  sevenPart105 k
                else
                  sevenPart106 k
            else
              if k < 113959 then
                sevenPart107 k
              else
                if k < 113975 then
                  sevenPart108 k
                else
                  sevenPart109 k
          else
            if k < 114476 then
              if k < 114444 then
                sevenPart110 k
              else
                if k < 114460 then
                  sevenPart111 k
                else
                  sevenPart112 k
            else
              if k < 114949 then
                if k < 114492 then
                  sevenPart113 k
                else
                  sevenPart114 k
              else
                if k < 114965 then
                  sevenPart115 k
                else
                  sevenPart116 k
        else
          if k < 115514 then
            if k < 115466 then
              if k < 114997 then
                sevenPart117 k
              else
                if k < 115013 then
                  sevenPart118 k
                else
                  sevenPart119 k
            else
              if k < 115482 then
                sevenPart120 k
              else
                if k < 115498 then
                  sevenPart121 k
                else
                  sevenPart122 k
          else
            if k < 116005 then
              if k < 115530 then
                sevenPart123 k
              else
                if k < 115987 then
                  sevenPart124 k
                else
                  sevenPart125 k
            else
              if k < 116037 then
                if k < 116021 then
                  sevenPart126 k
                else
                  sevenPart127 k
              else
                if k < 116055 then
                  sevenPart128 k
                else
                  sevenPart129 k
      else
        if k < 117590 then
          if k < 117039 then
            if k < 116556 then
              if k < 116524 then
                sevenPart130 k
              else
                if k < 116540 then
                  sevenPart131 k
                else
                  sevenPart132 k
            else
              if k < 116574 then
                sevenPart133 k
              else
                if k < 117023 then
                  sevenPart134 k
                else
                  sevenPart135 k
          else
            if k < 117087 then
              if k < 117055 then
                sevenPart136 k
              else
                if k < 117071 then
                  sevenPart137 k
                else
                  sevenPart138 k
            else
              if k < 117558 then
                if k < 117542 then
                  sevenPart139 k
                else
                  sevenPart140 k
              else
                if k < 117574 then
                  sevenPart141 k
                else
                  sevenPart142 k
        else
          if k < 118123 then
            if k < 118075 then
              if k < 117606 then
                sevenPart143 k
              else
                if k < 117628 then
                  sevenPart144 k
                else
                  sevenPart145 k
            else
              if k < 118091 then
                sevenPart146 k
              else
                if k < 118107 then
                  sevenPart147 k
                else
                  sevenPart148 k
          else
            if k < 118614 then
              if k < 118580 then
                sevenPart149 k
              else
                if k < 118598 then
                  sevenPart150 k
                else
                  sevenPart151 k
            else
              if k < 118646 then
                if k < 118630 then
                  sevenPart152 k
                else
                  sevenPart153 k
              else
                if k < 119101 then
                  sevenPart154 k
                else
                  sevenPart155 k
    else
      if k < 122227 then
        if k < 120215 then
          if k < 119656 then
            if k < 119167 then
              if k < 119133 then
                sevenPart156 k
              else
                if k < 119149 then
                  sevenPart157 k
                else
                  sevenPart158 k
            else
              if k < 119624 then
                sevenPart159 k
              else
                if k < 119640 then
                  sevenPart160 k
                else
                  sevenPart161 k
          else
            if k < 120145 then
              if k < 119672 then
                sevenPart162 k
              else
                if k < 119688 then
                  sevenPart163 k
                else
                  sevenPart164 k
            else
              if k < 120177 then
                if k < 120161 then
                  sevenPart165 k
                else
                  sevenPart166 k
              else
                if k < 120193 then
                  sevenPart167 k
                else
                  sevenPart168 k
        else
          if k < 121211 then
            if k < 120710 then
              if k < 120678 then
                sevenPart169 k
              else
                if k < 120694 then
                  sevenPart170 k
                else
                  sevenPart171 k
            else
              if k < 120726 then
                sevenPart172 k
              else
                if k < 121195 then
                  sevenPart173 k
                else
                  sevenPart174 k
          else
            if k < 121708 then
              if k < 121227 then
                sevenPart175 k
              else
                if k < 121243 then
                  sevenPart176 k
                else
                  sevenPart177 k
            else
              if k < 121740 then
                if k < 121724 then
                  sevenPart178 k
                else
                  sevenPart179 k
              else
                if k < 121756 then
                  sevenPart180 k
                else
                  sevenPart181 k
      else
        if k < 123824 then
          if k < 122784 then
            if k < 122277 then
              if k < 122243 then
                sevenPart182 k
              else
                if k < 122259 then
                  sevenPart183 k
                else
                  sevenPart184 k
            else
              if k < 122752 then
                sevenPart185 k
              else
                if k < 122768 then
                  sevenPart186 k
                else
                  sevenPart187 k
          else
            if k < 123293 then
              if k < 122804 then
                sevenPart188 k
              else
                if k < 123277 then
                  sevenPart189 k
                else
                  sevenPart190 k
            else
              if k < 123792 then
                if k < 123309 then
                  sevenPart191 k
                else
                  sevenPart192 k
              else
                if k < 123808 then
                  sevenPart193 k
                else
                  sevenPart194 k
        else
          if k < 125381 then
            if k < 124345 then
              if k < 123856 then
                sevenPart195 k
              else
                if k < 124329 then
                  sevenPart196 k
                else
                  sevenPart197 k
            else
              if k < 124858 then
                if k < 124840 then
                  sevenPart198 k
                else
                  sevenPart199 k
              else
                if k < 125363 then
                  sevenPart200 k
                else
                  sevenPart201 k
          else
            if k < 126421 then
              if k < 125890 then
                sevenPart202 k
              else
                if k < 125906 then
                  sevenPart203 k
                else
                  sevenPart204 k
            else
              if k < 127461 then
                if k < 126936 then
                  sevenPart205 k
                else
                  sevenPart206 k
              else
                if k < 128503 then
                  sevenPart207 k
                else
                  sevenPart208 k

private theorem coverage :
    (rowList 7).all (fun r => (seven (100000 * loss r + rowKey r)).contains r) = true := by
  decide +kernel

theorem mem_seven {r : Row} (h : Valid 7 r) :
    r ∈ seven (100000 * loss r + rowKey r) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_list (by decide) h))

end Erdos699.Peaks.Eight.Quint.Nonic
