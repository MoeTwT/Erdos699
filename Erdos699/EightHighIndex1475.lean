module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 14, row 7 with 5 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1475Part0 (k : ℕ) : List Row :=
  if k < 29785 then
    if k < 28758 then
      if k < 27729 then
        if k = 26698 then [⟨3,3,3,3,2,0,0,0⟩] else []
      else
        if k = 27729 then [⟨3,3,3,2,3,0,0,0⟩] else []
    else
      if k < 28764 then
        if k = 28758 then [⟨3,3,2,3,3,0,0,0⟩] else []
      else
        if k = 28764 then [⟨3,3,3,3,0,2,0,0⟩] else []
  else
    if k < 30828 then
      if k < 30810 then
        if k = 29785 then [⟨3,2,3,3,3,0,0,0⟩] else []
      else
        if k = 30810 then [⟨2,3,3,3,3,0,0,0⟩] else []
    else
      if k < 30834 then
        if k = 30828 then [⟨3,3,3,2,0,3,0,0⟩] else []
      else
        if k = 30834 then [⟨3,3,3,3,0,0,2,0⟩] else []

def index1475Part1 (k : ℕ) : List Row :=
  if k < 33909 then
    if k < 32890 then
      if k < 32884 then
        if k = 31857 then [⟨3,3,2,3,0,3,0,0⟩,⟨3,3,3,0,3,2,0,0⟩] else []
      else
        if k = 32884 then [⟨3,2,3,3,0,3,0,0⟩] else []
    else
      if k < 32908 then
        if k = 32890 then [⟨3,3,3,0,2,3,0,0⟩] else []
      else
        if k = 32908 then [⟨3,3,3,3,0,0,0,2⟩] else []
  else
    if k < 33933 then
      if k < 33927 then
        if k = 33909 then [⟨2,3,3,3,0,3,0,0⟩] else []
      else
        if k = 33927 then [⟨3,3,3,0,3,0,2,0⟩] else []
    else
      if k < 34944 then
        if k = 33933 then [⟨3,3,3,2,0,0,3,0⟩] else []
      else
        if k = 34944 then [⟨3,3,0,3,3,2,0,0⟩] else []

def index1475Part2 (k : ℕ) : List Row :=
  if k < 35995 then
    if k < 35977 then
      if k < 34962 then
        if k = 34950 then [⟨3,3,2,0,3,3,0,0⟩] else []
      else
        if k = 34962 then [⟨3,3,2,3,0,0,3,0⟩] else []
    else
      if k < 35989 then
        if k = 35977 then [⟨3,2,3,0,3,3,0,0⟩,⟨3,3,0,3,2,3,0,0⟩] else []
      else
        if k = 35989 then [⟨3,2,3,3,0,0,3,0⟩] else []
  else
    if k < 37002 then
      if k < 36001 then
        if k = 35995 then [⟨3,3,3,0,2,0,3,0⟩] else []
      else
        if k = 36001 then [⟨3,3,3,0,3,0,0,2⟩] else []
    else
      if k < 37008 then
        if k = 37002 then [⟨2,3,3,0,3,3,0,0⟩] else []
      else
        if k = 37008 then [⟨3,3,0,2,3,3,0,0⟩] else []

def index1475Part3 (k : ℕ) : List Row :=
  if k < 38055 then
    if k < 37044 then
      if k < 37026 then
        if k = 37014 then [⟨2,3,3,3,0,0,3,0⟩,⟨3,3,0,3,3,0,2,0⟩] else []
      else
        if k = 37026 then [⟨3,3,3,0,0,3,2,0⟩] else []
    else
      if k < 38025 then
        if k = 37044 then [⟨3,3,3,2,0,0,0,3⟩] else []
      else
        if k = 38025 then [⟨3,0,3,3,3,2,0,0⟩] else []
  else
    if k < 38073 then
      if k < 38061 then
        if k = 38055 then [⟨3,3,2,0,3,0,3,0⟩] else []
      else
        if k = 38061 then [⟨3,3,3,0,0,2,3,0⟩] else []
    else
      if k < 39058 then
        if k = 38073 then [⟨3,3,2,3,0,0,0,3⟩] else []
      else
        if k = 39058 then [⟨3,0,3,3,2,3,0,0⟩] else []

def index1475Part4 (k : ℕ) : List Row :=
  if k < 39106 then
    if k < 39088 then
      if k < 39082 then
        if k = 39064 then [⟨3,2,0,3,3,3,0,0⟩] else []
      else
        if k = 39082 then [⟨3,2,3,0,3,0,3,0⟩,⟨3,3,0,3,2,0,3,0⟩] else []
    else
      if k < 39100 then
        if k = 39088 then [⟨3,3,0,3,3,0,0,2⟩] else []
      else
        if k = 39100 then [⟨3,2,3,3,0,0,0,3⟩,⟨3,3,3,0,0,3,0,2⟩] else []
  else
    if k < 40095 then
      if k < 40089 then
        if k = 39106 then [⟨3,3,3,0,2,0,0,3⟩] else []
      else
        if k = 40089 then [⟨2,3,0,3,3,3,0,0⟩,⟨3,0,3,2,3,3,0,0⟩] else []
    else
      if k < 40107 then
        if k = 40095 then [⟨3,0,3,3,3,0,2,0⟩] else []
      else
        if k = 40107 then [⟨2,3,3,0,3,0,3,0⟩] else []

def index1475Part5 (k : ℕ) : List Row :=
  if k < 41148 then
    if k < 41100 then
      if k < 40125 then
        if k = 40113 then [⟨3,3,0,2,3,0,3,0⟩,⟨3,3,0,3,0,3,2,0⟩] else []
      else
        if k = 40125 then [⟨2,3,3,3,0,0,0,3⟩] else []
    else
      if k < 41118 then
        if k = 41100 then [⟨0,3,3,3,3,2,0,0⟩] else []
      else
        if k = 41118 then [⟨3,0,2,3,3,3,0,0⟩] else []
  else
    if k < 41166 then
      if k < 41154 then
        if k = 41148 then [⟨3,3,0,3,0,2,3,0⟩] else []
      else
        if k = 41154 then [⟨3,3,2,0,0,3,3,0⟩] else []
    else
      if k < 41172 then
        if k = 41166 then [⟨3,3,2,0,3,0,0,3⟩] else []
      else
        if k = 41172 then [⟨3,3,3,0,0,2,0,3⟩] else []

def index1475Part6 (k : ℕ) : List Row :=
  if k < 42187 then
    if k < 42169 then
      if k < 42163 then
        if k = 42133 then [⟨0,3,3,3,2,3,0,0⟩] else []
      else
        if k = 42163 then [⟨3,0,3,3,2,0,3,0⟩] else []
    else
      if k < 42181 then
        if k = 42169 then [⟨3,0,3,3,3,0,0,2⟩,⟨3,2,0,3,3,0,3,0⟩] else []
      else
        if k = 42181 then [⟨3,2,3,0,0,3,3,0⟩] else []
  else
    if k < 42205 then
      if k < 42193 then
        if k = 42187 then [⟨3,3,0,3,0,3,0,2⟩] else []
      else
        if k = 42193 then [⟨3,2,3,0,3,0,0,3⟩,⟨3,3,0,3,2,0,0,3⟩] else []
    else
      if k < 43164 then
        if k = 42205 then [⟨3,3,3,0,0,0,3,2⟩] else []
      else
        if k = 43164 then [⟨0,3,3,2,3,3,0,0⟩] else []

def index1475Part7 (k : ℕ) : List Row :=
  if k < 43218 then
    if k < 43206 then
      if k < 43194 then
        if k = 43170 then [⟨0,3,3,3,3,0,2,0⟩,⟨2,0,3,3,3,3,0,0⟩] else []
      else
        if k = 43194 then [⟨2,3,0,3,3,0,3,0⟩,⟨3,0,3,2,3,0,3,0⟩,⟨3,0,3,3,0,3,2,0⟩] else []
    else
      if k < 43212 then
        if k = 43206 then [⟨2,3,3,0,0,3,3,0⟩,⟨3,3,0,0,3,3,2,0⟩] else []
      else
        if k = 43212 then [⟨3,3,0,2,0,3,3,0⟩] else []
  else
    if k < 43242 then
      if k < 43224 then
        if k = 43218 then [⟨2,3,3,0,3,0,0,3⟩] else []
      else
        if k = 43224 then [⟨3,3,0,2,3,0,0,3⟩] else []
    else
      if k < 44193 then
        if k = 43242 then [⟨3,3,3,0,0,0,2,3⟩] else []
      else
        if k = 44193 then [⟨0,3,2,3,3,3,0,0⟩] else []

def index1475Part8 (k : ℕ) : List Row :=
  if k < 44265 then
    if k < 44241 then
      if k < 44229 then
        if k = 44223 then [⟨3,0,2,3,3,0,3,0⟩] else []
      else
        if k = 44229 then [⟨3,0,3,3,0,2,3,0⟩] else []
    else
      if k < 44259 then
        if k = 44241 then [⟨3,3,0,0,3,2,3,0⟩] else []
      else
        if k = 44259 then [⟨3,3,0,3,0,2,0,3⟩] else []
  else
    if k < 45238 then
      if k < 45220 then
        if k = 44265 then [⟨3,3,2,0,0,3,0,3⟩] else []
      else
        if k = 45220 then [⟨0,2,3,3,3,3,0,0⟩] else []
    else
      if k < 45244 then
        if k = 45238 then [⟨0,3,3,3,2,0,3,0⟩] else []
      else
        if k = 45244 then [⟨0,3,3,3,3,0,0,2⟩] else []

def index1475Part9 (k : ℕ) : List Row :=
  if k < 46269 then
    if k < 45280 then
      if k < 45274 then
        if k = 45268 then [⟨3,0,3,3,0,3,0,2⟩,⟨3,2,0,3,0,3,3,0⟩] else []
      else
        if k = 45274 then [⟨3,0,3,3,2,0,0,3⟩,⟨3,3,0,0,2,3,3,0⟩] else []
    else
      if k < 45292 then
        if k = 45280 then [⟨3,2,0,3,3,0,0,3⟩,⟨3,3,0,0,3,3,0,2⟩] else []
      else
        if k = 45292 then [⟨3,2,3,0,0,3,0,3⟩,⟨3,3,0,3,0,0,3,2⟩] else []
  else
    if k < 46287 then
      if k < 46275 then
        if k = 46269 then [⟨0,3,3,2,3,0,3,0⟩,⟨0,3,3,3,0,3,2,0⟩] else []
      else
        if k = 46275 then [⟨2,0,3,3,3,0,3,0⟩] else []
    else
      if k < 46293 then
        if k = 46287 then [⟨3,0,3,0,3,3,2,0⟩] else []
      else
        if k = 46293 then [⟨2,3,0,3,0,3,3,0⟩,⟨3,0,3,2,0,3,3,0⟩] else []

def index1475Part10 (k : ℕ) : List Row :=
  if k < 47298 then
    if k < 46323 then
      if k < 46317 then
        if k = 46305 then [⟨2,3,0,3,3,0,0,3⟩,⟨3,0,3,2,3,0,0,3⟩] else []
      else
        if k = 46317 then [⟨2,3,3,0,0,3,0,3⟩] else []
    else
      if k < 46329 then
        if k = 46323 then [⟨3,3,0,2,0,3,0,3⟩] else []
      else
        if k = 46329 then [⟨3,3,0,3,0,0,2,3⟩] else []
  else
    if k < 47322 then
      if k < 47304 then
        if k = 47298 then [⟨0,3,2,3,3,0,3,0⟩] else []
      else
        if k = 47304 then [⟨0,3,3,3,0,2,3,0⟩] else []
    else
      if k < 47334 then
        if k = 47322 then [⟨3,0,2,3,0,3,3,0⟩,⟨3,0,3,0,3,2,3,0⟩] else []
      else
        if k = 47334 then [⟨3,0,2,3,3,0,0,3⟩] else []

def index1475Part11 (k : ℕ) : List Row :=
  if k < 48343 then
    if k < 47370 then
      if k < 47352 then
        if k = 47340 then [⟨3,0,3,3,0,2,0,3⟩] else []
      else
        if k = 47352 then [⟨3,3,0,0,3,2,0,3⟩] else []
    else
      if k < 48325 then
        if k = 47370 then [⟨3,3,2,0,0,0,3,3⟩] else []
      else
        if k = 48325 then [⟨0,2,3,3,3,0,3,0⟩] else []
  else
    if k < 48355 then
      if k < 48349 then
        if k = 48343 then [⟨0,3,3,3,0,3,0,2⟩] else []
      else
        if k = 48349 then [⟨0,3,3,3,2,0,0,3⟩] else []
    else
      if k < 48361 then
        if k = 48355 then [⟨3,0,3,0,2,3,3,0⟩] else []
      else
        if k = 48361 then [⟨3,0,3,0,3,3,0,2⟩,⟨3,2,0,0,3,3,3,0⟩] else []

def index1475Part12 (k : ℕ) : List Row :=
  if k < 49362 then
    if k < 48385 then
      if k < 48379 then
        if k = 48373 then [⟨3,0,3,3,0,0,3,2⟩] else []
      else
        if k = 48379 then [⟨3,2,0,3,0,3,0,3⟩] else []
    else
      if k < 48397 then
        if k = 48385 then [⟨3,3,0,0,2,3,0,3⟩,⟨3,3,0,0,3,0,3,2⟩] else []
      else
        if k = 48397 then [⟨3,2,3,0,0,0,3,3⟩] else []
  else
    if k < 49374 then
      if k < 49368 then
        if k = 49362 then [⟨0,3,3,0,3,3,2,0⟩] else []
      else
        if k = 49368 then [⟨0,3,3,2,0,3,3,0⟩] else []
    else
      if k < 49380 then
        if k = 49374 then [⟨2,0,3,3,0,3,3,0⟩,⟨3,0,0,3,3,3,2,0⟩] else []
      else
        if k = 49380 then [⟨0,3,3,2,3,0,0,3⟩] else []

def index1475Part13 (k : ℕ) : List Row :=
  if k < 49428 then
    if k < 49410 then
      if k < 49404 then
        if k = 49386 then [⟨2,0,3,3,3,0,0,3⟩,⟨2,3,0,0,3,3,3,0⟩] else []
      else
        if k = 49404 then [⟨2,3,0,3,0,3,0,3⟩,⟨3,0,3,2,0,3,0,3⟩] else []
    else
      if k < 49422 then
        if k = 49410 then [⟨3,0,3,3,0,0,2,3⟩] else []
      else
        if k = 49422 then [⟨2,3,3,0,0,0,3,3⟩,⟨3,3,0,0,3,0,2,3⟩] else []
  else
    if k < 50409 then
      if k < 50397 then
        if k = 49428 then [⟨3,3,0,2,0,0,3,3⟩] else []
      else
        if k = 50397 then [⟨0,3,2,3,0,3,3,0⟩,⟨0,3,3,0,3,2,3,0⟩] else []
    else
      if k < 50415 then
        if k = 50409 then [⟨0,3,2,3,3,0,0,3⟩,⟨3,0,0,3,3,2,3,0⟩] else []
      else
        if k = 50415 then [⟨0,3,3,3,0,2,0,3⟩,⟨3,0,2,0,3,3,3,0⟩] else []

def index1475Part14 (k : ℕ) : List Row :=
  if k < 51442 then
    if k < 51430 then
      if k < 51424 then
        if k = 50433 then [⟨3,0,2,3,0,3,0,3⟩,⟨3,0,3,0,3,2,0,3⟩] else []
      else
        if k = 51424 then [⟨0,2,3,3,0,3,3,0⟩] else []
    else
      if k < 51436 then
        if k = 51430 then [⟨0,3,3,0,2,3,3,0⟩] else []
      else
        if k = 51436 then [⟨0,2,3,3,3,0,0,3⟩,⟨0,3,3,0,3,3,0,2⟩] else []
  else
    if k < 51466 then
      if k < 51448 then
        if k = 51442 then [⟨3,0,0,3,2,3,3,0⟩] else []
      else
        if k = 51448 then [⟨0,3,3,3,0,0,3,2⟩,⟨3,0,0,3,3,3,0,2⟩] else []
    else
      if k < 51472 then
        if k = 51466 then [⟨3,0,3,0,2,3,0,3⟩,⟨3,0,3,0,3,0,3,2⟩] else []
      else
        if k = 51472 then [⟨3,2,0,0,3,3,0,3⟩] else []

def index1475Part15 (k : ℕ) : List Row :=
  if k < 52473 then
    if k < 52449 then
      if k < 51490 then
        if k = 51484 then [⟨3,2,0,3,0,0,3,3⟩,⟨3,3,0,0,0,3,3,2⟩] else []
      else
        if k = 51490 then [⟨3,3,0,0,2,0,3,3⟩] else []
    else
      if k < 52467 then
        if k = 52449 then [⟨0,3,0,3,3,3,2,0⟩] else []
      else
        if k = 52467 then [⟨2,0,3,0,3,3,3,0⟩] else []
  else
    if k < 52485 then
      if k < 52479 then
        if k = 52473 then [⟨3,0,0,2,3,3,3,0⟩] else []
      else
        if k = 52479 then [⟨0,3,3,2,0,3,0,3⟩] else []
    else
      if k < 52497 then
        if k = 52485 then [⟨0,3,3,3,0,0,2,3⟩,⟨2,0,3,3,0,3,0,3⟩] else []
      else
        if k = 52497 then [⟨2,3,0,0,3,3,0,3⟩] else []

def index1475Part16 (k : ℕ) : List Row :=
  if k < 53490 then
    if k < 52521 then
      if k < 52509 then
        if k = 52503 then [⟨3,0,3,0,3,0,2,3⟩] else []
      else
        if k = 52509 then [⟨2,3,0,3,0,0,3,3⟩,⟨3,0,3,2,0,0,3,3⟩] else []
    else
      if k < 53484 then
        if k = 52521 then [⟨3,3,0,0,0,3,2,3⟩] else []
      else
        if k = 53484 then [⟨0,3,0,3,3,2,3,0⟩] else []
  else
    if k < 53520 then
      if k < 53508 then
        if k = 53490 then [⟨0,3,2,0,3,3,3,0⟩] else []
      else
        if k = 53508 then [⟨0,3,2,3,0,3,0,3⟩,⟨0,3,3,0,3,2,0,3⟩] else []
    else
      if k < 53526 then
        if k = 53520 then [⟨3,0,0,3,3,2,0,3⟩] else []
      else
        if k = 53526 then [⟨3,0,2,0,3,3,0,3⟩] else []

def index1475Part17 (k : ℕ) : List Row :=
  if k < 54535 then
    if k < 54517 then
      if k < 53556 then
        if k = 53538 then [⟨3,0,2,3,0,0,3,3⟩] else []
      else
        if k = 53556 then [⟨3,3,0,0,0,2,3,3⟩] else []
    else
      if k < 54523 then
        if k = 54517 then [⟨0,2,3,0,3,3,3,0⟩,⟨0,3,0,3,2,3,3,0⟩] else []
      else
        if k = 54523 then [⟨0,3,0,3,3,3,0,2⟩] else []
  else
    if k < 54553 then
      if k < 54541 then
        if k = 54535 then [⟨0,2,3,3,0,3,0,3⟩] else []
      else
        if k = 54541 then [⟨0,3,3,0,2,3,0,3⟩,⟨0,3,3,0,3,0,3,2⟩] else []
    else
      if k < 54565 then
        if k = 54553 then [⟨3,0,0,3,2,3,0,3⟩,⟨3,0,0,3,3,0,3,2⟩] else []
      else
        if k = 54565 then [⟨3,0,3,0,0,3,3,2⟩] else []

def index1475Part18 (k : ℕ) : List Row :=
  if k < 55554 then
    if k < 55530 then
      if k < 54577 then
        if k = 54571 then [⟨3,0,3,0,2,0,3,3⟩] else []
      else
        if k = 54577 then [⟨3,2,0,0,3,0,3,3⟩] else []
    else
      if k < 55548 then
        if k = 55530 then [⟨0,0,3,3,3,3,2,0⟩] else []
      else
        if k = 55548 then [⟨0,3,0,2,3,3,3,0⟩] else []
  else
    if k < 55584 then
      if k < 55578 then
        if k = 55554 then [⟨2,0,0,3,3,3,3,0⟩] else []
      else
        if k = 55578 then [⟨0,3,3,0,3,0,2,3⟩,⟨2,0,3,0,3,3,0,3⟩] else []
    else
      if k < 55590 then
        if k = 55584 then [⟨0,3,3,2,0,0,3,3⟩,⟨3,0,0,2,3,3,0,3⟩] else []
      else
        if k = 55590 then [⟨2,0,3,3,0,0,3,3⟩,⟨3,0,0,3,3,0,2,3⟩] else []

def index1475Part19 (k : ℕ) : List Row :=
  if k < 56613 then
    if k < 56595 then
      if k < 56565 then
        if k = 55602 then [⟨2,3,0,0,3,0,3,3⟩,⟨3,0,3,0,0,3,2,3⟩] else []
      else
        if k = 56565 then [⟨0,0,3,3,3,2,3,0⟩] else []
    else
      if k < 56601 then
        if k = 56595 then [⟨0,3,0,3,3,2,0,3⟩] else []
      else
        if k = 56601 then [⟨0,3,2,0,3,3,0,3⟩] else []
  else
    if k < 56637 then
      if k < 56631 then
        if k = 56613 then [⟨0,3,2,3,0,0,3,3⟩] else []
      else
        if k = 56631 then [⟨3,0,2,0,3,0,3,3⟩] else []
    else
      if k < 57598 then
        if k = 56637 then [⟨3,0,3,0,0,2,3,3⟩] else []
      else
        if k = 57598 then [⟨0,0,3,3,2,3,3,0⟩] else []

def index1475Part20 (k : ℕ) : List Row :=
  if k < 57652 then
    if k < 57640 then
      if k < 57628 then
        if k = 57604 then [⟨0,0,3,3,3,3,0,2⟩,⟨0,2,0,3,3,3,3,0⟩] else []
      else
        if k = 57628 then [⟨0,2,3,0,3,3,0,3⟩,⟨0,3,0,3,2,3,0,3⟩,⟨0,3,0,3,3,0,3,2⟩] else []
    else
      if k < 57646 then
        if k = 57640 then [⟨0,2,3,3,0,0,3,3⟩,⟨0,3,3,0,0,3,3,2⟩] else []
      else
        if k = 57646 then [⟨0,3,3,0,2,0,3,3⟩] else []
  else
    if k < 57676 then
      if k < 57658 then
        if k = 57652 then [⟨3,0,0,3,0,3,3,2⟩] else []
      else
        if k = 57658 then [⟨3,0,0,3,2,0,3,3⟩] else []
    else
      if k < 58629 then
        if k = 57676 then [⟨3,2,0,0,0,3,3,3⟩] else []
      else
        if k = 58629 then [⟨0,0,3,2,3,3,3,0⟩] else []

def index1475Part21 (k : ℕ) : List Row :=
  if k < 58689 then
    if k < 58677 then
      if k < 58665 then
        if k = 58659 then [⟨0,3,0,2,3,3,0,3⟩] else []
      else
        if k = 58665 then [⟨0,3,0,3,3,0,2,3⟩,⟨2,0,0,3,3,3,0,3⟩] else []
    else
      if k < 58683 then
        if k = 58677 then [⟨0,3,3,0,0,3,2,3⟩] else []
      else
        if k = 58683 then [⟨2,0,3,0,3,0,3,3⟩] else []
  else
    if k < 59658 then
      if k < 58701 then
        if k = 58689 then [⟨3,0,0,2,3,0,3,3⟩,⟨3,0,0,3,0,3,2,3⟩] else []
      else
        if k = 58701 then [⟨2,3,0,0,0,3,3,3⟩] else []
    else
      if k < 59676 then
        if k = 59658 then [⟨0,0,2,3,3,3,3,0⟩] else []
      else
        if k = 59676 then [⟨0,0,3,3,3,2,0,3⟩] else []

def index1475Part22 (k : ℕ) : List Row :=
  if k < 60709 then
    if k < 59724 then
      if k < 59712 then
        if k = 59706 then [⟨0,3,2,0,3,0,3,3⟩] else []
      else
        if k = 59712 then [⟨0,3,3,0,0,2,3,3⟩] else []
    else
      if k < 59730 then
        if k = 59724 then [⟨3,0,0,3,0,2,3,3⟩] else []
      else
        if k = 59730 then [⟨3,0,2,0,0,3,3,3⟩] else []
  else
    if k < 60727 then
      if k < 60715 then
        if k = 60709 then [⟨0,0,3,3,2,3,0,3⟩,⟨0,0,3,3,3,0,3,2⟩] else []
      else
        if k = 60715 then [⟨0,2,0,3,3,3,0,3⟩] else []
    else
      if k < 60733 then
        if k = 60727 then [⟨0,3,0,3,0,3,3,2⟩] else []
      else
        if k = 60733 then [⟨0,2,3,0,3,0,3,3⟩,⟨0,3,0,3,2,0,3,3⟩] else []

def index1475Part23 (k : ℕ) : List Row :=
  if k < 61770 then
    if k < 61746 then
      if k < 61740 then
        if k = 60745 then [⟨3,0,0,0,3,3,3,2⟩] else []
      else
        if k = 61740 then [⟨0,0,3,2,3,3,0,3⟩] else []
    else
      if k < 61764 then
        if k = 61746 then [⟨0,0,3,3,3,0,2,3⟩] else []
      else
        if k = 61764 then [⟨0,3,0,2,3,0,3,3⟩,⟨0,3,0,3,0,3,2,3⟩] else []
  else
    if k < 61788 then
      if k < 61782 then
        if k = 61770 then [⟨2,0,0,3,3,0,3,3⟩] else []
      else
        if k = 61782 then [⟨2,0,3,0,0,3,3,3⟩,⟨3,0,0,0,3,3,2,3⟩] else []
    else
      if k < 62769 then
        if k = 61788 then [⟨3,0,0,2,0,3,3,3⟩] else []
      else
        if k = 62769 then [⟨0,0,2,3,3,3,0,3⟩] else []

def index1475Part24 (k : ℕ) : List Row :=
  if k < 63814 then
    if k < 62817 then
      if k < 62805 then
        if k = 62799 then [⟨0,3,0,3,0,2,3,3⟩] else []
      else
        if k = 62805 then [⟨0,3,2,0,0,3,3,3⟩] else []
    else
      if k < 63808 then
        if k = 62817 then [⟨3,0,0,0,3,2,3,3⟩] else []
      else
        if k = 63808 then [⟨0,0,3,3,0,3,3,2⟩] else []
  else
    if k < 63832 then
      if k < 63820 then
        if k = 63814 then [⟨0,0,3,3,2,0,3,3⟩] else []
      else
        if k = 63820 then [⟨0,2,0,3,3,0,3,3⟩,⟨0,3,0,0,3,3,3,2⟩] else []
    else
      if k < 63850 then
        if k = 63832 then [⟨0,2,3,0,0,3,3,3⟩] else []
      else
        if k = 63850 then [⟨3,0,0,0,2,3,3,3⟩] else []

def index1475Part25 (k : ℕ) : List Row :=
  if k < 65874 then
    if k < 64863 then
      if k < 64857 then
        if k = 64845 then [⟨0,0,3,2,3,0,3,3⟩,⟨0,0,3,3,0,3,2,3⟩] else []
      else
        if k = 64857 then [⟨0,3,0,0,3,3,2,3⟩] else []
    else
      if k < 64869 then
        if k = 64863 then [⟨0,3,0,2,0,3,3,3⟩] else []
      else
        if k = 64869 then [⟨2,0,0,3,0,3,3,3⟩] else []
  else
    if k < 65892 then
      if k < 65880 then
        if k = 65874 then [⟨0,0,2,3,3,0,3,3⟩] else []
      else
        if k = 65880 then [⟨0,0,3,3,0,2,3,3⟩] else []
    else
      if k < 66901 then
        if k = 65892 then [⟨0,3,0,0,3,2,3,3⟩] else []
      else
        if k = 66901 then [⟨0,0,3,0,3,3,3,2⟩] else []

def index1475Part26 (k : ℕ) : List Row :=
  if k < 67962 then
    if k < 67938 then
      if k < 66925 then
        if k = 66919 then [⟨0,2,0,3,0,3,3,3⟩] else []
      else
        if k = 66925 then [⟨0,3,0,0,2,3,3,3⟩] else []
    else
      if k < 67944 then
        if k = 67938 then [⟨0,0,3,0,3,3,2,3⟩] else []
      else
        if k = 67944 then [⟨0,0,3,2,0,3,3,3⟩] else []
  else
    if k < 69988 then
      if k < 68973 then
        if k = 67962 then [⟨2,0,0,0,3,3,3,3⟩] else []
      else
        if k = 68973 then [⟨0,0,2,3,0,3,3,3⟩,⟨0,0,3,0,3,2,3,3⟩] else []
    else
      if k < 70006 then
        if k = 69988 then [⟨0,0,0,3,3,3,3,2⟩] else []
      else
        if k = 70006 then [⟨0,0,3,0,2,3,3,3⟩] else []

def index1475Part27 (k : ℕ) : List Row :=
  if k < 73093 then
    if k < 72060 then
      if k < 71025 then
        if k = 70012 then [⟨0,2,0,0,3,3,3,3⟩] else []
      else
        if k = 71025 then [⟨0,0,0,3,3,3,2,3⟩] else []
    else
      if k < 72066 then
        if k = 72060 then [⟨0,0,0,3,3,2,3,3⟩] else []
      else
        if k = 72066 then [⟨0,0,2,0,3,3,3,3⟩] else []
  else
    if k < 222586 then
      if k < 74124 then
        if k = 73093 then [⟨0,0,0,3,2,3,3,3⟩] else []
      else
        if k = 74124 then [⟨0,0,0,2,3,3,3,3⟩] else []
    else
      if k < 223611 then
        if k = 222586 then [⟨4,3,3,3,1,0,0,0⟩] else []
      else
        if k = 223611 then [⟨3,4,3,3,1,0,0,0⟩] else []

def index1475Part28 (k : ℕ) : List Row :=
  if k < 224644 then
    if k < 224638 then
      if k < 223619 then
        if k = 223617 then [⟨4,3,3,2,2,0,0,0⟩] else []
      else
        if k = 223619 then [⟨4,3,3,3,0,1,0,0⟩] else []
    else
      if k < 224642 then
        if k = 224638 then [⟨3,3,4,3,1,0,0,0⟩] else []
      else
        if k = 224642 then [⟨3,4,3,2,2,0,0,0⟩] else []
  else
    if k < 224648 then
      if k < 224646 then
        if k = 224644 then [⟨3,4,3,3,0,1,0,0⟩] else []
      else
        if k = 224646 then [⟨4,3,2,3,2,0,0,0⟩] else []
    else
      if k < 224654 then
        if k = 224648 then [⟨4,3,3,1,3,0,0,0⟩] else []
      else
        if k = 224654 then [⟨4,3,3,3,0,0,1,0⟩] else []

def index1475Part29 (k : ℕ) : List Row :=
  if k < 225677 then
    if k < 225671 then
      if k < 225669 then
        if k = 225667 then [⟨3,3,3,4,1,0,0,0⟩] else []
      else
        if k = 225669 then [⟨3,3,4,2,2,0,0,0⟩] else []
    else
      if k < 225673 then
        if k = 225671 then [⟨3,3,4,3,0,1,0,0⟩,⟨3,4,2,3,2,0,0,0⟩] else []
      else
        if k = 225673 then [⟨3,4,3,1,3,0,0,0⟩,⟨4,2,3,3,2,0,0,0⟩] else []
  else
    if k < 225683 then
      if k < 225679 then
        if k = 225677 then [⟨4,3,2,2,3,0,0,0⟩] else []
      else
        if k = 225679 then [⟨3,4,3,3,0,0,1,0⟩] else []
    else
      if k < 225691 then
        if k = 225683 then [⟨4,3,3,2,0,2,0,0⟩] else []
      else
        if k = 225691 then [⟨4,3,3,3,0,0,0,1⟩] else []

def index1475Part30 (k : ℕ) : List Row :=
  if k < 226708 then
    if k < 226704 then
      if k < 226702 then
        if k = 226700 then [⟨3,3,3,4,0,1,0,0⟩,⟨3,3,4,1,3,0,0,0⟩] else []
      else
        if k = 226702 then [⟨3,4,2,2,3,0,0,0⟩] else []
    else
      if k < 226706 then
        if k = 226704 then [⟨4,2,3,2,3,0,0,0⟩] else []
      else
        if k = 226706 then [⟨3,3,4,3,0,0,1,0⟩,⟨4,3,1,3,3,0,0,0⟩] else []
  else
    if k < 226716 then
      if k < 226712 then
        if k = 226708 then [⟨3,4,3,2,0,2,0,0⟩] else []
      else
        if k = 226712 then [⟨4,3,2,3,0,2,0,0⟩,⟨4,3,3,0,3,1,0,0⟩] else []
    else
      if k < 227723 then
        if k = 226716 then [⟨3,4,3,3,0,0,0,1⟩] else []
      else
        if k = 227723 then [⟨2,4,3,3,2,0,0,0⟩] else []

def index1475Part31 (k : ℕ) : List Row :=
  if k < 227735 then
    if k < 227731 then
      if k < 227727 then
        if k = 227725 then [⟨3,2,4,3,2,0,0,0⟩] else []
      else
        if k = 227727 then [⟨3,3,2,4,2,0,0,0⟩] else []
    else
      if k < 227733 then
        if k = 227731 then [⟨3,4,1,3,3,0,0,0⟩] else []
      else
        if k = 227733 then [⟨4,2,2,3,3,0,0,0⟩] else []
  else
    if k < 227739 then
      if k < 227737 then
        if k = 227735 then [⟨3,3,3,4,0,0,1,0⟩,⟨3,3,4,2,0,2,0,0⟩] else []
      else
        if k = 227737 then [⟨3,4,2,3,0,2,0,0⟩,⟨3,4,3,0,3,1,0,0⟩] else []
    else
      if k < 227743 then
        if k = 227739 then [⟨4,2,3,3,0,2,0,0⟩] else []
      else
        if k = 227743 then [⟨3,3,4,3,0,0,0,1⟩] else []

def index1475Part32 (k : ℕ) : List Row :=
  if k < 228754 then
    if k < 227753 then
      if k < 227747 then
        if k = 227745 then [⟨4,3,3,0,2,2,0,0⟩] else []
      else
        if k = 227747 then [⟨4,3,3,0,3,0,1,0⟩,⟨4,3,3,1,0,3,0,0⟩] else []
    else
      if k < 228750 then
        if k = 227753 then [⟨4,3,3,2,0,0,2,0⟩] else []
      else
        if k = 228750 then [⟨2,3,4,3,2,0,0,0⟩] else []
  else
    if k < 228760 then
      if k < 228756 then
        if k = 228754 then [⟨2,4,3,2,3,0,0,0⟩,⟨3,2,3,4,2,0,0,0⟩] else []
      else
        if k = 228756 then [⟨3,2,4,2,3,0,0,0⟩] else []
    else
      if k < 228764 then
        if k = 228760 then [⟨3,3,3,1,4,0,0,0⟩,⟨4,1,3,3,3,0,0,0⟩] else []
      else
        if k = 228764 then [⟨3,3,4,0,3,1,0,0⟩] else []

def index1475Part33 (k : ℕ) : List Row :=
  if k < 228782 then
    if k < 228776 then
      if k < 228772 then
        if k = 228770 then [⟨3,4,3,0,2,2,0,0⟩] else []
      else
        if k = 228772 then [⟨3,3,3,4,0,0,0,1⟩,⟨3,4,3,0,3,0,1,0⟩,⟨3,4,3,1,0,3,0,0⟩] else []
    else
      if k < 228778 then
        if k = 228776 then [⟨4,3,2,2,0,3,0,0⟩] else []
      else
        if k = 228778 then [⟨3,4,3,2,0,0,2,0⟩,⟨4,3,3,0,1,3,0,0⟩] else []
  else
    if k < 229779 then
      if k < 228784 then
        if k = 228782 then [⟨4,3,2,3,0,0,2,0⟩] else []
      else
        if k = 228784 then [⟨4,3,3,0,3,0,0,1⟩] else []
    else
      if k < 229781 then
        if k = 229779 then [⟨2,3,3,4,2,0,0,0⟩] else []
      else
        if k = 229781 then [⟨2,3,4,2,3,0,0,0⟩] else []

def index1475Part34 (k : ℕ) : List Row :=
  if k < 229793 then
    if k < 229789 then
      if k < 229787 then
        if k = 229783 then [⟨2,4,2,3,3,0,0,0⟩] else []
      else
        if k = 229787 then [⟨3,3,1,4,3,0,0,0⟩] else []
    else
      if k < 229791 then
        if k = 229789 then [⟨2,4,3,3,0,2,0,0⟩,⟨3,3,2,2,4,0,0,0⟩] else []
      else
        if k = 229791 then [⟨3,2,4,3,0,2,0,0⟩] else []
  else
    if k < 229799 then
      if k < 229797 then
        if k = 229793 then [⟨3,3,2,4,0,2,0,0⟩] else []
      else
        if k = 229797 then [⟨3,3,4,0,2,2,0,0⟩] else []
    else
      if k < 229801 then
        if k = 229799 then [⟨3,3,4,0,3,0,1,0⟩,⟨3,3,4,1,0,3,0,0⟩,⟨4,3,0,3,3,1,0,0⟩] else []
      else
        if k = 229801 then [⟨3,4,2,2,0,3,0,0⟩] else []

def index1475Part35 (k : ℕ) : List Row :=
  if k < 229815 then
    if k < 229807 then
      if k < 229805 then
        if k = 229803 then [⟨3,4,3,0,1,3,0,0⟩,⟨4,2,3,2,0,3,0,0⟩] else []
      else
        if k = 229805 then [⟨3,3,4,2,0,0,2,0⟩,⟨4,3,1,3,0,3,0,0⟩,⟨4,3,2,0,3,2,0,0⟩] else []
    else
      if k < 229809 then
        if k = 229807 then [⟨3,4,2,3,0,0,2,0⟩] else []
      else
        if k = 229809 then [⟨3,4,3,0,3,0,0,1⟩,⟨4,2,3,3,0,0,2,0⟩] else []
  else
    if k < 230812 then
      if k < 229827 then
        if k = 229815 then [⟨4,3,3,0,2,0,2,0⟩] else []
      else
        if k = 229827 then [⟨4,3,3,2,0,0,0,2⟩] else []
    else
      if k < 230814 then
        if k = 230812 then [⟨3,1,4,3,3,0,0,0⟩] else []
      else
        if k = 230814 then [⟨3,2,2,4,3,0,0,0⟩] else []

def index1475Part36 (k : ℕ) : List Row :=
  if k < 230830 then
    if k < 230820 then
      if k < 230818 then
        if k = 230816 then [⟨2,3,4,3,0,2,0,0⟩,⟨3,2,3,2,4,0,0,0⟩] else []
      else
        if k = 230818 then [⟨3,3,1,3,4,0,0,0⟩] else []
    else
      if k < 230824 then
        if k = 230820 then [⟨3,2,3,4,0,2,0,0⟩] else []
      else
        if k = 230824 then [⟨3,3,3,0,4,1,0,0⟩,⟨3,4,0,3,3,1,0,0⟩] else []
  else
    if k < 230834 then
      if k < 230832 then
        if k = 230830 then [⟨3,3,4,0,1,3,0,0⟩,⟨3,4,1,3,0,3,0,0⟩,⟨3,4,2,0,3,2,0,0⟩] else []
      else
        if k = 230832 then [⟨4,2,2,3,0,3,0,0⟩,⟨4,2,3,0,3,2,0,0⟩,⟨4,3,0,3,2,2,0,0⟩] else []
    else
      if k < 230836 then
        if k = 230834 then [⟨4,3,0,3,3,0,1,0⟩] else []
      else
        if k = 230836 then [⟨3,3,4,0,3,0,0,1⟩] else []

def index1475Part37 (k : ℕ) : List Row :=
  if k < 230856 then
    if k < 230846 then
      if k < 230840 then
        if k = 230838 then [⟨4,3,2,0,2,3,0,0⟩] else []
      else
        if k = 230840 then [⟨3,4,3,0,2,0,2,0⟩] else []
    else
      if k < 230852 then
        if k = 230846 then [⟨4,3,3,0,0,3,1,0⟩] else []
      else
        if k = 230852 then [⟨3,4,3,2,0,0,0,2⟩,⟨4,3,3,1,0,0,3,0⟩] else []
  else
    if k < 231837 then
      if k < 231835 then
        if k = 230856 then [⟨4,3,2,3,0,0,0,2⟩] else []
      else
        if k = 231835 then [⟨1,4,3,3,3,0,0,0⟩] else []
    else
      if k < 231839 then
        if k = 231837 then [⟨2,2,4,3,3,0,0,0⟩] else []
      else
        if k = 231839 then [⟨2,3,2,4,3,0,0,0⟩] else []

def index1475Part38 (k : ℕ) : List Row :=
  if k < 231857 then
    if k < 231853 then
      if k < 231845 then
        if k = 231841 then [⟨2,3,3,2,4,0,0,0⟩,⟨3,1,3,4,3,0,0,0⟩] else []
      else
        if k = 231845 then [⟨2,3,3,4,0,2,0,0⟩,⟨3,2,2,3,4,0,0,0⟩] else []
    else
      if k < 231855 then
        if k = 231853 then [⟨2,4,3,2,0,3,0,0⟩] else []
      else
        if k = 231855 then [⟨3,2,4,2,0,3,0,0⟩] else []
  else
    if k < 231861 then
      if k < 231859 then
        if k = 231857 then [⟨3,4,0,3,2,2,0,0⟩] else []
      else
        if k = 231859 then [⟨2,4,3,3,0,0,2,0⟩,⟨3,3,3,0,4,0,1,0⟩,⟨3,4,0,3,3,0,1,0⟩,⟨4,1,3,3,0,3,0,0⟩] else []
    else
      if k < 231863 then
        if k = 231861 then [⟨3,2,4,3,0,0,2,0⟩] else []
      else
        if k = 231863 then [⟨3,3,2,4,0,0,2,0⟩,⟨3,4,2,0,2,3,0,0⟩,⟨4,3,0,2,3,2,0,0⟩] else []

def index1475Part39 (k : ℕ) : List Row :=
  if k < 231877 then
    if k < 231871 then
      if k < 231867 then
        if k = 231865 then [⟨4,2,3,0,2,3,0,0⟩,⟨4,3,0,3,1,3,0,0⟩] else []
      else
        if k = 231867 then [⟨3,3,4,0,2,0,2,0⟩] else []
    else
      if k < 231875 then
        if k = 231871 then [⟨3,4,3,0,0,3,1,0⟩,⟨4,3,0,3,3,0,0,1⟩] else []
      else
        if k = 231875 then [⟨4,3,2,0,3,0,2,0⟩] else []
  else
    if k < 231881 then
      if k < 231879 then
        if k = 231877 then [⟨3,4,3,1,0,0,3,0⟩] else []
      else
        if k = 231879 then [⟨3,3,4,2,0,0,0,2⟩] else []
    else
      if k < 231883 then
        if k = 231881 then [⟨3,4,2,3,0,0,0,2⟩,⟨4,3,2,2,0,0,3,0⟩,⟨4,3,3,0,0,2,2,0⟩] else []
      else
        if k = 231883 then [⟨4,2,3,3,0,0,0,2⟩,⟨4,3,3,0,0,3,0,1⟩,⟨4,3,3,0,1,0,3,0⟩] else []

def index1475Part40 (k : ℕ) : List Row :=
  if k < 232872 then
    if k < 232866 then
      if k < 232862 then
        if k = 231889 then [⟨4,3,3,0,2,0,0,2⟩] else []
      else
        if k = 232862 then [⟨1,3,4,3,3,0,0,0⟩] else []
    else
      if k < 232870 then
        if k = 232866 then [⟨2,2,3,4,3,0,0,0⟩] else []
      else
        if k = 232870 then [⟨2,3,2,3,4,0,0,0⟩] else []
  else
    if k < 232882 then
      if k < 232880 then
        if k = 232872 then [⟨3,1,3,3,4,0,0,0⟩] else []
      else
        if k = 232880 then [⟨2,3,4,2,0,3,0,0⟩,⟨3,3,0,4,3,1,0,0⟩,⟨4,0,3,3,3,1,0,0⟩] else []
    else
      if k < 232884 then
        if k = 232882 then [⟨2,4,2,3,0,3,0,0⟩,⟨2,4,3,0,3,2,0,0⟩] else []
      else
        if k = 232884 then [⟨3,2,4,0,3,2,0,0⟩] else []

def index1475Part41 (k : ℕ) : List Row :=
  if k < 232896 then
    if k < 232890 then
      if k < 232888 then
        if k = 232886 then [⟨2,3,4,3,0,0,2,0⟩,⟨3,3,1,4,0,3,0,0⟩] else []
      else
        if k = 232888 then [⟨3,4,0,2,3,2,0,0⟩] else []
    else
      if k < 232892 then
        if k = 232890 then [⟨3,2,3,4,0,0,2,0⟩,⟨3,4,0,3,1,3,0,0⟩] else []
      else
        if k = 232892 then [⟨3,3,3,1,0,4,0,0⟩] else []
  else
    if k < 232900 then
      if k < 232898 then
        if k = 232896 then [⟨3,3,3,0,4,0,0,1⟩,⟨3,4,0,3,3,0,0,1⟩,⟨4,3,0,2,2,3,0,0⟩] else []
      else
        if k = 232898 then [⟨3,3,4,0,0,3,1,0⟩,⟨4,3,1,0,3,3,0,0⟩] else []
    else
      if k < 232902 then
        if k = 232900 then [⟨3,4,2,0,3,0,2,0⟩] else []
      else
        if k = 232902 then [⟨4,2,3,0,3,0,2,0⟩,⟨4,3,0,3,2,0,2,0⟩] else []

def index1475Part42 (k : ℕ) : List Row :=
  if k < 232914 then
    if k < 232908 then
      if k < 232906 then
        if k = 232904 then [⟨3,3,4,1,0,0,3,0⟩] else []
      else
        if k = 232906 then [⟨3,4,2,2,0,0,3,0⟩,⟨3,4,3,0,0,2,2,0⟩] else []
    else
      if k < 232910 then
        if k = 232908 then [⟨3,4,3,0,0,3,0,1⟩,⟨3,4,3,0,1,0,3,0⟩,⟨4,2,3,2,0,0,3,0⟩] else []
      else
        if k = 232910 then [⟨4,3,1,3,0,0,3,0⟩] else []
  else
    if k < 233891 then
      if k < 232916 then
        if k = 232914 then [⟨3,4,3,0,2,0,0,2⟩] else []
      else
        if k = 232916 then [⟨4,3,3,0,0,1,3,0⟩] else []
    else
      if k < 233897 then
        if k = 233891 then [⟨1,3,3,4,3,0,0,0⟩] else []
      else
        if k = 233897 then [⟨2,2,3,3,4,0,0,0⟩] else []

def index1475Part43 (k : ℕ) : List Row :=
  if k < 233917 then
    if k < 233913 then
      if k < 233911 then
        if k = 233909 then [⟨2,3,4,0,3,2,0,0⟩] else []
      else
        if k = 233911 then [⟨3,1,4,3,0,3,0,0⟩,⟨3,3,0,3,4,1,0,0⟩] else []
    else
      if k < 233915 then
        if k = 233913 then [⟨3,2,2,4,0,3,0,0⟩,⟨3,3,0,4,2,2,0,0⟩,⟨4,0,3,3,2,2,0,0⟩] else []
      else
        if k = 233915 then [⟨2,3,3,4,0,0,2,0⟩,⟨2,4,3,0,2,3,0,0⟩,⟨3,3,0,4,3,0,1,0⟩,⟨4,0,3,3,3,0,1,0⟩] else []
  else
    if k < 233921 then
      if k < 233919 then
        if k = 233917 then [⟨3,2,4,0,2,3,0,0⟩,⟨3,3,2,0,4,2,0,0⟩] else []
      else
        if k = 233919 then [⟨4,2,0,3,3,2,0,0⟩] else []
    else
      if k < 233923 then
        if k = 233921 then [⟨3,3,2,2,0,4,0,0⟩,⟨3,4,0,2,2,3,0,0⟩] else []
      else
        if k = 233923 then [⟨3,3,3,0,1,4,0,0⟩,⟨3,4,1,0,3,3,0,0⟩] else []

def index1475Part44 (k : ℕ) : List Row :=
  if k < 233937 then
    if k < 233933 then
      if k < 233927 then
        if k = 233925 then [⟨4,2,2,0,3,3,0,0⟩] else []
      else
        if k = 233927 then [⟨3,4,0,3,2,0,2,0⟩,⟨4,3,0,1,3,3,0,0⟩] else []
    else
      if k < 233935 then
        if k = 233933 then [⟨2,4,3,3,0,0,0,2⟩,⟨3,3,4,0,0,2,2,0⟩,⟨4,3,0,2,3,0,2,0⟩,⟨4,3,0,3,0,3,1,0⟩] else []
      else
        if k = 233935 then [⟨3,2,4,3,0,0,0,2⟩,⟨3,3,4,0,0,3,0,1⟩,⟨3,3,4,0,1,0,3,0⟩,⟨3,4,1,3,0,0,3,0⟩] else []
  else
    if k < 233943 then
      if k < 233941 then
        if k = 233937 then [⟨3,3,2,4,0,0,0,2⟩,⟨4,2,2,3,0,0,3,0⟩] else []
      else
        if k = 233941 then [⟨3,3,4,0,2,0,0,2⟩,⟨3,4,3,0,0,1,3,0⟩] else []
    else
      if k < 233949 then
        if k = 233943 then [⟨4,3,2,0,2,0,3,0⟩] else []
      else
        if k = 233949 then [⟨4,3,2,0,3,0,0,2⟩] else []

def index1475Part45 (k : ℕ) : List Row :=
  if k < 234934 then
    if k < 234922 then
      if k < 233963 then
        if k = 233955 then [⟨4,3,3,0,0,2,0,2⟩] else []
      else
        if k = 233963 then [⟨4,3,3,1,0,0,0,3⟩] else []
    else
      if k < 234932 then
        if k = 234922 then [⟨1,3,3,3,4,0,0,0⟩] else []
      else
        if k = 234932 then [⟨3,0,4,3,3,1,0,0⟩] else []
  else
    if k < 234938 then
      if k < 234936 then
        if k = 234934 then [⟨1,4,3,3,0,3,0,0⟩] else []
      else
        if k = 234936 then [⟨2,2,4,3,0,3,0,0⟩] else []
    else
      if k < 234940 then
        if k = 234938 then [⟨2,3,2,4,0,3,0,0⟩] else []
      else
        if k = 234940 then [⟨3,1,3,4,0,3,0,0⟩] else []

def index1475Part46 (k : ℕ) : List Row :=
  if k < 234950 then
    if k < 234946 then
      if k < 234944 then
        if k = 234942 then [⟨2,3,4,0,2,3,0,0⟩] else []
      else
        if k = 234944 then [⟨3,2,3,0,4,2,0,0⟩,⟨4,0,3,2,3,2,0,0⟩] else []
    else
      if k < 234948 then
        if k = 234946 then [⟨3,3,0,3,4,0,1,0⟩,⟨3,3,0,4,1,3,0,0⟩,⟨4,0,3,3,1,3,0,0⟩] else []
      else
        if k = 234948 then [⟨3,2,3,2,0,4,0,0⟩] else []
  else
    if k < 234954 then
      if k < 234952 then
        if k = 234950 then [⟨3,3,1,3,0,4,0,0⟩] else []
      else
        if k = 234952 then [⟨2,4,3,0,3,0,2,0⟩,⟨3,3,0,4,3,0,0,1⟩,⟨3,4,0,1,3,3,0,0⟩,⟨4,0,3,3,3,0,0,1⟩,⟨4,1,3,0,3,3,0,0⟩,⟨4,2,0,3,2,3,0,0⟩] else []
    else
      if k < 234958 then
        if k = 234954 then [⟨3,2,4,0,3,0,2,0⟩] else []
      else
        if k = 234958 then [⟨2,4,3,2,0,0,3,0⟩,⟨3,4,0,2,3,0,2,0⟩,⟨3,4,0,3,0,3,1,0⟩] else []

def index1475Part47 (k : ℕ) : List Row :=
  if k < 234974 then
    if k < 234968 then
      if k < 234964 then
        if k = 234960 then [⟨2,3,4,3,0,0,0,2⟩,⟨3,2,4,2,0,0,3,0⟩] else []
      else
        if k = 234964 then [⟨3,2,3,4,0,0,0,2⟩,⟨4,1,3,3,0,0,3,0⟩] else []
    else
      if k < 234970 then
        if k = 234968 then [⟨3,3,4,0,0,1,3,0⟩,⟨3,4,2,0,2,0,3,0⟩,⟨4,3,0,3,0,2,2,0⟩] else []
      else
        if k = 234970 then [⟨4,2,3,0,2,0,3,0⟩,⟨4,3,0,3,0,3,0,1⟩,⟨4,3,0,3,1,0,3,0⟩] else []
  else
    if k < 234980 then
      if k < 234976 then
        if k = 234974 then [⟨3,4,2,0,3,0,0,2⟩,⟨4,3,2,0,0,3,2,0⟩] else []
      else
        if k = 234976 then [⟨4,2,3,0,3,0,0,2⟩,⟨4,3,0,3,2,0,0,2⟩] else []
    else
      if k < 234988 then
        if k = 234980 then [⟨3,4,3,0,0,2,0,2⟩] else []
      else
        if k = 234988 then [⟨3,4,3,1,0,0,0,3⟩,⟨4,3,3,0,0,0,3,1⟩] else []

def index1475Part48 (k : ℕ) : List Row :=
  if k < 235967 then
    if k < 235961 then
      if k < 234994 then
        if k = 234992 then [⟨4,3,2,2,0,0,0,3⟩] else []
      else
        if k = 234994 then [⟨4,3,3,0,1,0,0,3⟩] else []
    else
      if k < 235965 then
        if k = 235961 then [⟨1,3,4,3,0,3,0,0⟩,⟨3,0,3,4,3,1,0,0⟩] else []
      else
        if k = 235965 then [⟨2,2,3,4,0,3,0,0⟩,⟨3,0,4,3,2,2,0,0⟩] else []
  else
    if k < 235973 then
      if k < 235969 then
        if k = 235967 then [⟨3,0,4,3,3,0,1,0⟩] else []
      else
        if k = 235969 then [⟨2,3,3,0,4,2,0,0⟩,⟨2,4,0,3,3,2,0,0⟩] else []
    else
      if k < 235975 then
        if k = 235973 then [⟨2,3,3,2,0,4,0,0⟩,⟨4,0,2,3,3,2,0,0⟩] else []
      else
        if k = 235975 then [⟨2,4,2,0,3,3,0,0⟩,⟨3,3,0,2,4,2,0,0⟩] else []

def index1475Part49 (k : ℕ) : List Row :=
  if k < 235987 then
    if k < 235983 then
      if k < 235979 then
        if k = 235977 then [⟨3,2,2,3,0,4,0,0⟩,⟨4,0,3,2,2,3,0,0⟩] else []
      else
        if k = 235979 then [⟨2,3,4,0,3,0,2,0⟩] else []
    else
      if k < 235985 then
        if k = 235983 then [⟨3,3,0,3,4,0,0,1⟩,⟨3,3,0,4,2,0,2,0⟩,⟨3,3,2,0,2,4,0,0⟩,⟨4,0,3,3,2,0,2,0⟩,⟨4,2,0,2,3,3,0,0⟩] else []
      else
        if k = 235985 then [⟨2,3,4,2,0,0,3,0⟩] else []
  else
    if k < 235991 then
      if k < 235989 then
        if k = 235987 then [⟨2,4,2,3,0,0,3,0⟩,⟨3,3,2,0,4,0,2,0⟩] else []
      else
        if k = 235989 then [⟨2,3,3,4,0,0,0,2⟩,⟨4,2,0,3,3,0,2,0⟩] else []
    else
      if k < 235993 then
        if k = 235991 then [⟨3,3,1,4,0,0,3,0⟩,⟨3,3,3,0,0,4,1,0⟩] else []
      else
        if k = 235993 then [⟨3,4,0,3,0,2,2,0⟩] else []

def index1475Part50 (k : ℕ) : List Row :=
  if k < 236007 then
    if k < 236001 then
      if k < 235999 then
        if k = 235995 then [⟨3,4,0,3,0,3,0,1⟩,⟨3,4,0,3,1,0,3,0⟩] else []
      else
        if k = 235999 then [⟨3,4,2,0,0,3,2,0⟩] else []
    else
      if k < 236003 then
        if k = 236001 then [⟨3,4,0,3,2,0,0,2⟩,⟨4,2,3,0,0,3,2,0⟩,⟨4,3,0,2,2,0,3,0⟩] else []
      else
        if k = 236003 then [⟨4,3,0,3,0,1,3,0⟩,⟨4,3,1,0,3,0,3,0⟩] else []
  else
    if k < 236013 then
      if k < 236009 then
        if k = 236007 then [⟨3,3,4,0,0,2,0,2⟩,⟨4,3,0,2,3,0,0,2⟩] else []
      else
        if k = 236009 then [⟨4,3,2,0,0,2,3,0⟩] else []
    else
      if k < 236015 then
        if k = 236013 then [⟨3,4,3,0,0,0,3,1⟩] else []
      else
        if k = 236015 then [⟨3,3,4,1,0,0,0,3⟩] else []

def index1475Part51 (k : ℕ) : List Row :=
  if k < 236027 then
    if k < 236021 then
      if k < 236019 then
        if k = 236017 then [⟨3,4,2,2,0,0,0,3⟩] else []
      else
        if k = 236019 then [⟨3,4,3,0,1,0,0,3⟩,⟨4,2,3,2,0,0,0,3⟩] else []
    else
      if k < 236025 then
        if k = 236021 then [⟨4,3,1,3,0,0,0,3⟩] else []
      else
        if k = 236025 then [⟨4,3,3,0,0,0,2,2⟩] else []
  else
    if k < 236990 then
      if k < 236980 then
        if k = 236027 then [⟨4,3,3,0,0,1,0,3⟩] else []
      else
        if k = 236980 then [⟨0,4,3,3,3,1,0,0⟩] else []
    else
      if k < 236992 then
        if k = 236990 then [⟨1,3,3,4,0,3,0,0⟩] else []
      else
        if k = 236992 then [⟨3,0,3,3,4,1,0,0⟩] else []

def index1475Part52 (k : ℕ) : List Row :=
  if k < 237002 then
    if k < 236998 then
      if k < 236996 then
        if k = 236994 then [⟨3,0,3,4,2,2,0,0⟩] else []
      else
        if k = 236996 then [⟨3,0,3,4,3,0,1,0⟩,⟨3,0,4,2,3,2,0,0⟩] else []
    else
      if k < 237000 then
        if k = 236998 then [⟨3,0,4,3,1,3,0,0⟩] else []
      else
        if k = 237000 then [⟨3,2,0,4,3,2,0,0⟩] else []
  else
    if k < 237006 then
      if k < 237004 then
        if k = 237002 then [⟨2,3,2,3,0,4,0,0⟩,⟨2,4,0,3,2,3,0,0⟩] else []
      else
        if k = 237004 then [⟨3,0,4,3,3,0,0,1⟩,⟨3,1,3,3,0,4,0,0⟩,⟨3,1,4,0,3,3,0,0⟩] else []
    else
      if k < 237008 then
        if k = 237006 then [⟨4,0,2,3,2,3,0,0⟩] else []
      else
        if k = 237008 then [⟨4,0,3,1,3,3,0,0⟩] else []

def index1475Part53 (k : ℕ) : List Row :=
  if k < 237020 then
    if k < 237016 then
      if k < 237014 then
        if k = 237010 then [⟨3,2,3,0,2,4,0,0⟩,⟨3,3,0,3,1,4,0,0⟩,⟨3,3,1,0,4,3,0,0⟩] else []
      else
        if k = 237014 then [⟨3,2,3,0,4,0,2,0⟩,⟨3,3,0,4,0,3,1,0⟩,⟨4,0,3,2,3,0,2,0⟩,⟨4,0,3,3,0,3,1,0⟩] else []
    else
      if k < 237018 then
        if k = 237016 then [⟨3,1,4,3,0,0,3,0⟩] else []
      else
        if k = 237018 then [⟨3,2,2,4,0,0,3,0⟩] else []
  else
    if k < 237026 then
      if k < 237022 then
        if k = 237020 then [⟨2,4,3,0,2,0,3,0⟩] else []
      else
        if k = 237022 then [⟨3,2,4,0,2,0,3,0⟩] else []
    else
      if k < 237028 then
        if k = 237026 then [⟨2,4,3,0,3,0,0,2⟩,⟨3,4,0,2,2,0,3,0⟩,⟨4,3,0,0,3,3,1,0⟩] else []
      else
        if k = 237028 then [⟨3,2,4,0,3,0,0,2⟩,⟨3,3,3,0,0,4,0,1⟩,⟨3,4,0,3,0,1,3,0⟩,⟨3,4,1,0,3,0,3,0⟩] else []

def index1475Part54 (k : ℕ) : List Row :=
  if k < 237040 then
    if k < 237034 then
      if k < 237032 then
        if k = 237030 then [⟨4,2,2,0,3,0,3,0⟩] else []
      else
        if k = 237032 then [⟨3,3,3,1,0,0,4,0⟩,⟨3,4,0,2,3,0,0,2⟩,⟨4,3,0,1,3,0,3,0⟩,⟨4,3,0,2,0,3,2,0⟩] else []
    else
      if k < 237036 then
        if k = 237034 then [⟨3,4,2,0,0,2,3,0⟩] else []
      else
        if k = 237036 then [⟨4,2,3,0,0,2,3,0⟩] else []
  else
    if k < 237046 then
      if k < 237042 then
        if k = 237040 then [⟨3,3,4,0,0,0,3,1⟩] else []
      else
        if k = 237042 then [⟨4,3,0,3,0,2,0,2⟩] else []
    else
      if k < 237048 then
        if k = 237046 then [⟨3,3,4,0,1,0,0,3⟩,⟨3,4,1,3,0,0,0,3⟩] else []
      else
        if k = 237048 then [⟨4,2,2,3,0,0,0,3⟩,⟨4,3,2,0,0,3,0,2⟩] else []

def index1475Part55 (k : ℕ) : List Row :=
  if k < 238007 then
    if k < 237054 then
      if k < 237052 then
        if k = 237050 then [⟨3,4,3,0,0,0,2,2⟩] else []
      else
        if k = 237052 then [⟨3,4,3,0,0,1,0,3⟩] else []
    else
      if k < 237062 then
        if k = 237054 then [⟨4,3,2,0,2,0,0,3⟩] else []
      else
        if k = 237062 then [⟨4,3,3,0,0,0,1,3⟩] else []
  else
    if k < 238015 then
      if k < 238013 then
        if k = 238007 then [⟨0,3,4,3,3,1,0,0⟩] else []
      else
        if k = 238013 then [⟨0,4,3,3,2,2,0,0⟩] else []
    else
      if k < 238025 then
        if k = 238015 then [⟨0,4,3,3,3,0,1,0⟩] else []
      else
        if k = 238025 then [⟨2,3,0,4,3,2,0,0⟩] else []

def index1475Part56 (k : ℕ) : List Row :=
  if k < 238035 then
    if k < 238031 then
      if k < 238029 then
        if k = 238027 then [⟨1,4,3,0,3,3,0,0⟩,⟨3,0,3,3,4,0,1,0⟩,⟨3,0,3,4,1,3,0,0⟩] else []
      else
        if k = 238029 then [⟨2,2,3,3,0,4,0,0⟩,⟨2,2,4,0,3,3,0,0⟩,⟨3,0,4,2,2,3,0,0⟩] else []
    else
      if k < 238033 then
        if k = 238031 then [⟨3,2,0,3,4,2,0,0⟩] else []
      else
        if k = 238033 then [⟨2,4,0,2,3,3,0,0⟩,⟨3,0,3,4,3,0,0,1⟩,⟨3,2,0,4,2,3,0,0⟩] else []
  else
    if k < 238039 then
      if k < 238037 then
        if k = 238035 then [⟨2,3,3,0,2,4,0,0⟩,⟨3,0,4,3,2,0,2,0⟩] else []
      else
        if k = 238037 then [⟨3,2,2,0,4,3,0,0⟩,⟨4,0,2,2,3,3,0,0⟩] else []
    else
      if k < 238041 then
        if k = 238039 then [⟨1,4,3,3,0,0,3,0⟩,⟨2,3,3,0,4,0,2,0⟩,⟨2,4,0,3,3,0,2,0⟩,⟨3,3,0,1,4,3,0,0⟩,⟨4,1,0,3,3,3,0,0⟩] else []
      else
        if k = 238041 then [⟨2,2,4,3,0,0,3,0⟩,⟨3,3,0,2,2,4,0,0⟩] else []

def index1475Part57 (k : ℕ) : List Row :=
  if k < 238051 then
    if k < 238047 then
      if k < 238045 then
        if k = 238043 then [⟨2,3,2,4,0,0,3,0⟩,⟨3,3,1,0,3,4,0,0⟩,⟨4,0,2,3,3,0,2,0⟩] else []
      else
        if k = 238045 then [⟨3,1,3,4,0,0,3,0⟩,⟨3,3,0,2,4,0,2,0⟩] else []
    else
      if k < 238049 then
        if k = 238047 then [⟨2,3,4,0,2,0,3,0⟩] else []
      else
        if k = 238049 then [⟨3,3,0,4,0,2,2,0⟩,⟨4,0,3,3,0,2,2,0⟩] else []
  else
    if k < 238057 then
      if k < 238053 then
        if k = 238051 then [⟨2,4,3,0,0,3,2,0⟩,⟨3,3,0,4,0,3,0,1⟩,⟨3,3,0,4,1,0,3,0⟩,⟨3,4,0,0,3,3,1,0⟩,⟨4,0,3,3,0,3,0,1⟩,⟨4,0,3,3,1,0,3,0⟩] else []
      else
        if k = 238053 then [⟨2,3,4,0,3,0,0,2⟩,⟨3,2,4,0,0,3,2,0⟩] else []
    else
      if k < 238061 then
        if k = 238057 then [⟨3,3,0,4,2,0,0,2⟩,⟨3,4,0,1,3,0,3,0⟩,⟨3,4,0,2,0,3,2,0⟩,⟨4,0,3,3,2,0,0,2⟩,⟨4,1,3,0,3,0,3,0⟩,⟨4,2,0,3,2,0,3,0⟩] else []
      else
        if k = 238061 then [⟨3,3,2,0,4,0,0,2⟩,⟨3,3,2,2,0,0,4,0⟩,⟨4,3,0,0,3,2,2,0⟩] else []

def index1475Part58 (k : ℕ) : List Row :=
  if k < 238073 then
    if k < 238069 then
      if k < 238067 then
        if k = 238063 then [⟨3,3,3,0,1,0,4,0⟩,⟨4,2,0,3,3,0,0,2⟩,⟨4,3,0,0,3,3,0,1⟩] else []
      else
        if k = 238067 then [⟨3,4,0,3,0,2,0,2⟩,⟨4,3,0,2,0,2,3,0⟩] else []
    else
      if k < 238071 then
        if k = 238069 then [⟨2,4,3,2,0,0,0,3⟩] else []
      else
        if k = 238071 then [⟨3,2,4,2,0,0,0,3⟩] else []
  else
    if k < 238077 then
      if k < 238075 then
        if k = 238073 then [⟨3,4,2,0,0,3,0,2⟩] else []
      else
        if k = 238075 then [⟨4,1,3,3,0,0,0,3⟩,⟨4,2,3,0,0,3,0,2⟩,⟨4,3,0,3,0,0,3,1⟩] else []
    else
      if k < 238079 then
        if k = 238077 then [⟨3,3,4,0,0,0,2,2⟩] else []
      else
        if k = 238079 then [⟨3,3,4,0,0,1,0,3⟩,⟨3,4,2,0,2,0,0,3⟩] else []

def index1475Part59 (k : ℕ) : List Row :=
  if k < 239042 then
    if k < 239036 then
      if k < 238087 then
        if k = 238081 then [⟨4,2,3,0,2,0,0,3⟩,⟨4,3,0,3,1,0,0,3⟩] else []
      else
        if k = 238087 then [⟨3,4,3,0,0,0,1,3⟩] else []
    else
      if k < 239040 then
        if k = 239036 then [⟨0,3,3,4,3,1,0,0⟩] else []
      else
        if k = 239040 then [⟨0,3,4,3,2,2,0,0⟩] else []
  else
    if k < 239046 then
      if k < 239044 then
        if k = 239042 then [⟨0,3,4,3,3,0,1,0⟩] else []
      else
        if k = 239044 then [⟨0,4,3,2,3,2,0,0⟩] else []
    else
      if k < 239052 then
        if k = 239046 then [⟨0,4,3,3,1,3,0,0⟩] else []
      else
        if k = 239052 then [⟨0,4,3,3,3,0,0,1⟩] else []

def index1475Part60 (k : ℕ) : List Row :=
  if k < 239062 then
    if k < 239058 then
      if k < 239056 then
        if k = 239054 then [⟨1,3,3,3,0,4,0,0⟩,⟨1,3,4,0,3,3,0,0⟩,⟨3,0,2,4,3,2,0,0⟩] else []
      else
        if k = 239056 then [⟨2,3,0,3,4,2,0,0⟩,⟨3,0,3,2,4,2,0,0⟩] else []
    else
      if k < 239060 then
        if k = 239058 then [⟨2,3,0,4,2,3,0,0⟩] else []
      else
        if k = 239060 then [⟨3,0,4,1,3,3,0,0⟩] else []
  else
    if k < 239066 then
      if k < 239064 then
        if k = 239062 then [⟨2,3,2,0,4,3,0,0⟩] else []
      else
        if k = 239064 then [⟨3,0,3,3,4,0,0,1⟩,⟨3,0,3,4,2,0,2,0⟩,⟨3,1,3,0,4,3,0,0⟩] else []
    else
      if k < 239070 then
        if k = 239066 then [⟨1,3,4,3,0,0,3,0⟩,⟨3,0,4,2,3,0,2,0⟩,⟨3,0,4,3,0,3,1,0⟩,⟨4,0,1,3,3,3,0,0⟩] else []
      else
        if k = 239070 then [⟨2,2,3,4,0,0,3,0⟩,⟨3,2,0,4,3,0,2,0⟩,⟨3,2,2,0,3,4,0,0⟩] else []

def index1475Part61 (k : ℕ) : List Row :=
  if k < 239084 then
    if k < 239080 then
      if k < 239078 then
        if k = 239072 then [⟨3,3,0,1,3,4,0,0⟩] else []
      else
        if k = 239078 then [⟨2,3,4,0,0,3,2,0⟩,⟨3,3,0,3,0,4,1,0⟩] else []
    else
      if k < 239082 then
        if k = 239080 then [⟨2,4,2,0,3,0,3,0⟩] else []
      else
        if k = 239082 then [⟨4,0,3,2,2,0,3,0⟩] else []
  else
    if k < 239088 then
      if k < 239086 then
        if k = 239084 then [⟨3,3,0,4,0,1,3,0⟩,⟨4,0,3,3,0,1,3,0⟩] else []
      else
        if k = 239086 then [⟨2,4,3,0,0,2,3,0⟩,⟨3,4,0,0,3,2,2,0⟩] else []
    else
      if k < 239090 then
        if k = 239088 then [⟨3,2,3,0,4,0,0,2⟩,⟨3,2,3,2,0,0,4,0⟩,⟨3,2,4,0,0,2,3,0⟩,⟨3,4,0,0,3,3,0,1⟩,⟨4,0,3,2,3,0,0,2⟩,⟨4,2,0,2,3,0,3,0⟩,⟨4,2,0,3,0,3,2,0⟩] else []
      else
        if k = 239090 then [⟨3,3,1,3,0,0,4,0⟩] else []

def index1475Part62 (k : ℕ) : List Row :=
  if k < 239100 then
    if k < 239096 then
      if k < 239094 then
        if k = 239092 then [⟨3,4,0,2,0,2,3,0⟩] else []
      else
        if k = 239094 then [⟨4,3,0,0,2,3,2,0⟩] else []
    else
      if k < 239098 then
        if k = 239096 then [⟨2,3,4,2,0,0,0,3⟩,⟨3,3,3,0,0,1,4,0⟩,⟨4,3,0,0,3,1,3,0⟩] else []
      else
        if k = 239098 then [⟨2,4,2,3,0,0,0,3⟩] else []
  else
    if k < 239106 then
      if k < 239102 then
        if k = 239100 then [⟨3,4,0,3,0,0,3,1⟩] else []
      else
        if k = 239102 then [⟨3,3,1,4,0,0,0,3⟩,⟨4,3,1,0,0,3,3,0⟩] else []
    else
      if k < 239112 then
        if k = 239106 then [⟨3,4,0,3,1,0,0,3⟩,⟨4,3,0,2,0,3,0,2⟩] else []
      else
        if k = 239112 then [⟨4,3,0,2,2,0,0,3⟩,⟨4,3,0,3,0,0,2,2⟩] else []

def index1475Part63 (k : ℕ) : List Row :=
  if k < 240071 then
    if k < 240067 then
      if k < 239120 then
        if k = 239114 then [⟨3,3,4,0,0,0,1,3⟩,⟨4,3,0,3,0,1,0,3⟩,⟨4,3,1,0,3,0,0,3⟩] else []
      else
        if k = 239120 then [⟨4,3,2,0,0,2,0,3⟩] else []
    else
      if k < 240069 then
        if k = 240067 then [⟨0,3,3,3,4,1,0,0⟩] else []
      else
        if k = 240069 then [⟨0,3,3,4,2,2,0,0⟩] else []
  else
    if k < 240077 then
      if k < 240073 then
        if k = 240071 then [⟨0,3,3,4,3,0,1,0⟩,⟨0,3,4,2,3,2,0,0⟩] else []
      else
        if k = 240073 then [⟨0,3,4,3,1,3,0,0⟩,⟨0,4,2,3,3,2,0,0⟩] else []
    else
      if k < 240079 then
        if k = 240077 then [⟨0,4,3,2,2,3,0,0⟩,⟨2,0,4,3,3,2,0,0⟩] else []
      else
        if k = 240079 then [⟨0,3,4,3,3,0,0,1⟩] else []

def index1475Part64 (k : ℕ) : List Row :=
  if k < 240091 then
    if k < 240087 then
      if k < 240085 then
        if k = 240083 then [⟨0,4,3,3,2,0,2,0⟩] else []
      else
        if k = 240085 then [⟨3,0,2,3,4,2,0,0⟩] else []
    else
      if k < 240089 then
        if k = 240087 then [⟨3,0,2,4,2,3,0,0⟩] else []
      else
        if k = 240089 then [⟨2,2,3,0,4,3,0,0⟩] else []
  else
    if k < 240097 then
      if k < 240095 then
        if k = 240091 then [⟨3,0,3,3,1,4,0,0⟩] else []
      else
        if k = 240095 then [⟨1,3,3,4,0,0,3,0⟩,⟨2,3,0,4,3,0,2,0⟩,⟨2,3,2,0,3,4,0,0⟩,⟨3,0,3,4,0,3,1,0⟩,⟨3,2,0,2,4,3,0,0⟩] else []
    else
      if k < 240101 then
        if k = 240097 then [⟨3,1,3,0,3,4,0,0⟩,⟨3,2,0,3,2,4,0,0⟩] else []
      else
        if k = 240101 then [⟨3,0,4,3,0,2,2,0⟩,⟨3,2,0,3,4,0,2,0⟩] else []

def index1475Part65 (k : ℕ) : List Row :=
  if k < 240113 then
    if k < 240109 then
      if k < 240107 then
        if k = 240103 then [⟨3,0,4,3,0,3,0,1⟩,⟨3,0,4,3,1,0,3,0⟩] else []
      else
        if k = 240107 then [⟨2,4,0,3,2,0,3,0⟩,⟨4,0,3,0,3,3,1,0⟩] else []
    else
      if k < 240111 then
        if k = 240109 then [⟨3,0,4,3,2,0,0,2⟩,⟨3,1,4,0,3,0,3,0⟩] else []
      else
        if k = 240111 then [⟨4,0,2,3,2,0,3,0⟩] else []
  else
    if k < 240117 then
      if k < 240115 then
        if k = 240113 then [⟨2,3,3,0,4,0,0,2⟩,⟨2,3,3,2,0,0,4,0⟩,⟨2,3,4,0,0,2,3,0⟩,⟨2,4,0,3,3,0,0,2⟩,⟨4,0,3,1,3,0,3,0⟩,⟨4,0,3,2,0,3,2,0⟩] else []
      else
        if k = 240115 then [⟨3,3,0,3,0,4,0,1⟩,⟨3,3,1,0,4,0,3,0⟩] else []
    else
      if k < 240119 then
        if k = 240117 then [⟨3,2,2,3,0,0,4,0⟩,⟨4,0,2,3,3,0,0,2⟩] else []
      else
        if k = 240119 then [⟨3,3,0,2,4,0,0,2⟩,⟨3,3,2,0,0,4,2,0⟩,⟨3,4,0,0,2,3,2,0⟩] else []

def index1475Part66 (k : ℕ) : List Row :=
  if k < 240129 then
    if k < 240125 then
      if k < 240123 then
        if k = 240121 then [⟨3,4,0,0,3,1,3,0⟩] else []
      else
        if k = 240123 then [⟨3,3,0,4,0,2,0,2⟩,⟨3,3,2,0,2,0,4,0⟩,⟨4,0,3,3,0,2,0,2⟩,⟨4,2,0,3,0,2,3,0⟩] else []
    else
      if k < 240127 then
        if k = 240125 then [⟨2,4,3,0,0,3,0,2⟩] else []
      else
        if k = 240127 then [⟨3,1,4,3,0,0,0,3⟩,⟨3,2,4,0,0,3,0,2⟩,⟨3,4,1,0,0,3,3,0⟩] else []
  else
    if k < 240133 then
      if k < 240131 then
        if k = 240129 then [⟨3,2,2,4,0,0,0,3⟩,⟨4,2,2,0,0,3,3,0⟩,⟨4,3,0,0,2,2,3,0⟩] else []
      else
        if k = 240131 then [⟨2,4,3,0,2,0,0,3⟩,⟨3,4,0,2,0,3,0,2⟩,⟨4,3,0,1,0,3,3,0⟩] else []
    else
      if k < 240135 then
        if k = 240133 then [⟨3,2,4,0,2,0,0,3⟩] else []
      else
        if k = 240135 then [⟨4,3,0,0,3,2,0,2⟩] else []

def index1475Part67 (k : ℕ) : List Row :=
  if k < 240145 then
    if k < 240141 then
      if k < 240139 then
        if k = 240137 then [⟨3,4,0,2,2,0,0,3⟩,⟨3,4,0,3,0,0,2,2⟩] else []
      else
        if k = 240139 then [⟨3,4,0,3,0,1,0,3⟩,⟨3,4,1,0,3,0,0,3⟩] else []
    else
      if k < 240143 then
        if k = 240141 then [⟨4,2,2,0,3,0,0,3⟩] else []
      else
        if k = 240143 then [⟨4,3,0,1,3,0,0,3⟩] else []
  else
    if k < 240149 then
      if k < 240147 then
        if k = 240145 then [⟨3,4,2,0,0,2,0,3⟩] else []
      else
        if k = 240147 then [⟨4,2,3,0,0,2,0,3⟩] else []
    else
      if k < 240153 then
        if k = 240149 then [⟨4,3,0,3,0,0,1,3⟩] else []
      else
        if k = 240153 then [⟨4,3,2,0,0,0,3,2⟩] else []

def index1475Part68 (k : ℕ) : List Row :=
  if k < 241110 then
    if k < 241106 then
      if k < 241104 then
        if k = 241102 then [⟨0,3,3,3,4,0,1,0⟩,⟨0,3,3,4,1,3,0,0⟩] else []
      else
        if k = 241104 then [⟨0,3,4,2,2,3,0,0⟩] else []
    else
      if k < 241108 then
        if k = 241106 then [⟨0,4,2,3,2,3,0,0⟩,⟨2,0,3,4,3,2,0,0⟩] else []
      else
        if k = 241108 then [⟨0,3,3,4,3,0,0,1⟩,⟨0,4,3,1,3,3,0,0⟩] else []
  else
    if k < 241120 then
      if k < 241114 then
        if k = 241110 then [⟨0,3,4,3,2,0,2,0⟩,⟨2,0,4,3,2,3,0,0⟩] else []
      else
        if k = 241114 then [⟨0,4,3,2,3,0,2,0⟩,⟨0,4,3,3,0,3,1,0⟩,⟨1,3,3,0,4,3,0,0⟩,⟨1,4,0,3,3,3,0,0⟩] else []
    else
      if k < 241122 then
        if k = 241120 then [⟨2,3,0,2,4,3,0,0⟩,⟨3,0,3,1,4,3,0,0⟩,⟨3,1,0,4,3,3,0,0⟩] else []
      else
        if k = 241122 then [⟨2,2,3,0,3,4,0,0⟩,⟨2,3,0,3,2,4,0,0⟩,⟨3,0,3,2,2,4,0,0⟩] else []

def index1475Part69 (k : ℕ) : List Row :=
  if k < 241132 then
    if k < 241128 then
      if k < 241126 then
        if k = 241124 then [⟨3,0,2,4,3,0,2,0⟩] else []
      else
        if k = 241126 then [⟨2,3,0,3,4,0,2,0⟩,⟨3,0,3,2,4,0,2,0⟩] else []
    else
      if k < 241130 then
        if k = 241128 then [⟨3,2,0,2,3,4,0,0⟩] else []
      else
        if k = 241130 then [⟨3,0,3,4,0,2,2,0⟩] else []
  else
    if k < 241136 then
      if k < 241134 then
        if k = 241132 then [⟨1,4,3,0,3,0,3,0⟩,⟨3,0,3,4,0,3,0,1⟩,⟨3,0,3,4,1,0,3,0⟩] else []
      else
        if k = 241134 then [⟨2,2,4,0,3,0,3,0⟩,⟨3,0,4,2,2,0,3,0⟩] else []
    else
      if k < 241138 then
        if k = 241136 then [⟨3,0,4,3,0,1,3,0⟩] else []
      else
        if k = 241138 then [⟨2,4,0,2,3,0,3,0⟩,⟨2,4,0,3,0,3,2,0⟩,⟨3,0,3,4,2,0,0,2⟩,⟨3,2,0,4,2,0,3,0⟩,⟨3,3,0,0,4,3,1,0⟩] else []

def index1475Part70 (k : ℕ) : List Row :=
  if k < 241148 then
    if k < 241144 then
      if k < 241142 then
        if k = 241140 then [⟨3,0,4,2,3,0,0,2⟩] else []
      else
        if k = 241142 then [⟨2,3,2,3,0,0,4,0⟩,⟨3,2,2,0,4,0,3,0⟩,⟨4,0,2,2,3,0,3,0⟩,⟨4,0,2,3,0,3,2,0⟩,⟨4,0,3,0,3,2,2,0⟩] else []
    else
      if k < 241146 then
        if k = 241144 then [⟨3,1,3,3,0,0,4,0⟩,⟨3,2,0,4,3,0,0,2⟩,⟨3,3,0,1,4,0,3,0⟩,⟨4,0,3,0,3,3,0,1⟩,⟨4,1,0,3,3,0,3,0⟩] else []
      else
        if k = 241146 then [⟨3,2,3,0,0,4,2,0⟩] else []
  else
    if k < 241152 then
      if k < 241150 then
        if k = 241148 then [⟨4,0,3,2,0,2,3,0⟩] else []
      else
        if k = 241150 then [⟨1,4,3,3,0,0,0,3⟩,⟨3,2,3,0,2,0,4,0⟩,⟨3,3,0,3,1,0,4,0⟩] else []
    else
      if k < 241154 then
        if k = 241152 then [⟨2,2,4,3,0,0,0,3⟩,⟨2,3,4,0,0,3,0,2⟩] else []
      else
        if k = 241154 then [⟨2,3,2,4,0,0,0,3⟩,⟨3,4,0,0,2,2,3,0⟩] else []

def index1475Part71 (k : ℕ) : List Row :=
  if k < 241168 then
    if k < 241160 then
      if k < 241158 then
        if k = 241156 then [⟨3,1,3,4,0,0,0,3⟩,⟨3,3,0,4,0,0,3,1⟩,⟨3,4,0,1,0,3,3,0⟩,⟨4,0,3,3,0,0,3,1⟩,⟨4,1,3,0,0,3,3,0⟩] else []
      else
        if k = 241158 then [⟨2,3,4,0,2,0,0,3⟩] else []
    else
      if k < 241162 then
        if k = 241160 then [⟨3,4,0,0,3,2,0,2⟩] else []
      else
        if k = 241162 then [⟨3,3,0,4,1,0,0,3⟩,⟨4,0,3,3,1,0,0,3⟩,⟨4,2,0,3,0,3,0,2⟩,⟨4,3,0,0,1,3,3,0⟩] else []
  else
    if k < 241178 then
      if k < 241174 then
        if k = 241168 then [⟨3,3,3,0,0,0,4,1⟩,⟨3,4,0,1,3,0,0,3⟩,⟨4,1,3,0,3,0,0,3⟩,⟨4,2,0,3,2,0,0,3⟩,⟨4,3,0,0,2,3,0,2⟩,⟨4,3,0,0,3,0,3,1⟩] else []
      else
        if k = 241174 then [⟨3,4,0,3,0,0,1,3⟩] else []
    else
      if k < 241180 then
        if k = 241178 then [⟨3,4,2,0,0,0,3,2⟩,⟨4,3,0,2,0,2,0,3⟩] else []
      else
        if k = 241180 then [⟨3,3,3,1,0,0,0,4⟩,⟨4,2,3,0,0,0,3,2⟩] else []

def index1475Part72 (k : ℕ) : List Row :=
  if k < 242135 then
    if k < 242129 then
      if k < 242127 then
        if k = 241190 then [⟨4,3,2,0,0,0,2,3⟩] else []
      else
        if k = 242127 then [⟨0,2,4,3,3,2,0,0⟩] else []
    else
      if k < 242131 then
        if k = 242129 then [⟨0,3,2,4,3,2,0,0⟩] else []
      else
        if k = 242131 then [⟨0,3,3,2,4,2,0,0⟩] else []
  else
    if k < 242139 then
      if k < 242137 then
        if k = 242135 then [⟨0,3,4,1,3,3,0,0⟩] else []
      else
        if k = 242137 then [⟨0,4,2,2,3,3,0,0⟩,⟨2,0,3,3,4,2,0,0⟩] else []
    else
      if k < 242141 then
        if k = 242139 then [⟨0,3,3,3,4,0,0,1⟩,⟨0,3,3,4,2,0,2,0⟩,⟨2,0,3,4,2,3,0,0⟩] else []
      else
        if k = 242141 then [⟨0,3,4,2,3,0,2,0⟩,⟨0,3,4,3,0,3,1,0⟩,⟨2,0,4,2,3,3,0,0⟩] else []

def index1475Part73 (k : ℕ) : List Row :=
  if k < 242151 then
    if k < 242147 then
      if k < 242145 then
        if k = 242143 then [⟨0,4,2,3,3,0,2,0⟩] else []
      else
        if k = 242145 then [⟨2,2,0,4,3,3,0,0⟩] else []
    else
      if k < 242149 then
        if k = 242147 then [⟨1,3,3,0,3,4,0,0⟩,⟨2,0,4,3,3,0,2,0⟩,⟨3,0,1,4,3,3,0,0⟩] else []
      else
        if k = 242149 then [⟨0,4,3,3,0,2,2,0⟩,⟨3,0,2,2,4,3,0,0⟩] else []
  else
    if k < 242155 then
      if k < 242153 then
        if k = 242151 then [⟨0,4,3,3,0,3,0,1⟩,⟨0,4,3,3,1,0,3,0⟩,⟨3,0,2,3,2,4,0,0⟩,⟨3,1,0,3,4,3,0,0⟩] else []
      else
        if k = 242153 then [⟨2,3,0,2,3,4,0,0⟩,⟨3,0,3,1,3,4,0,0⟩] else []
    else
      if k < 242157 then
        if k = 242155 then [⟨3,0,2,3,4,0,2,0⟩] else []
      else
        if k = 242157 then [⟨0,4,3,3,2,0,0,2⟩] else []

def index1475Part74 (k : ℕ) : List Row :=
  if k < 242169 then
    if k < 242165 then
      if k < 242163 then
        if k = 242159 then [⟨1,3,4,0,3,0,3,0⟩,⟨3,0,3,3,0,4,1,0⟩,⟨3,0,4,0,3,3,1,0⟩] else []
      else
        if k = 242163 then [⟨2,3,0,4,2,0,3,0⟩] else []
    else
      if k < 242167 then
        if k = 242165 then [⟨3,0,3,4,0,1,3,0⟩,⟨3,0,4,1,3,0,3,0⟩,⟨3,0,4,2,0,3,2,0⟩] else []
      else
        if k = 242167 then [⟨2,3,2,0,4,0,3,0⟩] else []
  else
    if k < 242173 then
      if k < 242171 then
        if k = 242169 then [⟨2,2,3,3,0,0,4,0⟩,⟨2,3,0,4,3,0,0,2⟩,⟨3,1,3,0,4,0,3,0⟩,⟨3,2,0,4,0,3,2,0⟩] else []
      else
        if k = 242171 then [⟨2,3,3,0,0,4,2,0⟩,⟨3,3,0,0,3,4,1,0⟩,⟨4,0,1,3,3,0,3,0⟩] else []
    else
      if k < 242175 then
        if k = 242173 then [⟨2,4,0,3,0,2,3,0⟩,⟨3,3,0,0,4,2,2,0⟩] else []
      else
        if k = 242175 then [⟨2,3,3,0,2,0,4,0⟩,⟨3,0,4,3,0,2,0,2⟩,⟨3,2,0,3,4,0,0,2⟩,⟨3,3,0,0,4,3,0,1⟩,⟨4,0,3,0,2,3,2,0⟩] else []

def index1475Part75 (k : ℕ) : List Row :=
  if k < 242187 then
    if k < 242181 then
      if k < 242179 then
        if k = 242177 then [⟨1,3,4,3,0,0,0,3⟩,⟨3,3,0,2,0,4,2,0⟩,⟨4,0,2,3,0,2,3,0⟩,⟨4,0,3,0,3,1,3,0⟩] else []
      else
        if k = 242179 then [⟨2,4,2,0,0,3,3,0⟩] else []
    else
      if k < 242183 then
        if k = 242181 then [⟨2,2,3,4,0,0,0,3⟩,⟨3,3,0,2,2,0,4,0⟩,⟨4,2,0,0,3,3,2,0⟩] else []
      else
        if k = 242183 then [⟨3,3,0,3,0,1,4,0⟩,⟨3,3,1,0,3,0,4,0⟩] else []
  else
    if k < 242191 then
      if k < 242189 then
        if k = 242187 then [⟨3,4,0,0,1,3,3,0⟩,⟨4,0,3,2,0,3,0,2⟩,⟨4,2,0,2,0,3,3,0⟩] else []
      else
        if k = 242189 then [⟨3,3,2,0,0,2,4,0⟩] else []
    else
      if k < 242193 then
        if k = 242191 then [⟨2,4,2,0,3,0,0,3⟩] else []
      else
        if k = 242193 then [⟨3,3,0,4,0,0,2,2⟩,⟨3,3,2,0,0,4,0,2⟩,⟨3,4,0,0,2,3,0,2⟩,⟨3,4,0,0,3,0,3,1⟩,⟨4,0,3,2,2,0,0,3⟩,⟨4,0,3,3,0,0,2,2⟩] else []

def index1475Part76 (k : ℕ) : List Row :=
  if k < 242205 then
    if k < 242199 then
      if k < 242197 then
        if k = 242195 then [⟨3,3,0,4,0,1,0,3⟩,⟨4,0,3,3,0,1,0,3⟩] else []
      else
        if k = 242197 then [⟨2,4,3,0,0,2,0,3⟩] else []
    else
      if k < 242203 then
        if k = 242199 then [⟨3,2,4,0,0,2,0,3⟩,⟨4,2,0,2,3,0,0,3⟩] else []
      else
        if k = 242203 then [⟨3,4,0,2,0,2,0,3⟩] else []
  else
    if k < 242209 then
      if k < 242207 then
        if k = 242205 then [⟨4,3,0,0,3,0,2,2⟩] else []
      else
        if k = 242207 then [⟨4,3,0,0,3,1,0,3⟩] else []
    else
      if k < 242211 then
        if k = 242209 then [⟨3,3,2,2,0,0,0,4⟩] else []
      else
        if k = 242211 then [⟨3,3,3,0,1,0,0,4⟩,⟨4,3,0,2,0,0,3,2⟩] else []

def index1475Part77 (k : ℕ) : List Row :=
  if k < 243160 then
    if k < 242217 then
      if k < 242215 then
        if k = 242213 then [⟨4,3,1,0,0,3,0,3⟩] else []
      else
        if k = 242215 then [⟨3,4,2,0,0,0,2,3⟩] else []
    else
      if k < 243156 then
        if k = 242217 then [⟨4,2,3,0,0,0,2,3⟩] else []
      else
        if k = 243156 then [⟨0,2,3,4,3,2,0,0⟩] else []
  else
    if k < 243166 then
      if k < 243162 then
        if k = 243160 then [⟨0,2,4,3,2,3,0,0⟩,⟨0,3,2,3,4,2,0,0⟩] else []
      else
        if k = 243162 then [⟨0,3,2,4,2,3,0,0⟩] else []
    else
      if k < 243170 then
        if k = 243166 then [⟨0,3,3,3,1,4,0,0⟩,⟨0,4,1,3,3,3,0,0⟩] else []
      else
        if k = 243170 then [⟨0,3,3,4,0,3,1,0⟩,⟨1,3,0,4,3,3,0,0⟩] else []

def index1475Part78 (k : ℕ) : List Row :=
  if k < 243188 then
    if k < 243182 then
      if k < 243178 then
        if k = 243176 then [⟨0,3,4,3,0,2,2,0⟩,⟨2,0,3,4,3,0,2,0⟩,⟨2,2,0,3,4,3,0,0⟩] else []
      else
        if k = 243178 then [⟨0,3,4,3,0,3,0,1⟩,⟨0,3,4,3,1,0,3,0⟩,⟨3,0,1,3,4,3,0,0⟩] else []
    else
      if k < 243184 then
        if k = 243182 then [⟨0,4,3,2,2,0,3,0⟩,⟨3,0,2,2,3,4,0,0⟩] else []
      else
        if k = 243184 then [⟨0,3,4,3,2,0,0,2⟩,⟨0,4,3,3,0,1,3,0⟩,⟨3,1,0,3,3,4,0,0⟩] else []
  else
    if k < 243194 then
      if k < 243192 then
        if k = 243188 then [⟨0,4,3,2,3,0,0,2⟩] else []
      else
        if k = 243192 then [⟨3,0,2,4,2,0,3,0⟩] else []
    else
      if k < 243196 then
        if k = 243194 then [⟨1,3,3,3,0,0,4,0⟩,⟨2,2,3,0,4,0,3,0⟩,⟨2,3,0,4,0,3,2,0⟩,⟨3,0,4,0,3,2,2,0⟩,⟨4,0,0,3,3,3,1,0⟩] else []
      else
        if k = 243196 then [⟨3,0,3,3,0,4,0,1⟩,⟨3,0,4,0,3,3,0,1⟩] else []

def index1475Part79 (k : ℕ) : List Row :=
  if k < 243208 then
    if k < 243204 then
      if k < 243200 then
        if k = 243198 then [⟨3,0,2,4,3,0,0,2⟩] else []
      else
        if k = 243200 then [⟨2,3,0,3,4,0,0,2⟩,⟨3,0,3,2,4,0,0,2⟩,⟨3,0,4,2,0,2,3,0⟩,⟨3,2,0,2,4,0,3,0⟩] else []
    else
      if k < 243206 then
        if k = 243204 then [⟨3,0,3,4,0,2,0,2⟩,⟨3,2,0,4,0,2,3,0⟩] else []
      else
        if k = 243206 then [⟨1,3,3,4,0,0,0,3⟩] else []
  else
    if k < 243212 then
      if k < 243210 then
        if k = 243208 then [⟨3,0,4,3,0,0,3,1⟩,⟨3,1,4,0,0,3,3,0⟩,⟨3,3,0,0,3,4,0,1⟩,⟨3,3,0,0,4,1,3,0⟩] else []
      else
        if k = 243210 then [⟨3,2,2,0,3,0,4,0⟩,⟨4,0,3,0,2,2,3,0⟩] else []
    else
      if k < 243214 then
        if k = 243212 then [⟨2,4,0,3,0,3,0,2⟩,⟨3,3,0,1,3,0,4,0⟩,⟨4,0,3,1,0,3,3,0⟩] else []
      else
        if k = 243214 then [⟨3,0,4,3,1,0,0,3⟩] else []

def index1475Part80 (k : ℕ) : List Row :=
  if k < 243224 then
    if k < 243220 then
      if k < 243218 then
        if k = 243216 then [⟨3,2,3,0,0,2,4,0⟩,⟨4,0,2,3,0,3,0,2⟩,⟨4,0,3,0,3,2,0,2⟩,⟨4,2,0,0,3,2,3,0⟩] else []
      else
        if k = 243218 then [⟨2,4,0,3,2,0,0,3⟩] else []
    else
      if k < 243222 then
        if k = 243220 then [⟨3,1,4,0,3,0,0,3⟩,⟨3,2,3,0,0,4,0,2⟩] else []
      else
        if k = 243222 then [⟨4,0,2,3,2,0,0,3⟩] else []
  else
    if k < 243230 then
      if k < 243226 then
        if k = 243224 then [⟨2,3,4,0,0,2,0,3⟩,⟨4,0,3,1,3,0,0,3⟩] else []
      else
        if k = 243226 then [⟨3,3,1,0,4,0,0,3⟩] else []
    else
      if k < 243232 then
        if k = 243230 then [⟨2,4,3,0,0,0,3,2⟩,⟨3,3,0,4,0,0,1,3⟩,⟨3,4,0,0,3,0,2,2⟩,⟨4,0,3,3,0,0,1,3⟩] else []
      else
        if k = 243232 then [⟨3,2,4,0,0,0,3,2⟩,⟨3,4,0,0,3,1,0,3⟩] else []

def index1475Part81 (k : ℕ) : List Row :=
  if k < 243242 then
    if k < 243238 then
      if k < 243236 then
        if k = 243234 then [⟨4,2,0,3,0,2,0,3⟩] else []
      else
        if k = 243236 then [⟨3,2,3,2,0,0,0,4⟩,⟨3,4,0,2,0,0,3,2⟩] else []
    else
      if k < 243240 then
        if k = 243238 then [⟨3,3,1,3,0,0,0,4⟩,⟨3,4,1,0,0,3,0,3⟩] else []
      else
        if k = 243240 then [⟨4,2,2,0,0,3,0,3⟩,⟨4,3,0,0,2,2,0,3⟩] else []
  else
    if k < 243248 then
      if k < 243244 then
        if k = 243242 then [⟨4,3,0,0,3,0,1,3⟩,⟨4,3,0,1,0,3,0,3⟩] else []
      else
        if k = 243244 then [⟨3,3,3,0,0,1,0,4⟩] else []
    else
      if k < 244187 then
        if k = 243248 then [⟨4,3,0,2,0,0,2,3⟩] else []
      else
        if k = 244187 then [⟨0,2,3,3,4,2,0,0⟩] else []

def index1475Part82 (k : ℕ) : List Row :=
  if k < 244199 then
    if k < 244195 then
      if k < 244191 then
        if k = 244189 then [⟨0,2,3,4,2,3,0,0⟩] else []
      else
        if k = 244191 then [⟨0,2,4,2,3,3,0,0⟩] else []
    else
      if k < 244197 then
        if k = 244195 then [⟨0,3,3,1,4,3,0,0⟩] else []
      else
        if k = 244197 then [⟨0,2,4,3,3,0,2,0⟩,⟨0,3,3,2,2,4,0,0⟩] else []
  else
    if k < 244203 then
      if k < 244201 then
        if k = 244199 then [⟨0,3,2,4,3,0,2,0⟩,⟨2,0,2,4,3,3,0,0⟩] else []
      else
        if k = 244201 then [⟨0,3,3,2,4,0,2,0⟩,⟨1,3,0,3,4,3,0,0⟩,⟨2,0,3,2,4,3,0,0⟩] else []
    else
      if k < 244205 then
        if k = 244203 then [⟨2,0,3,3,2,4,0,0⟩] else []
      else
        if k = 244205 then [⟨0,3,3,4,0,2,2,0⟩] else []

def index1475Part83 (k : ℕ) : List Row :=
  if k < 244215 then
    if k < 244211 then
      if k < 244209 then
        if k = 244207 then [⟨0,3,3,4,0,3,0,1⟩,⟨0,3,3,4,1,0,3,0⟩,⟨0,4,3,0,3,3,1,0⟩,⟨2,0,3,3,4,0,2,0⟩] else []
      else
        if k = 244209 then [⟨0,3,4,2,2,0,3,0⟩,⟨2,2,0,3,3,4,0,0⟩] else []
    else
      if k < 244213 then
        if k = 244211 then [⟨0,3,4,3,0,1,3,0⟩,⟨0,4,2,3,2,0,3,0⟩,⟨3,0,1,3,3,4,0,0⟩] else []
      else
        if k = 244213 then [⟨0,3,3,4,2,0,0,2⟩,⟨0,4,3,1,3,0,3,0⟩,⟨0,4,3,2,0,3,2,0⟩] else []
  else
    if k < 244219 then
      if k < 244217 then
        if k = 244215 then [⟨0,3,4,2,3,0,0,2⟩,⟨2,0,4,3,2,0,3,0⟩] else []
      else
        if k = 244217 then [⟨0,4,2,3,3,0,0,2⟩] else []
    else
      if k < 244221 then
        if k = 244219 then [⟨1,3,3,0,4,0,3,0⟩,⟨1,4,0,3,3,0,3,0⟩,⟨3,0,3,0,4,3,1,0⟩] else []
      else
        if k = 244221 then [⟨2,0,4,3,3,0,0,2⟩] else []

def index1475Part84 (k : ℕ) : List Row :=
  if k < 244231 then
    if k < 244227 then
      if k < 244225 then
        if k = 244223 then [⟨0,4,3,3,0,2,0,2⟩,⟨3,0,2,4,0,3,2,0⟩] else []
      else
        if k = 244225 then [⟨2,3,0,2,4,0,3,0⟩,⟨3,0,3,1,4,0,3,0⟩,⟨3,1,0,4,3,0,3,0⟩] else []
    else
      if k < 244229 then
        if k = 244227 then [⟨3,0,4,0,2,3,2,0⟩] else []
      else
        if k = 244229 then [⟨2,3,0,4,0,2,3,0⟩,⟨3,0,2,3,4,0,0,2⟩,⟨3,0,4,0,3,1,3,0⟩,⟨4,0,0,3,3,2,2,0⟩] else []
  else
    if k < 244235 then
      if k < 244233 then
        if k = 244231 then [⟨1,4,3,0,0,3,3,0⟩,⟨2,4,0,0,3,3,2,0⟩,⟨3,0,3,3,1,0,4,0⟩,⟨4,0,0,3,3,3,0,1⟩] else []
      else
        if k = 244233 then [⟨2,2,4,0,0,3,3,0⟩,⟨3,2,0,3,0,4,2,0⟩] else []
    else
      if k < 244237 then
        if k = 244235 then [⟨2,3,2,0,3,0,4,0⟩,⟨4,0,2,0,3,3,2,0⟩] else []
      else
        if k = 244237 then [⟨2,4,0,2,0,3,3,0⟩,⟨3,0,3,4,0,0,3,1⟩,⟨3,1,3,0,3,0,4,0⟩,⟨3,2,0,3,2,0,4,0⟩] else []

def index1475Part85 (k : ℕ) : List Row :=
  if k < 244247 then
    if k < 244243 then
      if k < 244241 then
        if k = 244239 then [⟨3,0,4,2,0,3,0,2⟩,⟨3,3,0,0,2,4,2,0⟩] else []
      else
        if k = 244241 then [⟨2,3,3,0,0,2,4,0⟩,⟨4,0,2,2,0,3,3,0⟩] else []
    else
      if k < 244245 then
        if k = 244243 then [⟨1,4,3,0,3,0,0,3⟩,⟨3,0,3,4,1,0,0,3⟩,⟨3,2,0,4,0,3,0,2⟩,⟨4,0,3,0,1,3,3,0⟩,⟨4,1,0,3,0,3,3,0⟩] else []
      else
        if k = 244245 then [⟨2,2,4,0,3,0,0,3⟩,⟨2,3,3,0,0,4,0,2⟩,⟨3,0,4,2,2,0,0,3⟩,⟨3,0,4,3,0,0,2,2⟩] else []
  else
    if k < 244251 then
      if k < 244249 then
        if k = 244247 then [⟨3,0,4,3,0,1,0,3⟩,⟨3,3,0,0,4,2,0,2⟩,⟨3,3,0,2,0,2,4,0⟩,⟨3,3,1,0,0,4,3,0⟩] else []
      else
        if k = 244249 then [⟨2,4,0,2,3,0,0,3⟩,⟨3,2,0,4,2,0,0,3⟩,⟨4,0,3,0,2,3,0,2⟩,⟨4,0,3,0,3,0,3,1⟩,⟨4,2,0,0,2,3,3,0⟩] else []
    else
      if k < 244253 then
        if k = 244251 then [⟨3,3,0,2,0,4,0,2⟩] else []
      else
        if k = 244253 then [⟨3,2,2,0,4,0,0,3⟩,⟨4,0,2,2,3,0,0,3⟩] else []

def index1475Part86 (k : ℕ) : List Row :=
  if k < 244265 then
    if k < 244259 then
      if k < 244257 then
        if k = 244255 then [⟨3,3,0,1,4,0,0,3⟩,⟨3,3,0,3,0,0,4,1⟩,⟨4,1,0,3,3,0,0,3⟩,⟨4,2,0,0,3,3,0,2⟩] else []
      else
        if k = 244257 then [⟨2,3,4,0,0,0,3,2⟩] else []
    else
      if k < 244261 then
        if k = 244259 then [⟨4,0,3,2,0,2,0,3⟩] else []
      else
        if k = 244261 then [⟨2,3,3,2,0,0,0,4⟩] else []
  else
    if k < 244269 then
      if k < 244267 then
        if k = 244265 then [⟨3,2,2,3,0,0,0,4⟩,⟨3,4,0,0,2,2,0,3⟩] else []
      else
        if k = 244267 then [⟨2,4,3,0,0,0,2,3⟩,⟨3,4,0,0,3,0,1,3⟩,⟨3,4,0,1,0,3,0,3⟩,⟨4,1,3,0,0,3,0,3⟩,⟨4,2,0,3,0,0,3,2⟩,⟨4,3,0,0,0,3,3,1⟩] else []
    else
      if k < 244271 then
        if k = 244269 then [⟨3,2,4,0,0,0,2,3⟩] else []
      else
        if k = 244271 then [⟨3,3,2,0,2,0,0,4⟩] else []

def index1475Part87 (k : ℕ) : List Row :=
  if k < 245226 then
    if k < 245222 then
      if k < 244279 then
        if k = 244273 then [⟨3,4,0,2,0,0,2,3⟩,⟨4,3,0,0,1,3,0,3⟩,⟨4,3,0,0,2,0,3,2⟩] else []
      else
        if k = 244279 then [⟨3,3,3,0,0,0,1,4⟩] else []
    else
      if k < 245224 then
        if k = 245222 then [⟨0,3,1,4,3,3,0,0⟩,⟨1,0,4,3,3,3,0,0⟩] else []
      else
        if k = 245224 then [⟨0,3,2,2,4,3,0,0⟩] else []
  else
    if k < 245230 then
      if k < 245228 then
        if k = 245226 then [⟨0,2,3,4,3,0,2,0⟩,⟨0,3,2,3,2,4,0,0⟩] else []
      else
        if k = 245228 then [⟨0,3,3,1,3,4,0,0⟩] else []
    else
      if k < 245234 then
        if k = 245230 then [⟨0,3,2,3,4,0,2,0⟩,⟨2,0,2,3,4,3,0,0⟩] else []
      else
        if k = 245234 then [⟨0,3,3,3,0,4,1,0⟩,⟨0,3,4,0,3,3,1,0⟩,⟨1,3,0,3,3,4,0,0⟩,⟨2,0,3,2,3,4,0,0⟩] else []

def index1475Part88 (k : ℕ) : List Row :=
  if k < 245248 then
    if k < 245244 then
      if k < 245242 then
        if k = 245240 then [⟨0,3,3,4,0,1,3,0⟩,⟨0,3,4,1,3,0,3,0⟩,⟨0,3,4,2,0,3,2,0⟩] else []
      else
        if k = 245242 then [⟨0,4,2,2,3,0,3,0⟩,⟨0,4,2,3,0,3,2,0⟩,⟨0,4,3,0,3,2,2,0⟩] else []
    else
      if k < 245246 then
        if k = 245244 then [⟨0,4,3,0,3,3,0,1⟩,⟨2,0,3,4,2,0,3,0⟩] else []
      else
        if k = 245246 then [⟨2,0,4,2,3,0,3,0⟩,⟨2,0,4,3,0,3,2,0⟩] else []
  else
    if k < 245252 then
      if k < 245250 then
        if k = 245248 then [⟨0,4,3,2,0,2,3,0⟩] else []
      else
        if k = 245250 then [⟨0,3,4,3,0,2,0,2⟩,⟨2,0,3,4,3,0,0,2⟩,⟨2,2,0,4,3,0,3,0⟩] else []
    else
      if k < 245254 then
        if k = 245252 then [⟨3,0,1,4,3,0,3,0⟩,⟨3,0,3,0,3,4,1,0⟩] else []
      else
        if k = 245254 then [⟨3,0,2,2,4,0,3,0⟩,⟨3,0,3,0,4,2,2,0⟩] else []

def index1475Part89 (k : ℕ) : List Row :=
  if k < 245266 then
    if k < 245262 then
      if k < 245258 then
        if k = 245256 then [⟨0,4,3,3,0,0,3,1⟩,⟨3,0,3,0,4,3,0,1⟩,⟨3,1,0,3,4,0,3,0⟩] else []
      else
        if k = 245258 then [⟨1,3,4,0,0,3,3,0⟩,⟨2,3,0,3,0,4,2,0⟩,⟨3,0,2,4,0,2,3,0⟩,⟨3,0,3,2,0,4,2,0⟩] else []
    else
      if k < 245264 then
        if k = 245262 then [⟨0,4,3,3,1,0,0,3⟩,⟨2,2,3,0,3,0,4,0⟩,⟨2,3,0,3,2,0,4,0⟩,⟨3,0,3,2,2,0,4,0⟩,⟨3,0,4,0,2,2,3,0⟩,⟨4,0,0,3,2,3,2,0⟩] else []
      else
        if k = 245264 then [⟨3,0,3,3,0,1,4,0⟩,⟨3,0,4,1,0,3,3,0⟩,⟨4,0,0,3,3,1,3,0⟩] else []
  else
    if k < 245270 then
      if k < 245268 then
        if k = 245266 then [⟨2,4,0,0,3,2,3,0⟩] else []
      else
        if k = 245268 then [⟨2,3,0,4,0,3,0,2⟩,⟨3,0,4,0,3,2,0,2⟩,⟨3,2,0,2,3,0,4,0⟩] else []
    else
      if k < 245274 then
        if k = 245270 then [⟨1,3,4,0,3,0,0,3⟩,⟨4,0,1,3,0,3,3,0⟩,⟨4,0,2,0,3,2,3,0⟩] else []
      else
        if k = 245274 then [⟨2,3,0,4,2,0,0,3⟩,⟨3,0,3,4,0,0,2,2⟩,⟨3,2,2,0,0,4,3,0⟩] else []

def index1475Part90 (k : ℕ) : List Row :=
  if k < 245284 then
    if k < 245280 then
      if k < 245278 then
        if k = 245276 then [⟨3,0,3,4,0,1,0,3⟩,⟨3,0,4,1,3,0,0,3⟩,⟨3,3,0,0,3,1,4,0⟩,⟨3,3,0,1,0,4,3,0⟩] else []
      else
        if k = 245278 then [⟨2,3,2,0,4,0,0,3⟩] else []
    else
      if k < 245282 then
        if k = 245280 then [⟨3,1,3,0,4,0,0,3⟩,⟨3,3,0,0,4,0,3,1⟩] else []
      else
        if k = 245282 then [⟨3,0,4,3,0,0,1,3⟩,⟨3,3,1,0,0,3,4,0⟩,⟨4,0,1,3,3,0,0,3⟩] else []
  else
    if k < 245288 then
      if k < 245286 then
        if k = 245284 then [⟨2,4,0,3,0,2,0,3⟩] else []
      else
        if k = 245286 then [⟨4,0,3,0,3,0,2,2⟩] else []
    else
      if k < 245290 then
        if k = 245288 then [⟨4,0,2,3,0,2,0,3⟩,⟨4,0,3,0,3,1,0,3⟩] else []
      else
        if k = 245290 then [⟨2,3,2,3,0,0,0,4⟩,⟨2,4,2,0,0,3,0,3⟩] else []

def index1475Part91 (k : ℕ) : List Row :=
  if k < 245310 then
    if k < 245298 then
      if k < 245294 then
        if k = 245292 then [⟨3,1,3,3,0,0,0,4⟩,⟨3,4,0,0,0,3,3,1⟩,⟨4,0,3,2,0,0,3,2⟩] else []
      else
        if k = 245294 then [⟨2,3,4,0,0,0,2,3⟩] else []
    else
      if k < 245304 then
        if k = 245298 then [⟨3,2,3,0,2,0,0,4⟩,⟨3,3,0,3,1,0,0,4⟩,⟨3,4,0,0,1,3,0,3⟩,⟨3,4,0,0,2,0,3,2⟩,⟨4,2,0,2,0,3,0,3⟩] else []
      else
        if k = 245304 then [⟨4,2,0,3,0,0,2,3⟩,⟨4,3,0,0,0,3,2,2⟩] else []
  else
    if k < 246247 then
      if k < 245318 then
        if k = 245310 then [⟨4,3,0,0,2,0,2,3⟩] else []
      else
        if k = 245318 then [⟨4,3,1,0,0,0,3,3⟩] else []
    else
      if k < 246249 then
        if k = 246247 then [⟨0,1,4,3,3,3,0,0⟩] else []
      else
        if k = 246249 then [⟨0,2,2,4,3,3,0,0⟩] else []

def index1475Part92 (k : ℕ) : List Row :=
  if k < 246265 then
    if k < 246257 then
      if k < 246253 then
        if k = 246251 then [⟨0,2,3,2,4,3,0,0⟩,⟨1,0,3,4,3,3,0,0⟩] else []
      else
        if k = 246253 then [⟨0,2,3,3,2,4,0,0⟩,⟨0,3,1,3,4,3,0,0⟩] else []
    else
      if k < 246263 then
        if k = 246257 then [⟨0,2,3,3,4,0,2,0⟩,⟨0,3,2,2,3,4,0,0⟩] else []
      else
        if k = 246263 then [⟨2,0,2,3,3,4,0,0⟩] else []
  else
    if k < 246269 then
      if k < 246267 then
        if k = 246265 then [⟨0,2,4,3,2,0,3,0⟩] else []
      else
        if k = 246267 then [⟨0,3,2,4,2,0,3,0⟩] else []
    else
      if k < 246271 then
        if k = 246269 then [⟨0,3,4,0,3,2,2,0⟩] else []
      else
        if k = 246271 then [⟨0,2,4,3,3,0,0,2⟩,⟨0,3,3,3,0,4,0,1⟩,⟨0,3,4,0,3,3,0,1⟩,⟨0,4,1,3,3,0,3,0⟩] else []

def index1475Part93 (k : ℕ) : List Row :=
  if k < 246281 then
    if k < 246277 then
      if k < 246275 then
        if k = 246273 then [⟨0,3,2,4,3,0,0,2⟩] else []
      else
        if k = 246275 then [⟨0,3,3,2,4,0,0,2⟩,⟨0,3,4,2,0,2,3,0⟩,⟨0,4,3,0,2,3,2,0⟩,⟨1,3,0,4,3,0,3,0⟩,⟨2,0,3,4,0,3,2,0⟩,⟨3,0,0,4,3,3,1,0⟩] else []
    else
      if k < 246279 then
        if k = 246277 then [⟨0,4,2,3,0,2,3,0⟩,⟨0,4,3,0,3,1,3,0⟩] else []
      else
        if k = 246279 then [⟨0,3,3,4,0,2,0,2⟩] else []
  else
    if k < 246287 then
      if k < 246283 then
        if k = 246281 then [⟨2,0,3,3,4,0,0,2⟩,⟨2,0,4,3,0,2,3,0⟩,⟨2,2,0,3,4,0,3,0⟩] else []
      else
        if k = 246283 then [⟨0,3,4,3,0,0,3,1⟩,⟨3,0,1,3,4,0,3,0⟩] else []
    else
      if k < 246289 then
        if k = 246287 then [⟨0,4,3,2,0,3,0,2⟩,⟨1,3,3,0,3,0,4,0⟩,⟨3,0,2,3,0,4,2,0⟩] else []
      else
        if k = 246289 then [⟨0,3,4,3,1,0,0,3⟩,⟨3,0,3,0,3,4,0,1⟩,⟨3,0,3,0,4,1,3,0⟩] else []

def index1475Part94 (k : ℕ) : List Row :=
  if k < 246299 then
    if k < 246295 then
      if k < 246293 then
        if k = 246291 then [⟨3,0,2,3,2,0,4,0⟩] else []
      else
        if k = 246293 then [⟨0,4,3,2,2,0,0,3⟩,⟨0,4,3,3,0,0,2,2⟩,⟨2,3,0,2,3,0,4,0⟩,⟨3,0,3,1,3,0,4,0⟩,⟨3,2,0,0,4,3,2,0⟩,⟨4,0,0,2,3,3,2,0⟩] else []
    else
      if k < 246297 then
        if k = 246295 then [⟨0,4,3,3,0,1,0,3⟩,⟨3,0,4,0,1,3,3,0⟩] else []
      else
        if k = 246297 then [⟨3,0,2,4,0,3,0,2⟩,⟨4,0,0,3,2,2,3,0⟩] else []
  else
    if k < 246303 then
      if k < 246301 then
        if k = 246299 then [⟨2,3,2,0,0,4,3,0⟩,⟨2,4,0,0,2,3,3,0⟩] else []
      else
        if k = 246301 then [⟨3,0,4,0,2,3,0,2⟩,⟨3,0,4,0,3,0,3,1⟩,⟨3,1,3,0,0,4,3,0⟩] else []
    else
      if k < 246305 then
        if k = 246303 then [⟨3,0,2,4,2,0,0,3⟩,⟨3,2,0,3,0,2,4,0⟩,⟨4,0,0,3,3,2,0,2⟩,⟨4,0,2,0,2,3,3,0⟩] else []
      else
        if k = 246305 then [⟨2,2,3,0,4,0,0,3⟩,⟨2,4,0,0,3,3,0,2⟩] else []

def index1475Part95 (k : ℕ) : List Row :=
  if k < 246315 then
    if k < 246311 then
      if k < 246309 then
        if k = 246307 then [⟨3,2,0,3,0,4,0,2⟩,⟨3,3,0,0,1,4,3,0⟩] else []
      else
        if k = 246309 then [⟨3,2,2,0,0,3,4,0⟩,⟨3,3,0,0,2,2,4,0⟩,⟨4,0,2,0,3,3,0,2⟩] else []
    else
      if k < 246313 then
        if k = 246311 then [⟨3,0,3,4,0,0,1,3⟩,⟨3,0,4,2,0,2,0,3⟩,⟨3,2,0,2,4,0,0,3⟩,⟨3,3,0,1,0,3,4,0⟩] else []
      else
        if k = 246313 then [⟨3,3,0,0,2,4,0,2⟩] else []
  else
    if k < 246319 then
      if k < 246317 then
        if k = 246315 then [⟨3,2,0,4,0,2,0,3⟩] else []
      else
        if k = 246317 then [⟨2,2,3,3,0,0,0,4⟩,⟨2,4,0,3,0,0,3,2⟩,⟨3,3,0,0,4,0,2,2⟩] else []
    else
      if k < 246321 then
        if k = 246319 then [⟨3,1,4,0,0,3,0,3⟩,⟨3,3,0,0,4,1,0,3⟩] else []
      else
        if k = 246321 then [⟨4,0,2,3,0,0,3,2⟩,⟨4,0,3,0,2,2,0,3⟩] else []

def index1475Part96 (k : ℕ) : List Row :=
  if k < 246333 then
    if k < 246329 then
      if k < 246327 then
        if k = 246323 then [⟨2,3,3,0,2,0,0,4⟩,⟨4,0,3,0,3,0,1,3⟩,⟨4,0,3,1,0,3,0,3⟩] else []
      else
        if k = 246327 then [⟨4,2,0,0,3,2,0,3⟩] else []
    else
      if k < 246331 then
        if k = 246329 then [⟨3,3,0,2,2,0,0,4⟩,⟨3,4,0,0,0,3,2,2⟩,⟨4,0,3,2,0,0,2,3⟩] else []
      else
        if k = 246331 then [⟨3,3,0,3,0,1,0,4⟩,⟨3,3,1,0,3,0,0,4⟩] else []
  else
    if k < 246337 then
      if k < 246335 then
        if k = 246333 then [⟨3,3,2,0,0,0,4,2⟩] else []
      else
        if k = 246335 then [⟨3,4,0,0,2,0,2,3⟩] else []
    else
      if k < 246339 then
        if k = 246337 then [⟨3,3,2,0,0,2,0,4⟩] else []
      else
        if k = 246339 then [⟨4,3,0,0,0,2,3,2⟩] else []

def index1475Part97 (k : ℕ) : List Row :=
  if k < 247276 then
    if k < 246345 then
      if k < 246343 then
        if k = 246341 then [⟨4,3,0,0,0,3,1,3⟩] else []
      else
        if k = 246343 then [⟨3,4,1,0,0,0,3,3⟩] else []
    else
      if k < 246347 then
        if k = 246345 then [⟨4,2,2,0,0,0,3,3⟩] else []
      else
        if k = 246347 then [⟨4,3,0,1,0,0,3,3⟩] else []
  else
    if k < 247282 then
      if k < 247280 then
        if k = 247276 then [⟨0,1,3,4,3,3,0,0⟩] else []
      else
        if k = 247280 then [⟨0,2,2,3,4,3,0,0⟩] else []
    else
      if k < 247284 then
        if k = 247282 then [⟨1,0,3,3,4,3,0,0⟩] else []
      else
        if k = 247284 then [⟨0,2,3,2,3,4,0,0⟩] else []

def index1475Part98 (k : ℕ) : List Row :=
  if k < 247300 then
    if k < 247296 then
      if k < 247294 then
        if k = 247286 then [⟨0,3,1,3,3,4,0,0⟩] else []
      else
        if k = 247294 then [⟨0,2,3,4,2,0,3,0⟩,⟨0,3,3,0,4,3,1,0⟩,⟨0,4,0,3,3,3,1,0⟩] else []
    else
      if k < 247298 then
        if k = 247296 then [⟨0,2,4,2,3,0,3,0⟩,⟨0,2,4,3,0,3,2,0⟩] else []
      else
        if k = 247298 then [⟨0,3,2,4,0,3,2,0⟩] else []
  else
    if k < 247304 then
      if k < 247302 then
        if k = 247300 then [⟨0,2,3,4,3,0,0,2⟩,⟨0,3,3,1,4,0,3,0⟩] else []
      else
        if k = 247302 then [⟨0,3,4,0,2,3,2,0⟩] else []
    else
      if k < 247306 then
        if k = 247304 then [⟨0,3,2,3,4,0,0,2⟩,⟨0,3,4,0,3,1,3,0⟩,⟨2,0,2,4,3,0,3,0⟩] else []
      else
        if k = 247306 then [⟨0,3,3,3,1,0,4,0⟩,⟨1,3,0,3,4,0,3,0⟩,⟨2,0,3,2,4,0,3,0⟩,⟨3,0,0,3,4,3,1,0⟩] else []

def index1475Part99 (k : ℕ) : List Row :=
  if k < 247318 then
    if k < 247314 then
      if k < 247312 then
        if k = 247310 then [⟨0,4,3,0,2,2,3,0⟩,⟨2,0,3,4,0,2,3,0⟩,⟨3,0,0,4,3,2,2,0⟩] else []
      else
        if k = 247312 then [⟨0,3,3,4,0,0,3,1⟩,⟨0,4,3,1,0,3,3,0⟩,⟨3,0,0,4,3,3,0,1⟩] else []
    else
      if k < 247316 then
        if k = 247314 then [⟨0,3,4,2,0,3,0,2⟩] else []
      else
        if k = 247316 then [⟨0,4,2,3,0,3,0,2⟩,⟨0,4,3,0,3,2,0,2⟩] else []
  else
    if k < 247322 then
      if k < 247320 then
        if k = 247318 then [⟨0,3,3,4,1,0,0,3⟩,⟨1,4,0,3,0,3,3,0⟩,⟨2,3,0,0,4,3,2,0⟩] else []
      else
        if k = 247320 then [⟨0,3,4,2,2,0,0,3⟩,⟨0,3,4,3,0,0,2,2⟩,⟨2,0,4,3,0,3,0,2⟩,⟨3,0,3,0,2,4,2,0⟩] else []
    else
      if k < 247324 then
        if k = 247322 then [⟨0,3,4,3,0,1,0,3⟩,⟨0,4,2,3,2,0,0,3⟩,⟨3,0,2,2,3,0,4,0⟩] else []
      else
        if k = 247324 then [⟨0,4,3,1,3,0,0,3⟩,⟨3,1,0,3,3,0,4,0⟩,⟨3,1,0,4,0,3,3,0⟩] else []

def index1475Part100 (k : ℕ) : List Row :=
  if k < 247334 then
    if k < 247330 then
      if k < 247328 then
        if k = 247326 then [⟨2,0,4,3,2,0,0,3⟩,⟨2,2,3,0,0,4,3,0⟩,⟨3,2,0,0,3,4,2,0⟩] else []
      else
        if k = 247328 then [⟨2,3,0,3,0,2,4,0⟩,⟨3,0,3,0,4,2,0,2⟩,⟨3,0,3,2,0,2,4,0⟩,⟨3,2,0,0,4,2,3,0⟩,⟨4,0,0,2,3,2,3,0⟩] else []
    else
      if k < 247332 then
        if k = 247330 then [⟨0,4,3,3,0,0,1,3⟩,⟨1,3,3,0,4,0,0,3⟩,⟨1,4,0,3,3,0,0,3⟩,⟨4,0,0,3,1,3,3,0⟩] else []
      else
        if k = 247332 then [⟨2,3,0,3,0,4,0,2⟩,⟨3,0,3,2,0,4,0,2⟩,⟨3,2,0,2,0,4,3,0⟩] else []
  else
    if k < 247338 then
      if k < 247336 then
        if k = 247334 then [⟨2,3,2,0,0,3,4,0⟩] else []
      else
        if k = 247336 then [⟨2,3,0,2,4,0,0,3⟩,⟨3,0,3,1,4,0,0,3⟩,⟨3,0,3,3,0,0,4,1⟩,⟨3,1,0,4,3,0,0,3⟩,⟨3,1,3,0,0,3,4,0⟩,⟨4,0,0,3,2,3,0,2⟩,⟨4,0,0,3,3,0,3,1⟩,⟨4,1,0,0,3,3,3,0⟩] else []
    else
      if k < 247340 then
        if k = 247338 then [⟨3,0,4,0,3,0,2,2⟩] else []
      else
        if k = 247340 then [⟨2,3,0,4,0,2,0,3⟩,⟨3,0,4,0,3,1,0,3⟩] else []

def index1475Part101 (k : ℕ) : List Row :=
  if k < 247354 then
    if k < 247348 then
      if k < 247344 then
        if k = 247342 then [⟨1,3,3,3,0,0,0,4⟩,⟨1,4,3,0,0,3,0,3⟩,⟨3,3,0,0,1,3,4,0⟩] else []
      else
        if k = 247344 then [⟨2,2,4,0,0,3,0,3⟩,⟨3,0,4,2,0,0,3,2⟩] else []
    else
      if k < 247352 then
        if k = 247348 then [⟨2,4,0,2,0,3,0,3⟩,⟨3,2,0,4,0,0,3,2⟩,⟨3,3,0,0,3,0,4,1⟩,⟨4,0,3,0,0,3,3,1⟩] else []
      else
        if k = 247352 then [⟨4,0,2,2,0,3,0,3⟩] else []
  else
    if k < 247360 then
      if k < 247358 then
        if k = 247354 then [⟨2,4,0,3,0,0,2,3⟩,⟨3,3,0,0,4,0,1,3⟩,⟨4,0,3,0,1,3,0,3⟩,⟨4,0,3,0,2,0,3,2⟩,⟨4,1,0,3,0,3,0,3⟩] else []
      else
        if k = 247358 then [⟨3,2,2,0,3,0,0,4⟩,⟨3,3,1,0,0,4,0,3⟩,⟨4,0,2,3,0,0,2,3⟩] else []
    else
      if k < 247364 then
        if k = 247360 then [⟨3,2,3,0,0,0,4,2⟩,⟨3,3,0,1,3,0,0,4⟩,⟨4,2,0,0,2,3,0,3⟩,⟨4,2,0,0,3,0,3,2⟩] else []
      else
        if k = 247364 then [⟨3,2,3,0,0,2,0,4⟩,⟨3,4,0,0,0,2,3,2⟩] else []

def index1475Part102 (k : ℕ) : List Row :=
  if k < 248307 then
    if k < 247376 then
      if k < 247372 then
        if k = 247366 then [⟨3,3,0,3,0,0,1,4⟩,⟨3,4,0,0,0,3,1,3⟩] else []
      else
        if k = 247372 then [⟨3,4,0,1,0,0,3,3⟩,⟨4,1,3,0,0,0,3,3⟩] else []
    else
      if k < 247378 then
        if k = 247376 then [⟨4,3,0,0,0,2,2,3⟩] else []
      else
        if k = 247378 then [⟨4,3,0,0,1,0,3,3⟩] else []
  else
    if k < 248315 then
      if k < 248313 then
        if k = 248307 then [⟨0,1,3,3,4,3,0,0⟩] else []
      else
        if k = 248313 then [⟨0,2,2,3,3,4,0,0⟩] else []
    else
      if k < 248325 then
        if k = 248315 then [⟨1,0,3,3,3,4,0,0⟩] else []
      else
        if k = 248325 then [⟨0,2,3,4,0,3,2,0⟩] else []

def index1475Part103 (k : ℕ) : List Row :=
  if k < 248335 then
    if k < 248331 then
      if k < 248329 then
        if k = 248327 then [⟨0,3,1,4,3,0,3,0⟩,⟨0,3,3,0,3,4,1,0⟩,⟨1,0,4,3,3,0,3,0⟩] else []
      else
        if k = 248329 then [⟨0,3,2,2,4,0,3,0⟩,⟨0,3,3,0,4,2,2,0⟩,⟨0,4,0,3,3,2,2,0⟩] else []
    else
      if k < 248333 then
        if k = 248331 then [⟨0,2,3,3,4,0,0,2⟩,⟨0,2,4,3,0,2,3,0⟩,⟨0,3,3,0,4,3,0,1⟩,⟨0,4,0,3,3,3,0,1⟩] else []
      else
        if k = 248333 then [⟨0,3,2,4,0,2,3,0⟩,⟨0,3,3,2,0,4,2,0⟩] else []
  else
    if k < 248339 then
      if k < 248337 then
        if k = 248335 then [⟨0,4,2,0,3,3,2,0⟩,⟨2,0,2,3,4,0,3,0⟩] else []
      else
        if k = 248337 then [⟨0,3,3,2,2,0,4,0⟩,⟨0,3,4,0,2,2,3,0⟩] else []
    else
      if k < 248341 then
        if k = 248339 then [⟨0,3,3,3,0,1,4,0⟩,⟨0,3,4,1,0,3,3,0⟩,⟨2,0,3,3,0,4,2,0⟩,⟨2,0,4,0,3,3,2,0⟩,⟨3,0,0,3,3,4,1,0⟩] else []
      else
        if k = 248341 then [⟨0,4,2,2,0,3,3,0⟩,⟨3,0,0,3,4,2,2,0⟩] else []

def index1475Part104 (k : ℕ) : List Row :=
  if k < 248351 then
    if k < 248347 then
      if k < 248345 then
        if k = 248343 then [⟨0,3,4,0,3,2,0,2⟩,⟨0,4,3,0,1,3,3,0⟩,⟨2,0,3,3,2,0,4,0⟩,⟨3,0,0,3,4,3,0,1⟩,⟨3,0,0,4,2,3,2,0⟩] else []
      else
        if k = 248345 then [⟨2,0,4,2,0,3,3,0⟩,⟨3,0,0,4,3,1,3,0⟩] else []
    else
      if k < 248349 then
        if k = 248347 then [⟨3,0,2,0,4,3,2,0⟩] else []
      else
        if k = 248349 then [⟨0,3,3,4,0,0,2,2⟩,⟨0,4,3,0,2,3,0,2⟩,⟨0,4,3,0,3,0,3,1⟩,⟨2,0,3,4,0,3,0,2⟩,⟨2,2,0,3,3,0,4,0⟩,⟨2,2,0,4,0,3,3,0⟩] else []
  else
    if k < 248355 then
      if k < 248353 then
        if k = 248351 then [⟨0,3,3,4,0,1,0,3⟩,⟨0,3,4,1,3,0,0,3⟩,⟨1,3,3,0,0,4,3,0⟩,⟨2,3,0,0,3,4,2,0⟩,⟨3,0,1,3,3,0,4,0⟩,⟨3,0,1,4,0,3,3,0⟩] else []
      else
        if k = 248353 then [⟨0,4,2,2,3,0,0,3⟩,⟨2,3,0,0,4,2,3,0⟩] else []
    else
      if k < 248357 then
        if k = 248355 then [⟨2,0,3,4,2,0,0,3⟩] else []
      else
        if k = 248357 then [⟨0,3,4,3,0,0,1,3⟩,⟨2,0,4,2,3,0,0,3⟩,⟨2,3,0,2,0,4,3,0⟩,⟨3,0,2,3,0,2,4,0⟩,⟨3,0,3,0,3,1,4,0⟩,⟨3,0,3,1,0,4,3,0⟩] else []

def index1475Part105 (k : ℕ) : List Row :=
  if k < 248367 then
    if k < 248363 then
      if k < 248361 then
        if k = 248359 then [⟨0,4,3,2,0,2,0,3⟩] else []
      else
        if k = 248361 then [⟨2,2,0,4,3,0,0,3⟩,⟨2,2,3,0,0,3,4,0⟩,⟨3,0,2,3,0,4,0,2⟩,⟨3,0,3,0,4,0,3,1⟩,⟨4,0,0,2,2,3,3,0⟩] else []
    else
      if k < 248365 then
        if k = 248363 then [⟨3,0,1,4,3,0,0,3⟩,⟨4,0,1,0,3,3,3,0⟩] else []
      else
        if k = 248365 then [⟨3,0,2,2,4,0,0,3⟩] else []
  else
    if k < 248373 then
      if k < 248369 then
        if k = 248367 then [⟨3,1,0,3,4,0,0,3⟩,⟨3,2,0,0,4,3,0,2⟩,⟨3,2,0,2,0,3,4,0⟩,⟨4,0,0,2,3,3,0,2⟩] else []
      else
        if k = 248369 then [⟨1,3,4,0,0,3,0,3⟩,⟨3,0,2,4,0,2,0,3⟩] else []
    else
      if k < 248375 then
        if k = 248373 then [⟨2,3,0,4,0,0,3,2⟩,⟨3,0,4,0,2,2,0,3⟩,⟨4,0,0,3,3,0,2,2⟩] else []
      else
        if k = 248375 then [⟨3,0,4,0,3,0,1,3⟩,⟨3,0,4,1,0,3,0,3⟩,⟨4,0,0,3,3,1,0,3⟩] else []

def index1475Part106 (k : ℕ) : List Row :=
  if k < 248385 then
    if k < 248381 then
      if k < 248379 then
        if k = 248377 then [⟨2,4,0,0,3,2,0,3⟩] else []
      else
        if k = 248379 then [⟨3,0,3,3,1,0,0,4⟩] else []
    else
      if k < 248383 then
        if k = 248381 then [⟨3,0,4,2,0,0,2,3⟩,⟨4,0,1,3,0,3,0,3⟩,⟨4,0,2,0,3,2,0,3⟩] else []
      else
        if k = 248383 then [⟨2,3,2,0,3,0,0,4⟩] else []
  else
    if k < 248389 then
      if k < 248387 then
        if k = 248385 then [⟨2,3,3,0,0,0,4,2⟩,⟨3,1,3,0,3,0,0,4⟩,⟨3,2,0,3,2,0,0,4⟩,⟨3,2,0,4,0,0,2,3⟩,⟨3,2,2,0,0,4,0,3⟩,⟨4,0,3,0,0,3,2,2⟩] else []
      else
        if k = 248387 then [⟨3,3,0,1,0,4,0,3⟩] else []
    else
      if k < 248391 then
        if k = 248389 then [⟨2,3,3,0,0,2,0,4⟩] else []
      else
        if k = 248391 then [⟨3,3,0,2,0,0,4,2⟩,⟨4,0,3,0,2,0,2,3⟩] else []

def index1475Part107 (k : ℕ) : List Row :=
  if k < 248407 then
    if k < 248401 then
      if k < 248397 then
        if k = 248395 then [⟨2,4,2,0,0,0,3,3⟩,⟨3,3,0,2,0,2,0,4⟩] else []
      else
        if k = 248397 then [⟨4,2,0,0,3,0,2,3⟩] else []
    else
      if k < 248403 then
        if k = 248401 then [⟨3,4,0,0,0,2,2,3⟩] else []
      else
        if k = 248403 then [⟨3,4,0,0,1,0,3,3⟩,⟨4,2,0,2,0,0,3,3⟩] else []
  else
    if k < 249340 then
      if k < 248411 then
        if k = 248407 then [⟨3,3,2,0,0,0,2,4⟩] else []
      else
        if k = 248411 then [⟨4,3,0,0,0,1,3,3⟩] else []
    else
      if k < 249350 then
        if k = 249340 then [⟨0,1,3,3,3,4,0,0⟩] else []
      else
        if k = 249350 then [⟨0,3,0,4,3,3,1,0⟩] else []

def index1475Part108 (k : ℕ) : List Row :=
  if k < 249360 then
    if k < 249356 then
      if k < 249354 then
        if k = 249352 then [⟨0,1,4,3,3,0,3,0⟩] else []
      else
        if k = 249354 then [⟨0,2,2,4,3,0,3,0⟩] else []
    else
      if k < 249358 then
        if k = 249356 then [⟨0,2,3,2,4,0,3,0⟩,⟨1,0,3,4,3,0,3,0⟩] else []
      else
        if k = 249358 then [⟨0,3,1,3,4,0,3,0⟩] else []
  else
    if k < 249364 then
      if k < 249362 then
        if k = 249360 then [⟨0,2,3,4,0,2,3,0⟩] else []
      else
        if k = 249362 then [⟨0,3,2,3,0,4,2,0⟩,⟨0,4,0,3,2,3,2,0⟩] else []
    else
      if k < 249366 then
        if k = 249364 then [⟨0,3,3,0,3,4,0,1⟩,⟨0,3,3,0,4,1,3,0⟩,⟨0,4,0,3,3,1,3,0⟩] else []
      else
        if k = 249366 then [⟨0,3,2,3,2,0,4,0⟩] else []

def index1475Part109 (k : ℕ) : List Row :=
  if k < 249376 then
    if k < 249372 then
      if k < 249370 then
        if k = 249368 then [⟨0,3,3,1,3,0,4,0⟩] else []
      else
        if k = 249370 then [⟨0,2,4,3,0,3,0,2⟩,⟨0,3,4,0,1,3,3,0⟩,⟨0,4,1,3,0,3,3,0⟩,⟨0,4,2,0,3,2,3,0⟩] else []
    else
      if k < 249374 then
        if k = 249372 then [⟨0,3,2,4,0,3,0,2⟩] else []
      else
        if k = 249374 then [⟨1,3,0,3,3,0,4,0⟩,⟨1,3,0,4,0,3,3,0⟩,⟨2,0,3,2,3,0,4,0⟩,⟨2,0,4,0,3,2,3,0⟩] else []
  else
    if k < 249380 then
      if k < 249378 then
        if k = 249376 then [⟨0,2,4,3,2,0,0,3⟩,⟨0,3,4,0,2,3,0,2⟩,⟨0,3,4,0,3,0,3,1⟩,⟨3,0,0,3,3,4,0,1⟩,⟨3,0,0,3,4,1,3,0⟩] else []
      else
        if k = 249378 then [⟨0,3,2,4,2,0,0,3⟩,⟨3,0,0,4,2,2,3,0⟩] else []
    else
      if k < 249382 then
        if k = 249380 then [⟨3,0,2,0,3,4,2,0⟩] else []
      else
        if k = 249382 then [⟨0,4,1,3,3,0,0,3⟩,⟨3,0,2,0,4,2,3,0⟩] else []

def index1475Part110 (k : ℕ) : List Row :=
  if k < 249392 then
    if k < 249388 then
      if k < 249386 then
        if k = 249384 then [⟨3,0,0,4,3,2,0,2⟩] else []
      else
        if k = 249386 then [⟨0,3,3,4,0,0,1,3⟩,⟨0,3,4,2,0,2,0,3⟩,⟨0,4,3,0,3,0,2,2⟩,⟨1,3,0,4,3,0,0,3⟩,⟨1,3,3,0,0,3,4,0⟩,⟨3,0,2,2,0,4,3,0⟩] else []
    else
      if k < 249390 then
        if k = 249388 then [⟨0,4,2,3,0,2,0,3⟩,⟨0,4,3,0,3,1,0,3⟩,⟨3,0,3,0,1,4,3,0⟩,⟨3,1,0,3,0,4,3,0⟩] else []
      else
        if k = 249390 then [⟨3,0,3,0,2,2,4,0⟩] else []
  else
    if k < 249396 then
      if k < 249394 then
        if k = 249392 then [⟨0,4,3,2,0,0,3,2⟩,⟨2,0,4,3,0,2,0,3⟩,⟨2,2,0,3,4,0,0,3⟩,⟨2,3,0,0,4,3,0,2⟩,⟨2,3,0,2,0,3,4,0⟩,⟨3,0,3,1,0,3,4,0⟩,⟨4,0,0,1,3,3,3,0⟩] else []
      else
        if k = 249394 then [⟨3,0,1,3,4,0,0,3⟩,⟨3,0,3,0,2,4,0,2⟩,⟨3,2,0,0,2,4,3,0⟩] else []
    else
      if k < 249398 then
        if k = 249396 then [⟨3,2,0,0,3,2,4,0⟩] else []
      else
        if k = 249398 then [⟨3,0,3,0,4,0,2,2⟩] else []

def index1475Part111 (k : ℕ) : List Row :=
  if k < 249410 then
    if k < 249406 then
      if k < 249402 then
        if k = 249400 then [⟨3,0,3,0,4,1,0,3⟩,⟨3,0,4,0,0,3,3,1⟩,⟨3,2,0,0,3,4,0,2⟩] else []
      else
        if k = 249402 then [⟨3,0,2,4,0,0,3,2⟩] else []
    else
      if k < 249408 then
        if k = 249406 then [⟨3,0,4,0,1,3,0,3⟩,⟨3,0,4,0,2,0,3,2⟩] else []
      else
        if k = 249408 then [⟨4,0,0,3,2,2,0,3⟩] else []
  else
    if k < 249414 then
      if k < 249412 then
        if k = 249410 then [⟨2,2,3,0,3,0,0,4⟩,⟨2,3,0,3,2,0,0,4⟩,⟨2,3,0,4,0,0,2,3⟩,⟨2,3,2,0,0,4,0,3⟩,⟨2,4,0,0,2,3,0,3⟩,⟨2,4,0,0,3,0,3,2⟩,⟨3,0,3,2,2,0,0,4⟩,⟨4,0,0,3,3,0,1,3⟩] else []
      else
        if k = 249412 then [⟨3,0,3,3,0,1,0,4⟩,⟨3,1,3,0,0,4,0,3⟩,⟨3,3,0,0,0,4,3,1⟩] else []
    else
      if k < 249416 then
        if k = 249414 then [⟨4,0,2,0,2,3,0,3⟩,⟨4,0,2,0,3,0,3,2⟩] else []
      else
        if k = 249416 then [⟨3,2,0,2,3,0,0,4⟩] else []

def index1475Part112 (k : ℕ) : List Row :=
  if k < 249428 then
    if k < 249422 then
      if k < 249420 then
        if k = 249418 then [⟨3,3,0,0,1,4,0,3⟩] else []
      else
        if k = 249420 then [⟨4,0,3,0,0,2,3,2⟩] else []
    else
      if k < 249424 then
        if k = 249422 then [⟨4,0,3,0,0,3,1,3⟩] else []
      else
        if k = 249424 then [⟨3,1,4,0,0,0,3,3⟩,⟨3,3,0,0,3,1,0,4⟩] else []
  else
    if k < 249434 then
      if k < 249430 then
        if k = 249428 then [⟨4,0,3,1,0,0,3,3⟩] else []
      else
        if k = 249430 then [⟨3,3,1,0,0,3,0,4⟩] else []
    else
      if k < 249436 then
        if k = 249434 then [⟨3,2,3,0,0,0,2,4⟩] else []
      else
        if k = 249436 then [⟨3,4,0,0,0,1,3,3⟩] else []

def index1475Part113 (k : ℕ) : List Row :=
  if k < 250393 then
    if k < 250387 then
      if k < 250385 then
        if k = 250381 then [⟨0,1,3,4,3,0,3,0⟩,⟨0,3,0,3,4,3,1,0⟩] else []
      else
        if k = 250385 then [⟨0,2,2,3,4,0,3,0⟩,⟨0,3,0,4,3,2,2,0⟩] else []
    else
      if k < 250389 then
        if k = 250387 then [⟨0,3,0,4,3,3,0,1⟩,⟨1,0,3,3,4,0,3,0⟩] else []
      else
        if k = 250389 then [⟨0,2,3,3,0,4,2,0⟩,⟨0,2,4,0,3,3,2,0⟩] else []
  else
    if k < 250397 then
      if k < 250395 then
        if k = 250393 then [⟨0,2,3,3,2,0,4,0⟩,⟨0,4,0,2,3,3,2,0⟩] else []
      else
        if k = 250395 then [⟨0,2,4,2,0,3,3,0⟩,⟨0,3,3,0,2,4,2,0⟩] else []
    else
      if k < 250399 then
        if k = 250397 then [⟨0,3,2,2,3,0,4,0⟩,⟨0,4,0,3,2,2,3,0⟩] else []
      else
        if k = 250399 then [⟨0,2,3,4,0,3,0,2⟩,⟨2,0,3,0,4,3,2,0⟩] else []

def index1475Part114 (k : ℕ) : List Row :=
  if k < 250411 then
    if k < 250407 then
      if k < 250405 then
        if k = 250403 then [⟨0,3,3,0,4,2,0,2⟩,⟨0,3,3,2,0,2,4,0⟩,⟨0,4,0,3,3,2,0,2⟩,⟨0,4,2,0,2,3,3,0⟩,⟨2,0,2,3,3,0,4,0⟩,⟨2,0,2,4,0,3,3,0⟩] else []
      else
        if k = 250405 then [⟨0,2,3,4,2,0,0,3⟩,⟨3,0,0,2,4,3,2,0⟩] else []
    else
      if k < 250409 then
        if k = 250407 then [⟨0,2,4,2,3,0,0,3⟩,⟨0,3,3,2,0,4,0,2⟩,⟨2,0,4,0,2,3,3,0⟩,⟨3,0,0,3,2,4,2,0⟩] else []
      else
        if k = 250409 then [⟨0,4,2,0,3,3,0,2⟩,⟨2,0,3,3,0,2,4,0⟩] else []
  else
    if k < 250415 then
      if k < 250413 then
        if k = 250411 then [⟨0,3,3,1,4,0,0,3⟩,⟨0,3,3,3,0,0,4,1⟩,⟨1,4,0,0,3,3,3,0⟩,⟨3,0,0,4,1,3,3,0⟩] else []
      else
        if k = 250413 then [⟨0,3,4,0,3,0,2,2⟩,⟨2,0,3,3,0,4,0,2⟩,⟨2,0,4,0,3,3,0,2⟩,⟨2,2,0,3,0,4,3,0⟩] else []
    else
      if k < 250417 then
        if k = 250415 then [⟨0,3,4,0,3,1,0,3⟩,⟨2,0,2,4,3,0,0,3⟩,⟨3,0,0,3,4,2,0,2⟩,⟨3,0,1,3,0,4,3,0⟩] else []
      else
        if k = 250417 then [⟨1,3,0,3,4,0,0,3⟩,⟨2,0,3,2,4,0,0,3⟩,⟨3,0,0,4,2,3,0,2⟩,⟨3,0,0,4,3,0,3,1⟩] else []

def index1475Part115 (k : ℕ) : List Row :=
  if k < 250429 then
    if k < 250423 then
      if k < 250421 then
        if k = 250419 then [⟨0,3,4,2,0,0,3,2⟩,⟨2,3,0,0,2,4,3,0⟩] else []
      else
        if k = 250421 then [⟨0,4,2,3,0,0,3,2⟩,⟨0,4,3,0,2,2,0,3⟩,⟨2,0,3,4,0,2,0,3⟩,⟨2,3,0,0,3,2,4,0⟩,⟨3,0,2,0,4,3,0,2⟩,⟨3,0,2,2,0,3,4,0⟩] else []
    else
      if k < 250425 then
        if k = 250423 then [⟨0,4,3,0,3,0,1,3⟩,⟨0,4,3,1,0,3,0,3⟩,⟨3,0,3,0,1,3,4,0⟩,⟨3,1,0,3,0,3,4,0⟩] else []
      else
        if k = 250425 then [⟨2,0,4,3,0,0,3,2⟩,⟨2,3,0,0,3,4,0,2⟩] else []
  else
    if k < 250437 then
      if k < 250435 then
        if k = 250429 then [⟨0,4,3,2,0,0,2,3⟩,⟨1,4,0,3,0,3,0,3⟩,⟨3,0,3,0,3,0,4,1⟩,⟨3,2,0,0,2,3,4,0⟩] else []
      else
        if k = 250435 then [⟨1,3,3,0,3,0,0,4⟩,⟨3,0,3,0,4,0,1,3⟩,⟨3,1,0,4,0,3,0,3⟩,⟨4,0,0,3,0,3,3,1⟩] else []
    else
      if k < 250439 then
        if k = 250437 then [⟨2,2,3,0,0,4,0,3⟩,⟨3,0,4,0,0,3,2,2⟩] else []
      else
        if k = 250439 then [⟨3,0,2,3,2,0,0,4⟩,⟨3,0,2,4,0,0,2,3⟩,⟨3,2,0,0,4,2,0,3⟩,⟨4,0,0,2,3,2,0,3⟩] else []

def index1475Part116 (k : ℕ) : List Row :=
  if k < 250451 then
    if k < 250447 then
      if k < 250443 then
        if k = 250441 then [⟨2,3,0,2,3,0,0,4⟩,⟨3,0,3,1,3,0,0,4⟩,⟨4,0,0,3,1,3,0,3⟩,⟨4,0,0,3,2,0,3,2⟩] else []
      else
        if k = 250443 then [⟨3,0,4,0,2,0,2,3⟩,⟨3,2,0,2,0,4,0,3⟩] else []
    else
      if k < 250449 then
        if k = 250447 then [⟨1,4,3,0,0,0,3,3⟩,⟨2,4,0,0,3,0,2,3⟩,⟨3,0,3,3,0,0,1,4⟩,⟨3,2,0,3,0,0,4,2⟩,⟨3,3,0,0,0,3,4,1⟩,⟨4,1,0,0,3,3,0,3⟩] else []
      else
        if k = 250449 then [⟨2,2,4,0,0,0,3,3⟩,⟨3,3,0,0,0,4,2,2⟩] else []
  else
    if k < 250457 then
      if k < 250453 then
        if k = 250451 then [⟨3,2,0,3,0,2,0,4⟩,⟨4,0,2,0,3,0,2,3⟩] else []
      else
        if k = 250453 then [⟨2,4,0,2,0,0,3,3⟩,⟨3,3,0,0,2,0,4,2⟩] else []
    else
      if k < 250459 then
        if k = 250457 then [⟨3,2,2,0,0,3,0,4⟩,⟨3,3,0,0,2,2,0,4⟩,⟨4,0,2,2,0,0,3,3⟩,⟨4,0,3,0,0,2,2,3⟩] else []
      else
        if k = 250459 then [⟨2,3,3,0,0,0,2,4⟩,⟨3,3,0,0,3,0,1,4⟩,⟨3,3,0,1,0,3,0,4⟩,⟨4,0,3,0,1,0,3,3⟩,⟨4,1,0,3,0,0,3,3⟩,⟨4,2,0,0,0,3,3,2⟩] else []

def index1475Part117 (k : ℕ) : List Row :=
  if k < 251416 then
    if k < 251412 then
      if k < 251402 then
        if k = 250465 then [⟨3,3,0,2,0,0,2,4⟩,⟨4,2,0,0,2,0,3,3⟩] else []
      else
        if k = 251402 then [⟨0,0,4,3,3,3,1,0⟩] else []
    else
      if k < 251414 then
        if k = 251412 then [⟨0,1,3,3,4,0,3,0⟩] else []
      else
        if k = 251414 then [⟨0,3,0,3,3,4,1,0⟩] else []
  else
    if k < 251420 then
      if k < 251418 then
        if k = 251416 then [⟨0,3,0,3,4,2,2,0⟩] else []
      else
        if k = 251418 then [⟨0,3,0,3,4,3,0,1⟩,⟨0,3,0,4,2,3,2,0⟩] else []
    else
      if k < 251422 then
        if k = 251420 then [⟨0,3,0,4,3,1,3,0⟩] else []
      else
        if k = 251422 then [⟨0,3,2,0,4,3,2,0⟩] else []

def index1475Part118 (k : ℕ) : List Row :=
  if k < 251432 then
    if k < 251428 then
      if k < 251426 then
        if k = 251424 then [⟨0,2,3,2,3,0,4,0⟩,⟨0,2,4,0,3,2,3,0⟩] else []
      else
        if k = 251426 then [⟨0,3,1,3,3,0,4,0⟩,⟨0,3,1,4,0,3,3,0⟩,⟨1,0,4,3,0,3,3,0⟩] else []
    else
      if k < 251430 then
        if k = 251428 then [⟨0,4,0,2,3,2,3,0⟩] else []
      else
        if k = 251430 then [⟨0,4,0,3,1,3,3,0⟩] else []
  else
    if k < 251436 then
      if k < 251434 then
        if k = 251432 then [⟨0,3,2,3,0,2,4,0⟩,⟨0,3,3,0,3,1,4,0⟩,⟨0,3,3,1,0,4,3,0⟩,⟨2,0,3,0,3,4,2,0⟩] else []
      else
        if k = 251434 then [⟨2,0,3,0,4,2,3,0⟩] else []
    else
      if k < 251438 then
        if k = 251436 then [⟨0,3,2,3,0,4,0,2⟩,⟨0,3,3,0,4,0,3,1⟩,⟨0,4,0,3,2,3,0,2⟩,⟨0,4,0,3,3,0,3,1⟩] else []
      else
        if k = 251438 then [⟨0,3,1,4,3,0,0,3⟩,⟨1,0,4,3,3,0,0,3⟩,⟨1,3,0,3,0,4,3,0⟩,⟨2,0,3,2,0,4,3,0⟩,⟨3,0,0,2,3,4,2,0⟩] else []

def index1475Part119 (k : ℕ) : List Row :=
  if k < 251448 then
    if k < 251444 then
      if k < 251442 then
        if k = 251440 then [⟨0,3,2,2,4,0,0,3⟩,⟨3,0,0,2,4,2,3,0⟩] else []
      else
        if k = 251442 then [⟨0,2,4,3,0,2,0,3⟩] else []
    else
      if k < 251446 then
        if k = 251444 then [⟨0,3,2,4,0,2,0,3⟩,⟨3,0,0,3,3,1,4,0⟩] else []
      else
        if k = 251446 then [⟨2,0,2,3,4,0,0,3⟩] else []
  else
    if k < 251452 then
      if k < 251450 then
        if k = 251448 then [⟨0,3,4,0,2,2,0,3⟩,⟨0,4,3,0,0,3,3,1⟩,⟨2,2,0,3,0,3,4,0⟩,⟨3,0,0,3,4,0,3,1⟩,⟨3,0,2,0,2,4,3,0⟩,⟨3,1,0,0,4,3,3,0⟩] else []
      else
        if k = 251450 then [⟨0,3,4,0,3,0,1,3⟩,⟨0,3,4,1,0,3,0,3⟩,⟨3,0,1,3,0,3,4,0⟩,⟨3,0,2,0,3,2,4,0⟩] else []
    else
      if k < 251454 then
        if k = 251452 then [⟨0,4,2,2,0,3,0,3⟩] else []
      else
        if k = 251454 then [⟨0,3,3,3,1,0,0,4⟩,⟨0,4,3,0,1,3,0,3⟩,⟨0,4,3,0,2,0,3,2⟩,⟨2,0,3,4,0,0,3,2⟩,⟨2,3,0,0,2,3,4,0⟩,⟨3,0,0,4,3,0,2,2⟩,⟨3,0,2,0,3,4,0,2⟩] else []

def index1475Part120 (k : ℕ) : List Row :=
  if k < 251464 then
    if k < 251460 then
      if k < 251458 then
        if k = 251456 then [⟨0,3,4,2,0,0,2,3⟩,⟨2,0,4,2,0,3,0,3⟩,⟨3,0,0,4,3,1,0,3⟩] else []
      else
        if k = 251458 then [⟨0,4,2,3,0,0,2,3⟩] else []
    else
      if k < 251462 then
        if k = 251460 then [⟨2,2,0,4,0,3,0,3⟩] else []
      else
        if k = 251462 then [⟨1,3,3,0,0,4,0,3⟩,⟨2,0,4,3,0,0,2,3⟩,⟨3,0,1,4,0,3,0,3⟩] else []
  else
    if k < 251470 then
      if k < 251468 then
        if k = 251464 then [⟨2,3,0,0,4,2,0,3⟩] else []
      else
        if k = 251468 then [⟨2,3,0,2,0,4,0,3⟩,⟨3,0,3,1,0,4,0,3⟩] else []
    else
      if k < 251472 then
        if k = 251470 then [⟨3,0,2,2,3,0,0,4⟩] else []
      else
        if k = 251472 then [⟨2,3,0,3,0,0,4,2⟩,⟨3,0,3,2,0,0,4,2⟩,⟨3,0,4,0,0,2,3,2⟩,⟨3,1,0,3,3,0,0,4⟩,⟨3,2,0,0,4,0,3,2⟩,⟨4,0,0,2,2,3,0,3⟩,⟨4,0,0,2,3,0,3,2⟩,⟨4,0,0,3,0,3,2,2⟩] else []

def index1475Part121 (k : ℕ) : List Row :=
  if k < 251482 then
    if k < 251478 then
      if k < 251476 then
        if k = 251474 then [⟨1,3,4,0,0,0,3,3⟩,⟨3,0,4,0,0,3,1,3⟩,⟨4,0,1,0,3,3,0,3⟩] else []
      else
        if k = 251476 then [⟨2,3,0,3,0,2,0,4⟩,⟨3,0,3,2,0,2,0,4⟩] else []
    else
      if k < 251480 then
        if k = 251478 then [⟨4,0,0,3,2,0,2,3⟩] else []
      else
        if k = 251480 then [⟨3,0,4,1,0,0,3,3⟩] else []
  else
    if k < 251486 then
      if k < 251484 then
        if k = 251482 then [⟨2,3,2,0,0,3,0,4⟩] else []
      else
        if k = 251484 then [⟨3,1,3,0,0,3,0,4⟩] else []
    else
      if k < 251490 then
        if k = 251486 then [⟨3,3,0,0,0,4,1,3⟩,⟨4,0,1,3,0,0,3,3⟩] else []
      else
        if k = 251490 then [⟨3,3,0,0,1,3,0,4⟩] else []

def index1475Part122 (k : ℕ) : List Row :=
  if k < 252437 then
    if k < 251498 then
      if k < 251496 then
        if k = 251492 then [⟨4,0,3,0,0,1,3,3⟩] else []
      else
        if k = 251496 then [⟨4,2,0,0,0,3,2,3⟩] else []
    else
      if k < 252431 then
        if k = 251498 then [⟨3,3,1,0,0,0,4,3⟩] else []
      else
        if k = 252431 then [⟨0,0,3,4,3,3,1,0⟩] else []
  else
    if k < 252449 then
      if k < 252439 then
        if k = 252437 then [⟨0,0,4,3,3,2,2,0⟩] else []
      else
        if k = 252439 then [⟨0,0,4,3,3,3,0,1⟩] else []
    else
      if k < 252451 then
        if k = 252449 then [⟨0,2,3,0,4,3,2,0⟩] else []
      else
        if k = 252451 then [⟨0,1,4,3,0,3,3,0⟩,⟨0,3,0,3,3,4,0,1⟩,⟨0,3,0,3,4,1,3,0⟩] else []

def index1475Part123 (k : ℕ) : List Row :=
  if k < 252461 then
    if k < 252457 then
      if k < 252455 then
        if k = 252453 then [⟨0,2,2,3,3,0,4,0⟩,⟨0,2,2,4,0,3,3,0⟩,⟨0,3,0,4,2,2,3,0⟩] else []
      else
        if k = 252455 then [⟨0,3,2,0,3,4,2,0⟩,⟨1,0,3,3,3,0,4,0⟩,⟨1,0,3,4,0,3,3,0⟩,⟨2,0,0,4,3,3,2,0⟩] else []
    else
      if k < 252459 then
        if k = 252457 then [⟨0,2,4,0,2,3,3,0⟩,⟨0,3,2,0,4,2,3,0⟩] else []
      else
        if k = 252459 then [⟨0,2,3,3,0,2,4,0⟩,⟨0,3,0,4,3,2,0,2⟩] else []
  else
    if k < 252465 then
      if k < 252463 then
        if k = 252461 then [⟨0,3,2,2,0,4,3,0⟩,⟨0,4,0,2,2,3,3,0⟩] else []
      else
        if k = 252463 then [⟨0,1,4,3,3,0,0,3⟩,⟨0,2,3,3,0,4,0,2⟩,⟨0,2,4,0,3,3,0,2⟩,⟨0,3,3,0,1,4,3,0⟩,⟨0,4,1,0,3,3,3,0⟩] else []
    else
      if k < 252467 then
        if k = 252465 then [⟨0,2,2,4,3,0,0,3⟩,⟨0,3,3,0,2,2,4,0⟩] else []
      else
        if k = 252467 then [⟨0,2,3,2,4,0,0,3⟩,⟨0,3,3,1,0,3,4,0⟩,⟨0,4,0,2,3,3,0,2⟩,⟨1,0,3,4,3,0,0,3⟩,⟨2,0,2,3,0,4,3,0⟩] else []

def index1475Part124 (k : ℕ) : List Row :=
  if k < 252477 then
    if k < 252473 then
      if k < 252471 then
        if k = 252469 then [⟨0,3,1,3,4,0,0,3⟩,⟨0,3,3,0,2,4,0,2⟩] else []
      else
        if k = 252471 then [⟨0,2,3,4,0,2,0,3⟩] else []
    else
      if k < 252475 then
        if k = 252473 then [⟨0,3,3,0,4,0,2,2⟩,⟨0,4,0,3,3,0,2,2⟩,⟨1,3,0,3,0,3,4,0⟩,⟨2,0,3,0,4,3,0,2⟩,⟨2,0,3,2,0,3,4,0⟩,⟨2,2,0,0,4,3,3,0⟩] else []
      else
        if k = 252475 then [⟨0,2,4,3,0,0,3,2⟩,⟨0,3,3,0,4,1,0,3⟩,⟨0,3,4,0,0,3,3,1⟩,⟨0,4,0,3,3,1,0,3⟩,⟨3,0,0,3,1,4,3,0⟩,⟨3,0,1,0,4,3,3,0⟩] else []
  else
    if k < 252481 then
      if k < 252479 then
        if k = 252477 then [⟨0,3,2,4,0,0,3,2⟩,⟨3,0,0,3,2,2,4,0⟩] else []
      else
        if k = 252479 then [⟨3,0,0,2,4,3,0,2⟩] else []
    else
      if k < 252483 then
        if k = 252481 then [⟨0,3,4,0,1,3,0,3⟩,⟨0,3,4,0,2,0,3,2⟩,⟨0,4,1,3,0,3,0,3⟩,⟨0,4,2,0,3,2,0,3⟩,⟨3,0,0,3,2,4,0,2⟩,⟨3,1,0,0,3,4,3,0⟩] else []
      else
        if k = 252483 then [⟨3,0,2,0,2,3,4,0⟩] else []

def index1475Part125 (k : ℕ) : List Row :=
  if k < 252493 then
    if k < 252489 then
      if k < 252487 then
        if k = 252485 then [⟨0,3,3,2,2,0,0,4⟩,⟨0,4,3,0,0,3,2,2⟩,⟨1,3,0,4,0,3,0,3⟩,⟨2,0,4,0,3,2,0,3⟩,⟨3,0,0,3,4,0,2,2⟩] else []
      else
        if k = 252487 then [⟨0,3,3,3,0,1,0,4⟩,⟨3,0,0,3,4,1,0,3⟩] else []
    else
      if k < 252491 then
        if k = 252489 then [⟨3,0,0,4,2,2,0,3⟩] else []
      else
        if k = 252491 then [⟨0,4,3,0,2,0,2,3⟩,⟨2,0,3,3,2,0,0,4⟩,⟨2,0,3,4,0,0,2,3⟩,⟨3,0,0,4,3,0,1,3⟩] else []
  else
    if k < 252499 then
      if k < 252497 then
        if k = 252493 then [⟨3,0,2,0,4,2,0,3⟩,⟨3,0,3,0,0,4,3,1⟩] else []
      else
        if k = 252497 then [⟨2,2,0,3,3,0,0,4⟩,⟨2,3,0,0,4,0,3,2⟩,⟨3,0,2,2,0,4,0,3⟩] else []
    else
      if k < 252501 then
        if k = 252499 then [⟨3,0,1,3,3,0,0,4⟩,⟨3,0,3,0,1,4,0,3⟩,⟨3,1,0,3,0,4,0,3⟩] else []
      else
        if k = 252501 then [⟨3,0,2,3,0,0,4,2⟩] else []

def index1475Part126 (k : ℕ) : List Row :=
  if k < 252511 then
    if k < 252507 then
      if k < 252505 then
        if k = 252503 then [⟨4,0,0,1,3,3,0,3⟩] else []
      else
        if k = 252505 then [⟨3,0,2,3,0,2,0,4⟩,⟨3,0,3,0,3,1,0,4⟩,⟨3,2,0,0,2,4,0,3⟩] else []
    else
      if k < 252509 then
        if k = 252507 then [⟨4,0,0,3,0,2,3,2⟩] else []
      else
        if k = 252509 then [⟨2,2,3,0,0,3,0,4⟩,⟨2,4,0,0,0,3,3,2⟩,⟨3,0,4,0,0,2,2,3⟩,⟨3,2,0,0,4,0,2,3⟩,⟨4,0,0,2,3,0,2,3⟩,⟨4,0,0,3,0,3,1,3⟩] else []
  else
    if k < 252515 then
      if k < 252513 then
        if k = 252511 then [⟨3,0,4,0,1,0,3,3⟩] else []
      else
        if k = 252513 then [⟨4,0,2,0,0,3,3,2⟩] else []
    else
      if k < 252519 then
        if k = 252515 then [⟨2,4,0,0,2,0,3,3⟩,⟨3,2,0,2,0,3,0,4⟩] else []
      else
        if k = 252519 then [⟨3,3,0,0,0,2,4,2⟩,⟨4,0,2,0,2,0,3,3⟩] else []

def index1475Part127 (k : ℕ) : List Row :=
  if k < 252535 then
    if k < 252527 then
      if k < 252525 then
        if k = 252521 then [⟨3,2,0,3,0,0,2,4⟩] else []
      else
        if k = 252525 then [⟨3,2,2,0,0,0,4,3⟩] else []
    else
      if k < 252531 then
        if k = 252527 then [⟨3,3,0,0,2,0,2,4⟩,⟨3,3,0,1,0,0,4,3⟩] else []
      else
        if k = 252531 then [⟨4,2,0,0,0,2,3,3⟩] else []
  else
    if k < 253466 then
      if k < 253462 then
        if k = 252535 then [⟨3,3,1,0,0,0,3,4⟩] else []
      else
        if k = 253462 then [⟨0,0,3,3,4,3,1,0⟩] else []
    else
      if k < 253468 then
        if k = 253466 then [⟨0,0,3,4,3,2,2,0⟩] else []
      else
        if k = 253468 then [⟨0,0,3,4,3,3,0,1⟩] else []

def index1475Part128 (k : ℕ) : List Row :=
  if k < 253484 then
    if k < 253480 then
      if k < 253472 then
        if k = 253470 then [⟨0,0,4,3,2,3,2,0⟩] else []
      else
        if k = 253472 then [⟨0,0,4,3,3,1,3,0⟩] else []
    else
      if k < 253482 then
        if k = 253480 then [⟨0,1,3,3,3,0,4,0⟩,⟨0,1,3,4,0,3,3,0⟩,⟨0,3,0,2,4,3,2,0⟩] else []
      else
        if k = 253482 then [⟨0,2,3,0,3,4,2,0⟩,⟨0,3,0,3,2,4,2,0⟩] else []
  else
    if k < 253488 then
      if k < 253486 then
        if k = 253484 then [⟨0,2,3,0,4,2,3,0⟩] else []
      else
        if k = 253486 then [⟨0,3,0,4,1,3,3,0⟩,⟨2,0,0,3,4,3,2,0⟩] else []
    else
      if k < 253490 then
        if k = 253488 then [⟨0,2,3,2,0,4,3,0⟩] else []
      else
        if k = 253490 then [⟨0,3,0,3,4,2,0,2⟩,⟨0,3,1,3,0,4,3,0⟩,⟨2,0,0,4,3,2,3,0⟩] else []

def index1475Part129 (k : ℕ) : List Row :=
  if k < 253502 then
    if k < 253498 then
      if k < 253496 then
        if k = 253492 then [⟨0,1,3,4,3,0,0,3⟩,⟨0,3,0,4,2,3,0,2⟩,⟨0,3,0,4,3,0,3,1⟩,⟨0,4,0,1,3,3,3,0⟩] else []
      else
        if k = 253496 then [⟨0,2,2,3,4,0,0,3⟩,⟨0,3,2,0,4,3,0,2⟩,⟨0,3,2,2,0,3,4,0⟩] else []
    else
      if k < 253500 then
        if k = 253498 then [⟨0,3,3,0,1,3,4,0⟩,⟨1,0,3,3,4,0,0,3⟩,⟨1,3,0,0,4,3,3,0⟩] else []
      else
        if k = 253500 then [⟨2,0,3,0,2,4,3,0⟩] else []
  else
    if k < 253506 then
      if k < 253504 then
        if k = 253502 then [⟨2,0,2,3,0,3,4,0⟩,⟨2,0,3,0,3,2,4,0⟩] else []
      else
        if k = 253504 then [⟨0,2,3,4,0,0,3,2⟩,⟨0,3,3,0,3,0,4,1⟩,⟨3,0,0,1,4,3,3,0⟩] else []
    else
      if k < 253508 then
        if k = 253506 then [⟨0,2,4,2,0,3,0,3⟩,⟨2,0,3,0,3,4,0,2⟩,⟨2,2,0,0,3,4,3,0⟩,⟨3,0,0,2,2,4,3,0⟩] else []
      else
        if k = 253508 then [⟨0,4,0,3,2,2,0,3⟩,⟨3,0,0,2,3,2,4,0⟩,⟨3,0,1,0,3,4,3,0⟩] else []

def index1475Part130 (k : ℕ) : List Row :=
  if k < 253518 then
    if k < 253514 then
      if k < 253512 then
        if k = 253510 then [⟨0,3,3,0,4,0,1,3⟩,⟨0,4,0,3,3,0,1,3⟩,⟨3,0,0,3,1,3,4,0⟩] else []
      else
        if k = 253512 then [⟨0,2,4,3,0,0,2,3⟩,⟨0,3,4,0,0,3,2,2⟩,⟨3,0,0,2,3,4,0,2⟩] else []
    else
      if k < 253516 then
        if k = 253514 then [⟨0,3,2,3,2,0,0,4⟩,⟨0,3,2,4,0,0,2,3⟩,⟨0,4,2,0,2,3,0,3⟩,⟨0,4,2,0,3,0,3,2⟩,⟨2,0,2,4,0,3,0,3⟩] else []
      else
        if k = 253516 then [⟨0,3,3,1,3,0,0,4⟩,⟨3,0,0,3,3,0,4,1⟩,⟨3,0,0,4,0,3,3,1⟩,⟨3,1,0,0,3,3,4,0⟩] else []
  else
    if k < 253522 then
      if k < 253520 then
        if k = 253518 then [⟨0,3,4,0,2,0,2,3⟩,⟨2,0,4,0,2,3,0,3⟩,⟨2,0,4,0,3,0,3,2⟩] else []
      else
        if k = 253520 then [⟨0,4,3,0,0,2,3,2⟩] else []
    else
      if k < 253524 then
        if k = 253522 then [⟨0,3,3,3,0,0,1,4⟩,⟨0,4,3,0,0,3,1,3⟩,⟨1,3,0,3,3,0,0,4⟩,⟨1,4,0,0,3,3,0,3⟩,⟨2,0,3,2,3,0,0,4⟩,⟨3,0,0,3,4,0,1,3⟩,⟨3,0,0,4,1,3,0,3⟩,⟨3,0,0,4,2,0,3,2⟩] else []
      else
        if k = 253524 then [⟨2,2,0,3,0,4,0,3⟩] else []

def index1475Part131 (k : ℕ) : List Row :=
  if k < 253538 then
    if k < 253530 then
      if k < 253528 then
        if k = 253526 then [⟨3,0,1,3,0,4,0,3⟩,⟨3,0,2,0,4,0,3,2⟩] else []
      else
        if k = 253528 then [⟨0,4,3,1,0,0,3,3⟩,⟨3,0,3,0,0,3,4,1⟩,⟨4,0,0,0,3,3,3,1⟩] else []
    else
      if k < 253534 then
        if k = 253530 then [⟨2,3,0,0,2,4,0,3⟩,⟨3,0,3,0,0,4,2,2⟩] else []
      else
        if k = 253534 then [⟨1,3,3,0,0,3,0,4⟩,⟨1,4,0,3,0,0,3,3⟩,⟨2,3,0,0,4,0,2,3⟩,⟨3,0,3,0,2,0,4,2⟩] else []
  else
    if k < 253544 then
      if k < 253540 then
        if k = 253538 then [⟨3,0,3,0,2,2,0,4⟩] else []
      else
        if k = 253540 then [⟨2,3,0,2,0,3,0,4⟩,⟨3,0,3,0,3,0,1,4⟩,⟨3,0,3,1,0,3,0,4⟩,⟨3,1,0,4,0,0,3,3⟩,⟨3,2,0,0,3,0,4,2⟩] else []
    else
      if k < 253546 then
        if k = 253544 then [⟨3,0,4,0,0,1,3,3⟩,⟨3,2,0,0,3,2,0,4⟩,⟨4,0,0,3,0,2,2,3⟩] else []
      else
        if k = 253546 then [⟨2,3,0,3,0,0,2,4⟩,⟨2,4,0,0,0,3,2,3⟩,⟨3,0,3,2,0,0,2,4⟩,⟨4,0,0,3,1,0,3,3⟩] else []

def index1475Part132 (k : ℕ) : List Row :=
  if k < 253564 then
    if k < 253558 then
      if k < 253552 then
        if k = 253550 then [⟨2,3,2,0,0,0,4,3⟩,⟨4,0,2,0,0,3,2,3⟩] else []
      else
        if k = 253552 then [⟨3,1,3,0,0,0,4,3⟩,⟨4,1,0,0,3,0,3,3⟩] else []
    else
      if k < 253562 then
        if k = 253558 then [⟨3,3,0,0,0,3,1,4⟩,⟨3,3,0,0,1,0,4,3⟩] else []
      else
        if k = 253562 then [⟨3,2,2,0,0,0,3,4⟩] else []
  else
    if k < 254497 then
      if k < 254495 then
        if k = 253564 then [⟨3,3,0,1,0,0,3,4⟩] else []
      else
        if k = 254495 then [⟨0,0,3,3,3,4,1,0⟩] else []
    else
      if k < 254499 then
        if k = 254497 then [⟨0,0,3,3,4,2,2,0⟩] else []
      else
        if k = 254499 then [⟨0,0,3,3,4,3,0,1⟩,⟨0,0,3,4,2,3,2,0⟩] else []

def index1475Part133 (k : ℕ) : List Row :=
  if k < 254515 then
    if k < 254511 then
      if k < 254505 then
        if k = 254501 then [⟨0,0,3,4,3,1,3,0⟩,⟨0,0,4,2,3,3,2,0⟩] else []
      else
        if k = 254505 then [⟨0,0,4,3,2,2,3,0⟩,⟨0,2,0,4,3,3,2,0⟩] else []
    else
      if k < 254513 then
        if k = 254511 then [⟨0,0,4,3,3,2,0,2⟩] else []
      else
        if k = 254513 then [⟨0,3,0,2,3,4,2,0⟩] else []
  else
    if k < 254519 then
      if k < 254517 then
        if k = 254515 then [⟨0,3,0,2,4,2,3,0⟩] else []
      else
        if k = 254517 then [⟨0,2,2,3,0,4,3,0⟩] else []
    else
      if k < 254521 then
        if k = 254519 then [⟨0,3,0,3,3,1,4,0⟩,⟨1,0,3,3,0,4,3,0⟩,⟨1,0,4,0,3,3,3,0⟩,⟨2,0,0,3,3,4,2,0⟩] else []
      else
        if k = 254521 then [⟨2,0,0,3,4,2,3,0⟩] else []

def index1475Part134 (k : ℕ) : List Row :=
  if k < 254531 then
    if k < 254527 then
      if k < 254525 then
        if k = 254523 then [⟨0,1,3,3,4,0,0,3⟩,⟨0,2,3,0,4,3,0,2⟩,⟨0,2,3,2,0,3,4,0⟩,⟨0,3,0,3,4,0,3,1⟩,⟨0,3,2,0,2,4,3,0⟩,⟨2,0,0,4,2,3,3,0⟩] else []
      else
        if k = 254525 then [⟨0,3,1,3,0,3,4,0⟩,⟨0,3,2,0,3,2,4,0⟩] else []
    else
      if k < 254529 then
        if k = 254527 then [⟨2,0,2,0,4,3,3,0⟩] else []
      else
        if k = 254529 then [⟨0,3,0,4,3,0,2,2⟩,⟨0,3,2,0,3,4,0,2⟩,⟨2,0,0,4,3,3,0,2⟩] else []
  else
    if k < 254537 then
      if k < 254535 then
        if k = 254531 then [⟨0,3,0,4,3,1,0,3⟩,⟨1,3,0,0,3,4,3,0⟩] else []
      else
        if k = 254535 then [⟨0,2,4,0,3,2,0,3⟩,⟨0,4,0,3,0,3,3,1⟩,⟨2,0,3,0,2,3,4,0⟩] else []
    else
      if k < 254539 then
        if k = 254537 then [⟨0,3,1,4,0,3,0,3⟩,⟨1,0,4,3,0,3,0,3⟩,⟨3,0,0,1,3,4,3,0⟩] else []
      else
        if k = 254539 then [⟨0,4,0,2,3,2,0,3⟩] else []

def index1475Part135 (k : ℕ) : List Row :=
  if k < 254549 then
    if k < 254545 then
      if k < 254543 then
        if k = 254541 then [⟨0,2,3,3,2,0,0,4⟩,⟨0,2,3,4,0,0,2,3⟩,⟨0,4,0,3,1,3,0,3⟩,⟨0,4,0,3,2,0,3,2⟩,⟨2,2,0,0,3,3,4,0⟩,⟨3,0,0,2,2,3,4,0⟩] else []
      else
        if k = 254543 then [⟨0,3,3,1,0,4,0,3⟩,⟨3,0,1,0,3,3,4,0⟩] else []
    else
      if k < 254547 then
        if k = 254545 then [⟨0,3,2,2,3,0,0,4⟩,⟨2,0,3,0,4,2,0,3⟩] else []
      else
        if k = 254547 then [⟨0,3,3,2,0,0,4,2⟩,⟨0,3,4,0,0,2,3,2⟩] else []
  else
    if k < 254553 then
      if k < 254551 then
        if k = 254549 then [⟨0,3,4,0,0,3,1,3⟩,⟨1,3,0,3,0,4,0,3⟩,⟨2,0,3,2,0,4,0,3⟩] else []
      else
        if k = 254551 then [⟨0,3,3,2,0,2,0,4⟩,⟨0,4,2,0,3,0,2,3⟩,⟨2,0,2,3,3,0,0,4⟩,⟨3,0,0,2,4,2,0,3⟩] else []
    else
      if k < 254555 then
        if k = 254553 then [⟨2,0,3,3,0,0,4,2⟩,⟨3,0,0,4,0,3,2,2⟩] else []
      else
        if k = 254555 then [⟨0,3,4,1,0,0,3,3⟩,⟨2,0,4,0,3,0,2,3⟩] else []

def index1475Part136 (k : ℕ) : List Row :=
  if k < 254565 then
    if k < 254561 then
      if k < 254559 then
        if k = 254557 then [⟨0,4,2,2,0,0,3,3⟩,⟨0,4,3,0,0,2,2,3⟩,⟨2,0,3,3,0,2,0,4⟩] else []
      else
        if k = 254559 then [⟨0,4,3,0,1,0,3,3⟩,⟨3,0,0,4,2,0,2,3⟩,⟨3,0,2,0,2,4,0,3⟩,⟨3,1,0,0,4,3,0,3⟩] else []
    else
      if k < 254563 then
        if k = 254561 then [⟨2,0,4,2,0,0,3,3⟩] else []
      else
        if k = 254563 then [⟨3,0,2,0,4,0,2,3⟩] else []
  else
    if k < 254569 then
      if k < 254567 then
        if k = 254565 then [⟨2,2,0,4,0,0,3,3⟩,⟨2,3,0,0,3,0,4,2⟩,⟨4,0,0,0,3,3,2,2⟩] else []
      else
        if k = 254567 then [⟨3,0,1,4,0,0,3,3⟩,⟨3,0,3,0,0,4,1,3⟩] else []
    else
      if k < 254571 then
        if k = 254569 then [⟨2,3,0,0,3,2,0,4⟩,⟨3,0,2,2,0,3,0,4⟩] else []
      else
        if k = 254571 then [⟨3,0,3,0,1,3,0,4⟩,⟨3,1,0,3,0,3,0,4⟩,⟨4,0,0,2,0,3,3,2⟩] else []

def index1475Part137 (k : ℕ) : List Row :=
  if k < 254583 then
    if k < 254579 then
      if k < 254577 then
        if k = 254575 then [⟨3,0,2,3,0,0,2,4⟩] else []
      else
        if k = 254577 then [⟨2,2,3,0,0,0,4,3⟩,⟨3,2,0,0,2,3,0,4⟩,⟨4,0,0,2,2,0,3,3⟩] else []
    else
      if k < 254581 then
        if k = 254579 then [⟨4,0,0,3,0,1,3,3⟩,⟨4,0,1,0,3,0,3,3⟩] else []
      else
        if k = 254581 then [⟨2,4,0,0,0,2,3,3⟩] else []
  else
    if k < 254587 then
      if k < 254585 then
        if k = 254583 then [⟨3,2,0,2,0,0,4,3⟩] else []
      else
        if k = 254585 then [⟨4,0,2,0,0,2,3,3⟩] else []
    else
      if k < 254589 then
        if k = 254587 then [⟨2,3,2,0,0,0,3,4⟩] else []
      else
        if k = 254589 then [⟨3,1,3,0,0,0,3,4⟩] else []

def index1475Part138 (k : ℕ) : List Row :=
  if k < 255534 then
    if k < 254595 then
      if k < 254593 then
        if k = 254591 then [⟨3,3,0,0,0,1,4,3⟩] else []
      else
        if k = 254593 then [⟨3,3,0,0,0,2,2,4⟩] else []
    else
      if k < 255532 then
        if k = 254595 then [⟨3,3,0,0,1,0,3,4⟩] else []
      else
        if k = 255532 then [⟨0,0,3,3,3,4,0,1⟩,⟨0,0,3,3,4,1,3,0⟩] else []
  else
    if k < 255538 then
      if k < 255536 then
        if k = 255534 then [⟨0,0,3,4,2,2,3,0⟩] else []
      else
        if k = 255536 then [⟨0,0,4,2,3,2,3,0⟩,⟨0,2,0,3,4,3,2,0⟩] else []
    else
      if k < 255540 then
        if k = 255538 then [⟨0,0,4,3,1,3,3,0⟩] else []
      else
        if k = 255540 then [⟨0,0,3,4,3,2,0,2⟩,⟨0,2,0,4,3,2,3,0⟩] else []

def index1475Part139 (k : ℕ) : List Row :=
  if k < 255556 then
    if k < 255552 then
      if k < 255550 then
        if k = 255544 then [⟨0,0,4,3,2,3,0,2⟩,⟨0,0,4,3,3,0,3,1⟩,⟨0,1,3,3,0,4,3,0⟩,⟨0,1,4,0,3,3,3,0⟩] else []
      else
        if k = 255550 then [⟨0,2,3,0,2,4,3,0⟩,⟨0,3,0,3,1,4,3,0⟩,⟨0,3,1,0,4,3,3,0⟩] else []
    else
      if k < 255554 then
        if k = 255552 then [⟨0,2,2,3,0,3,4,0⟩,⟨0,2,3,0,3,2,4,0⟩,⟨0,3,0,3,2,2,4,0⟩] else []
      else
        if k = 255554 then [⟨0,3,0,2,4,3,0,2⟩,⟨1,0,3,3,0,3,4,0⟩] else []
  else
    if k < 255560 then
      if k < 255558 then
        if k = 255556 then [⟨0,2,3,0,3,4,0,2⟩,⟨0,3,0,3,2,4,0,2⟩] else []
      else
        if k = 255558 then [⟨0,3,2,0,2,3,4,0⟩] else []
    else
      if k < 255562 then
        if k = 255560 then [⟨0,3,0,3,4,0,2,2⟩,⟨2,0,0,3,4,3,0,2⟩,⟨2,0,2,0,3,4,3,0⟩] else []
      else
        if k = 255562 then [⟨0,1,4,3,0,3,0,3⟩,⟨0,3,0,3,4,1,0,3⟩] else []

def index1475Part140 (k : ℕ) : List Row :=
  if k < 255574 then
    if k < 255568 then
      if k < 255566 then
        if k = 255564 then [⟨0,2,2,4,0,3,0,3⟩,⟨0,3,0,4,2,2,0,3⟩] else []
      else
        if k = 255566 then [⟨0,3,0,4,3,0,1,3⟩,⟨1,0,3,4,0,3,0,3⟩,⟨1,3,0,0,3,3,4,0⟩] else []
    else
      if k < 255572 then
        if k = 255568 then [⟨0,2,4,0,2,3,0,3⟩,⟨0,2,4,0,3,0,3,2⟩,⟨0,3,2,0,4,2,0,3⟩,⟨0,3,3,0,0,4,3,1⟩] else []
      else
        if k = 255572 then [⟨0,2,3,2,3,0,0,4⟩,⟨0,3,2,2,0,4,0,3⟩,⟨0,4,0,2,2,3,0,3⟩,⟨0,4,0,2,3,0,3,2⟩,⟨0,4,0,3,0,3,2,2⟩,⟨3,0,0,1,3,3,4,0⟩] else []
  else
    if k < 255578 then
      if k < 255576 then
        if k = 255574 then [⟨0,3,1,3,3,0,0,4⟩,⟨0,3,3,0,1,4,0,3⟩,⟨0,4,1,0,3,3,0,3⟩] else []
      else
        if k = 255576 then [⟨0,3,2,3,0,0,4,2⟩] else []
    else
      if k < 255580 then
        if k = 255578 then [⟨0,4,0,3,2,0,2,3⟩,⟨2,0,2,3,0,4,0,3⟩,⟨2,0,3,0,4,0,3,2⟩] else []
      else
        if k = 255580 then [⟨0,3,2,3,0,2,0,4⟩,⟨0,3,3,0,3,1,0,4⟩,⟨3,0,0,3,0,4,3,1⟩] else []

def index1475Part141 (k : ℕ) : List Row :=
  if k < 255592 then
    if k < 255588 then
      if k < 255586 then
        if k = 255584 then [⟨0,3,4,0,0,2,2,3⟩,⟨2,2,0,0,4,3,0,3⟩,⟨3,0,0,2,4,0,3,2⟩] else []
      else
        if k = 255586 then [⟨0,3,4,0,1,0,3,3⟩,⟨0,4,1,3,0,0,3,3⟩,⟨3,0,0,3,1,4,0,3⟩,⟨3,0,1,0,4,3,0,3⟩] else []
    else
      if k < 255590 then
        if k = 255588 then [⟨3,0,0,4,0,2,3,2⟩] else []
      else
        if k = 255590 then [⟨1,3,0,4,0,0,3,3⟩,⟨3,0,0,4,0,3,1,3⟩] else []
  else
    if k < 255596 then
      if k < 255594 then
        if k = 255592 then [⟨0,4,3,0,0,1,3,3⟩,⟨3,0,0,3,3,1,0,4⟩,⟨3,1,0,0,3,4,0,3⟩] else []
      else
        if k = 255594 then [⟨3,0,2,0,3,0,4,2⟩] else []
    else
      if k < 255598 then
        if k = 255596 then [⟨2,2,0,3,0,3,0,4⟩] else []
      else
        if k = 255598 then [⟨3,0,1,3,0,3,0,4⟩,⟨3,0,2,0,3,2,0,4⟩] else []

def index1475Part142 (k : ℕ) : List Row :=
  if k < 255614 then
    if k < 255604 then
      if k < 255602 then
        if k = 255600 then [⟨3,0,3,0,0,2,4,2⟩,⟨4,0,0,0,3,2,3,2⟩] else []
      else
        if k = 255602 then [⟨1,3,3,0,0,0,4,3⟩,⟨2,3,0,0,2,3,0,4⟩,⟨4,0,0,0,3,3,1,3⟩] else []
    else
      if k < 255608 then
        if k = 255604 then [⟨3,2,0,0,0,4,3,2⟩] else []
      else
        if k = 255608 then [⟨2,3,0,2,0,0,4,3⟩,⟨3,0,3,0,2,0,2,4⟩,⟨3,0,3,1,0,0,4,3⟩,⟨4,0,0,1,3,0,3,3⟩,⟨4,0,0,2,0,3,2,3⟩] else []
  else
    if k < 255628 then
      if k < 255620 then
        if k = 255614 then [⟨2,2,3,0,0,0,3,4⟩,⟨3,2,0,0,3,0,2,4⟩] else []
      else
        if k = 255620 then [⟨3,2,0,2,0,0,3,4⟩] else []
    else
      if k < 256559 then
        if k = 255628 then [⟨3,3,0,0,0,1,3,4⟩] else []
      else
        if k = 256559 then [⟨0,0,2,4,3,3,2,0⟩] else []

def index1475Part143 (k : ℕ) : List Row :=
  if k < 256571 then
    if k < 256567 then
      if k < 256563 then
        if k = 256561 then [⟨0,0,3,2,4,3,2,0⟩] else []
      else
        if k = 256563 then [⟨0,0,3,3,2,4,2,0⟩] else []
    else
      if k < 256569 then
        if k = 256567 then [⟨0,0,3,4,1,3,3,0⟩] else []
      else
        if k = 256569 then [⟨0,0,4,2,2,3,3,0⟩,⟨0,2,0,3,3,4,2,0⟩] else []
  else
    if k < 256575 then
      if k < 256573 then
        if k = 256571 then [⟨0,0,3,3,4,2,0,2⟩,⟨0,2,0,3,4,2,3,0⟩] else []
      else
        if k = 256573 then [⟨0,0,3,4,2,3,0,2⟩,⟨0,0,3,4,3,0,3,1⟩,⟨0,2,0,4,2,3,3,0⟩] else []
    else
      if k < 256577 then
        if k = 256575 then [⟨0,0,4,2,3,3,0,2⟩] else []
      else
        if k = 256577 then [⟨0,2,2,0,4,3,3,0⟩] else []

def index1475Part144 (k : ℕ) : List Row :=
  if k < 256587 then
    if k < 256583 then
      if k < 256581 then
        if k = 256579 then [⟨0,1,3,3,0,3,4,0⟩,⟨0,2,0,4,3,3,0,2⟩,⟨0,3,0,1,4,3,3,0⟩,⟨1,0,3,0,4,3,3,0⟩] else []
      else
        if k = 256581 then [⟨0,0,4,3,3,0,2,2⟩,⟨0,3,0,2,2,4,3,0⟩] else []
    else
      if k < 256585 then
        if k = 256583 then [⟨0,0,4,3,3,1,0,3⟩,⟨0,3,0,2,3,2,4,0⟩,⟨0,3,1,0,3,4,3,0⟩] else []
      else
        if k = 256585 then [⟨0,2,3,0,2,3,4,0⟩,⟨0,3,0,3,1,3,4,0⟩,⟨2,0,0,2,4,3,3,0⟩] else []
  else
    if k < 256591 then
      if k < 256589 then
        if k = 256587 then [⟨0,3,0,2,3,4,0,2⟩,⟨2,0,0,3,2,4,3,0⟩] else []
      else
        if k = 256589 then [⟨2,0,0,3,3,2,4,0⟩] else []
    else
      if k < 256593 then
        if k = 256591 then [⟨0,1,3,4,0,3,0,3⟩,⟨0,3,0,3,3,0,4,1⟩,⟨0,3,0,4,0,3,3,1⟩] else []
      else
        if k = 256593 then [⟨2,0,0,3,3,4,0,2⟩] else []

def index1475Part145 (k : ℕ) : List Row :=
  if k < 256603 then
    if k < 256599 then
      if k < 256597 then
        if k = 256595 then [⟨0,2,3,0,4,2,0,3⟩,⟨2,0,2,0,3,3,4,0⟩] else []
      else
        if k = 256597 then [⟨0,3,0,3,4,0,1,3⟩,⟨0,3,0,4,1,3,0,3⟩,⟨0,3,0,4,2,0,3,2⟩] else []
    else
      if k < 256601 then
        if k = 256599 then [⟨0,2,3,2,0,4,0,3⟩] else []
      else
        if k = 256601 then [⟨0,2,2,3,3,0,0,4⟩,⟨0,3,1,3,0,4,0,3⟩,⟨0,3,2,0,4,0,3,2⟩,⟨2,0,0,4,3,2,0,3⟩] else []
  else
    if k < 256607 then
      if k < 256605 then
        if k = 256603 then [⟨0,2,3,3,0,0,4,2⟩,⟨0,3,3,0,0,3,4,1⟩,⟨0,4,0,1,3,3,0,3⟩,⟨1,0,3,3,3,0,0,4⟩] else []
      else
        if k = 256605 then [⟨0,2,4,0,3,0,2,3⟩,⟨0,3,3,0,0,4,2,2⟩] else []
    else
      if k < 256609 then
        if k = 256607 then [⟨0,2,3,3,0,2,0,4⟩,⟨0,4,0,3,0,2,3,2⟩] else []
      else
        if k = 256609 then [⟨0,3,3,0,2,0,4,2⟩,⟨0,4,0,2,3,0,2,3⟩,⟨0,4,0,3,0,3,1,3⟩,⟨1,3,0,0,4,3,0,3⟩] else []

def index1475Part146 (k : ℕ) : List Row :=
  if k < 256619 then
    if k < 256615 then
      if k < 256613 then
        if k = 256611 then [⟨0,2,4,2,0,0,3,3⟩,⟨2,0,3,0,2,4,0,3⟩] else []
      else
        if k = 256613 then [⟨0,3,3,0,2,2,0,4⟩,⟨0,4,2,0,0,3,3,2⟩] else []
    else
      if k < 256617 then
        if k = 256615 then [⟨0,3,3,0,3,0,1,4⟩,⟨0,3,3,1,0,3,0,4⟩,⟨2,0,3,0,4,0,2,3⟩,⟨3,0,0,1,4,3,0,3⟩,⟨3,0,0,3,0,3,4,1⟩] else []
      else
        if k = 256617 then [⟨2,0,4,0,0,3,3,2⟩,⟨2,2,0,0,3,4,0,3⟩,⟨3,0,0,2,2,4,0,3⟩,⟨3,0,0,3,0,4,2,2⟩] else []
  else
    if k < 256623 then
      if k < 256621 then
        if k = 256619 then [⟨0,3,4,0,0,1,3,3⟩,⟨0,4,2,0,2,0,3,3⟩,⟨2,0,2,4,0,0,3,3⟩,⟨3,0,1,0,3,4,0,3⟩] else []
      else
        if k = 256621 then [⟨0,3,3,2,0,0,2,4⟩,⟨1,3,0,3,0,3,0,4⟩,⟨2,0,3,2,0,3,0,4⟩,⟨3,0,0,2,4,0,2,3⟩,⟨3,0,0,3,2,0,4,2⟩] else []
    else
      if k < 256625 then
        if k = 256623 then [⟨2,0,4,0,2,0,3,3⟩] else []
      else
        if k = 256625 then [⟨3,0,0,3,2,2,0,4⟩,⟨3,0,0,4,0,2,2,3⟩] else []

def index1475Part147 (k : ℕ) : List Row :=
  if k < 256637 then
    if k < 256631 then
      if k < 256629 then
        if k = 256627 then [⟨1,4,0,0,3,0,3,3⟩,⟨2,0,3,3,0,0,2,4⟩,⟨3,0,0,3,3,0,1,4⟩,⟨3,0,0,4,1,0,3,3⟩] else []
      else
        if k = 256629 then [⟨2,3,0,0,0,4,3,2⟩] else []
    else
      if k < 256633 then
        if k = 256631 then [⟨3,0,2,0,2,3,0,4⟩] else []
      else
        if k = 256633 then [⟨4,0,0,0,2,3,3,2⟩] else []
  else
    if k < 256641 then
      if k < 256639 then
        if k = 256637 then [⟨3,0,2,2,0,0,4,3⟩,⟨4,0,0,0,3,2,2,3⟩] else []
      else
        if k = 256639 then [⟨1,3,3,0,0,0,3,4⟩,⟨2,3,0,0,3,0,2,4⟩,⟨3,0,3,0,0,3,1,4⟩,⟨3,0,3,0,1,0,4,3⟩,⟨3,1,0,3,0,0,4,3⟩,⟨3,2,0,0,0,3,4,2⟩] else []
    else
      if k < 256643 then
        if k = 256641 then [⟨3,2,0,0,0,4,2,3⟩] else []
      else
        if k = 256643 then [⟨4,0,0,2,0,2,3,3⟩] else []

def index1475Part148 (k : ℕ) : List Row :=
  if k < 257596 then
    if k < 257590 then
      if k < 256651 then
        if k = 256645 then [⟨2,3,0,2,0,0,3,4⟩,⟨3,0,3,1,0,0,3,4⟩,⟨3,2,0,0,2,0,4,3⟩] else []
      else
        if k = 256651 then [⟨4,1,0,0,0,3,3,3⟩] else []
    else
      if k < 257594 then
        if k = 257590 then [⟨0,0,2,3,4,3,2,0⟩] else []
      else
        if k = 257594 then [⟨0,0,2,4,3,2,3,0⟩,⟨0,0,3,2,3,4,2,0⟩] else []
  else
    if k < 257604 then
      if k < 257600 then
        if k = 257596 then [⟨0,0,3,2,4,2,3,0⟩] else []
      else
        if k = 257600 then [⟨0,0,3,3,3,1,4,0⟩,⟨0,0,4,1,3,3,3,0⟩] else []
    else
      if k < 257610 then
        if k = 257604 then [⟨0,0,3,3,4,0,3,1⟩,⟨0,1,3,0,4,3,3,0⟩] else []
      else
        if k = 257610 then [⟨0,0,3,4,3,0,2,2⟩,⟨0,2,0,3,4,3,0,2⟩,⟨0,2,2,0,3,4,3,0⟩] else []

def index1475Part149 (k : ℕ) : List Row :=
  if k < 257626 then
    if k < 257618 then
      if k < 257616 then
        if k = 257612 then [⟨0,0,3,4,3,1,0,3⟩,⟨0,3,0,1,3,4,3,0⟩,⟨1,0,3,0,3,4,3,0⟩] else []
      else
        if k = 257616 then [⟨0,0,4,3,2,2,0,3⟩,⟨0,3,0,2,2,3,4,0⟩] else []
    else
      if k < 257622 then
        if k = 257618 then [⟨0,0,4,3,3,0,1,3⟩,⟨0,3,1,0,3,3,4,0⟩,⟨2,0,0,2,3,4,3,0⟩] else []
      else
        if k = 257622 then [⟨2,0,0,3,2,3,4,0⟩] else []
  else
    if k < 257630 then
      if k < 257628 then
        if k = 257626 then [⟨0,3,0,2,4,2,0,3⟩] else []
      else
        if k = 257628 then [⟨0,1,3,3,3,0,0,4⟩,⟨0,2,2,3,0,4,0,3⟩,⟨0,2,3,0,4,0,3,2⟩,⟨0,3,0,4,0,3,2,2⟩,⟨0,4,0,0,3,3,3,1⟩] else []
    else
      if k < 257632 then
        if k = 257630 then [⟨1,0,3,3,0,4,0,3⟩,⟨1,0,4,0,3,3,0,3⟩] else []
      else
        if k = 257632 then [⟨2,0,0,3,4,2,0,3⟩] else []

def index1475Part150 (k : ℕ) : List Row :=
  if k < 257644 then
    if k < 257640 then
      if k < 257638 then
        if k = 257634 then [⟨0,3,0,4,2,0,2,3⟩,⟨0,3,2,0,2,4,0,3⟩,⟨2,0,0,4,2,3,0,3⟩,⟨2,0,0,4,3,0,3,2⟩] else []
      else
        if k = 257638 then [⟨0,3,2,0,4,0,2,3⟩,⟨2,0,2,0,4,3,0,3⟩] else []
    else
      if k < 257642 then
        if k = 257640 then [⟨3,0,0,0,4,3,3,1⟩] else []
      else
        if k = 257642 then [⟨0,3,1,4,0,0,3,3⟩,⟨0,3,3,0,0,4,1,3⟩,⟨1,0,4,3,0,0,3,3⟩,⟨1,3,0,0,3,4,0,3⟩] else []
  else
    if k < 257648 then
      if k < 257646 then
        if k = 257644 then [⟨0,3,2,2,0,3,0,4⟩,⟨0,4,0,3,0,2,2,3⟩] else []
      else
        if k = 257646 then [⟨0,3,3,0,1,3,0,4⟩,⟨0,4,0,3,1,0,3,3⟩,⟨2,0,3,0,3,0,4,2⟩] else []
    else
      if k < 257650 then
        if k = 257648 then [⟨3,0,0,1,3,4,0,3⟩] else []
      else
        if k = 257650 then [⟨0,3,2,3,0,0,2,4⟩,⟨0,4,2,0,0,3,2,3⟩,⟨2,0,2,3,0,3,0,4⟩,⟨2,0,3,0,3,2,0,4⟩] else []

def index1475Part151 (k : ℕ) : List Row :=
  if k < 257660 then
    if k < 257656 then
      if k < 257654 then
        if k = 257652 then [⟨3,0,0,2,3,0,4,2⟩] else []
      else
        if k = 257654 then [⟨2,0,4,0,0,3,2,3⟩,⟨3,0,0,3,0,4,1,3⟩] else []
    else
      if k < 257658 then
        if k = 257656 then [⟨3,0,0,2,3,2,0,4⟩] else []
      else
        if k = 257658 then [⟨3,0,0,3,1,3,0,4⟩,⟨3,0,2,0,0,4,3,2⟩] else []
  else
    if k < 257666 then
      if k < 257664 then
        if k = 257660 then [⟨3,0,0,4,0,1,3,3⟩] else []
      else
        if k = 257664 then [⟨2,2,0,3,0,0,4,3⟩,⟨2,3,0,0,0,3,4,2⟩,⟨3,1,0,0,3,3,0,4⟩,⟨3,1,0,0,4,0,3,3⟩] else []
    else
      if k < 257668 then
        if k = 257666 then [⟨2,3,0,0,0,4,2,3⟩,⟨3,0,1,3,0,0,4,3⟩] else []
      else
        if k = 257668 then [⟨3,0,2,0,3,0,2,4⟩] else []

def index1475Part152 (k : ℕ) : List Row :=
  if k < 257678 then
    if k < 257674 then
      if k < 257672 then
        if k = 257670 then [⟨2,3,0,0,2,0,4,3⟩,⟨4,0,0,0,2,3,2,3⟩] else []
      else
        if k = 257672 then [⟨3,0,3,0,0,1,4,3⟩,⟨4,0,0,0,3,1,3,3⟩] else []
    else
      if k < 257676 then
        if k = 257674 then [⟨3,0,2,2,0,0,3,4⟩,⟨3,0,3,0,0,2,2,4⟩] else []
      else
        if k = 257676 then [⟨3,0,3,0,1,0,3,4⟩,⟨3,1,0,3,0,0,3,4⟩] else []
  else
    if k < 258623 then
      if k < 257682 then
        if k = 257678 then [⟨4,0,1,0,0,3,3,3⟩] else []
      else
        if k = 257682 then [⟨3,2,0,0,2,0,3,4⟩] else []
    else
      if k < 258625 then
        if k = 258623 then [⟨0,0,2,3,3,4,2,0⟩] else []
      else
        if k = 258625 then [⟨0,0,2,3,4,2,3,0⟩] else []

def index1475Part153 (k : ℕ) : List Row :=
  if k < 258637 then
    if k < 258633 then
      if k < 258631 then
        if k = 258627 then [⟨0,0,2,4,2,3,3,0⟩] else []
      else
        if k = 258631 then [⟨0,0,3,3,1,4,3,0⟩] else []
    else
      if k < 258635 then
        if k = 258633 then [⟨0,0,2,4,3,3,0,2⟩,⟨0,0,3,3,2,2,4,0⟩] else []
      else
        if k = 258635 then [⟨0,0,3,2,4,3,0,2⟩,⟨0,2,0,2,4,3,3,0⟩,⟨1,0,0,4,3,3,3,0⟩] else []
  else
    if k < 258641 then
      if k < 258639 then
        if k = 258637 then [⟨0,0,3,3,2,4,0,2⟩,⟨0,1,3,0,3,4,3,0⟩,⟨0,2,0,3,2,4,3,0⟩] else []
      else
        if k = 258639 then [⟨0,2,0,3,3,2,4,0⟩] else []
    else
      if k < 258643 then
        if k = 258641 then [⟨0,0,3,3,4,0,2,2⟩] else []
      else
        if k = 258643 then [⟨0,0,3,3,4,1,0,3⟩,⟨0,0,4,3,0,3,3,1⟩,⟨0,2,0,3,3,4,0,2⟩] else []

def index1475Part154 (k : ℕ) : List Row :=
  if k < 258653 then
    if k < 258649 then
      if k < 258647 then
        if k = 258645 then [⟨0,0,3,4,2,2,0,3⟩,⟨0,2,2,0,3,3,4,0⟩] else []
      else
        if k = 258647 then [⟨0,0,3,4,3,0,1,3⟩,⟨0,0,4,2,3,2,0,3⟩,⟨0,3,0,1,3,3,4,0⟩,⟨1,0,3,0,3,3,4,0⟩] else []
    else
      if k < 258651 then
        if k = 258649 then [⟨0,0,4,3,1,3,0,3⟩,⟨0,0,4,3,2,0,3,2⟩] else []
      else
        if k = 258651 then [⟨0,2,0,4,3,2,0,3⟩] else []
  else
    if k < 258659 then
      if k < 258655 then
        if k = 258653 then [⟨2,0,0,2,3,3,4,0⟩] else []
      else
        if k = 258655 then [⟨0,1,3,3,0,4,0,3⟩,⟨0,1,4,0,3,3,0,3⟩,⟨0,3,0,3,0,4,3,1⟩] else []
    else
      if k < 258661 then
        if k = 258659 then [⟨0,3,0,2,4,0,3,2⟩] else []
      else
        if k = 258661 then [⟨0,2,3,0,2,4,0,3⟩,⟨0,3,0,3,1,4,0,3⟩,⟨0,3,1,0,4,3,0,3⟩] else []

def index1475Part155 (k : ℕ) : List Row :=
  if k < 258671 then
    if k < 258667 then
      if k < 258665 then
        if k = 258663 then [⟨0,3,0,4,0,2,3,2⟩] else []
      else
        if k = 258665 then [⟨0,2,3,0,4,0,2,3⟩,⟨0,3,0,4,0,3,1,3⟩,⟨0,4,0,0,3,3,2,2⟩,⟨2,0,0,3,4,0,3,2⟩] else []
    else
      if k < 258669 then
        if k = 258667 then [⟨0,1,4,3,0,0,3,3⟩,⟨0,2,4,0,0,3,3,2⟩,⟨0,3,0,3,3,1,0,4⟩] else []
      else
        if k = 258669 then [⟨0,2,2,4,0,0,3,3⟩,⟨0,3,2,0,3,0,4,2⟩] else []
  else
    if k < 258675 then
      if k < 258673 then
        if k = 258671 then [⟨0,2,3,2,0,3,0,4⟩,⟨0,4,0,2,0,3,3,2⟩,⟨1,0,3,4,0,0,3,3⟩,⟨2,0,0,4,3,0,2,3⟩,⟨2,0,2,0,3,4,0,3⟩] else []
      else
        if k = 258673 then [⟨0,2,4,0,2,0,3,3⟩,⟨0,3,1,3,0,3,0,4⟩,⟨0,3,2,0,3,2,0,4⟩,⟨3,0,0,0,3,4,3,1⟩] else []
    else
      if k < 258677 then
        if k = 258675 then [⟨0,3,3,0,0,2,4,2⟩] else []
      else
        if k = 258677 then [⟨0,2,3,3,0,0,2,4⟩,⟨0,4,0,2,2,0,3,3⟩,⟨3,0,0,0,4,3,2,2⟩] else []

def index1475Part156 (k : ℕ) : List Row :=
  if k < 258689 then
    if k < 258685 then
      if k < 258683 then
        if k = 258679 then [⟨0,4,0,3,0,1,3,3⟩,⟨0,4,1,0,3,0,3,3⟩] else []
      else
        if k = 258683 then [⟨0,3,3,0,2,0,2,4⟩,⟨0,3,3,1,0,0,4,3⟩,⟨2,0,3,0,2,3,0,4⟩] else []
    else
      if k < 258687 then
        if k = 258685 then [⟨0,4,2,0,0,2,3,3⟩] else []
      else
        if k = 258687 then [⟨3,0,0,3,0,2,4,2⟩] else []
  else
    if k < 258693 then
      if k < 258691 then
        if k = 258689 then [⟨1,3,0,3,0,0,4,3⟩,⟨2,0,3,2,0,0,4,3⟩,⟨2,0,4,0,0,2,3,3⟩,⟨2,2,0,0,3,3,0,4⟩,⟨2,2,0,0,4,0,3,3⟩,⟨3,0,0,2,2,3,0,4⟩] else []
      else
        if k = 258691 then [⟨3,0,1,0,3,3,0,4⟩,⟨3,0,1,0,4,0,3,3⟩] else []
    else
      if k < 258695 then
        if k = 258693 then [⟨3,0,2,0,0,3,4,2⟩] else []
      else
        if k = 258695 then [⟨3,0,0,3,2,0,2,4⟩,⟨3,0,2,0,0,4,2,3⟩] else []

def index1475Part157 (k : ℕ) : List Row :=
  if k < 258707 then
    if k < 258703 then
      if k < 258701 then
        if k = 258699 then [⟨3,0,2,0,2,0,4,3⟩] else []
      else
        if k = 258701 then [⟨2,2,0,3,0,0,3,4⟩] else []
    else
      if k < 258705 then
        if k = 258703 then [⟨3,0,1,3,0,0,3,4⟩] else []
      else
        if k = 258705 then [⟨4,0,0,0,2,2,3,3⟩] else []
  else
    if k < 258711 then
      if k < 258709 then
        if k = 258707 then [⟨2,3,0,0,2,0,3,4⟩,⟨4,0,0,1,0,3,3,3⟩] else []
      else
        if k = 258709 then [⟨3,0,3,0,0,1,3,4⟩] else []
    else
      if k < 258713 then
        if k = 258711 then [⟨3,2,0,0,0,2,4,3⟩] else []
      else
        if k = 258713 then [⟨3,2,0,0,0,3,2,4⟩] else []

def index1475Part158 (k : ℕ) : List Row :=
  if k < 259668 then
    if k < 259664 then
      if k < 259662 then
        if k = 259660 then [⟨0,0,3,1,4,3,3,0⟩,⟨0,1,0,4,3,3,3,0⟩] else []
      else
        if k = 259662 then [⟨0,0,3,2,2,4,3,0⟩] else []
    else
      if k < 259666 then
        if k = 259664 then [⟨0,0,2,3,4,3,0,2⟩,⟨0,0,3,2,3,2,4,0⟩] else []
      else
        if k = 259666 then [⟨0,0,3,3,1,3,4,0⟩,⟨1,0,0,3,4,3,3,0⟩] else []
  else
    if k < 259678 then
      if k < 259672 then
        if k = 259668 then [⟨0,0,3,2,3,4,0,2⟩,⟨0,2,0,2,3,4,3,0⟩] else []
      else
        if k = 259672 then [⟨0,0,3,3,3,0,4,1⟩,⟨0,0,3,4,0,3,3,1⟩,⟨0,1,3,0,3,3,4,0⟩,⟨0,2,0,3,2,3,4,0⟩] else []
    else
      if k < 259680 then
        if k = 259678 then [⟨0,0,3,3,4,0,1,3⟩,⟨0,0,3,4,1,3,0,3⟩,⟨0,0,3,4,2,0,3,2⟩] else []
      else
        if k = 259680 then [⟨0,0,4,2,2,3,0,3⟩,⟨0,0,4,2,3,0,3,2⟩,⟨0,0,4,3,0,3,2,2⟩] else []

def index1475Part159 (k : ℕ) : List Row :=
  if k < 259690 then
    if k < 259686 then
      if k < 259684 then
        if k = 259682 then [⟨0,2,0,3,4,2,0,3⟩] else []
      else
        if k = 259684 then [⟨0,2,0,4,2,3,0,3⟩,⟨0,2,0,4,3,0,3,2⟩] else []
    else
      if k < 259688 then
        if k = 259686 then [⟨0,0,4,3,2,0,2,3⟩] else []
      else
        if k = 259688 then [⟨0,2,2,0,4,3,0,3⟩] else []
  else
    if k < 259694 then
      if k < 259692 then
        if k = 259690 then [⟨0,3,0,1,4,3,0,3⟩,⟨0,3,0,3,0,3,4,1⟩,⟨1,0,3,0,4,3,0,3⟩] else []
      else
        if k = 259692 then [⟨0,3,0,2,2,4,0,3⟩,⟨0,3,0,3,0,4,2,2⟩] else []
    else
      if k < 259696 then
        if k = 259694 then [⟨0,3,1,0,3,4,0,3⟩] else []
      else
        if k = 259696 then [⟨0,1,3,4,0,0,3,3⟩,⟨0,2,3,0,3,0,4,2⟩,⟨0,3,0,2,4,0,2,3⟩,⟨0,3,0,3,2,0,4,2⟩,⟨2,0,0,2,4,3,0,3⟩] else []

def index1475Part160 (k : ℕ) : List Row :=
  if k < 259706 then
    if k < 259702 then
      if k < 259700 then
        if k = 259698 then [⟨2,0,0,3,2,4,0,3⟩] else []
      else
        if k = 259700 then [⟨0,2,2,3,0,3,0,4⟩,⟨0,2,3,0,3,2,0,4⟩,⟨0,3,0,3,2,2,0,4⟩,⟨0,3,0,4,0,2,2,3⟩,⟨0,4,0,0,3,2,3,2⟩] else []
    else
      if k < 259704 then
        if k = 259702 then [⟨0,3,0,3,3,0,1,4⟩,⟨0,3,0,4,1,0,3,3⟩,⟨0,4,0,0,3,3,1,3⟩,⟨1,0,3,3,0,3,0,4⟩,⟨2,0,0,3,4,0,2,3⟩] else []
      else
        if k = 259704 then [⟨0,2,4,0,0,3,2,3⟩] else []
  else
    if k < 259710 then
      if k < 259708 then
        if k = 259706 then [⟨0,3,2,0,2,3,0,4⟩] else []
      else
        if k = 259708 then [⟨0,4,0,1,3,0,3,3⟩,⟨0,4,0,2,0,3,2,3⟩,⟨3,0,0,0,3,3,4,1⟩] else []
    else
      if k < 259712 then
        if k = 259710 then [⟨2,0,3,0,0,4,3,2⟩,⟨3,0,0,0,3,4,2,2⟩] else []
      else
        if k = 259712 then [⟨0,3,2,2,0,0,4,3⟩,⟨3,0,0,0,4,2,3,2⟩] else []

def index1475Part161 (k : ℕ) : List Row :=
  if k < 259726 then
    if k < 259718 then
      if k < 259716 then
        if k = 259714 then [⟨0,3,3,0,0,3,1,4⟩,⟨0,3,3,0,1,0,4,3⟩,⟨1,3,0,0,3,3,0,4⟩,⟨1,3,0,0,4,0,3,3⟩,⟨3,0,0,0,4,3,1,3⟩] else []
      else
        if k = 259716 then [⟨3,0,0,2,0,4,3,2⟩] else []
    else
      if k < 259720 then
        if k = 259718 then [⟨2,0,2,3,0,0,4,3⟩] else []
      else
        if k = 259720 then [⟨0,3,3,1,0,0,3,4⟩,⟨2,0,3,0,3,0,2,4⟩,⟨3,0,0,1,3,3,0,4⟩,⟨3,0,0,1,4,0,3,3⟩] else []
  else
    if k < 259736 then
      if k < 259732 then
        if k = 259726 then [⟨1,3,0,3,0,0,3,4⟩,⟨1,4,0,0,0,3,3,3⟩,⟨2,0,3,2,0,0,3,4⟩,⟨3,0,0,2,3,0,2,4⟩,⟨3,0,0,3,0,3,1,4⟩,⟨3,0,0,3,1,0,4,3⟩] else []
      else
        if k = 259732 then [⟨3,1,0,0,3,0,4,3⟩] else []
    else
      if k < 259738 then
        if k = 259736 then [⟨2,3,0,0,0,2,4,3⟩,⟨3,0,2,0,2,0,3,4⟩] else []
      else
        if k = 259738 then [⟨2,3,0,0,0,3,2,4⟩,⟨4,0,0,0,1,3,3,3⟩] else []

def index1475Part162 (k : ℕ) : List Row :=
  if k < 260693 then
    if k < 260689 then
      if k < 260687 then
        if k = 259748 then [⟨3,2,0,0,0,2,3,4⟩] else []
      else
        if k = 260687 then [⟨0,0,1,4,3,3,3,0⟩] else []
    else
      if k < 260691 then
        if k = 260689 then [⟨0,0,2,2,4,3,3,0⟩] else []
      else
        if k = 260691 then [⟨0,0,2,3,2,4,3,0⟩,⟨0,1,0,3,4,3,3,0⟩] else []
  else
    if k < 260699 then
      if k < 260697 then
        if k = 260693 then [⟨0,0,2,3,3,2,4,0⟩,⟨0,0,3,1,3,4,3,0⟩] else []
      else
        if k = 260697 then [⟨0,0,2,3,3,4,0,2⟩,⟨0,0,3,2,2,3,4,0⟩] else []
    else
      if k < 260703 then
        if k = 260699 then [⟨1,0,0,3,3,4,3,0⟩] else []
      else
        if k = 260703 then [⟨0,2,0,2,3,3,4,0⟩] else []

def index1475Part163 (k : ℕ) : List Row :=
  if k < 260715 then
    if k < 260709 then
      if k < 260707 then
        if k = 260705 then [⟨0,0,2,4,3,2,0,3⟩] else []
      else
        if k = 260707 then [⟨0,0,3,2,4,2,0,3⟩] else []
    else
      if k < 260711 then
        if k = 260709 then [⟨0,0,3,4,0,3,2,2⟩] else []
      else
        if k = 260711 then [⟨0,0,4,1,3,3,0,3⟩] else []
  else
    if k < 260721 then
      if k < 260717 then
        if k = 260715 then [⟨0,0,3,4,2,0,2,3⟩,⟨0,0,4,3,0,2,3,2⟩,⟨0,1,3,0,4,3,0,3⟩,⟨0,2,0,3,4,0,3,2⟩,⟨0,3,0,0,4,3,3,1⟩] else []
      else
        if k = 260717 then [⟨0,0,4,2,3,0,2,3⟩,⟨0,0,4,3,0,3,1,3⟩] else []
    else
      if k < 260723 then
        if k = 260721 then [⟨0,2,0,4,3,0,2,3⟩,⟨0,2,2,0,3,4,0,3⟩] else []
      else
        if k = 260723 then [⟨0,3,0,1,3,4,0,3⟩,⟨1,0,3,0,3,4,0,3⟩] else []

def index1475Part164 (k : ℕ) : List Row :=
  if k < 260735 then
    if k < 260731 then
      if k < 260729 then
        if k = 260727 then [⟨0,1,3,3,0,3,0,4⟩,⟨0,3,0,2,3,0,4,2⟩] else []
      else
        if k = 260729 then [⟨0,3,0,3,0,4,1,3⟩,⟨2,0,0,2,3,4,0,3⟩] else []
    else
      if k < 260733 then
        if k = 260731 then [⟨0,3,0,2,3,2,0,4⟩] else []
      else
        if k = 260733 then [⟨0,2,3,0,2,3,0,4⟩,⟨0,3,0,3,1,3,0,4⟩,⟨0,3,2,0,0,4,3,2⟩,⟨0,4,0,0,2,3,3,2⟩,⟨2,0,0,3,3,0,4,2⟩,⟨2,0,0,4,0,3,3,2⟩] else []
  else
    if k < 260739 then
      if k < 260737 then
        if k = 260735 then [⟨0,3,0,4,0,1,3,3⟩,⟨1,0,4,0,3,0,3,3⟩] else []
      else
        if k = 260737 then [⟨0,4,0,0,3,2,2,3⟩,⟨2,0,0,3,3,2,0,4⟩] else []
    else
      if k < 260741 then
        if k = 260739 then [⟨0,2,3,2,0,0,4,3⟩,⟨0,2,4,0,0,2,3,3⟩,⟨2,0,0,4,2,0,3,3⟩] else []
      else
        if k = 260741 then [⟨0,3,1,3,0,0,4,3⟩] else []

def index1475Part165 (k : ℕ) : List Row :=
  if k < 260751 then
    if k < 260747 then
      if k < 260745 then
        if k = 260743 then [⟨0,3,2,0,3,0,2,4⟩,⟨0,4,0,2,0,2,3,3⟩,⟨2,0,2,0,3,3,0,4⟩,⟨2,0,2,0,4,0,3,3⟩] else []
      else
        if k = 260745 then [⟨2,0,3,0,0,3,4,2⟩] else []
    else
      if k < 260749 then
        if k = 260747 then [⟨0,3,3,0,0,1,4,3⟩,⟨2,0,3,0,0,4,2,3⟩,⟨3,0,0,0,3,4,1,3⟩] else []
      else
        if k = 260749 then [⟨0,3,2,2,0,0,3,4⟩,⟨0,3,3,0,0,2,2,4⟩,⟨3,0,0,0,4,2,2,3⟩] else []
  else
    if k < 260755 then
      if k < 260753 then
        if k = 260751 then [⟨0,3,3,0,1,0,3,4⟩,⟨2,0,3,0,2,0,4,3⟩,⟨3,0,0,2,0,3,4,2⟩] else []
      else
        if k = 260753 then [⟨3,0,0,2,0,4,2,3⟩] else []
    else
      if k < 260757 then
        if k = 260755 then [⟨2,0,2,3,0,0,3,4⟩] else []
      else
        if k = 260757 then [⟨2,2,0,0,3,0,4,3⟩,⟨3,0,0,2,2,0,4,3⟩] else []

def index1475Part166 (k : ℕ) : List Row :=
  if k < 260767 then
    if k < 260763 then
      if k < 260761 then
        if k = 260759 then [⟨3,0,0,3,0,1,4,3⟩,⟨3,0,1,0,3,0,4,3⟩] else []
      else
        if k = 260761 then [⟨3,0,0,3,0,2,2,4⟩] else []
    else
      if k < 260765 then
        if k = 260763 then [⟨3,0,0,3,1,0,3,4⟩] else []
      else
        if k = 260765 then [⟨3,0,2,0,0,2,4,3⟩] else []
  else
    if k < 260773 then
      if k < 260769 then
        if k = 260767 then [⟨3,0,2,0,0,3,2,4⟩] else []
      else
        if k = 260769 then [⟨3,1,0,0,3,0,3,4⟩] else []
    else
      if k < 261718 then
        if k = 260773 then [⟨2,3,0,0,0,2,3,4⟩] else []
      else
        if k = 261718 then [⟨0,0,1,3,4,3,3,0⟩] else []

def index1475Part167 (k : ℕ) : List Row :=
  if k < 261734 then
    if k < 261726 then
      if k < 261724 then
        if k = 261722 then [⟨0,0,2,2,3,4,3,0⟩] else []
      else
        if k = 261724 then [⟨0,1,0,3,3,4,3,0⟩] else []
    else
      if k < 261728 then
        if k = 261726 then [⟨0,0,2,3,2,3,4,0⟩] else []
      else
        if k = 261728 then [⟨0,0,3,1,3,3,4,0⟩] else []
  else
    if k < 261738 then
      if k < 261736 then
        if k = 261734 then [⟨1,0,0,3,3,3,4,0⟩] else []
      else
        if k = 261736 then [⟨0,0,2,3,4,2,0,3⟩,⟨0,0,3,3,0,4,3,1⟩,⟨0,0,4,0,3,3,3,1⟩] else []
    else
      if k < 261740 then
        if k = 261738 then [⟨0,0,2,4,2,3,0,3⟩,⟨0,0,2,4,3,0,3,2⟩] else []
      else
        if k = 261740 then [⟨0,0,3,2,4,0,3,2⟩] else []

def index1475Part168 (k : ℕ) : List Row :=
  if k < 261752 then
    if k < 261746 then
      if k < 261744 then
        if k = 261742 then [⟨0,0,3,3,1,4,0,3⟩] else []
      else
        if k = 261744 then [⟨0,0,3,4,0,2,3,2⟩] else []
    else
      if k < 261748 then
        if k = 261746 then [⟨0,0,3,4,0,3,1,3⟩,⟨0,2,0,2,4,3,0,3⟩,⟨1,0,0,4,3,3,0,3⟩] else []
      else
        if k = 261748 then [⟨0,0,3,3,3,1,0,4⟩,⟨0,1,3,0,3,4,0,3⟩,⟨0,2,0,3,2,4,0,3⟩,⟨0,3,0,0,3,4,3,1⟩] else []
  else
    if k < 261760 then
      if k < 261754 then
        if k = 261752 then [⟨0,0,4,3,0,2,2,3⟩,⟨0,2,0,3,4,0,2,3⟩,⟨0,3,0,0,4,3,2,2⟩] else []
      else
        if k = 261754 then [⟨0,0,4,3,1,0,3,3⟩] else []
    else
      if k < 261762 then
        if k = 261760 then [⟨0,1,4,0,3,0,3,3⟩,⟨0,2,3,0,0,4,3,2⟩] else []
      else
        if k = 261762 then [⟨0,3,0,3,0,2,4,2⟩] else []

def index1475Part169 (k : ℕ) : List Row :=
  if k < 261772 then
    if k < 261768 then
      if k < 261766 then
        if k = 261764 then [⟨0,3,0,2,2,3,0,4⟩] else []
      else
        if k = 261766 then [⟨0,3,1,0,3,3,0,4⟩,⟨0,3,1,0,4,0,3,3⟩] else []
    else
      if k < 261770 then
        if k = 261768 then [⟨0,2,2,3,0,0,4,3⟩,⟨0,3,2,0,0,3,4,2⟩] else []
      else
        if k = 261770 then [⟨0,2,3,0,3,0,2,4⟩,⟨0,3,0,3,2,0,2,4⟩,⟨0,3,2,0,0,4,2,3⟩,⟨0,4,0,0,2,3,2,3⟩,⟨1,0,3,3,0,0,4,3⟩,⟨2,0,0,3,2,3,0,4⟩,⟨2,0,0,4,0,3,2,3⟩] else []
  else
    if k < 261776 then
      if k < 261774 then
        if k = 261772 then [⟨0,4,0,0,3,1,3,3⟩] else []
      else
        if k = 261774 then [⟨0,3,2,0,2,0,4,3⟩] else []
    else
      if k < 261778 then
        if k = 261776 then [⟨0,2,3,2,0,0,3,4⟩] else []
      else
        if k = 261778 then [⟨0,3,1,3,0,0,3,4⟩,⟨0,4,1,0,0,3,3,3⟩,⟨3,0,0,0,2,4,3,2⟩] else []

def index1475Part170 (k : ℕ) : List Row :=
  if k < 261794 then
    if k < 261784 then
      if k < 261782 then
        if k = 261780 then [⟨3,0,0,0,3,2,4,2⟩] else []
      else
        if k = 261782 then [⟨1,3,0,0,3,0,4,3⟩] else []
    else
      if k < 261788 then
        if k = 261784 then [⟨0,3,3,0,0,1,3,4⟩,⟨3,0,0,0,4,1,3,3⟩] else []
      else
        if k = 261788 then [⟨2,0,3,0,2,0,3,4⟩,⟨3,0,0,1,3,0,4,3⟩] else []
  else
    if k < 261802 then
      if k < 261796 then
        if k = 261794 then [⟨2,2,0,0,3,0,3,4⟩,⟨3,0,0,2,2,0,3,4⟩] else []
      else
        if k = 261796 then [⟨3,0,0,3,0,1,3,4⟩,⟨3,0,1,0,3,0,3,4⟩,⟨3,1,0,0,0,4,3,3⟩] else []
    else
      if k < 262751 then
        if k = 261802 then [⟨3,0,2,0,0,2,3,4⟩] else []
      else
        if k = 262751 then [⟨0,0,1,3,3,4,3,0⟩] else []

def index1475Part171 (k : ℕ) : List Row :=
  if k < 262773 then
    if k < 262769 then
      if k < 262759 then
        if k = 262757 then [⟨0,0,2,2,3,3,4,0⟩] else []
      else
        if k = 262759 then [⟨0,1,0,3,3,3,4,0⟩] else []
    else
      if k < 262771 then
        if k = 262769 then [⟨0,0,2,3,4,0,3,2⟩] else []
      else
        if k = 262771 then [⟨0,0,3,1,4,3,0,3⟩,⟨0,0,3,3,0,3,4,1⟩,⟨0,1,0,4,3,3,0,3⟩] else []
  else
    if k < 262777 then
      if k < 262775 then
        if k = 262773 then [⟨0,0,3,2,2,4,0,3⟩,⟨0,0,3,3,0,4,2,2⟩,⟨0,0,4,0,3,3,2,2⟩] else []
      else
        if k = 262775 then [⟨0,0,2,4,3,0,2,3⟩] else []
    else
      if k < 262779 then
        if k = 262777 then [⟨0,0,3,2,4,0,2,3⟩,⟨0,0,3,3,2,0,4,2⟩,⟨1,0,0,3,4,3,0,3⟩] else []
      else
        if k = 262779 then [⟨0,0,4,2,0,3,3,2⟩,⟨0,2,0,2,3,4,0,3⟩] else []

def index1475Part172 (k : ℕ) : List Row :=
  if k < 262789 then
    if k < 262785 then
      if k < 262783 then
        if k = 262781 then [⟨0,0,3,3,2,2,0,4⟩,⟨0,0,3,4,0,2,2,3⟩] else []
      else
        if k = 262783 then [⟨0,0,3,3,3,0,1,4⟩,⟨0,0,3,4,1,0,3,3⟩,⟨0,2,0,3,3,0,4,2⟩,⟨0,2,0,4,0,3,3,2⟩,⟨0,3,0,0,3,3,4,1⟩] else []
    else
      if k < 262787 then
        if k = 262785 then [⟨0,0,4,2,2,0,3,3⟩,⟨0,3,0,0,3,4,2,2⟩] else []
      else
        if k = 262787 then [⟨0,0,4,3,0,1,3,3⟩,⟨0,2,0,3,3,2,0,4⟩,⟨0,3,0,0,4,2,3,2⟩] else []
  else
    if k < 262793 then
      if k < 262791 then
        if k = 262789 then [⟨0,2,0,4,2,0,3,3⟩,⟨0,3,0,0,4,3,1,3⟩] else []
      else
        if k = 262791 then [⟨0,3,0,2,0,4,3,2⟩] else []
    else
      if k < 262795 then
        if k = 262793 then [⟨0,2,2,0,3,3,0,4⟩,⟨0,2,2,0,4,0,3,3⟩] else []
      else
        if k = 262795 then [⟨0,1,3,3,0,0,4,3⟩,⟨0,2,3,0,0,3,4,2⟩,⟨0,3,0,1,3,3,0,4⟩,⟨0,3,0,1,4,0,3,3⟩,⟨1,0,3,0,3,3,0,4⟩,⟨1,0,3,0,4,0,3,3⟩] else []

def index1475Part173 (k : ℕ) : List Row :=
  if k < 262811 then
    if k < 262805 then
      if k < 262801 then
        if k = 262797 then [⟨0,2,3,0,0,4,2,3⟩,⟨2,0,0,3,0,4,3,2⟩] else []
      else
        if k = 262801 then [⟨0,2,3,0,2,0,4,3⟩,⟨0,3,0,2,3,0,2,4⟩,⟨0,3,0,3,0,3,1,4⟩,⟨0,3,0,3,1,0,4,3⟩,⟨2,0,0,2,3,3,0,4⟩,⟨2,0,0,2,4,0,3,3⟩] else []
    else
      if k < 262807 then
        if k = 262805 then [⟨0,2,2,3,0,0,3,4⟩,⟨0,4,0,0,2,2,3,3⟩,⟨2,0,0,4,0,2,3,3⟩] else []
      else
        if k = 262807 then [⟨0,4,0,1,0,3,3,3⟩,⟨1,0,3,3,0,0,3,4⟩,⟨2,0,0,3,3,0,2,4⟩] else []
  else
    if k < 262815 then
      if k < 262813 then
        if k = 262811 then [⟨0,3,2,0,2,0,3,4⟩,⟨2,0,2,0,3,0,4,3⟩] else []
      else
        if k = 262813 then [⟨3,0,0,0,2,3,4,2⟩] else []
    else
      if k < 262817 then
        if k = 262815 then [⟨3,0,0,0,2,4,2,3⟩] else []
      else
        if k = 262817 then [⟨2,0,3,0,0,2,4,3⟩] else []

def index1475Part174 (k : ℕ) : List Row :=
  if k < 262831 then
    if k < 262823 then
      if k < 262821 then
        if k = 262819 then [⟨1,3,0,0,3,0,3,4⟩,⟨2,0,3,0,0,3,2,4⟩,⟨3,0,0,0,3,3,1,4⟩] else []
      else
        if k = 262821 then [⟨2,2,0,0,0,4,3,3⟩] else []
    else
      if k < 262825 then
        if k = 262823 then [⟨3,0,0,2,0,2,4,3⟩,⟨3,0,1,0,0,4,3,3⟩] else []
      else
        if k = 262825 then [⟨3,0,0,1,3,0,3,4⟩,⟨3,0,0,2,0,3,2,4⟩] else []
  else
    if k < 263796 then
      if k < 263786 then
        if k = 262831 then [⟨3,1,0,0,0,3,4,3⟩] else []
      else
        if k = 263786 then [⟨0,0,1,3,3,3,4,0⟩] else []
    else
      if k < 263798 then
        if k = 263796 then [⟨0,0,3,0,4,3,3,1⟩] else []
      else
        if k = 263798 then [⟨0,0,1,4,3,3,0,3⟩] else []

def index1475Part175 (k : ℕ) : List Row :=
  if k < 263808 then
    if k < 263804 then
      if k < 263802 then
        if k = 263800 then [⟨0,0,2,2,4,3,0,3⟩] else []
      else
        if k = 263802 then [⟨0,0,2,3,2,4,0,3⟩,⟨0,1,0,3,4,3,0,3⟩] else []
    else
      if k < 263806 then
        if k = 263804 then [⟨0,0,3,1,3,4,0,3⟩] else []
      else
        if k = 263806 then [⟨0,0,2,3,4,0,2,3⟩] else []
  else
    if k < 263812 then
      if k < 263810 then
        if k = 263808 then [⟨0,0,3,2,3,0,4,2⟩,⟨0,0,4,0,3,2,3,2⟩] else []
      else
        if k = 263810 then [⟨0,0,3,3,0,4,1,3⟩,⟨0,0,4,0,3,3,1,3⟩,⟨1,0,0,3,3,4,0,3⟩] else []
    else
      if k < 263814 then
        if k = 263812 then [⟨0,0,3,2,3,2,0,4⟩] else []
      else
        if k = 263814 then [⟨0,0,3,3,1,3,0,4⟩] else []

def index1475Part176 (k : ℕ) : List Row :=
  if k < 263826 then
    if k < 263822 then
      if k < 263820 then
        if k = 263816 then [⟨0,0,3,4,0,1,3,3⟩,⟨0,0,4,1,3,0,3,3⟩,⟨0,0,4,2,0,3,2,3⟩] else []
      else
        if k = 263820 then [⟨0,1,3,0,3,3,0,4⟩,⟨0,1,3,0,4,0,3,3⟩,⟨0,2,0,3,2,3,0,4⟩,⟨0,2,0,4,0,3,2,3⟩] else []
    else
      if k < 263824 then
        if k = 263822 then [⟨0,3,0,0,3,4,1,3⟩] else []
      else
        if k = 263824 then [⟨0,3,0,0,4,2,2,3⟩] else []
  else
    if k < 263832 then
      if k < 263828 then
        if k = 263826 then [⟨0,3,0,2,0,3,4,2⟩] else []
      else
        if k = 263828 then [⟨0,3,0,2,0,4,2,3⟩] else []
    else
      if k < 263834 then
        if k = 263832 then [⟨0,1,3,3,0,0,3,4⟩,⟨0,3,0,2,2,0,4,3⟩,⟨2,0,0,3,0,3,4,2⟩] else []
      else
        if k = 263834 then [⟨0,3,0,3,0,1,4,3⟩,⟨0,3,1,0,3,0,4,3⟩,⟨1,0,4,0,0,3,3,3⟩,⟨2,0,0,3,0,4,2,3⟩] else []

def index1475Part177 (k : ℕ) : List Row :=
  if k < 263846 then
    if k < 263840 then
      if k < 263838 then
        if k = 263836 then [⟨0,3,0,3,0,2,2,4⟩] else []
      else
        if k = 263838 then [⟨0,2,3,0,2,0,3,4⟩,⟨0,3,0,3,1,0,3,4⟩,⟨0,4,0,0,1,3,3,3⟩,⟨2,0,0,3,2,0,4,3⟩] else []
    else
      if k < 263842 then
        if k = 263840 then [⟨0,3,2,0,0,2,4,3⟩] else []
      else
        if k = 263842 then [⟨0,3,2,0,0,3,2,4⟩] else []
  else
    if k < 263852 then
      if k < 263848 then
        if k = 263846 then [⟨1,3,0,0,0,4,3,3⟩] else []
      else
        if k = 263848 then [⟨2,0,2,0,3,0,3,4⟩] else []
    else
      if k < 263854 then
        if k = 263852 then [⟨3,0,0,0,3,1,4,3⟩,⟨3,0,0,1,0,4,3,3⟩] else []
      else
        if k = 263854 then [⟨2,0,3,0,0,2,3,4⟩,⟨3,0,0,0,3,2,2,4⟩] else []

def index1475Part178 (k : ℕ) : List Row :=
  if k < 264829 then
    if k < 263860 then
      if k < 263858 then
        if k = 263856 then [⟨2,2,0,0,0,3,4,3⟩] else []
      else
        if k = 263858 then [⟨3,0,1,0,0,3,4,3⟩] else []
    else
      if k < 263868 then
        if k = 263860 then [⟨3,0,0,2,0,2,3,4⟩] else []
      else
        if k = 263868 then [⟨3,1,0,0,0,3,3,4⟩] else []
  else
    if k < 264835 then
      if k < 264833 then
        if k = 264829 then [⟨0,0,1,3,4,3,0,3⟩,⟨0,0,3,0,3,4,3,1⟩] else []
      else
        if k = 264833 then [⟨0,0,2,2,3,4,0,3⟩,⟨0,0,3,0,4,3,2,2⟩] else []
    else
      if k < 264837 then
        if k = 264835 then [⟨0,1,0,3,3,4,0,3⟩] else []
      else
        if k = 264837 then [⟨0,0,2,3,3,0,4,2⟩,⟨0,0,2,4,0,3,3,2⟩] else []

def index1475Part179 (k : ℕ) : List Row :=
  if k < 264851 then
    if k < 264845 then
      if k < 264843 then
        if k = 264841 then [⟨0,0,2,3,3,2,0,4⟩,⟨0,0,4,0,2,3,3,2⟩] else []
      else
        if k = 264843 then [⟨0,0,2,4,2,0,3,3⟩,⟨0,0,3,3,0,2,4,2⟩] else []
    else
      if k < 264847 then
        if k = 264845 then [⟨0,0,3,2,2,3,0,4⟩,⟨0,0,4,0,3,2,2,3⟩] else []
      else
        if k = 264847 then [⟨0,2,0,3,0,4,3,2⟩] else []
  else
    if k < 264855 then
      if k < 264853 then
        if k = 264851 then [⟨0,0,3,3,2,0,2,4⟩,⟨0,0,4,2,0,2,3,3⟩,⟨0,2,0,2,3,3,0,4⟩,⟨0,2,0,2,4,0,3,3⟩,⟨1,0,0,4,3,0,3,3⟩] else []
      else
        if k = 264853 then [⟨0,3,0,0,2,4,3,2⟩] else []
    else
      if k < 264857 then
        if k = 264855 then [⟨0,2,0,4,0,2,3,3⟩,⟨0,3,0,0,3,2,4,2⟩] else []
      else
        if k = 264857 then [⟨0,2,0,3,3,0,2,4⟩,⟨2,0,0,0,4,3,3,2⟩] else []

def index1475Part180 (k : ℕ) : List Row :=
  if k < 264869 then
    if k < 264863 then
      if k < 264861 then
        if k = 264859 then [⟨0,1,4,0,0,3,3,3⟩,⟨0,3,0,0,4,1,3,3⟩] else []
      else
        if k = 264861 then [⟨0,2,2,0,3,0,4,3⟩] else []
    else
      if k < 264867 then
        if k = 264863 then [⟨0,3,0,1,3,0,4,3⟩,⟨1,0,3,0,3,0,4,3⟩] else []
      else
        if k = 264867 then [⟨0,2,3,0,0,2,4,3⟩] else []
  else
    if k < 264875 then
      if k < 264871 then
        if k = 264869 then [⟨0,2,3,0,0,3,2,4⟩,⟨0,3,0,2,2,0,3,4⟩,⟨2,0,0,2,3,0,4,3⟩] else []
      else
        if k = 264871 then [⟨0,3,0,3,0,1,3,4⟩,⟨0,3,1,0,3,0,3,4⟩] else []
    else
      if k < 264877 then
        if k = 264875 then [⟨2,0,0,3,2,0,3,4⟩,⟨2,0,2,0,0,4,3,3⟩] else []
      else
        if k = 264877 then [⟨0,3,2,0,0,2,3,4⟩] else []

def index1475Part181 (k : ℕ) : List Row :=
  if k < 264889 then
    if k < 264885 then
      if k < 264883 then
        if k = 264881 then [⟨1,3,0,0,0,3,4,3⟩] else []
      else
        if k = 264883 then [⟨3,0,0,0,1,4,3,3⟩] else []
    else
      if k < 264887 then
        if k = 264885 then [⟨3,0,0,0,2,2,4,3⟩] else []
      else
        if k = 264887 then [⟨3,0,0,0,2,3,2,4⟩,⟨3,0,0,1,0,3,4,3⟩] else []
  else
    if k < 264895 then
      if k < 264893 then
        if k = 264889 then [⟨3,0,0,0,3,1,3,4⟩] else []
      else
        if k = 264893 then [⟨2,2,0,0,0,3,3,4⟩] else []
    else
      if k < 265852 then
        if k = 264895 then [⟨3,0,1,0,0,3,3,4⟩] else []
      else
        if k = 265852 then [⟨0,0,0,4,3,3,3,1⟩] else []

def index1475Part182 (k : ℕ) : List Row :=
  if k < 265870 then
    if k < 265866 then
      if k < 265864 then
        if k = 265862 then [⟨0,0,1,3,3,4,0,3⟩] else []
      else
        if k = 265864 then [⟨0,0,3,0,3,3,4,1⟩] else []
    else
      if k < 265868 then
        if k = 265866 then [⟨0,0,3,0,3,4,2,2⟩] else []
      else
        if k = 265868 then [⟨0,0,3,0,4,2,3,2⟩] else []
  else
    if k < 265874 then
      if k < 265872 then
        if k = 265870 then [⟨0,0,3,0,4,3,1,3⟩] else []
      else
        if k = 265872 then [⟨0,0,3,2,0,4,3,2⟩] else []
    else
      if k < 265876 then
        if k = 265874 then [⟨0,0,2,3,2,3,0,4⟩,⟨0,0,2,4,0,3,2,3⟩] else []
      else
        if k = 265876 then [⟨0,0,3,1,3,3,0,4⟩,⟨0,0,3,1,4,0,3,3⟩,⟨0,1,0,4,3,0,3,3⟩] else []

def index1475Part183 (k : ℕ) : List Row :=
  if k < 265888 then
    if k < 265882 then
      if k < 265880 then
        if k = 265878 then [⟨0,0,4,0,2,3,2,3⟩] else []
      else
        if k = 265880 then [⟨0,0,4,0,3,1,3,3⟩] else []
    else
      if k < 265884 then
        if k = 265882 then [⟨0,0,3,2,3,0,2,4⟩,⟨0,0,3,3,0,3,1,4⟩,⟨0,0,3,3,1,0,4,3⟩,⟨0,2,0,3,0,3,4,2⟩,⟨1,0,0,3,3,3,0,4⟩,⟨1,0,0,3,4,0,3,3⟩] else []
      else
        if k = 265884 then [⟨0,2,0,3,0,4,2,3⟩] else []
  else
    if k < 265894 then
      if k < 265890 then
        if k = 265888 then [⟨0,1,3,0,3,0,4,3⟩,⟨0,2,0,3,2,0,4,3⟩,⟨0,3,0,0,2,3,4,2⟩] else []
      else
        if k = 265890 then [⟨0,3,0,0,2,4,2,3⟩,⟨2,0,0,0,3,4,3,2⟩] else []
    else
      if k < 265898 then
        if k = 265894 then [⟨0,3,0,0,3,3,1,4⟩,⟨2,0,0,0,4,3,2,3⟩] else []
      else
        if k = 265898 then [⟨0,2,2,0,3,0,3,4⟩,⟨0,3,0,2,0,2,4,3⟩,⟨0,3,1,0,0,4,3,3⟩] else []

def index1475Part184 (k : ℕ) : List Row :=
  if k < 265918 then
    if k < 265906 then
      if k < 265904 then
        if k = 265900 then [⟨0,3,0,1,3,0,3,4⟩,⟨0,3,0,2,0,3,2,4⟩,⟨1,0,3,0,3,0,3,4⟩] else []
      else
        if k = 265904 then [⟨0,2,3,0,0,2,3,4⟩,⟨2,0,0,3,0,2,4,3⟩] else []
    else
      if k < 265910 then
        if k = 265906 then [⟨2,0,0,2,3,0,3,4⟩,⟨2,0,0,3,0,3,2,4⟩] else []
      else
        if k = 265910 then [⟨2,0,2,0,0,3,4,3⟩] else []
  else
    if k < 265924 then
      if k < 265922 then
        if k = 265918 then [⟨1,3,0,0,0,3,3,4⟩,⟨3,0,0,0,1,3,4,3⟩] else []
      else
        if k = 265922 then [⟨3,0,0,0,2,2,3,4⟩] else []
    else
      if k < 266883 then
        if k = 265924 then [⟨3,0,0,1,0,3,3,4⟩] else []
      else
        if k = 266883 then [⟨0,0,0,3,4,3,3,1⟩] else []

def index1475Part185 (k : ℕ) : List Row :=
  if k < 266907 then
    if k < 266903 then
      if k < 266901 then
        if k = 266889 then [⟨0,0,0,4,3,3,2,2⟩] else []
      else
        if k = 266901 then [⟨0,0,2,3,0,4,3,2⟩] else []
    else
      if k < 266905 then
        if k = 266903 then [⟨0,0,1,4,3,0,3,3⟩,⟨0,0,3,0,3,4,1,3⟩] else []
      else
        if k = 266905 then [⟨0,0,2,2,3,3,0,4⟩,⟨0,0,2,2,4,0,3,3⟩,⟨0,0,3,0,4,2,2,3⟩] else []
  else
    if k < 266911 then
      if k < 266909 then
        if k = 266907 then [⟨0,0,3,2,0,3,4,2⟩,⟨0,1,0,3,3,3,0,4⟩,⟨0,1,0,3,4,0,3,3⟩,⟨0,2,0,0,4,3,3,2⟩] else []
      else
        if k = 266909 then [⟨0,0,2,4,0,2,3,3⟩,⟨0,0,3,2,0,4,2,3⟩] else []
    else
      if k < 266913 then
        if k = 266911 then [⟨0,0,2,3,3,0,2,4⟩] else []
      else
        if k = 266913 then [⟨0,0,3,2,2,0,4,3⟩,⟨0,0,4,0,2,2,3,3⟩] else []

def index1475Part186 (k : ℕ) : List Row :=
  if k < 266927 then
    if k < 266919 then
      if k < 266917 then
        if k = 266915 then [⟨0,0,3,3,0,1,4,3⟩,⟨0,0,4,1,0,3,3,3⟩] else []
      else
        if k = 266917 then [⟨0,0,3,3,0,2,2,4⟩] else []
    else
      if k < 266925 then
        if k = 266919 then [⟨0,0,3,3,1,0,3,4⟩,⟨0,2,0,2,3,0,4,3⟩] else []
      else
        if k = 266925 then [⟨0,1,3,0,3,0,3,4⟩,⟨0,2,0,3,2,0,3,4⟩,⟨0,2,2,0,0,4,3,3⟩,⟨2,0,0,0,3,3,4,2⟩] else []
  else
    if k < 266933 then
      if k < 266929 then
        if k = 266927 then [⟨0,3,0,0,3,1,4,3⟩,⟨0,3,0,1,0,4,3,3⟩,⟨1,0,3,0,0,4,3,3⟩,⟨2,0,0,0,3,4,2,3⟩] else []
      else
        if k = 266929 then [⟨0,3,0,0,3,2,2,4⟩,⟨2,0,0,0,4,2,3,3⟩] else []
    else
      if k < 266935 then
        if k = 266933 then [⟨0,3,1,0,0,3,4,3⟩,⟨2,0,0,2,0,4,3,3⟩] else []
      else
        if k = 266935 then [⟨0,3,0,2,0,2,3,4⟩] else []

def index1475Part187 (k : ℕ) : List Row :=
  if k < 267920 then
    if k < 266955 then
      if k < 266947 then
        if k = 266941 then [⟨2,0,0,3,0,2,3,4⟩] else []
      else
        if k = 266947 then [⟨2,0,2,0,0,3,3,4⟩] else []
    else
      if k < 267916 then
        if k = 266955 then [⟨3,0,0,0,1,3,3,4⟩] else []
      else
        if k = 267916 then [⟨0,0,0,3,3,4,3,1⟩] else []
  else
    if k < 267926 then
      if k < 267924 then
        if k = 267920 then [⟨0,0,0,3,4,3,2,2⟩] else []
      else
        if k = 267924 then [⟨0,0,0,4,3,2,3,2⟩] else []
    else
      if k < 267934 then
        if k = 267926 then [⟨0,0,0,4,3,3,1,3⟩] else []
      else
        if k = 267934 then [⟨0,0,1,3,3,3,0,4⟩,⟨0,0,1,3,4,0,3,3⟩,⟨0,0,3,0,2,4,3,2⟩] else []

def index1475Part188 (k : ℕ) : List Row :=
  if k < 267944 then
    if k < 267940 then
      if k < 267938 then
        if k = 267936 then [⟨0,0,2,3,0,3,4,2⟩,⟨0,0,3,0,3,2,4,2⟩] else []
      else
        if k = 267938 then [⟨0,0,2,3,0,4,2,3⟩] else []
    else
      if k < 267942 then
        if k = 267940 then [⟨0,0,3,0,4,1,3,3⟩,⟨0,2,0,0,3,4,3,2⟩] else []
      else
        if k = 267942 then [⟨0,0,2,3,2,0,4,3⟩] else []
  else
    if k < 267950 then
      if k < 267946 then
        if k = 267944 then [⟨0,0,3,1,3,0,4,3⟩,⟨0,2,0,0,4,3,2,3⟩] else []
      else
        if k = 267946 then [⟨0,0,4,0,1,3,3,3⟩] else []
    else
      if k < 267952 then
        if k = 267950 then [⟨0,0,3,2,2,0,3,4⟩,⟨1,0,0,3,3,0,4,3⟩,⟨1,0,0,4,0,3,3,3⟩] else []
      else
        if k = 267952 then [⟨0,0,3,3,0,1,3,4⟩,⟨0,1,3,0,0,4,3,3⟩] else []

def index1475Part189 (k : ℕ) : List Row :=
  if k < 267962 then
    if k < 267958 then
      if k < 267956 then
        if k = 267954 then [⟨0,2,0,3,0,2,4,3⟩] else []
      else
        if k = 267956 then [⟨0,2,0,2,3,0,3,4⟩,⟨0,2,0,3,0,3,2,4⟩] else []
    else
      if k < 267960 then
        if k = 267958 then [⟨0,3,0,0,1,4,3,3⟩] else []
      else
        if k = 267960 then [⟨0,2,2,0,0,3,4,3⟩,⟨0,3,0,0,2,2,4,3⟩] else []
  else
    if k < 267968 then
      if k < 267964 then
        if k = 267962 then [⟨0,3,0,0,2,3,2,4⟩,⟨0,3,0,1,0,3,4,3⟩,⟨1,0,3,0,0,3,4,3⟩] else []
      else
        if k = 267964 then [⟨0,3,0,0,3,1,3,4⟩] else []
    else
      if k < 267970 then
        if k = 267968 then [⟨2,0,0,2,0,3,4,3⟩] else []
      else
        if k = 267970 then [⟨0,3,1,0,0,3,3,4⟩] else []

def index1475Part190 (k : ℕ) : List Row :=
  if k < 268961 then
    if k < 268955 then
      if k < 268953 then
        if k = 268951 then [⟨0,0,0,3,3,3,4,1⟩] else []
      else
        if k = 268953 then [⟨0,0,0,3,3,4,2,2⟩] else []
    else
      if k < 268957 then
        if k = 268955 then [⟨0,0,0,3,4,2,3,2⟩] else []
      else
        if k = 268957 then [⟨0,0,0,3,4,3,1,3⟩,⟨0,0,0,4,2,3,3,2⟩] else []
  else
    if k < 268971 then
      if k < 268969 then
        if k = 268961 then [⟨0,0,0,4,3,2,2,3⟩,⟨0,0,2,0,4,3,3,2⟩] else []
      else
        if k = 268969 then [⟨0,0,3,0,2,3,4,2⟩] else []
    else
      if k < 268973 then
        if k = 268971 then [⟨0,0,3,0,2,4,2,3⟩] else []
      else
        if k = 268973 then [⟨0,0,2,2,3,0,4,3⟩] else []

def index1475Part191 (k : ℕ) : List Row :=
  if k < 268983 then
    if k < 268979 then
      if k < 268977 then
        if k = 268975 then [⟨0,0,3,0,3,3,1,4⟩,⟨0,1,0,3,3,0,4,3⟩,⟨0,1,0,4,0,3,3,3⟩,⟨0,2,0,0,3,3,4,2⟩] else []
      else
        if k = 268977 then [⟨0,2,0,0,3,4,2,3⟩] else []
    else
      if k < 268981 then
        if k = 268979 then [⟨0,0,2,3,2,0,3,4⟩,⟨0,0,3,2,0,2,4,3⟩,⟨0,2,0,0,4,2,3,3⟩] else []
      else
        if k = 268981 then [⟨0,0,3,1,3,0,3,4⟩,⟨0,0,3,2,0,3,2,4⟩] else []
  else
    if k < 268991 then
      if k < 268987 then
        if k = 268983 then [⟨0,2,0,2,0,4,3,3⟩] else []
      else
        if k = 268987 then [⟨0,1,3,0,0,3,4,3⟩,⟨1,0,0,3,3,0,3,4⟩] else []
    else
      if k < 268993 then
        if k = 268991 then [⟨0,2,0,3,0,2,3,4⟩] else []
      else
        if k = 268993 then [⟨0,3,0,0,1,3,4,3⟩] else []

def index1475Part192 (k : ℕ) : List Row :=
  if k < 269990 then
    if k < 268999 then
      if k < 268997 then
        if k = 268995 then [⟨2,0,0,0,2,4,3,3⟩] else []
      else
        if k = 268997 then [⟨0,2,2,0,0,3,3,4⟩,⟨0,3,0,0,2,2,3,4⟩,⟨2,0,0,0,3,2,4,3⟩] else []
    else
      if k < 269005 then
        if k = 268999 then [⟨0,3,0,1,0,3,3,4⟩,⟨1,0,3,0,0,3,3,4⟩,⟨2,0,0,0,3,3,2,4⟩] else []
      else
        if k = 269005 then [⟨2,0,0,2,0,3,3,4⟩] else []
  else
    if k < 269994 then
      if k < 269992 then
        if k = 269990 then [⟨0,0,0,3,3,4,1,3⟩] else []
      else
        if k = 269992 then [⟨0,0,0,3,4,2,2,3⟩] else []
    else
      if k < 269996 then
        if k = 269994 then [⟨0,0,0,4,2,3,2,3⟩,⟨0,0,2,0,3,4,3,2⟩] else []
      else
        if k = 269996 then [⟨0,0,0,4,3,1,3,3⟩] else []

def index1475Part193 (k : ℕ) : List Row :=
  if k < 270012 then
    if k < 270008 then
      if k < 270002 then
        if k = 269998 then [⟨0,0,2,0,4,3,2,3⟩] else []
      else
        if k = 270002 then [⟨0,0,1,3,3,0,4,3⟩,⟨0,0,1,4,0,3,3,3⟩] else []
    else
      if k < 270010 then
        if k = 270008 then [⟨0,0,2,3,0,2,4,3⟩,⟨0,0,3,0,3,1,4,3⟩,⟨0,0,3,1,0,4,3,3⟩] else []
      else
        if k = 270010 then [⟨0,0,2,2,3,0,3,4⟩,⟨0,0,2,3,0,3,2,4⟩,⟨0,0,3,0,3,2,2,4⟩] else []
  else
    if k < 270016 then
      if k < 270014 then
        if k = 270012 then [⟨0,1,0,3,3,0,3,4⟩] else []
      else
        if k = 270014 then [⟨1,0,0,3,0,4,3,3⟩] else []
    else
      if k < 270018 then
        if k = 270016 then [⟨0,0,3,2,0,2,3,4⟩] else []
      else
        if k = 270018 then [⟨0,2,0,2,0,3,4,3⟩] else []

def index1475Part194 (k : ℕ) : List Row :=
  if k < 271021 then
    if k < 270034 then
      if k < 270030 then
        if k = 270024 then [⟨0,1,3,0,0,3,3,4⟩] else []
      else
        if k = 270030 then [⟨0,3,0,0,1,3,3,4⟩,⟨2,0,0,0,2,3,4,3⟩] else []
    else
      if k < 271019 then
        if k = 270034 then [⟨2,0,0,0,3,2,3,4⟩] else []
      else
        if k = 271019 then [⟨0,0,0,2,4,3,3,2⟩] else []
  else
    if k < 271027 then
      if k < 271023 then
        if k = 271021 then [⟨0,0,0,3,2,4,3,2⟩] else []
      else
        if k = 271023 then [⟨0,0,0,3,3,2,4,2⟩] else []
    else
      if k < 271029 then
        if k = 271027 then [⟨0,0,0,3,4,1,3,3⟩] else []
      else
        if k = 271029 then [⟨0,0,0,4,2,2,3,3⟩,⟨0,0,2,0,3,3,4,2⟩] else []

def index1475Part195 (k : ℕ) : List Row :=
  if k < 271041 then
    if k < 271037 then
      if k < 271033 then
        if k = 271031 then [⟨0,0,2,0,3,4,2,3⟩] else []
      else
        if k = 271033 then [⟨0,0,2,0,4,2,3,3⟩] else []
    else
      if k < 271039 then
        if k = 271037 then [⟨0,0,2,2,0,4,3,3⟩] else []
      else
        if k = 271039 then [⟨0,0,1,3,3,0,3,4⟩,⟨0,0,3,0,1,4,3,3⟩,⟨0,1,0,3,0,4,3,3⟩] else []
  else
    if k < 271045 then
      if k < 271043 then
        if k = 271041 then [⟨0,0,3,0,2,2,4,3⟩] else []
      else
        if k = 271043 then [⟨0,0,3,0,2,3,2,4⟩,⟨0,0,3,1,0,3,4,3⟩] else []
    else
      if k < 271047 then
        if k = 271045 then [⟨0,0,2,3,0,2,3,4⟩,⟨0,0,3,0,3,1,3,4⟩,⟨0,2,0,0,2,4,3,3⟩] else []
      else
        if k = 271047 then [⟨0,2,0,0,3,2,4,3⟩] else []

def index1475Part196 (k : ℕ) : List Row :=
  if k < 272056 then
    if k < 271067 then
      if k < 271055 then
        if k = 271049 then [⟨0,2,0,0,3,3,2,4⟩,⟨1,0,0,3,0,3,4,3⟩] else []
      else
        if k = 271055 then [⟨0,2,0,2,0,3,3,4⟩] else []
    else
      if k < 272052 then
        if k = 271067 then [⟨2,0,0,0,2,3,3,4⟩] else []
      else
        if k = 272052 then [⟨0,0,0,2,3,4,3,2⟩] else []
  else
    if k < 272062 then
      if k < 272058 then
        if k = 272056 then [⟨0,0,0,2,4,3,2,3⟩,⟨0,0,0,3,2,3,4,2⟩] else []
      else
        if k = 272058 then [⟨0,0,0,3,2,4,2,3⟩] else []
    else
      if k < 272066 then
        if k = 272062 then [⟨0,0,0,3,3,3,1,4⟩,⟨0,0,0,4,1,3,3,3⟩] else []
      else
        if k = 272066 then [⟨0,0,1,3,0,4,3,3⟩] else []

def index1475Part197 (k : ℕ) : List Row :=
  if k < 272084 then
    if k < 272078 then
      if k < 272074 then
        if k = 272072 then [⟨0,0,2,2,0,3,4,3⟩] else []
      else
        if k = 272074 then [⟨0,0,3,0,1,3,4,3⟩,⟨0,1,0,3,0,3,4,3⟩,⟨1,0,0,0,4,3,3,3⟩] else []
    else
      if k < 272080 then
        if k = 272078 then [⟨0,0,3,0,2,2,3,4⟩] else []
      else
        if k = 272080 then [⟨0,0,3,1,0,3,3,4⟩,⟨0,2,0,0,2,3,4,3⟩] else []
  else
    if k < 273087 then
      if k < 272086 then
        if k = 272084 then [⟨0,2,0,0,3,2,3,4⟩] else []
      else
        if k = 272086 then [⟨1,0,0,3,0,3,3,4⟩] else []
    else
      if k < 273089 then
        if k = 273087 then [⟨0,0,0,2,3,3,4,2⟩] else []
      else
        if k = 273089 then [⟨0,0,0,2,3,4,2,3⟩] else []

def index1475Part198 (k : ℕ) : List Row :=
  if k < 273101 then
    if k < 273097 then
      if k < 273095 then
        if k = 273091 then [⟨0,0,0,2,4,2,3,3⟩] else []
      else
        if k = 273095 then [⟨0,0,0,3,3,1,4,3⟩] else []
    else
      if k < 273099 then
        if k = 273097 then [⟨0,0,0,3,3,2,2,4⟩] else []
      else
        if k = 273099 then [⟨0,0,2,0,2,4,3,3⟩,⟨0,1,0,0,4,3,3,3⟩] else []
  else
    if k < 273107 then
      if k < 273103 then
        if k = 273101 then [⟨0,0,1,3,0,3,4,3⟩,⟨0,0,2,0,3,2,4,3⟩] else []
      else
        if k = 273103 then [⟨0,0,2,0,3,3,2,4⟩] else []
    else
      if k < 273109 then
        if k = 273107 then [⟨1,0,0,0,3,4,3,3⟩] else []
      else
        if k = 273109 then [⟨0,0,2,2,0,3,3,4⟩] else []

def index1475Part199 (k : ℕ) : List Row :=
  if k < 274130 then
    if k < 274126 then
      if k < 273117 then
        if k = 273111 then [⟨0,0,3,0,1,3,3,4⟩,⟨0,1,0,3,0,3,3,4⟩] else []
      else
        if k = 273117 then [⟨0,2,0,0,2,3,3,4⟩] else []
    else
      if k < 274128 then
        if k = 274126 then [⟨0,0,0,3,1,4,3,3⟩,⟨0,0,1,0,4,3,3,3⟩] else []
      else
        if k = 274128 then [⟨0,0,0,3,2,2,4,3⟩] else []
  else
    if k < 274134 then
      if k < 274132 then
        if k = 274130 then [⟨0,0,0,3,2,3,2,4⟩] else []
      else
        if k = 274132 then [⟨0,0,0,3,3,1,3,4⟩,⟨0,1,0,0,3,4,3,3⟩] else []
    else
      if k < 274138 then
        if k = 274134 then [⟨0,0,2,0,2,3,4,3⟩] else []
      else
        if k = 274138 then [⟨0,0,1,3,0,3,3,4⟩,⟨0,0,2,0,3,2,3,4⟩] else []

def index1475Part200 (k : ℕ) : List Row :=
  if k < 275161 then
    if k < 275157 then
      if k < 275155 then
        if k = 274142 then [⟨1,0,0,0,3,3,4,3⟩] else []
      else
        if k = 275155 then [⟨0,0,0,1,4,3,3,3⟩] else []
    else
      if k < 275159 then
        if k = 275157 then [⟨0,0,0,2,2,4,3,3⟩] else []
      else
        if k = 275159 then [⟨0,0,0,2,3,2,4,3⟩,⟨0,0,1,0,3,4,3,3⟩] else []
  else
    if k < 275167 then
      if k < 275165 then
        if k = 275161 then [⟨0,0,0,2,3,3,2,4⟩,⟨0,0,0,3,1,3,4,3⟩] else []
      else
        if k = 275165 then [⟨0,0,0,3,2,2,3,4⟩] else []
    else
      if k < 275171 then
        if k = 275167 then [⟨0,1,0,0,3,3,4,3⟩] else []
      else
        if k = 275171 then [⟨0,0,2,0,2,3,3,4⟩] else []

def index1475Part201 (k : ℕ) : List Row :=
  if k < 276196 then
    if k < 276192 then
      if k < 276188 then
        if k = 275179 then [⟨1,0,0,0,3,3,3,4⟩] else []
      else
        if k = 276188 then [⟨0,0,0,1,3,4,3,3⟩] else []
    else
      if k < 276194 then
        if k = 276192 then [⟨0,0,0,2,2,3,4,3⟩] else []
      else
        if k = 276194 then [⟨0,0,1,0,3,3,4,3⟩] else []
  else
    if k < 276204 then
      if k < 276198 then
        if k = 276196 then [⟨0,0,0,2,3,2,3,4⟩] else []
      else
        if k = 276198 then [⟨0,0,0,3,1,3,3,4⟩] else []
    else
      if k < 277223 then
        if k = 276204 then [⟨0,1,0,0,3,3,3,4⟩] else []
      else
        if k = 277223 then [⟨0,0,0,1,3,3,4,3⟩] else []

def index1475Part202 (k : ℕ) : List Row :=
  if k < 421557 then
    if k < 278260 then
      if k < 277231 then
        if k = 277229 then [⟨0,0,0,2,2,3,3,4⟩] else []
      else
        if k = 277231 then [⟨0,0,1,0,3,3,3,4⟩] else []
    else
      if k < 420530 then
        if k = 278260 then [⟨0,0,0,1,3,3,3,4⟩] else []
      else
        if k = 420530 then [⟨4,4,3,2,1,0,0,0⟩] else []
  else
    if k < 421561 then
      if k < 421559 then
        if k = 421557 then [⟨4,3,4,2,1,0,0,0⟩] else []
      else
        if k = 421559 then [⟨4,4,2,3,1,0,0,0⟩] else []
    else
      if k < 421563 then
        if k = 421561 then [⟨4,4,3,1,2,0,0,0⟩] else []
      else
        if k = 421563 then [⟨4,4,3,2,0,1,0,0⟩] else []

def index1475Part203 (k : ℕ) : List Row :=
  if k < 422598 then
    if k < 422590 then
      if k < 422588 then
        if k = 422582 then [⟨3,4,4,2,1,0,0,0⟩] else []
      else
        if k = 422588 then [⟨4,3,4,1,2,0,0,0⟩] else []
    else
      if k < 422592 then
        if k = 422590 then [⟨4,3,4,2,0,1,0,0⟩,⟨4,4,2,2,2,0,0,0⟩] else []
      else
        if k = 422592 then [⟨4,4,2,3,0,1,0,0⟩] else []
  else
    if k < 423615 then
      if k < 423613 then
        if k = 422598 then [⟨4,4,3,2,0,0,1,0⟩] else []
      else
        if k = 423613 then [⟨3,4,4,1,2,0,0,0⟩,⟨4,2,4,3,1,0,0,0⟩] else []
    else
      if k < 423619 then
        if k = 423615 then [⟨3,4,4,2,0,1,0,0⟩,⟨4,3,2,4,1,0,0,0⟩] else []
      else
        if k = 423619 then [⟨4,4,1,3,2,0,0,0⟩] else []

def index1475Part204 (k : ℕ) : List Row :=
  if k < 424640 then
    if k < 423627 then
      if k < 423625 then
        if k = 423621 then [⟨4,4,2,1,3,0,0,0⟩] else []
      else
        if k = 423625 then [⟨4,3,4,2,0,0,1,0⟩,⟨4,4,3,0,2,1,0,0⟩] else []
    else
      if k < 423635 then
        if k = 423627 then [⟨4,4,2,3,0,0,1,0⟩,⟨4,4,3,1,0,2,0,0⟩] else []
      else
        if k = 423635 then [⟨4,4,3,2,0,0,0,1⟩] else []
  else
    if k < 424644 then
      if k < 424642 then
        if k = 424640 then [⟨3,4,2,4,1,0,0,0⟩] else []
      else
        if k = 424642 then [⟨4,2,3,4,1,0,0,0⟩] else []
    else
      if k < 424646 then
        if k = 424644 then [⟨4,2,4,2,2,0,0,0⟩] else []
      else
        if k = 424646 then [⟨4,2,4,3,0,1,0,0⟩] else []

def index1475Part205 (k : ℕ) : List Row :=
  if k < 424656 then
    if k < 424652 then
      if k < 424650 then
        if k = 424648 then [⟨4,3,2,4,0,1,0,0⟩] else []
      else
        if k = 424650 then [⟨3,4,4,2,0,0,1,0⟩,⟨4,4,1,2,3,0,0,0⟩] else []
    else
      if k < 424654 then
        if k = 424652 then [⟨4,3,4,0,2,1,0,0⟩] else []
      else
        if k = 424654 then [⟨4,3,4,1,0,2,0,0⟩] else []
  else
    if k < 424660 then
      if k < 424658 then
        if k = 424656 then [⟨4,4,2,2,0,2,0,0⟩] else []
      else
        if k = 424658 then [⟨4,4,3,0,1,2,0,0⟩] else []
    else
      if k < 424662 then
        if k = 424660 then [⟨4,4,3,0,2,0,1,0⟩] else []
      else
        if k = 424662 then [⟨4,3,4,2,0,0,0,1⟩] else []

def index1475Part206 (k : ℕ) : List Row :=
  if k < 425677 then
    if k < 425673 then
      if k < 425663 then
        if k = 424664 then [⟨4,4,2,3,0,0,0,1⟩] else []
      else
        if k = 425663 then [⟨2,4,4,3,1,0,0,0⟩] else []
    else
      if k < 425675 then
        if k = 425673 then [⟨3,4,2,4,0,1,0,0⟩] else []
      else
        if k = 425675 then [⟨4,2,3,4,0,1,0,0⟩,⟨4,2,4,1,3,0,0,0⟩,⟨4,3,1,4,2,0,0,0⟩] else []
  else
    if k < 425681 then
      if k < 425679 then
        if k = 425677 then [⟨3,4,4,0,2,1,0,0⟩] else []
      else
        if k = 425679 then [⟨3,4,4,1,0,2,0,0⟩] else []
    else
      if k < 425683 then
        if k = 425681 then [⟨4,2,4,3,0,0,1,0⟩] else []
      else
        if k = 425683 then [⟨4,3,2,4,0,0,1,0⟩] else []

def index1475Part207 (k : ℕ) : List Row :=
  if k < 426694 then
    if k < 425697 then
      if k < 425687 then
        if k = 425685 then [⟨4,3,4,0,1,2,0,0⟩,⟨4,4,1,3,0,2,0,0⟩,⟨4,4,2,0,3,1,0,0⟩] else []
      else
        if k = 425687 then [⟨3,4,4,2,0,0,0,1⟩,⟨4,3,4,0,2,0,1,0⟩] else []
    else
      if k < 426692 then
        if k = 425697 then [⟨4,4,3,0,2,0,0,1⟩,⟨4,4,3,1,0,0,2,0⟩] else []
      else
        if k = 426692 then [⟨2,4,3,4,1,0,0,0⟩] else []
  else
    if k < 426700 then
      if k < 426696 then
        if k = 426694 then [⟨2,4,4,2,2,0,0,0⟩,⟨3,2,4,4,1,0,0,0⟩] else []
      else
        if k = 426696 then [⟨2,4,4,3,0,1,0,0⟩] else []
    else
      if k < 426702 then
        if k = 426700 then [⟨3,4,1,4,2,0,0,0⟩,⟨4,1,4,3,2,0,0,0⟩] else []
      else
        if k = 426702 then [⟨4,2,2,4,2,0,0,0⟩] else []

def index1475Part208 (k : ℕ) : List Row :=
  if k < 426720 then
    if k < 426712 then
      if k < 426710 then
        if k = 426708 then [⟨3,4,2,4,0,0,1,0⟩,⟨4,3,2,1,4,0,0,0⟩] else []
      else
        if k = 426710 then [⟨3,4,4,0,1,2,0,0⟩,⟨4,2,3,4,0,0,1,0⟩,⟨4,2,4,2,0,2,0,0⟩] else []
    else
      if k < 426718 then
        if k = 426712 then [⟨3,4,4,0,2,0,1,0⟩,⟨4,4,0,3,2,1,0,0⟩] else []
      else
        if k = 426718 then [⟨4,2,4,3,0,0,0,1⟩,⟨4,4,2,0,2,2,0,0⟩] else []
  else
    if k < 426726 then
      if k < 426724 then
        if k = 426720 then [⟨4,3,2,4,0,0,0,1⟩,⟨4,4,2,0,3,0,1,0⟩,⟨4,4,2,1,0,3,0,0⟩] else []
      else
        if k = 426724 then [⟨4,3,4,0,2,0,0,1⟩,⟨4,3,4,1,0,0,2,0⟩] else []
    else
      if k < 426728 then
        if k = 426726 then [⟨4,4,2,2,0,0,2,0⟩,⟨4,4,3,0,0,2,1,0⟩] else []
      else
        if k = 426728 then [⟨4,4,3,0,1,0,2,0⟩] else []

def index1475Part209 (k : ℕ) : List Row :=
  if k < 427731 then
    if k < 427727 then
      if k < 427725 then
        if k = 427719 then [⟨2,3,4,4,1,0,0,0⟩] else []
      else
        if k = 427725 then [⟨2,4,3,4,0,1,0,0⟩,⟨2,4,4,1,3,0,0,0⟩] else []
    else
      if k < 427729 then
        if k = 427727 then [⟨3,2,4,4,0,1,0,0⟩] else []
      else
        if k = 427729 then [⟨4,1,3,4,2,0,0,0⟩] else []
  else
    if k < 427735 then
      if k < 427733 then
        if k = 427731 then [⟨2,4,4,3,0,0,1,0⟩,⟨4,1,4,2,3,0,0,0⟩] else []
      else
        if k = 427733 then [⟨3,4,2,1,4,0,0,0⟩] else []
    else
      if k < 427737 then
        if k = 427735 then [⟨4,2,3,1,4,0,0,0⟩] else []
      else
        if k = 427737 then [⟨4,3,1,2,4,0,0,0⟩] else []

def index1475Part210 (k : ℕ) : List Row :=
  if k < 427747 then
    if k < 427743 then
      if k < 427741 then
        if k = 427739 then [⟨4,2,4,0,3,1,0,0⟩] else []
      else
        if k = 427741 then [⟨4,3,1,4,0,2,0,0⟩] else []
    else
      if k < 427745 then
        if k = 427743 then [⟨4,4,0,2,3,1,0,0⟩] else []
      else
        if k = 427745 then [⟨3,4,2,4,0,0,0,1⟩,⟨4,4,0,3,1,2,0,0⟩] else []
  else
    if k < 427751 then
      if k < 427749 then
        if k = 427747 then [⟨4,2,3,4,0,0,0,1⟩,⟨4,4,0,3,2,0,1,0⟩] else []
      else
        if k = 427749 then [⟨3,4,4,0,2,0,0,1⟩,⟨3,4,4,1,0,0,2,0⟩,⟨4,4,1,2,0,3,0,0⟩] else []
    else
      if k < 427753 then
        if k = 427751 then [⟨4,4,2,0,1,3,0,0⟩] else []
      else
        if k = 427753 then [⟨4,3,4,0,0,2,1,0⟩] else []

def index1475Part211 (k : ℕ) : List Row :=
  if k < 427771 then
    if k < 427761 then
      if k < 427757 then
        if k = 427755 then [⟨4,3,4,0,1,0,2,0⟩,⟨4,4,1,3,0,0,2,0⟩] else []
      else
        if k = 427757 then [⟨4,4,2,0,3,0,0,1⟩] else []
    else
      if k < 427763 then
        if k = 427761 then [⟨4,4,3,0,0,1,2,0⟩] else []
      else
        if k = 427763 then [⟨4,4,3,0,0,2,0,1⟩] else []
  else
    if k < 428760 then
      if k < 428752 then
        if k = 427771 then [⟨4,4,3,1,0,0,0,2⟩] else []
      else
        if k = 428752 then [⟨2,3,4,4,0,1,0,0⟩,⟨2,4,2,4,2,0,0,0⟩] else []
    else
      if k < 428762 then
        if k = 428760 then [⟨2,4,3,4,0,0,1,0⟩,⟨2,4,4,2,0,2,0,0⟩] else []
      else
        if k = 428762 then [⟨3,2,4,4,0,0,1,0⟩,⟨3,4,1,2,4,0,0,0⟩,⟨4,2,1,4,3,0,0,0⟩] else []

def index1475Part212 (k : ℕ) : List Row :=
  if k < 428774 then
    if k < 428768 then
      if k < 428766 then
        if k = 428764 then [⟨4,2,2,2,4,0,0,0⟩] else []
      else
        if k = 428766 then [⟨3,4,1,4,0,2,0,0⟩,⟨4,1,4,3,0,2,0,0⟩] else []
    else
      if k < 428772 then
        if k = 428768 then [⟨2,4,4,3,0,0,0,1⟩,⟨4,2,2,4,0,2,0,0⟩,⟨4,3,0,4,2,1,0,0⟩] else []
      else
        if k = 428772 then [⟨4,2,4,0,2,2,0,0⟩,⟨4,3,2,0,4,1,0,0⟩] else []
  else
    if k < 428778 then
      if k < 428776 then
        if k = 428774 then [⟨4,2,4,0,3,0,1,0⟩,⟨4,2,4,1,0,3,0,0⟩] else []
      else
        if k = 428776 then [⟨4,4,0,2,2,2,0,0⟩] else []
    else
      if k < 428780 then
        if k = 428778 then [⟨3,4,4,0,0,2,1,0⟩,⟨4,4,0,2,3,0,1,0⟩,⟨4,4,1,0,3,2,0,0⟩] else []
      else
        if k = 428780 then [⟨3,4,4,0,1,0,2,0⟩,⟨4,2,4,2,0,0,2,0⟩] else []

def index1475Part213 (k : ℕ) : List Row :=
  if k < 428800 then
    if k < 428790 then
      if k < 428788 then
        if k = 428784 then [⟨4,4,0,3,2,0,0,1⟩] else []
      else
        if k = 428788 then [⟨4,3,4,0,0,1,2,0⟩,⟨4,4,2,0,2,0,2,0⟩] else []
    else
      if k < 428798 then
        if k = 428790 then [⟨4,3,4,0,0,2,0,1⟩] else []
      else
        if k = 428798 then [⟨4,3,4,1,0,0,0,2⟩] else []
  else
    if k < 429775 then
      if k < 428802 then
        if k = 428800 then [⟨4,4,2,2,0,0,0,2⟩] else []
      else
        if k = 428802 then [⟨4,4,3,0,1,0,0,2⟩] else []
    else
      if k < 429781 then
        if k = 429775 then [⟨1,4,4,3,2,0,0,0⟩] else []
      else
        if k = 429781 then [⟨3,1,4,4,2,0,0,0⟩] else []

def index1475Part214 (k : ℕ) : List Row :=
  if k < 429793 then
    if k < 429789 then
      if k < 429787 then
        if k = 429785 then [⟨2,4,3,1,4,0,0,0⟩] else []
      else
        if k = 429787 then [⟨2,3,4,4,0,0,1,0⟩,⟨3,2,4,1,4,0,0,0⟩] else []
    else
      if k < 429791 then
        if k = 429789 then [⟨2,4,4,0,3,1,0,0⟩,⟨4,1,2,4,3,0,0,0⟩] else []
      else
        if k = 429791 then [⟨4,1,3,2,4,0,0,0⟩] else []
  else
    if k < 429797 then
      if k < 429795 then
        if k = 429793 then [⟨3,4,0,4,2,1,0,0⟩,⟨4,2,1,3,4,0,0,0⟩] else []
      else
        if k = 429795 then [⟨4,1,3,4,0,2,0,0⟩] else []
    else
      if k < 429799 then
        if k = 429797 then [⟨2,4,3,4,0,0,0,1⟩,⟨3,4,2,0,4,1,0,0⟩] else []
      else
        if k = 429799 then [⟨3,2,4,4,0,0,0,1⟩,⟨4,2,3,0,4,1,0,0⟩] else []

def index1475Part215 (k : ℕ) : List Row :=
  if k < 429809 then
    if k < 429805 then
      if k < 429803 then
        if k = 429801 then [⟨4,3,0,4,1,2,0,0⟩] else []
      else
        if k = 429803 then [⟨4,3,0,4,2,0,1,0⟩] else []
    else
      if k < 429807 then
        if k = 429805 then [⟨4,2,4,0,1,3,0,0⟩] else []
      else
        if k = 429807 then [⟨4,3,2,0,4,0,1,0⟩,⟨4,4,0,1,3,2,0,0⟩] else []
  else
    if k < 429813 then
      if k < 429811 then
        if k = 429809 then [⟨4,4,0,2,1,3,0,0⟩] else []
      else
        if k = 429811 then [⟨4,2,4,0,3,0,0,1⟩,⟨4,3,1,4,0,0,2,0⟩,⟨4,4,1,0,2,3,0,0⟩] else []
    else
      if k < 429815 then
        if k = 429813 then [⟨3,4,4,0,0,1,2,0⟩,⟨4,4,0,3,0,2,1,0⟩] else []
      else
        if k = 429815 then [⟨3,4,4,0,0,2,0,1⟩,⟨4,4,0,2,3,0,0,1⟩,⟨4,4,0,3,1,0,2,0⟩] else []

def index1475Part216 (k : ℕ) : List Row :=
  if k < 429833 then
    if k < 429825 then
      if k < 429823 then
        if k = 429819 then [⟨4,4,2,0,0,3,1,0⟩] else []
      else
        if k = 429823 then [⟨3,4,4,1,0,0,0,2⟩] else []
    else
      if k < 429829 then
        if k = 429825 then [⟨4,4,2,1,0,0,3,0⟩] else []
      else
        if k = 429829 then [⟨4,3,4,0,1,0,0,2⟩,⟨4,4,1,3,0,0,0,2⟩] else []
  else
    if k < 430804 then
      if k < 429835 then
        if k = 429833 then [⟨4,4,3,0,0,0,2,1⟩] else []
      else
        if k = 429835 then [⟨4,4,3,0,0,1,0,2⟩] else []
    else
      if k < 430806 then
        if k = 430804 then [⟨1,4,3,4,2,0,0,0⟩] else []
      else
        if k = 430806 then [⟨1,4,4,2,3,0,0,0⟩,⟨2,2,4,4,2,0,0,0⟩] else []

def index1475Part217 (k : ℕ) : List Row :=
  if k < 430822 then
    if k < 430818 then
      if k < 430814 then
        if k = 430812 then [⟨2,3,4,1,4,0,0,0⟩,⟨2,4,1,4,3,0,0,0⟩] else []
      else
        if k = 430814 then [⟨2,4,2,2,4,0,0,0⟩] else []
    else
      if k < 430820 then
        if k = 430818 then [⟨2,4,2,4,0,2,0,0⟩] else []
      else
        if k = 430820 then [⟨4,0,4,3,2,1,0,0⟩,⟨4,1,2,3,4,0,0,0⟩] else []
  else
    if k < 430826 then
      if k < 430824 then
        if k = 430822 then [⟨2,4,4,0,2,2,0,0⟩] else []
      else
        if k = 430824 then [⟨2,3,4,4,0,0,0,1⟩,⟨2,4,4,0,3,0,1,0⟩,⟨2,4,4,1,0,3,0,0⟩] else []
    else
      if k < 430828 then
        if k = 430826 then [⟨3,4,0,4,1,2,0,0⟩] else []
      else
        if k = 430828 then [⟨3,4,0,4,2,0,1,0⟩] else []

def index1475Part218 (k : ℕ) : List Row :=
  if k < 430838 then
    if k < 430834 then
      if k < 430832 then
        if k = 430830 then [⟨2,4,4,2,0,0,2,0⟩,⟨4,1,4,2,0,3,0,0⟩,⟨4,3,0,2,4,1,0,0⟩] else []
      else
        if k = 430832 then [⟨3,4,2,0,4,0,1,0⟩] else []
    else
      if k < 430836 then
        if k = 430834 then [⟨4,2,3,0,4,0,1,0⟩] else []
      else
        if k = 430836 then [⟨3,4,1,4,0,0,2,0⟩,⟨4,1,4,3,0,0,2,0⟩] else []
  else
    if k < 430842 then
      if k < 430840 then
        if k = 430838 then [⟨4,2,2,4,0,0,2,0⟩] else []
      else
        if k = 430840 then [⟨4,3,0,4,2,0,0,1⟩,⟨4,3,2,1,0,4,0,0⟩,⟨4,4,0,1,2,3,0,0⟩] else []
    else
      if k < 430844 then
        if k = 430842 then [⟨4,2,4,0,2,0,2,0⟩] else []
      else
        if k = 430844 then [⟨4,3,2,0,4,0,0,1⟩] else []

def index1475Part219 (k : ℕ) : List Row :=
  if k < 430856 then
    if k < 430850 then
      if k < 430848 then
        if k = 430846 then [⟨4,4,0,2,2,0,2,0⟩] else []
      else
        if k = 430848 then [⟨4,4,0,3,0,1,2,0⟩,⟨4,4,1,0,3,0,2,0⟩] else []
    else
      if k < 430854 then
        if k = 430850 then [⟨4,4,0,3,0,2,0,1⟩] else []
      else
        if k = 430854 then [⟨3,4,4,0,1,0,0,2⟩,⟨4,2,4,2,0,0,0,2⟩,⟨4,4,1,2,0,0,3,0⟩,⟨4,4,2,0,0,2,2,0⟩] else []
  else
    if k < 430862 then
      if k < 430860 then
        if k = 430856 then [⟨4,4,2,0,0,3,0,1⟩,⟨4,4,2,0,1,0,3,0⟩] else []
      else
        if k = 430860 then [⟨4,3,4,0,0,0,2,1⟩] else []
    else
      if k < 430870 then
        if k = 430862 then [⟨4,3,4,0,0,1,0,2⟩,⟨4,4,2,0,2,0,0,2⟩] else []
      else
        if k = 430870 then [⟨4,4,3,0,0,0,1,2⟩] else []

def index1475Part220 (k : ℕ) : List Row :=
  if k < 431849 then
    if k < 431843 then
      if k < 431841 then
        if k = 431831 then [⟨1,3,4,4,2,0,0,0⟩] else []
      else
        if k = 431841 then [⟨1,4,4,3,0,2,0,0⟩] else []
    else
      if k < 431847 then
        if k = 431843 then [⟨2,4,1,3,4,0,0,0⟩,⟨3,1,4,2,4,0,0,0⟩] else []
      else
        if k = 431847 then [⟨3,1,4,4,0,2,0,0⟩] else []
  else
    if k < 431853 then
      if k < 431851 then
        if k = 431849 then [⟨2,4,3,0,4,1,0,0⟩,⟨4,0,3,4,2,1,0,0⟩] else []
      else
        if k = 431851 then [⟨3,2,4,0,4,1,0,0⟩,⟨4,0,4,2,3,1,0,0⟩] else []
    else
      if k < 431855 then
        if k = 431853 then [⟨4,0,4,3,1,2,0,0⟩] else []
      else
        if k = 431855 then [⟨2,4,4,0,1,3,0,0⟩,⟨3,4,0,2,4,1,0,0⟩,⟨4,0,4,3,2,0,1,0⟩,⟨4,2,0,4,3,1,0,0⟩] else []

def index1475Part221 (k : ℕ) : List Row :=
  if k < 431869 then
    if k < 431865 then
      if k < 431861 then
        if k = 431859 then [⟨4,1,4,0,3,2,0,0⟩] else []
      else
        if k = 431861 then [⟨2,4,4,0,3,0,0,1⟩,⟨4,2,1,4,0,3,0,0⟩] else []
    else
      if k < 431867 then
        if k = 431865 then [⟨3,4,0,4,2,0,0,1⟩,⟨3,4,2,1,0,4,0,0⟩,⟨4,1,3,4,0,0,2,0⟩,⟨4,3,0,2,4,0,1,0⟩,⟨4,3,1,0,4,2,0,0⟩] else []
      else
        if k = 431867 then [⟨4,2,3,1,0,4,0,0⟩] else []
  else
    if k < 431873 then
      if k < 431871 then
        if k = 431869 then [⟨3,4,2,0,4,0,0,1⟩,⟨4,3,0,4,0,2,1,0⟩,⟨4,3,1,2,0,4,0,0⟩] else []
      else
        if k = 431871 then [⟨4,2,3,0,4,0,0,1⟩,⟨4,3,0,4,1,0,2,0⟩,⟨4,3,2,0,1,4,0,0⟩] else []
    else
      if k < 431877 then
        if k = 431873 then [⟨4,2,4,0,0,3,1,0⟩] else []
      else
        if k = 431877 then [⟨4,4,0,1,3,0,2,0⟩,⟨4,4,0,2,0,3,1,0⟩] else []

def index1475Part222 (k : ℕ) : List Row :=
  if k < 431897 then
    if k < 431887 then
      if k < 431885 then
        if k = 431879 then [⟨4,2,4,1,0,0,3,0⟩] else []
      else
        if k = 431885 then [⟨3,4,4,0,0,0,2,1⟩,⟨4,3,1,4,0,0,0,2⟩] else []
    else
      if k < 431889 then
        if k = 431887 then [⟨3,4,4,0,0,1,0,2⟩] else []
      else
        if k = 431889 then [⟨4,4,0,3,1,0,0,2⟩,⟨4,4,2,0,0,1,3,0⟩] else []
  else
    if k < 432866 then
      if k < 432864 then
        if k = 431897 then [⟨4,3,4,0,0,0,1,2⟩] else []
      else
        if k = 432864 then [⟨1,4,2,4,3,0,0,0⟩] else []
    else
      if k < 432868 then
        if k = 432866 then [⟨1,4,3,2,4,0,0,0⟩] else []
      else
        if k = 432868 then [⟨2,2,4,2,4,0,0,0⟩] else []

def index1475Part223 (k : ℕ) : List Row :=
  if k < 432882 then
    if k < 432874 then
      if k < 432872 then
        if k = 432870 then [⟨1,4,3,4,0,2,0,0⟩] else []
      else
        if k = 432872 then [⟨2,2,4,4,0,2,0,0⟩] else []
    else
      if k < 432876 then
        if k = 432874 then [⟨3,2,1,4,4,0,0,0⟩] else []
      else
        if k = 432876 then [⟨2,3,4,0,4,1,0,0⟩] else []
  else
    if k < 432886 then
      if k < 432884 then
        if k = 432882 then [⟨4,0,3,4,1,2,0,0⟩] else []
      else
        if k = 432884 then [⟨2,4,3,0,4,0,1,0⟩,⟨4,0,3,4,2,0,1,0⟩,⟨4,0,4,2,2,2,0,0⟩] else []
    else
      if k < 432888 then
        if k = 432886 then [⟨3,2,4,0,4,0,1,0⟩,⟨4,0,4,2,3,0,1,0⟩,⟨4,2,0,3,4,1,0,0⟩] else []
      else
        if k = 432888 then [⟨2,4,2,4,0,0,2,0⟩,⟨4,1,2,4,0,3,0,0⟩,⟨4,2,0,4,2,2,0,0⟩] else []

def index1475Part224 (k : ℕ) : List Row :=
  if k < 432898 then
    if k < 432894 then
      if k < 432892 then
        if k = 432890 then [⟨3,4,0,2,4,0,1,0⟩,⟨3,4,1,0,4,2,0,0⟩,⟨4,2,0,4,3,0,1,0⟩] else []
      else
        if k = 432892 then [⟨2,4,4,0,2,0,2,0⟩,⟨4,0,4,3,2,0,0,1⟩,⟨4,1,4,0,2,3,0,0⟩,⟨4,2,2,0,4,2,0,0⟩] else []
    else
      if k < 432896 then
        if k = 432894 then [⟨3,4,0,4,0,2,1,0⟩,⟨3,4,1,2,0,4,0,0⟩,⟨4,3,0,1,4,2,0,0⟩] else []
      else
        if k = 432896 then [⟨3,4,0,4,1,0,2,0⟩,⟨3,4,2,0,1,4,0,0⟩,⟨4,2,2,2,0,4,0,0⟩] else []
  else
    if k < 432904 then
      if k < 432902 then
        if k = 432898 then [⟨4,2,3,0,1,4,0,0⟩] else []
      else
        if k = 432902 then [⟨4,3,0,2,4,0,0,1⟩] else []
    else
      if k < 432906 then
        if k = 432904 then [⟨2,4,4,2,0,0,0,2⟩,⟨4,3,0,4,0,1,2,0⟩] else []
      else
        if k = 432906 then [⟨4,3,0,4,0,2,0,1⟩,⟨4,4,0,0,3,2,1,0⟩] else []

def index1475Part225 (k : ℕ) : List Row :=
  if k < 432916 then
    if k < 432912 then
      if k < 432910 then
        if k = 432908 then [⟨4,2,4,0,0,2,2,0⟩] else []
      else
        if k = 432910 then [⟨3,4,1,4,0,0,0,2⟩,⟨4,1,4,3,0,0,0,2⟩,⟨4,2,4,0,0,3,0,1⟩,⟨4,2,4,0,1,0,3,0⟩] else []
    else
      if k < 432914 then
        if k = 432912 then [⟨4,2,2,4,0,0,0,2⟩,⟨4,4,0,2,0,2,2,0⟩] else []
      else
        if k = 432914 then [⟨4,4,0,2,0,3,0,1⟩,⟨4,4,0,2,1,0,3,0⟩] else []
  else
    if k < 432922 then
      if k < 432920 then
        if k = 432916 then [⟨4,2,4,0,2,0,0,2⟩,⟨4,4,1,0,2,0,3,0⟩] else []
      else
        if k = 432920 then [⟨4,4,0,2,2,0,0,2⟩,⟨4,4,0,3,0,0,2,1⟩] else []
    else
      if k < 432928 then
        if k = 432922 then [⟨3,4,4,0,0,0,1,2⟩,⟨4,4,0,3,0,1,0,2⟩,⟨4,4,1,0,3,0,0,2⟩] else []
      else
        if k = 432928 then [⟨4,4,2,0,0,2,0,2⟩] else []

def index1475Part226 (k : ℕ) : List Row :=
  if k < 433899 then
    if k < 433895 then
      if k < 433893 then
        if k = 432936 then [⟨4,4,2,1,0,0,0,3⟩] else []
      else
        if k = 433893 then [⟨1,3,4,2,4,0,0,0⟩,⟨2,1,4,4,3,0,0,0⟩] else []
    else
      if k < 433897 then
        if k = 433895 then [⟨1,4,2,3,4,0,0,0⟩] else []
      else
        if k = 433897 then [⟨1,3,4,4,0,2,0,0⟩] else []
  else
    if k < 433905 then
      if k < 433901 then
        if k = 433899 then [⟨2,3,1,4,4,0,0,0⟩] else []
      else
        if k = 433901 then [⟨3,0,4,4,2,1,0,0⟩,⟨3,1,2,4,4,0,0,0⟩] else []
    else
      if k < 433909 then
        if k = 433905 then [⟨1,4,4,2,0,3,0,0⟩,⟨2,4,0,4,3,1,0,0⟩] else []
      else
        if k = 433909 then [⟨4,0,2,4,3,1,0,0⟩] else []

def index1475Part227 (k : ℕ) : List Row :=
  if k < 433921 then
    if k < 433917 then
      if k < 433915 then
        if k = 433911 then [⟨1,4,4,3,0,0,2,0⟩,⟨2,3,4,0,4,0,1,0⟩,⟨2,4,1,4,0,3,0,0⟩,⟨4,0,3,2,4,1,0,0⟩] else []
      else
        if k = 433915 then [⟨4,0,4,1,3,2,0,0⟩] else []
    else
      if k < 433919 then
        if k = 433917 then [⟨2,4,3,1,0,4,0,0⟩,⟨3,1,4,4,0,0,2,0⟩,⟨4,0,4,2,1,3,0,0⟩] else []
      else
        if k = 433919 then [⟨3,2,4,1,0,4,0,0⟩,⟨3,4,0,1,4,2,0,0⟩,⟨4,1,3,0,4,2,0,0⟩] else []
  else
    if k < 433925 then
      if k < 433923 then
        if k = 433921 then [⟨2,4,3,0,4,0,0,1⟩,⟨4,0,3,4,2,0,0,1⟩,⟨4,0,4,3,0,2,1,0⟩,⟨4,2,0,3,4,0,1,0⟩,⟨4,2,0,4,1,3,0,0⟩] else []
      else
        if k = 433923 then [⟨2,4,4,0,0,3,1,0⟩,⟨3,2,4,0,4,0,0,1⟩,⟨4,0,4,2,3,0,0,1⟩,⟨4,0,4,3,1,0,2,0⟩,⟨4,1,3,2,0,4,0,0⟩] else []
    else
      if k < 433927 then
        if k = 433925 then [⟨4,2,1,3,0,4,0,0⟩] else []
      else
        if k = 433927 then [⟨3,4,0,2,4,0,0,1⟩,⟨4,2,0,4,3,0,0,1⟩] else []

def index1475Part228 (k : ℕ) : List Row :=
  if k < 433941 then
    if k < 433935 then
      if k < 433931 then
        if k = 433929 then [⟨2,4,4,1,0,0,3,0⟩,⟨3,4,0,4,0,1,2,0⟩,⟨4,1,4,0,3,0,2,0⟩,⟨4,3,0,2,1,4,0,0⟩] else []
      else
        if k = 433931 then [⟨3,4,0,4,0,2,0,1⟩,⟨4,3,1,0,2,4,0,0⟩] else []
    else
      if k < 433939 then
        if k = 433935 then [⟨4,1,4,2,0,0,3,0⟩,⟨4,3,1,0,4,0,2,0⟩] else []
      else
        if k = 433939 then [⟨4,1,3,4,0,0,0,2⟩,⟨4,3,2,0,0,4,1,0⟩,⟨4,4,0,0,2,3,1,0⟩] else []
  else
    if k < 433945 then
      if k < 433943 then
        if k = 433941 then [⟨4,4,0,0,3,1,2,0⟩] else []
      else
        if k = 433943 then [⟨4,2,4,0,0,1,3,0⟩,⟨4,4,0,0,3,2,0,1⟩] else []
    else
      if k < 433947 then
        if k = 433945 then [⟨4,3,0,4,1,0,0,2⟩,⟨4,4,0,1,2,0,3,0⟩] else []
      else
        if k = 433947 then [⟨4,4,0,2,0,1,3,0⟩,⟨4,4,1,0,0,3,2,0⟩] else []

def index1475Part229 (k : ℕ) : List Row :=
  if k < 433967 then
    if k < 433961 then
      if k < 433957 then
        if k = 433951 then [⟨4,4,0,1,3,0,0,2⟩] else []
      else
        if k = 433957 then [⟨4,4,0,3,0,0,1,2⟩] else []
    else
      if k < 433965 then
        if k = 433961 then [⟨4,4,2,0,0,0,3,1⟩] else []
      else
        if k = 433965 then [⟨4,4,1,2,0,0,0,3⟩] else []
  else
    if k < 434920 then
      if k < 434918 then
        if k = 433967 then [⟨4,4,2,0,1,0,0,3⟩] else []
      else
        if k = 434918 then [⟨1,2,4,4,3,0,0,0⟩] else []
    else
      if k < 434924 then
        if k = 434920 then [⟨0,4,4,3,2,1,0,0⟩] else []
      else
        if k = 434924 then [⟨2,1,4,3,4,0,0,0⟩] else []

def index1475Part230 (k : ℕ) : List Row :=
  if k < 434940 then
    if k < 434936 then
      if k < 434934 then
        if k = 434926 then [⟨2,2,2,4,4,0,0,0⟩] else []
      else
        if k = 434934 then [⟨1,4,4,0,3,2,0,0⟩,⟨3,0,4,4,1,2,0,0⟩] else []
    else
      if k < 434938 then
        if k = 434936 then [⟨2,4,0,3,4,1,0,0⟩,⟨3,0,4,4,2,0,1,0⟩] else []
      else
        if k = 434938 then [⟨2,4,0,4,2,2,0,0⟩] else []
  else
    if k < 434944 then
      if k < 434942 then
        if k = 434940 then [⟨1,4,3,4,0,0,2,0⟩,⟨2,4,0,4,3,0,1,0⟩,⟨4,0,2,3,4,1,0,0⟩] else []
      else
        if k = 434942 then [⟨2,2,4,4,0,0,2,0⟩,⟨2,4,2,0,4,2,0,0⟩,⟨4,0,2,4,2,2,0,0⟩] else []
    else
      if k < 434946 then
        if k = 434944 then [⟨2,3,4,1,0,4,0,0⟩,⟨4,0,2,4,3,0,1,0⟩] else []
      else
        if k = 434946 then [⟨2,4,2,2,0,4,0,0⟩,⟨4,0,3,2,4,0,1,0⟩] else []

def index1475Part231 (k : ℕ) : List Row :=
  if k < 434956 then
    if k < 434952 then
      if k < 434950 then
        if k = 434948 then [⟨2,3,4,0,4,0,0,1⟩,⟨2,4,3,0,1,4,0,0⟩,⟨4,0,4,1,2,3,0,0⟩] else []
      else
        if k = 434950 then [⟨3,2,4,0,1,4,0,0⟩,⟨4,0,3,4,0,2,1,0⟩,⟨4,2,0,2,4,2,0,0⟩] else []
    else
      if k < 434954 then
        if k = 434952 then [⟨4,0,3,4,1,0,2,0⟩,⟨4,1,2,3,0,4,0,0⟩] else []
      else
        if k = 434954 then [⟨3,4,0,2,1,4,0,0⟩,⟨4,0,4,2,2,0,2,0⟩] else []
  else
    if k < 434960 then
      if k < 434958 then
        if k = 434956 then [⟨3,4,1,0,2,4,0,0⟩,⟨4,0,4,3,0,1,2,0⟩] else []
      else
        if k = 434958 then [⟨2,4,4,0,0,2,2,0⟩,⟨4,0,4,3,0,2,0,1⟩,⟨4,2,0,3,4,0,0,1⟩,⟨4,2,0,4,2,0,2,0⟩,⟨4,2,2,0,2,4,0,0⟩] else []
    else
      if k < 434962 then
        if k = 434960 then [⟨2,4,4,0,0,3,0,1⟩,⟨2,4,4,0,1,0,3,0⟩,⟨3,4,1,0,4,0,2,0⟩,⟨4,3,0,1,2,4,0,0⟩] else []
      else
        if k = 434962 then [⟨2,4,2,4,0,0,0,2⟩,⟨4,2,2,0,4,0,2,0⟩] else []

def index1475Part232 (k : ℕ) : List Row :=
  if k < 434976 then
    if k < 434970 then
      if k < 434966 then
        if k = 434964 then [⟨3,4,2,0,0,4,1,0⟩,⟨4,3,0,1,4,0,2,0⟩] else []
      else
        if k = 434966 then [⟨2,4,4,0,2,0,0,2⟩,⟨4,2,1,4,0,0,3,0⟩,⟨4,2,3,0,0,4,1,0⟩] else []
    else
      if k < 434974 then
        if k = 434970 then [⟨3,4,0,4,1,0,0,2⟩] else []
      else
        if k = 434974 then [⟨4,4,0,0,2,2,2,0⟩] else []
  else
    if k < 434980 then
      if k < 434978 then
        if k = 434976 then [⟨4,3,0,4,0,0,2,1⟩,⟨4,3,2,0,0,4,0,1⟩,⟨4,4,0,0,2,3,0,1⟩,⟨4,4,0,1,0,3,2,0⟩] else []
      else
        if k = 434978 then [⟨4,3,0,4,0,1,0,2⟩] else []
    else
      if k < 434982 then
        if k = 434980 then [⟨4,3,2,1,0,0,4,0⟩] else []
      else
        if k = 434982 then [⟨4,2,4,0,0,2,0,2⟩,⟨4,4,1,0,0,2,3,0⟩] else []

def index1475Part233 (k : ℕ) : List Row :=
  if k < 435949 then
    if k < 434998 then
      if k < 434990 then
        if k = 434986 then [⟨4,4,0,2,0,2,0,2⟩] else []
      else
        if k = 434990 then [⟨4,2,4,1,0,0,0,3⟩] else []
    else
      if k < 435000 then
        if k = 434998 then [⟨4,4,2,0,0,0,2,2⟩] else []
      else
        if k = 435000 then [⟨4,4,2,0,0,1,0,3⟩] else []
  else
    if k < 435953 then
      if k < 435951 then
        if k = 435949 then [⟨0,4,3,4,2,1,0,0⟩,⟨1,2,4,3,4,0,0,0⟩] else []
      else
        if k = 435951 then [⟨0,4,4,2,3,1,0,0⟩,⟨1,3,2,4,4,0,0,0⟩] else []
    else
      if k < 435955 then
        if k = 435953 then [⟨0,4,4,3,1,2,0,0⟩,⟨2,1,3,4,4,0,0,0⟩] else []
      else
        if k = 435955 then [⟨0,4,4,3,2,0,1,0⟩] else []

def index1475Part234 (k : ℕ) : List Row :=
  if k < 435975 then
    if k < 435971 then
      if k < 435967 then
        if k = 435963 then [⟨1,4,2,4,0,3,0,0⟩,⟨3,0,4,2,4,1,0,0⟩] else []
      else
        if k = 435967 then [⟨1,3,4,4,0,0,2,0⟩,⟨1,4,4,0,2,3,0,0⟩,⟨3,2,0,4,4,1,0,0⟩] else []
    else
      if k < 435973 then
        if k = 435971 then [⟨2,4,0,3,4,0,1,0⟩,⟨2,4,0,4,1,3,0,0⟩,⟨3,1,4,0,4,2,0,0⟩] else []
      else
        if k = 435973 then [⟨3,0,4,4,2,0,0,1⟩] else []
  else
    if k < 435981 then
      if k < 435977 then
        if k = 435975 then [⟨2,3,4,0,1,4,0,0⟩,⟨2,4,1,3,0,4,0,0⟩,⟨3,1,4,2,0,4,0,0⟩,⟨4,0,2,3,4,0,1,0⟩,⟨4,0,2,4,1,3,0,0⟩,⟨4,0,3,1,4,2,0,0⟩,⟨4,1,0,4,3,2,0,0⟩] else []
      else
        if k = 435977 then [⟨2,4,0,4,3,0,0,1⟩] else []
    else
      if k < 435983 then
        if k = 435981 then [⟨4,0,2,4,3,0,0,1⟩] else []
      else
        if k = 435983 then [⟨4,0,3,2,4,0,0,1⟩] else []

def index1475Part235 (k : ℕ) : List Row :=
  if k < 435993 then
    if k < 435989 then
      if k < 435987 then
        if k = 435985 then [⟨1,4,4,3,0,0,0,2⟩,⟨3,4,0,1,2,4,0,0⟩,⟨4,0,3,4,0,1,2,0⟩,⟨4,0,4,1,3,0,2,0⟩,⟨4,0,4,2,0,3,1,0⟩,⟨4,1,3,0,2,4,0,0⟩,⟨4,2,0,3,1,4,0,0⟩,⟨4,2,1,0,4,3,0,0⟩] else []
      else
        if k = 435987 then [⟨4,0,3,4,0,2,0,1⟩] else []
    else
      if k < 435991 then
        if k = 435989 then [⟨3,4,0,1,4,0,2,0⟩,⟨4,1,3,0,4,0,2,0⟩,⟨4,2,0,4,0,3,1,0⟩] else []
      else
        if k = 435991 then [⟨3,1,4,4,0,0,0,2⟩] else []
  else
    if k < 436001 then
      if k < 435997 then
        if k = 435993 then [⟨2,4,4,0,0,1,3,0⟩,⟨4,1,2,4,0,0,3,0⟩,⟨4,3,0,0,4,2,1,0⟩] else []
      else
        if k = 435997 then [⟨4,0,4,3,1,0,0,2⟩,⟨4,1,4,0,2,0,3,0⟩,⟨4,3,0,2,0,4,1,0⟩] else []
    else
      if k < 436003 then
        if k = 436001 then [⟨3,4,0,4,0,0,2,1⟩,⟨3,4,2,0,0,4,0,1⟩] else []
      else
        if k = 436003 then [⟨3,4,0,4,0,1,0,2⟩,⟨4,1,4,0,3,0,0,2⟩,⟨4,2,3,0,0,4,0,1⟩] else []

def index1475Part236 (k : ℕ) : List Row :=
  if k < 436013 then
    if k < 436009 then
      if k < 436007 then
        if k = 436005 then [⟨3,4,2,1,0,0,4,0⟩] else []
      else
        if k = 436007 then [⟨4,2,3,1,0,0,4,0⟩,⟨4,4,0,0,1,3,2,0⟩] else []
    else
      if k < 436011 then
        if k = 436009 then [⟨4,3,1,0,4,0,0,2⟩,⟨4,3,1,2,0,0,4,0⟩,⟨4,4,0,0,2,1,3,0⟩] else []
      else
        if k = 436011 then [⟨4,3,2,0,1,0,4,0⟩,⟨4,4,0,1,0,2,3,0⟩] else []
  else
    if k < 436019 then
      if k < 436015 then
        if k = 436013 then [⟨4,3,0,4,0,0,1,2⟩,⟨4,4,0,0,3,0,2,1⟩] else []
      else
        if k = 436015 then [⟨4,2,4,0,0,0,3,1⟩,⟨4,4,0,0,3,1,0,2⟩] else []
    else
      if k < 436021 then
        if k = 436019 then [⟨4,4,0,2,0,0,3,1⟩] else []
      else
        if k = 436021 then [⟨4,2,4,0,1,0,0,3⟩,⟨4,4,1,0,0,3,0,2⟩] else []

def index1475Part237 (k : ℕ) : List Row :=
  if k < 436978 then
    if k < 436035 then
      if k < 436027 then
        if k = 436025 then [⟨4,4,0,2,1,0,0,3⟩] else []
      else
        if k = 436027 then [⟨4,4,1,0,2,0,0,3⟩] else []
    else
      if k < 436976 then
        if k = 436035 then [⟨4,4,2,0,0,0,1,3⟩] else []
      else
        if k = 436976 then [⟨0,3,4,4,2,1,0,0⟩] else []
  else
    if k < 436984 then
      if k < 436982 then
        if k = 436978 then [⟨1,2,3,4,4,0,0,0⟩] else []
      else
        if k = 436982 then [⟨0,4,3,4,1,2,0,0⟩] else []
    else
      if k < 436986 then
        if k = 436984 then [⟨0,4,3,4,2,0,1,0⟩,⟨0,4,4,2,2,2,0,0⟩] else []
      else
        if k = 436986 then [⟨0,4,4,2,3,0,1,0⟩] else []

def index1475Part238 (k : ℕ) : List Row :=
  if k < 437000 then
    if k < 436996 then
      if k < 436994 then
        if k = 436992 then [⟨0,4,4,3,2,0,0,1⟩,⟨2,1,4,4,0,3,0,0⟩,⟨2,3,0,4,4,1,0,0⟩] else []
      else
        if k = 436994 then [⟨1,4,3,0,4,2,0,0⟩] else []
    else
      if k < 436998 then
        if k = 436996 then [⟨2,2,4,0,4,2,0,0⟩] else []
      else
        if k = 436998 then [⟨1,4,3,2,0,4,0,0⟩,⟨3,0,4,2,4,0,1,0⟩] else []
  else
    if k < 437004 then
      if k < 437002 then
        if k = 437000 then [⟨2,2,4,2,0,4,0,0⟩,⟨2,4,0,2,4,2,0,0⟩] else []
      else
        if k = 437002 then [⟨3,0,4,4,0,2,1,0⟩,⟨3,2,0,4,4,0,1,0⟩,⟨4,0,1,4,3,2,0,0⟩] else []
    else
      if k < 437006 then
        if k = 437004 then [⟨1,4,4,0,3,0,2,0⟩,⟨3,0,4,4,1,0,2,0⟩,⟨4,0,2,2,4,2,0,0⟩] else []
      else
        if k = 437006 then [⟨3,2,1,4,0,4,0,0⟩,⟨4,1,0,3,4,2,0,0⟩] else []

def index1475Part239 (k : ℕ) : List Row :=
  if k < 437016 then
    if k < 437012 then
      if k < 437010 then
        if k = 437008 then [⟨2,4,0,3,4,0,0,1⟩,⟨2,4,0,4,2,0,2,0⟩,⟨2,4,2,0,2,4,0,0⟩,⟨4,1,0,4,2,3,0,0⟩] else []
      else
        if k = 437010 then [⟨1,4,4,2,0,0,3,0⟩,⟨4,0,3,2,1,4,0,0⟩] else []
    else
      if k < 437014 then
        if k = 437012 then [⟨2,4,2,0,4,0,2,0⟩,⟨4,0,2,3,4,0,0,1⟩,⟨4,0,2,4,2,0,2,0⟩,⟨4,1,2,0,4,3,0,0⟩] else []
      else
        if k = 437014 then [⟨1,4,3,4,0,0,0,2⟩,⟨4,0,4,0,3,2,1,0⟩,⟨4,2,0,1,4,3,0,0⟩] else []
  else
    if k < 437020 then
      if k < 437018 then
        if k = 437016 then [⟨2,2,4,4,0,0,0,2⟩,⟨2,4,1,4,0,0,3,0⟩,⟨2,4,3,0,0,4,1,0⟩,⟨4,2,0,2,2,4,0,0⟩] else []
      else
        if k = 437018 then [⟨3,2,4,0,0,4,1,0⟩,⟨3,4,0,0,4,2,1,0⟩,⟨4,2,1,0,3,4,0,0⟩] else []
    else
      if k < 437022 then
        if k = 437020 then [⟨4,0,4,2,0,2,2,0⟩,⟨4,2,0,2,4,0,2,0⟩] else []
      else
        if k = 437022 then [⟨3,4,0,2,0,4,1,0⟩,⟨4,0,4,2,0,3,0,1⟩,⟨4,0,4,2,1,0,3,0⟩] else []

def index1475Part240 (k : ℕ) : List Row :=
  if k < 437032 then
    if k < 437028 then
      if k < 437026 then
        if k = 437024 then [⟨4,2,0,4,0,2,2,0⟩] else []
      else
        if k = 437026 then [⟨4,0,3,4,1,0,0,2⟩,⟨4,2,0,4,0,3,0,1⟩,⟨4,2,0,4,1,0,3,0⟩] else []
    else
      if k < 437030 then
        if k = 437028 then [⟨4,0,4,2,2,0,0,2⟩,⟨4,0,4,3,0,0,2,1⟩,⟨4,1,4,0,0,3,2,0⟩,⟨4,3,0,0,4,1,2,0⟩] else []
      else
        if k = 437030 then [⟨4,0,4,3,0,1,0,2⟩,⟨4,3,0,0,4,2,0,1⟩] else []
  else
    if k < 437036 then
      if k < 437034 then
        if k = 437032 then [⟨2,4,4,0,0,2,0,2⟩,⟨4,2,0,4,2,0,0,2⟩] else []
      else
        if k = 437034 then [⟨3,4,1,0,4,0,0,2⟩,⟨3,4,1,2,0,0,4,0⟩,⟨4,3,0,2,0,4,0,1⟩] else []
    else
      if k < 437038 then
        if k = 437036 then [⟨3,4,2,0,1,0,4,0⟩,⟨4,2,2,0,4,0,0,2⟩,⟨4,2,2,2,0,0,4,0⟩] else []
      else
        if k = 437038 then [⟨3,4,0,4,0,0,1,2⟩,⟨4,2,3,0,1,0,4,0⟩,⟨4,3,0,1,4,0,0,2⟩] else []

def index1475Part241 (k : ℕ) : List Row :=
  if k < 437048 then
    if k < 437044 then
      if k < 437042 then
        if k = 437040 then [⟨2,4,4,1,0,0,0,3⟩] else []
      else
        if k = 437042 then [⟨4,4,0,0,1,2,3,0⟩] else []
    else
      if k < 437046 then
        if k = 437044 then [⟨4,3,2,0,0,1,4,0⟩] else []
      else
        if k = 437046 then [⟨4,1,4,2,0,0,0,3⟩] else []
  else
    if k < 437052 then
      if k < 437050 then
        if k = 437048 then [⟨4,4,0,0,2,2,0,2⟩] else []
      else
        if k = 437050 then [⟨4,4,0,0,3,0,1,2⟩,⟨4,4,0,1,0,3,0,2⟩] else []
    else
      if k < 437054 then
        if k = 437052 then [⟨4,2,4,0,0,0,2,2⟩] else []
      else
        if k = 437054 then [⟨4,2,4,0,0,1,0,3⟩] else []

def index1475Part242 (k : ℕ) : List Row :=
  if k < 438013 then
    if k < 438009 then
      if k < 437058 then
        if k = 437056 then [⟨4,4,0,1,2,0,0,3⟩,⟨4,4,0,2,0,0,2,2⟩] else []
      else
        if k = 437058 then [⟨4,4,0,2,0,1,0,3⟩] else []
    else
      if k < 438011 then
        if k = 438009 then [⟨0,3,4,4,1,2,0,0⟩,⟨0,4,2,4,3,1,0,0⟩] else []
      else
        if k = 438011 then [⟨0,3,4,4,2,0,1,0⟩,⟨0,4,3,2,4,1,0,0⟩] else []
  else
    if k < 438017 then
      if k < 438015 then
        if k = 438013 then [⟨2,0,4,4,3,1,0,0⟩] else []
      else
        if k = 438015 then [⟨0,4,4,1,3,2,0,0⟩] else []
    else
      if k < 438021 then
        if k = 438017 then [⟨0,4,4,2,1,3,0,0⟩,⟨1,2,4,4,0,3,0,0⟩] else []
      else
        if k = 438021 then [⟨0,4,3,4,2,0,0,1⟩,⟨0,4,4,3,0,2,1,0⟩,⟨1,3,4,0,4,2,0,0⟩,⟨3,0,2,4,4,1,0,0⟩] else []

def index1475Part243 (k : ℕ) : List Row :=
  if k < 438033 then
    if k < 438027 then
      if k < 438025 then
        if k = 438023 then [⟨0,4,4,2,3,0,0,1⟩,⟨0,4,4,3,1,0,2,0⟩] else []
      else
        if k = 438025 then [⟨1,3,4,2,0,4,0,0⟩] else []
    else
      if k < 438031 then
        if k = 438027 then [⟨1,4,2,3,0,4,0,0⟩,⟨2,3,0,4,4,0,1,0⟩,⟨3,0,4,1,4,2,0,0⟩] else []
      else
        if k = 438031 then [⟨2,3,1,4,0,4,0,0⟩] else []
  else
    if k < 438037 then
      if k < 438035 then
        if k = 438033 then [⟨3,1,2,4,0,4,0,0⟩,⟨4,0,1,3,4,2,0,0⟩] else []
      else
        if k = 438035 then [⟨2,4,0,3,1,4,0,0⟩,⟨2,4,1,0,4,3,0,0⟩,⟨3,0,4,2,4,0,0,1⟩,⟨4,0,1,4,2,3,0,0⟩] else []
    else
      if k < 438039 then
        if k = 438037 then [⟨3,0,4,4,0,1,2,0⟩,⟨3,1,4,0,2,4,0,0⟩] else []
      else
        if k = 438039 then [⟨2,4,0,4,0,3,1,0⟩,⟨3,0,4,4,0,2,0,1⟩,⟨3,2,0,4,4,0,0,1⟩,⟨4,0,2,3,1,4,0,0⟩] else []

def index1475Part244 (k : ℕ) : List Row :=
  if k < 438049 then
    if k < 438045 then
      if k < 438043 then
        if k = 438041 then [⟨1,3,4,4,0,0,0,2⟩,⟨3,1,4,0,4,0,2,0⟩,⟨4,0,3,1,2,4,0,0⟩] else []
      else
        if k = 438043 then [⟨2,3,4,0,0,4,1,0⟩,⟨4,0,2,4,0,3,1,0⟩] else []
    else
      if k < 438047 then
        if k = 438045 then [⟨4,0,3,1,4,0,2,0⟩,⟨4,1,0,4,3,0,2,0⟩,⟨4,1,2,0,3,4,0,0⟩] else []
      else
        if k = 438047 then [⟨4,0,4,0,2,3,1,0⟩,⟨4,2,0,1,3,4,0,0⟩] else []
  else
    if k < 438053 then
      if k < 438051 then
        if k = 438049 then [⟨4,0,4,0,3,1,2,0⟩] else []
      else
        if k = 438051 then [⟨4,0,4,0,3,2,0,1⟩] else []
    else
      if k < 438055 then
        if k = 438053 then [⟨2,4,3,0,0,4,0,1⟩,⟨3,4,0,0,4,1,2,0⟩,⟨4,0,4,1,2,0,3,0⟩,⟨4,2,0,3,0,4,1,0⟩] else []
      else
        if k = 438055 then [⟨3,2,4,0,0,4,0,1⟩,⟨3,4,0,0,4,2,0,1⟩,⟨4,0,4,2,0,1,3,0⟩] else []

def index1475Part245 (k : ℕ) : List Row :=
  if k < 438067 then
    if k < 438063 then
      if k < 438059 then
        if k = 438057 then [⟨2,4,3,1,0,0,4,0⟩,⟨4,0,3,4,0,0,2,1⟩] else []
      else
        if k = 438059 then [⟨3,2,4,1,0,0,4,0⟩,⟨3,4,0,2,0,4,0,1⟩,⟨4,0,3,4,0,1,0,2⟩,⟨4,0,4,1,3,0,0,2⟩,⟨4,2,0,4,0,1,3,0⟩,⟨4,3,0,0,2,4,1,0⟩] else []
    else
      if k < 438065 then
        if k = 438063 then [⟨3,4,0,1,4,0,0,2⟩,⟨4,1,3,0,4,0,0,2⟩,⟨4,1,3,2,0,0,4,0⟩,⟨4,1,4,0,0,2,3,0⟩] else []
      else
        if k = 438065 then [⟨2,4,4,0,0,0,3,1⟩,⟨4,0,4,3,0,0,1,2⟩,⟨4,2,1,3,0,0,4,0⟩] else []
  else
    if k < 438071 then
      if k < 438069 then
        if k = 438067 then [⟨4,3,1,0,0,4,2,0⟩] else []
      else
        if k = 438069 then [⟨3,4,2,0,0,1,4,0⟩,⟨4,3,0,2,1,0,4,0⟩] else []
    else
      if k < 438077 then
        if k = 438071 then [⟨2,4,4,0,1,0,0,3⟩,⟨4,2,3,0,0,1,4,0⟩,⟨4,3,1,0,2,0,4,0⟩] else []
      else
        if k = 438077 then [⟨4,2,1,4,0,0,0,3⟩] else []

def index1475Part246 (k : ℕ) : List Row :=
  if k < 439040 then
    if k < 438093 then
      if k < 438089 then
        if k = 438081 then [⟨4,4,0,0,1,3,0,2⟩,⟨4,4,0,0,2,0,3,1⟩] else []
      else
        if k = 438089 then [⟨4,2,4,0,0,0,1,3⟩] else []
    else
      if k < 439038 then
        if k = 438093 then [⟨4,4,0,2,0,0,1,3⟩,⟨4,4,1,0,0,2,0,3⟩] else []
      else
        if k = 439038 then [⟨0,3,4,2,4,1,0,0⟩] else []
  else
    if k < 439044 then
      if k < 439042 then
        if k = 439040 then [⟨0,4,2,3,4,1,0,0⟩] else []
      else
        if k = 439042 then [⟨0,4,2,4,2,2,0,0⟩] else []
    else
      if k < 439046 then
        if k = 439044 then [⟨0,4,2,4,3,0,1,0⟩,⟨2,0,4,3,4,1,0,0⟩] else []
      else
        if k = 439046 then [⟨0,4,3,2,4,0,1,0⟩,⟨2,0,4,4,2,2,0,0⟩] else []

def index1475Part247 (k : ℕ) : List Row :=
  if k < 439056 then
    if k < 439052 then
      if k < 439050 then
        if k = 439048 then [⟨0,3,4,4,2,0,0,1⟩,⟨0,4,4,1,2,3,0,0⟩,⟨2,0,4,4,3,0,1,0⟩] else []
      else
        if k = 439050 then [⟨0,4,3,4,0,2,1,0⟩,⟨1,4,0,4,3,2,0,0⟩] else []
    else
      if k < 439054 then
        if k = 439052 then [⟨0,4,3,4,1,0,2,0⟩] else []
      else
        if k = 439054 then [⟨0,4,4,2,2,0,2,0⟩] else []
  else
    if k < 439060 then
      if k < 439058 then
        if k = 439056 then [⟨0,4,4,3,0,1,2,0⟩,⟨2,1,4,3,0,4,0,0⟩,⟨3,0,2,4,4,0,1,0⟩] else []
      else
        if k = 439058 then [⟨0,4,4,3,0,2,0,1⟩,⟨2,2,2,4,0,4,0,0⟩] else []
    else
      if k < 439062 then
        if k = 439060 then [⟨1,4,3,0,2,4,0,0⟩] else []
      else
        if k = 439062 then [⟨2,2,4,0,2,4,0,0⟩,⟨3,0,4,2,1,4,0,0⟩] else []

def index1475Part248 (k : ℕ) : List Row :=
  if k < 439072 then
    if k < 439068 then
      if k < 439066 then
        if k = 439064 then [⟨1,4,3,0,4,0,2,0⟩,⟨2,3,0,4,4,0,0,1⟩,⟨2,4,0,1,4,3,0,0⟩] else []
      else
        if k = 439066 then [⟨2,2,4,0,4,0,2,0⟩,⟨2,4,0,2,2,4,0,0⟩,⟨3,2,0,4,1,4,0,0⟩] else []
    else
      if k < 439070 then
        if k = 439068 then [⟨1,4,2,4,0,0,3,0⟩,⟨2,4,1,0,3,4,0,0⟩,⟨4,0,2,1,4,3,0,0⟩] else []
      else
        if k = 439070 then [⟨2,4,0,2,4,0,2,0⟩,⟨4,0,2,2,2,4,0,0⟩,⟨4,1,0,2,4,3,0,0⟩] else []
  else
    if k < 439076 then
      if k < 439074 then
        if k = 439072 then [⟨1,4,4,0,2,0,3,0⟩,⟨4,0,1,4,3,0,2,0⟩,⟨4,1,0,3,2,4,0,0⟩] else []
      else
        if k = 439074 then [⟨2,4,0,4,0,2,2,0⟩,⟨4,0,2,2,4,0,2,0⟩,⟨4,0,3,0,4,2,1,0⟩] else []
    else
      if k < 439078 then
        if k = 439076 then [⟨2,4,0,4,0,3,0,1⟩,⟨2,4,0,4,1,0,3,0⟩,⟨4,1,0,3,4,0,2,0⟩] else []
      else
        if k = 439078 then [⟨1,4,4,0,3,0,0,2⟩,⟨3,0,4,4,1,0,0,2⟩,⟨4,0,2,4,0,2,2,0⟩,⟨4,0,3,2,0,4,1,0⟩] else []

def index1475Part249 (k : ℕ) : List Row :=
  if k < 439088 then
    if k < 439084 then
      if k < 439082 then
        if k = 439080 then [⟨2,3,4,0,0,4,0,1⟩,⟨4,0,2,4,0,3,0,1⟩,⟨4,0,2,4,1,0,3,0⟩] else []
      else
        if k = 439082 then [⟨2,4,0,4,2,0,0,2⟩,⟨4,0,4,0,2,2,2,0⟩] else []
    else
      if k < 439086 then
        if k = 439084 then [⟨2,3,4,1,0,0,4,0⟩,⟨3,4,0,0,2,4,1,0⟩,⟨4,0,4,0,2,3,0,1⟩,⟨4,0,4,1,0,3,2,0⟩] else []
      else
        if k = 439086 then [⟨2,4,2,0,4,0,0,2⟩,⟨2,4,2,2,0,0,4,0⟩,⟨4,0,2,4,2,0,0,2⟩] else []
  else
    if k < 439092 then
      if k < 439090 then
        if k = 439088 then [⟨2,4,3,0,1,0,4,0⟩] else []
      else
        if k = 439090 then [⟨3,2,4,0,1,0,4,0⟩,⟨4,2,0,3,0,4,0,1⟩,⟨4,2,1,0,4,0,3,0⟩] else []
    else
      if k < 439094 then
        if k = 439092 then [⟨3,4,1,0,0,4,2,0⟩,⟨4,1,2,3,0,0,4,0⟩] else []
      else
        if k = 439094 then [⟨3,4,0,2,1,0,4,0⟩,⟨4,0,3,4,0,0,1,2⟩,⟨4,0,4,2,0,2,0,2⟩,⟨4,2,0,2,4,0,0,2⟩,⟨4,2,2,0,0,4,2,0⟩] else []

def index1475Part250 (k : ℕ) : List Row :=
  if k < 439104 then
    if k < 439100 then
      if k < 439098 then
        if k = 439096 then [⟨3,4,1,0,2,0,4,0⟩,⟨4,3,0,0,2,4,0,1⟩,⟨4,3,0,1,0,4,2,0⟩] else []
      else
        if k = 439098 then [⟨4,2,0,4,0,2,0,2⟩,⟨4,2,2,0,2,0,4,0⟩] else []
    else
      if k < 439102 then
        if k = 439100 then [⟨4,3,0,0,4,0,2,1⟩,⟨4,3,0,1,2,0,4,0⟩] else []
      else
        if k = 439102 then [⟨2,4,4,0,0,0,2,2⟩,⟨4,1,4,0,0,3,0,2⟩,⟨4,3,0,0,4,1,0,2⟩,⟨4,3,0,2,0,1,4,0⟩] else []
  else
    if k < 439112 then
      if k < 439108 then
        if k = 439104 then [⟨2,4,4,0,0,1,0,3⟩,⟨4,1,2,4,0,0,0,3⟩] else []
      else
        if k = 439108 then [⟨4,1,4,0,2,0,0,3⟩] else []
    else
      if k < 439116 then
        if k = 439112 then [⟨4,4,0,0,0,3,2,1⟩] else []
      else
        if k = 439116 then [⟨4,3,2,0,0,0,4,1⟩] else []

def index1475Part251 (k : ℕ) : List Row :=
  if k < 439128 then
    if k < 439122 then
      if k < 439120 then
        if k = 439118 then [⟨4,4,0,0,2,0,2,2⟩] else []
      else
        if k = 439120 then [⟨4,4,0,0,2,1,0,3⟩] else []
    else
      if k < 439126 then
        if k = 439122 then [⟨4,4,0,1,0,2,0,3⟩] else []
      else
        if k = 439126 then [⟨4,4,1,0,0,0,3,2⟩] else []
  else
    if k < 440073 then
      if k < 440063 then
        if k = 439128 then [⟨4,3,2,1,0,0,0,4⟩] else []
      else
        if k = 440063 then [⟨0,2,4,4,3,1,0,0⟩] else []
    else
      if k < 440075 then
        if k = 440073 then [⟨0,3,4,2,4,0,1,0⟩,⟨2,0,3,4,4,1,0,0⟩] else []
      else
        if k = 440075 then [⟨0,4,2,3,4,0,1,0⟩,⟨0,4,2,4,1,3,0,0⟩,⟨0,4,3,1,4,2,0,0⟩] else []

def index1475Part252 (k : ℕ) : List Row :=
  if k < 440085 then
    if k < 440081 then
      if k < 440079 then
        if k = 440077 then [⟨0,3,4,4,0,2,1,0⟩] else []
      else
        if k = 440079 then [⟨0,3,4,4,1,0,2,0⟩,⟨2,0,4,3,4,0,1,0⟩,⟨2,0,4,4,1,3,0,0⟩] else []
    else
      if k < 440083 then
        if k = 440081 then [⟨0,4,2,4,3,0,0,1⟩,⟨1,2,4,3,0,4,0,0⟩,⟨1,4,0,3,4,2,0,0⟩] else []
      else
        if k = 440083 then [⟨0,4,3,2,4,0,0,1⟩,⟨1,3,2,4,0,4,0,0⟩,⟨1,4,0,4,2,3,0,0⟩] else []
  else
    if k < 440091 then
      if k < 440087 then
        if k = 440085 then [⟨0,4,3,4,0,1,2,0⟩,⟨0,4,4,1,3,0,2,0⟩,⟨0,4,4,2,0,3,1,0⟩,⟨2,0,4,4,3,0,0,1⟩,⟨2,1,3,4,0,4,0,0⟩] else []
      else
        if k = 440087 then [⟨0,4,3,4,0,2,0,1⟩,⟨1,3,4,0,2,4,0,0⟩,⟨1,4,2,0,4,3,0,0⟩,⟨3,1,0,4,4,2,0,0⟩] else []
    else
      if k < 440093 then
        if k = 440091 then [⟨1,3,4,0,4,0,2,0⟩,⟨2,3,0,4,1,4,0,0⟩] else []
      else
        if k = 440093 then [⟨3,0,2,4,4,0,0,1⟩,⟨3,0,4,1,2,4,0,0⟩] else []

def index1475Part253 (k : ℕ) : List Row :=
  if k < 440107 then
    if k < 440101 then
      if k < 440099 then
        if k = 440097 then [⟨0,4,4,3,1,0,0,2⟩,⟨2,1,4,4,0,0,3,0⟩,⟨2,4,0,1,3,4,0,0⟩,⟨3,0,4,1,4,0,2,0⟩,⟨4,0,1,2,4,3,0,0⟩] else []
      else
        if k = 440099 then [⟨4,0,1,3,2,4,0,0⟩] else []
    else
      if k < 440103 then
        if k = 440101 then [⟨4,0,2,1,3,4,0,0⟩] else []
      else
        if k = 440103 then [⟨1,4,4,0,0,3,2,0⟩,⟨2,4,0,3,0,4,1,0⟩,⟨4,0,1,3,4,0,2,0⟩,⟨4,1,0,2,3,4,0,0⟩] else []
  else
    if k < 440111 then
      if k < 440109 then
        if k = 440107 then [⟨4,0,2,3,0,4,1,0⟩] else []
      else
        if k = 440109 then [⟨2,4,0,4,0,1,3,0⟩,⟨3,0,4,4,0,0,2,1⟩,⟨4,0,3,0,4,1,2,0⟩] else []
    else
      if k < 440113 then
        if k = 440111 then [⟨3,0,4,4,0,1,0,2⟩,⟨4,0,3,0,4,2,0,1⟩] else []
      else
        if k = 440113 then [⟨4,0,2,4,0,1,3,0⟩,⟨4,1,0,4,2,0,3,0⟩,⟨4,2,0,0,4,3,1,0⟩] else []

def index1475Part254 (k : ℕ) : List Row :=
  if k < 440123 then
    if k < 440119 then
      if k < 440117 then
        if k = 440115 then [⟨2,3,4,0,1,0,4,0⟩,⟨2,4,1,3,0,0,4,0⟩,⟨3,1,4,0,4,0,0,2⟩,⟨3,1,4,2,0,0,4,0⟩,⟨4,0,3,2,0,4,0,1⟩,⟨4,0,4,0,1,3,2,0⟩] else []
      else
        if k = 440117 then [⟨4,0,4,0,2,1,3,0⟩,⟨4,1,2,0,4,0,3,0⟩] else []
    else
      if k < 440121 then
        if k = 440119 then [⟨4,0,3,1,4,0,0,2⟩,⟨4,0,4,1,0,2,3,0⟩,⟨4,1,0,4,3,0,0,2⟩,⟨4,2,0,1,4,0,3,0⟩] else []
      else
        if k = 440121 then [⟨1,4,4,2,0,0,0,3⟩,⟨2,4,3,0,0,1,4,0⟩,⟨3,4,0,0,2,4,0,1⟩,⟨3,4,0,1,0,4,2,0⟩,⟨4,0,4,0,3,0,2,1⟩,⟨4,1,3,0,0,4,2,0⟩] else []
  else
    if k < 440127 then
      if k < 440125 then
        if k = 440123 then [⟨3,2,4,0,0,1,4,0⟩,⟨4,0,4,0,3,1,0,2⟩] else []
      else
        if k = 440125 then [⟨3,4,0,0,4,0,2,1⟩,⟨3,4,0,1,2,0,4,0⟩,⟨4,1,3,0,2,0,4,0⟩,⟨4,2,0,3,1,0,4,0⟩] else []
    else
      if k < 440131 then
        if k = 440127 then [⟨2,4,1,4,0,0,0,3⟩,⟨3,4,0,0,4,1,0,2⟩,⟨3,4,0,2,0,1,4,0⟩,⟨4,0,4,2,0,0,3,1⟩,⟨4,3,0,0,1,4,2,0⟩] else []
      else
        if k = 440131 then [⟨4,2,0,4,0,0,3,1⟩] else []

def index1475Part255 (k : ℕ) : List Row :=
  if k < 440143 then
    if k < 440139 then
      if k < 440137 then
        if k = 440133 then [⟨4,0,4,2,1,0,0,3⟩] else []
      else
        if k = 440137 then [⟨4,2,0,4,1,0,0,3⟩,⟨4,3,0,0,4,0,1,2⟩,⟨4,3,1,0,0,2,4,0⟩] else []
    else
      if k < 440141 then
        if k = 440139 then [⟨2,4,4,0,0,0,1,3⟩] else []
      else
        if k = 440141 then [⟨3,4,2,0,0,0,4,1⟩,⟨4,3,1,0,0,4,0,2⟩] else []
  else
    if k < 440149 then
      if k < 440147 then
        if k = 440143 then [⟨4,2,3,0,0,0,4,1⟩] else []
      else
        if k = 440147 then [⟨4,4,0,0,0,2,3,1⟩] else []
    else
      if k < 440153 then
        if k = 440149 then [⟨4,4,0,0,0,3,1,2⟩] else []
      else
        if k = 440153 then [⟨3,4,2,1,0,0,0,4⟩,⟨4,4,0,0,1,2,0,3⟩] else []

def index1475Part256 (k : ℕ) : List Row :=
  if k < 441094 then
    if k < 440159 then
      if k < 440157 then
        if k = 440155 then [⟨4,2,3,1,0,0,0,4⟩,⟨4,4,0,0,2,0,1,3⟩,⟨4,4,0,1,0,0,3,2⟩] else []
      else
        if k = 440157 then [⟨4,3,1,2,0,0,0,4⟩] else []
    else
      if k < 440163 then
        if k = 440159 then [⟨4,3,2,0,1,0,0,4⟩] else []
      else
        if k = 440163 then [⟨4,4,1,0,0,0,2,3⟩] else []
  else
    if k < 441098 then
      if k < 441096 then
        if k = 441094 then [⟨0,2,4,3,4,1,0,0⟩] else []
      else
        if k = 441096 then [⟨0,2,4,4,2,2,0,0⟩,⟨0,3,2,4,4,1,0,0⟩] else []
    else
      if k < 441102 then
        if k = 441098 then [⟨0,2,4,4,3,0,1,0⟩] else []
      else
        if k = 441102 then [⟨0,3,4,1,4,2,0,0⟩,⟨0,4,1,4,3,2,0,0⟩] else []

def index1475Part257 (k : ℕ) : List Row :=
  if k < 441114 then
    if k < 441110 then
      if k < 441108 then
        if k = 441104 then [⟨0,4,2,2,4,2,0,0⟩] else []
      else
        if k = 441108 then [⟨2,0,3,4,4,0,1,0⟩,⟨2,0,4,2,4,2,0,0⟩] else []
    else
      if k < 441112 then
        if k = 441110 then [⟨0,3,4,2,4,0,0,1⟩,⟨0,4,3,2,1,4,0,0⟩,⟨1,2,3,4,0,4,0,0⟩] else []
      else
        if k = 441112 then [⟨0,3,4,4,0,1,2,0⟩,⟨0,4,2,3,4,0,0,1⟩,⟨0,4,2,4,2,0,2,0⟩,⟨2,2,0,4,4,2,0,0⟩] else []
  else
    if k < 441120 then
      if k < 441116 then
        if k = 441114 then [⟨0,3,4,4,0,2,0,1⟩,⟨0,4,4,0,3,2,1,0⟩,⟨3,0,1,4,4,2,0,0⟩] else []
      else
        if k = 441116 then [⟨2,0,4,3,4,0,0,1⟩,⟨2,0,4,4,2,0,2,0⟩,⟨2,1,4,0,4,3,0,0⟩] else []
    else
      if k < 441122 then
        if k = 441120 then [⟨0,4,4,2,0,2,2,0⟩,⟨1,4,0,4,3,0,2,0⟩,⟨1,4,2,0,3,4,0,0⟩,⟨3,0,2,4,1,4,0,0⟩] else []
      else
        if k = 441122 then [⟨0,4,4,2,0,3,0,1⟩,⟨0,4,4,2,1,0,3,0⟩,⟨1,2,4,4,0,0,3,0⟩] else []

def index1475Part258 (k : ℕ) : List Row :=
  if k < 441138 then
    if k < 441130 then
      if k < 441128 then
        if k = 441126 then [⟨0,4,3,4,1,0,0,2⟩,⟨3,0,4,0,4,2,1,0⟩] else []
      else
        if k = 441128 then [⟨0,4,4,2,2,0,0,2⟩,⟨0,4,4,3,0,0,2,1⟩] else []
    else
      if k < 441134 then
        if k = 441130 then [⟨0,4,4,3,0,1,0,2⟩,⟨3,0,4,2,0,4,1,0⟩,⟨3,2,1,0,4,4,0,0⟩,⟨4,0,0,4,3,2,1,0⟩,⟨4,0,1,2,3,4,0,0⟩] else []
      else
        if k = 441134 then [⟨3,2,0,4,0,4,1,0⟩] else []
  else
    if k < 441144 then
      if k < 441140 then
        if k = 441138 then [⟨1,4,3,0,4,0,0,2⟩,⟨1,4,3,2,0,0,4,0⟩,⟨1,4,4,0,0,2,3,0⟩] else []
      else
        if k = 441140 then [⟨2,2,4,0,4,0,0,2⟩,⟨2,2,4,2,0,0,4,0⟩,⟨2,4,0,3,0,4,0,1⟩,⟨2,4,1,0,4,0,3,0⟩,⟨4,0,1,4,2,0,3,0⟩,⟨4,0,3,0,2,4,1,0⟩] else []
    else
      if k < 441146 then
        if k = 441144 then [⟨2,4,0,2,4,0,0,2⟩,⟨2,4,2,0,0,4,2,0⟩,⟨4,0,2,3,0,4,0,1⟩,⟨4,1,0,4,0,3,2,0⟩] else []
      else
        if k = 441146 then [⟨3,0,4,4,0,0,1,2⟩,⟨3,2,1,4,0,0,4,0⟩,⟨4,0,1,4,3,0,0,2⟩,⟨4,2,0,0,3,4,1,0⟩] else []

def index1475Part259 (k : ℕ) : List Row :=
  if k < 441158 then
    if k < 441152 then
      if k < 441150 then
        if k = 441148 then [⟨2,3,4,0,0,1,4,0⟩,⟨2,4,0,4,0,2,0,2⟩,⟨2,4,2,0,2,0,4,0⟩,⟨4,0,2,2,4,0,0,2⟩,⟨4,2,0,0,4,2,2,0⟩] else []
      else
        if k = 441150 then [⟨4,0,3,2,1,0,4,0⟩,⟨4,0,4,0,1,2,3,0⟩,⟨4,1,0,3,4,0,0,2⟩,⟨4,2,0,0,4,3,0,1⟩] else []
    else
      if k < 441156 then
        if k = 441152 then [⟨3,4,0,0,1,4,2,0⟩,⟨4,0,2,4,0,2,0,2⟩,⟨4,2,0,2,0,4,2,0⟩] else []
      else
        if k = 441156 then [⟨4,0,4,0,2,2,0,2⟩,⟨4,2,0,2,2,0,4,0⟩] else []
  else
    if k < 441164 then
      if k < 441162 then
        if k = 441158 then [⟨4,0,4,0,3,0,1,2⟩,⟨4,0,4,1,0,3,0,2⟩,⟨4,2,0,3,0,1,4,0⟩,⟨4,2,1,0,3,0,4,0⟩] else []
      else
        if k = 441162 then [⟨3,4,0,0,4,0,1,2⟩,⟨3,4,1,0,0,2,4,0⟩] else []
    else
      if k < 441166 then
        if k = 441164 then [⟨4,0,4,1,2,0,0,3⟩,⟨4,0,4,2,0,0,2,2⟩,⟨4,2,2,0,0,2,4,0⟩,⟨4,3,0,0,2,1,4,0⟩] else []
      else
        if k = 441166 then [⟨3,4,1,0,0,4,0,2⟩,⟨4,0,4,2,0,1,0,3⟩,⟨4,3,0,1,0,2,4,0⟩] else []

def index1475Part260 (k : ℕ) : List Row :=
  if k < 441184 then
    if k < 441174 then
      if k < 441170 then
        if k = 441168 then [⟨4,2,0,4,0,0,2,2⟩,⟨4,2,2,0,0,4,0,2⟩] else []
      else
        if k = 441170 then [⟨4,2,0,4,0,1,0,3⟩,⟨4,3,0,1,0,4,0,2⟩] else []
    else
      if k < 441182 then
        if k = 441174 then [⟨4,1,4,0,0,2,0,3⟩,⟨4,3,0,2,0,0,4,1⟩] else []
      else
        if k = 441182 then [⟨3,4,1,2,0,0,0,4⟩] else []
  else
    if k < 441192 then
      if k < 441186 then
        if k = 441184 then [⟨3,4,2,0,1,0,0,4⟩,⟨4,2,2,2,0,0,0,4⟩,⟨4,4,0,0,0,2,2,2⟩] else []
      else
        if k = 441186 then [⟨4,2,3,0,1,0,0,4⟩,⟨4,4,0,0,1,0,3,2⟩] else []
    else
      if k < 442123 then
        if k = 441192 then [⟨4,3,2,0,0,1,0,4⟩,⟨4,4,0,1,0,0,2,3⟩] else []
      else
        if k = 442123 then [⟨0,2,3,4,4,1,0,0⟩] else []

def index1475Part261 (k : ℕ) : List Row :=
  if k < 442137 then
    if k < 442133 then
      if k < 442131 then
        if k = 442129 then [⟨0,2,4,3,4,0,1,0⟩,⟨0,2,4,4,1,3,0,0⟩] else []
      else
        if k = 442131 then [⟨0,3,2,4,4,0,1,0⟩] else []
    else
      if k < 442135 then
        if k = 442133 then [⟨0,4,1,3,4,2,0,0⟩] else []
      else
        if k = 442135 then [⟨0,2,4,4,3,0,0,1⟩,⟨0,4,1,4,2,3,0,0⟩] else []
  else
    if k < 442141 then
      if k < 442139 then
        if k = 442137 then [⟨0,3,4,2,1,4,0,0⟩,⟨1,3,0,4,4,2,0,0⟩] else []
      else
        if k = 442139 then [⟨0,4,2,3,1,4,0,0⟩] else []
    else
      if k < 442143 then
        if k = 442141 then [⟨0,4,3,1,2,4,0,0⟩,⟨1,2,4,0,4,3,0,0⟩] else []
      else
        if k = 442143 then [⟨0,4,2,4,0,3,1,0⟩,⟨2,0,4,3,1,4,0,0⟩] else []

def index1475Part262 (k : ℕ) : List Row :=
  if k < 442153 then
    if k < 442149 then
      if k < 442147 then
        if k = 442145 then [⟨0,4,3,1,4,0,2,0⟩,⟨1,4,0,2,4,3,0,0⟩,⟨2,0,3,4,4,0,0,1⟩] else []
      else
        if k = 442147 then [⟨0,4,4,0,2,3,1,0⟩,⟨1,4,0,3,2,4,0,0⟩,⟨2,0,4,4,0,3,1,0⟩] else []
    else
      if k < 442151 then
        if k = 442149 then [⟨0,4,4,0,3,1,2,0⟩,⟨2,1,4,0,3,4,0,0⟩] else []
      else
        if k = 442151 then [⟨0,4,4,0,3,2,0,1⟩,⟨1,4,0,3,4,0,2,0⟩] else []
  else
    if k < 442157 then
      if k < 442155 then
        if k = 442153 then [⟨0,3,4,4,1,0,0,2⟩,⟨0,4,4,1,2,0,3,0⟩,⟨3,1,0,4,2,4,0,0⟩] else []
      else
        if k = 442155 then [⟨0,4,4,2,0,1,3,0⟩,⟨2,3,1,0,4,4,0,0⟩] else []
    else
      if k < 442159 then
        if k = 442157 then [⟨0,4,3,4,0,0,2,1⟩,⟨3,1,0,4,4,0,2,0⟩,⟨3,1,2,0,4,4,0,0⟩] else []
      else
        if k = 442159 then [⟨0,4,3,4,0,1,0,2⟩,⟨0,4,4,1,3,0,0,2⟩,⟨2,3,0,4,0,4,1,0⟩,⟨3,2,0,1,4,4,0,0⟩] else []

def index1475Part263 (k : ℕ) : List Row :=
  if k < 442169 then
    if k < 442165 then
      if k < 442163 then
        if k = 442161 then [⟨3,0,4,0,4,1,2,0⟩,⟨4,0,0,3,4,2,1,0⟩] else []
      else
        if k = 442163 then [⟨2,4,0,0,4,3,1,0⟩,⟨3,0,4,0,4,2,0,1⟩,⟨4,0,0,4,2,3,1,0⟩] else []
    else
      if k < 442167 then
        if k = 442165 then [⟨0,4,4,3,0,0,1,2⟩,⟨1,3,4,0,4,0,0,2⟩,⟨1,3,4,2,0,0,4,0⟩,⟨4,0,0,4,3,1,2,0⟩] else []
      else
        if k = 442167 then [⟨1,4,2,3,0,0,4,0⟩,⟨3,0,4,2,0,4,0,1⟩,⟨4,0,0,4,3,2,0,1⟩,⟨4,0,2,0,4,3,1,0⟩] else []
  else
    if k < 442173 then
      if k < 442171 then
        if k = 442169 then [⟨2,4,0,1,4,0,3,0⟩] else []
      else
        if k = 442171 then [⟨2,3,1,4,0,0,4,0⟩,⟨3,0,4,1,4,0,0,2⟩,⟨3,2,0,4,0,4,0,1⟩,⟨4,0,1,4,0,3,2,0⟩] else []
    else
      if k < 442175 then
        if k = 442173 then [⟨3,1,2,4,0,0,4,0⟩,⟨3,1,4,0,0,4,2,0⟩,⟨4,0,2,1,4,0,3,0⟩] else []
      else
        if k = 442175 then [⟨2,4,0,3,1,0,4,0⟩,⟨4,1,0,2,4,0,3,0⟩] else []

def index1475Part264 (k : ℕ) : List Row :=
  if k < 442185 then
    if k < 442181 then
      if k < 442179 then
        if k = 442177 then [⟨1,4,4,0,0,3,0,2⟩,⟨3,1,4,0,2,0,4,0⟩,⟨4,0,1,3,4,0,0,2⟩,⟨4,0,3,0,2,4,0,1⟩,⟨4,0,3,1,0,4,2,0⟩] else []
      else
        if k = 442179 then [⟨1,4,2,4,0,0,0,3⟩,⟨4,0,2,3,1,0,4,0⟩,⟨4,1,0,4,0,2,3,0⟩] else []
    else
      if k < 442183 then
        if k = 442181 then [⟨2,4,0,4,0,0,3,1⟩,⟨4,0,3,0,4,0,2,1⟩,⟨4,0,3,1,2,0,4,0⟩] else []
      else
        if k = 442183 then [⟨1,4,4,0,2,0,0,3⟩,⟨4,0,3,0,4,1,0,2⟩,⟨4,0,3,2,0,1,4,0⟩,⟨4,2,0,0,3,4,0,1⟩,⟨4,2,0,0,4,1,3,0⟩] else []
  else
    if k < 442189 then
      if k < 442187 then
        if k = 442185 then [⟨4,0,2,4,0,0,3,1⟩,⟨4,1,2,0,3,0,4,0⟩] else []
      else
        if k = 442187 then [⟨2,4,0,4,1,0,0,3⟩,⟨4,2,0,1,3,0,4,0⟩] else []
    else
      if k < 442191 then
        if k = 442189 then [⟨3,4,0,0,2,1,4,0⟩,⟨4,0,4,0,1,3,0,2⟩,⟨4,0,4,0,2,0,3,1⟩] else []
      else
        if k = 442191 then [⟨3,4,0,1,0,2,4,0⟩,⟨4,0,2,4,1,0,0,3⟩,⟨4,1,3,0,0,2,4,0⟩] else []

def index1475Part265 (k : ℕ) : List Row :=
  if k < 442201 then
    if k < 442197 then
      if k < 442195 then
        if k = 442193 then [⟨2,4,3,0,0,0,4,1⟩] else []
      else
        if k = 442195 then [⟨3,2,4,0,0,0,4,1⟩,⟨3,4,0,1,0,4,0,2⟩,⟨4,1,3,0,0,4,0,2⟩] else []
    else
      if k < 442199 then
        if k = 442197 then [⟨4,3,0,0,1,2,4,0⟩] else []
      else
        if k = 442199 then [⟨3,4,0,2,0,0,4,1⟩] else []
  else
    if k < 442207 then
      if k < 442205 then
        if k = 442201 then [⟨4,0,4,2,0,0,1,3⟩,⟨4,2,1,0,4,0,0,3⟩,⟨4,3,0,0,1,4,0,2⟩] else []
      else
        if k = 442205 then [⟨2,4,3,1,0,0,0,4⟩,⟨4,2,0,4,0,0,1,3⟩] else []
    else
      if k < 442211 then
        if k = 442207 then [⟨3,2,4,1,0,0,0,4⟩,⟨4,1,4,0,0,0,3,2⟩] else []
      else
        if k = 442211 then [⟨4,1,3,2,0,0,0,4⟩] else []

def index1475Part266 (k : ℕ) : List Row :=
  if k < 442223 then
    if k < 442219 then
      if k < 442217 then
        if k = 442213 then [⟨4,2,1,3,0,0,0,4⟩] else []
      else
        if k = 442217 then [⟨3,4,2,0,0,1,0,4⟩,⟨4,3,0,2,1,0,0,4⟩] else []
    else
      if k < 442221 then
        if k = 442219 then [⟨4,2,3,0,0,1,0,4⟩,⟨4,3,1,0,2,0,0,4⟩,⟨4,4,0,0,0,1,3,2⟩] else []
      else
        if k = 442221 then [⟨4,4,0,0,0,2,1,3⟩] else []
  else
    if k < 443158 then
      if k < 442227 then
        if k = 442223 then [⟨4,4,0,0,1,0,2,3⟩] else []
      else
        if k = 442227 then [⟨4,3,2,0,0,0,1,4⟩] else []
    else
      if k < 443166 then
        if k = 443158 then [⟨0,2,3,4,4,0,1,0⟩,⟨0,2,4,2,4,2,0,0⟩,⟨1,0,4,4,3,2,0,0⟩] else []
      else
        if k = 443166 then [⟨0,2,4,3,4,0,0,1⟩,⟨0,2,4,4,2,0,2,0⟩,⟨2,0,2,4,4,2,0,0⟩] else []

def index1475Part267 (k : ℕ) : List Row :=
  if k < 443178 then
    if k < 443172 then
      if k < 443170 then
        if k = 443168 then [⟨0,3,2,4,4,0,0,1⟩,⟨0,3,4,1,2,4,0,0⟩,⟨0,4,2,1,4,3,0,0⟩] else []
      else
        if k = 443170 then [⟨0,4,2,2,2,4,0,0⟩] else []
    else
      if k < 443174 then
        if k = 443172 then [⟨0,3,4,1,4,0,2,0⟩,⟨0,4,1,4,3,0,2,0⟩,⟨2,0,3,4,1,4,0,0⟩,⟨2,0,4,1,4,3,0,0⟩] else []
      else
        if k = 443174 then [⟨0,4,2,2,4,0,2,0⟩,⟨0,4,3,0,4,2,1,0⟩,⟨1,2,4,0,3,4,0,0⟩,⟨2,0,4,2,2,4,0,0⟩] else []
  else
    if k < 443182 then
      if k < 443180 then
        if k = 443178 then [⟨0,4,2,4,0,2,2,0⟩,⟨0,4,3,2,0,4,1,0⟩,⟨1,4,0,2,3,4,0,0⟩,⟨2,0,4,2,4,0,2,0⟩,⟨2,2,0,4,2,4,0,0⟩] else []
      else
        if k = 443180 then [⟨0,4,2,4,0,3,0,1⟩,⟨0,4,2,4,1,0,3,0⟩,⟨3,0,1,4,2,4,0,0⟩] else []
    else
      if k < 443184 then
        if k = 443182 then [⟨0,4,4,0,2,2,2,0⟩,⟨2,0,4,4,0,2,2,0⟩,⟨2,2,0,4,4,0,2,0⟩,⟨2,2,2,0,4,4,0,0⟩] else []
      else
        if k = 443184 then [⟨0,3,4,4,0,0,2,1⟩,⟨0,4,4,0,2,3,0,1⟩,⟨0,4,4,1,0,3,2,0⟩,⟨2,0,4,4,0,3,0,1⟩,⟨2,0,4,4,1,0,3,0⟩,⟨2,3,0,1,4,4,0,0⟩,⟨3,0,1,4,4,0,2,0⟩] else []

def index1475Part268 (k : ℕ) : List Row :=
  if k < 443194 then
    if k < 443190 then
      if k < 443188 then
        if k = 443186 then [⟨0,3,4,4,0,1,0,2⟩,⟨0,4,2,4,2,0,0,2⟩] else []
      else
        if k = 443188 then [⟨1,4,0,4,2,0,3,0⟩,⟨3,0,2,4,0,4,1,0⟩] else []
    else
      if k < 443192 then
        if k = 443190 then [⟨2,0,4,4,2,0,0,2⟩] else []
      else
        if k = 443192 then [⟨1,4,2,0,4,0,3,0⟩,⟨3,0,4,0,2,4,1,0⟩] else []
  else
    if k < 443198 then
      if k < 443196 then
        if k = 443194 then [⟨0,4,3,4,0,0,1,2⟩,⟨0,4,4,2,0,2,0,2⟩,⟨1,4,0,4,3,0,0,2⟩] else []
      else
        if k = 443196 then [⟨1,4,3,0,0,4,2,0⟩,⟨2,1,4,3,0,0,4,0⟩,⟨2,3,0,4,0,4,0,1⟩,⟨2,4,0,0,3,4,1,0⟩,⟨4,0,0,3,4,1,2,0⟩] else []
    else
      if k < 443200 then
        if k = 443198 then [⟨2,2,2,4,0,0,4,0⟩,⟨2,2,4,0,0,4,2,0⟩,⟨2,4,0,0,4,2,2,0⟩,⟨4,0,0,3,4,2,0,1⟩,⟨4,0,0,4,2,2,2,0⟩] else []
      else
        if k = 443200 then [⟨1,4,3,0,2,0,4,0⟩,⟨2,4,0,0,4,3,0,1⟩,⟨4,0,0,4,2,3,0,1⟩,⟨4,0,2,0,3,4,1,0⟩] else []

def index1475Part269 (k : ℕ) : List Row :=
  if k < 443210 then
    if k < 443206 then
      if k < 443204 then
        if k = 443202 then [⟨2,2,4,0,2,0,4,0⟩,⟨2,4,0,2,0,4,2,0⟩,⟨3,0,4,2,1,0,4,0⟩,⟨4,0,1,2,4,0,3,0⟩,⟨4,0,2,0,4,2,2,0⟩] else []
      else
        if k = 443204 then [⟨4,0,2,0,4,3,0,1⟩] else []
    else
      if k < 443208 then
        if k = 443206 then [⟨2,4,0,2,2,0,4,0⟩,⟨3,2,0,4,1,0,4,0⟩,⟨4,0,1,4,0,2,3,0⟩,⟨4,0,2,2,0,4,2,0⟩] else []
      else
        if k = 443208 then [⟨2,1,4,4,0,0,0,3⟩,⟨2,4,0,3,0,1,4,0⟩,⟨2,4,1,0,3,0,4,0⟩,⟨4,0,3,0,1,4,2,0⟩,⟨4,1,0,3,0,4,2,0⟩] else []
  else
    if k < 443214 then
      if k < 443212 then
        if k = 443210 then [⟨4,0,2,2,2,0,4,0⟩] else []
      else
        if k = 443212 then [⟨4,0,2,3,0,1,4,0⟩,⟨4,1,0,3,2,0,4,0⟩] else []
    else
      if k < 443218 then
        if k = 443214 then [⟨2,4,2,0,0,2,4,0⟩,⟨4,2,0,0,2,4,2,0⟩] else []
      else
        if k = 443218 then [⟨2,4,0,4,0,0,2,2⟩,⟨2,4,2,0,0,4,0,2⟩,⟨4,0,3,0,4,0,1,2⟩,⟨4,1,0,4,0,3,0,2⟩] else []

def index1475Part270 (k : ℕ) : List Row :=
  if k < 443228 then
    if k < 443224 then
      if k < 443222 then
        if k = 443220 then [⟨2,3,4,0,0,0,4,1⟩,⟨2,4,0,4,0,1,0,3⟩,⟨4,0,4,0,0,3,2,1⟩] else []
      else
        if k = 443222 then [⟨3,4,0,0,1,2,4,0⟩,⟨4,0,2,4,0,0,2,2⟩,⟨4,2,0,0,4,2,0,2⟩,⟨4,2,0,2,0,2,4,0⟩,⟨4,2,1,0,0,4,3,0⟩] else []
    else
      if k < 443226 then
        if k = 443224 then [⟨4,0,2,4,0,1,0,3⟩,⟨4,1,0,4,2,0,0,3⟩] else []
      else
        if k = 443226 then [⟨3,4,0,0,1,4,0,2⟩,⟨4,0,4,0,2,0,2,2⟩,⟨4,2,0,2,0,4,0,2⟩] else []
  else
    if k < 443232 then
      if k < 443230 then
        if k = 443228 then [⟨4,0,4,0,2,1,0,3⟩,⟨4,1,2,0,4,0,0,3⟩] else []
      else
        if k = 443230 then [⟨4,0,4,1,0,2,0,3⟩,⟨4,2,0,1,4,0,0,3⟩,⟨4,2,0,3,0,0,4,1⟩] else []
    else
      if k < 443234 then
        if k = 443232 then [⟨2,3,4,1,0,0,0,4⟩,⟨4,3,0,0,0,4,2,1⟩] else []
      else
        if k = 443234 then [⟨2,4,2,2,0,0,0,4⟩] else []

def index1475Part271 (k : ℕ) : List Row :=
  if k < 443244 then
    if k < 443240 then
      if k < 443238 then
        if k = 443236 then [⟨2,4,3,0,1,0,0,4⟩,⟨4,3,0,0,2,0,4,1⟩] else []
      else
        if k = 443238 then [⟨3,2,4,0,1,0,0,4⟩] else []
    else
      if k < 443242 then
        if k = 443240 then [⟨4,1,2,3,0,0,0,4⟩] else []
      else
        if k = 443242 then [⟨3,4,0,2,1,0,0,4⟩] else []
  else
    if k < 443248 then
      if k < 443246 then
        if k = 443244 then [⟨3,4,1,0,2,0,0,4⟩,⟨4,1,4,0,0,0,2,3⟩] else []
      else
        if k = 443246 then [⟨4,2,2,0,2,0,0,4⟩] else []
    else
      if k < 443250 then
        if k = 443248 then [⟨4,3,0,1,2,0,0,4⟩] else []
      else
        if k = 443250 then [⟨4,3,0,2,0,1,0,4⟩] else []

def index1475Part272 (k : ℕ) : List Row :=
  if k < 444189 then
    if k < 443256 then
      if k < 443254 then
        if k = 443252 then [⟨3,4,2,0,0,0,1,4⟩] else []
      else
        if k = 443254 then [⟨4,2,3,0,0,0,1,4⟩] else []
    else
      if k < 444183 then
        if k = 443256 then [⟨4,4,0,0,0,1,2,3⟩] else []
      else
        if k = 444183 then [⟨0,1,4,4,3,2,0,0⟩] else []
  else
    if k < 444193 then
      if k < 444191 then
        if k = 444189 then [⟨0,3,1,4,4,2,0,0⟩,⟨1,0,4,3,4,2,0,0⟩] else []
      else
        if k = 444191 then [⟨1,0,4,4,2,3,0,0⟩] else []
    else
      if k < 444195 then
        if k = 444193 then [⟨0,2,4,3,1,4,0,0⟩] else []
      else
        if k = 444195 then [⟨0,2,3,4,4,0,0,1⟩,⟨0,3,2,4,1,4,0,0⟩] else []

def index1475Part273 (k : ℕ) : List Row :=
  if k < 444205 then
    if k < 444201 then
      if k < 444199 then
        if k = 444197 then [⟨0,2,4,4,0,3,1,0⟩,⟨0,4,1,2,4,3,0,0⟩] else []
      else
        if k = 444199 then [⟨0,4,1,3,2,4,0,0⟩] else []
    else
      if k < 444203 then
        if k = 444201 then [⟨0,3,4,0,4,2,1,0⟩,⟨0,4,2,1,3,4,0,0⟩] else []
      else
        if k = 444203 then [⟨0,4,1,3,4,0,2,0⟩,⟨1,3,0,4,2,4,0,0⟩] else []
  else
    if k < 444209 then
      if k < 444207 then
        if k = 444205 then [⟨0,3,4,2,0,4,1,0⟩,⟨2,0,4,1,3,4,0,0⟩] else []
      else
        if k = 444207 then [⟨0,4,2,3,0,4,1,0⟩,⟨1,3,0,4,4,0,2,0⟩,⟨1,3,2,0,4,4,0,0⟩] else []
    else
      if k < 444211 then
        if k = 444209 then [⟨0,4,3,0,4,1,2,0⟩,⟨2,1,3,0,4,4,0,0⟩] else []
      else
        if k = 444211 then [⟨0,4,3,0,4,2,0,1⟩,⟨2,0,4,3,0,4,1,0⟩] else []

def index1475Part274 (k : ℕ) : List Row :=
  if k < 444221 then
    if k < 444217 then
      if k < 444215 then
        if k = 444213 then [⟨0,4,2,4,0,1,3,0⟩,⟨3,0,2,1,4,4,0,0⟩] else []
      else
        if k = 444215 then [⟨0,4,3,2,0,4,0,1⟩,⟨0,4,4,0,1,3,2,0⟩,⟨3,1,0,2,4,4,0,0⟩] else []
    else
      if k < 444219 then
        if k = 444217 then [⟨0,4,4,0,2,1,3,0⟩,⟨2,0,4,4,0,1,3,0⟩] else []
      else
        if k = 444219 then [⟨0,4,3,1,4,0,0,2⟩,⟨0,4,4,1,0,2,3,0⟩,⟨1,4,0,4,0,3,2,0⟩] else []
  else
    if k < 444225 then
      if k < 444223 then
        if k = 444221 then [⟨0,3,4,4,0,0,1,2⟩,⟨0,4,4,0,3,0,2,1⟩,⟨1,2,4,3,0,0,4,0⟩,⟨2,1,4,0,4,0,3,0⟩] else []
      else
        if k = 444223 then [⟨0,4,4,0,3,1,0,2⟩,⟨1,3,2,4,0,0,4,0⟩,⟨1,3,4,0,0,4,2,0⟩] else []
    else
      if k < 444227 then
        if k = 444225 then [⟨1,4,0,3,4,0,0,2⟩,⟨2,1,3,4,0,0,4,0⟩,⟨3,0,2,4,0,4,0,1⟩,⟨4,0,0,2,4,3,1,0⟩] else []
      else
        if k = 444227 then [⟨0,4,4,2,0,0,3,1⟩,⟨1,3,4,0,2,0,4,0⟩,⟨4,0,0,3,2,4,1,0⟩] else []

def index1475Part275 (k : ℕ) : List Row :=
  if k < 444237 then
    if k < 444233 then
      if k < 444231 then
        if k = 444229 then [⟨3,0,4,0,2,4,0,1⟩,⟨3,0,4,1,0,4,2,0⟩] else []
      else
        if k = 444231 then [⟨2,3,0,4,1,0,4,0⟩,⟨3,1,0,4,4,0,0,2⟩,⟨4,0,0,4,1,3,2,0⟩] else []
    else
      if k < 444235 then
        if k = 444233 then [⟨0,4,4,2,1,0,0,3⟩,⟨1,2,4,4,0,0,0,3⟩,⟨2,4,0,0,3,4,0,1⟩,⟨2,4,0,0,4,1,3,0⟩,⟨3,0,4,0,4,0,2,1⟩,⟨3,0,4,1,2,0,4,0⟩,⟨4,0,0,4,2,1,3,0⟩] else []
      else
        if k = 444235 then [⟨3,0,4,0,4,1,0,2⟩,⟨3,0,4,2,0,1,4,0⟩,⟨4,0,1,3,0,4,2,0⟩] else []
  else
    if k < 444241 then
      if k < 444239 then
        if k = 444237 then [⟨2,4,0,1,3,0,4,0⟩,⟨4,0,0,4,3,0,2,1⟩,⟨4,0,2,0,3,4,0,1⟩,⟨4,0,2,0,4,1,3,0⟩] else []
      else
        if k = 444239 then [⟨3,2,0,4,0,1,4,0⟩,⟨4,0,0,4,3,1,0,2⟩,⟨4,0,1,3,2,0,4,0⟩] else []
    else
      if k < 444243 then
        if k = 444241 then [⟨4,0,2,1,3,0,4,0⟩] else []
      else
        if k = 444243 then [⟨3,1,4,0,0,2,4,0⟩,⟨4,1,0,2,3,0,4,0⟩] else []

def index1475Part276 (k : ℕ) : List Row :=
  if k < 444255 then
    if k < 444249 then
      if k < 444247 then
        if k = 444245 then [⟨4,0,1,4,0,3,0,2⟩,⟨4,0,3,0,2,1,4,0⟩] else []
      else
        if k = 444247 then [⟨3,1,4,0,0,4,0,2⟩,⟨4,0,3,1,0,2,4,0⟩] else []
    else
      if k < 444251 then
        if k = 444249 then [⟨1,4,4,0,0,2,0,3⟩,⟨4,1,2,0,0,4,3,0⟩] else []
      else
        if k = 444251 then [⟨2,4,1,0,4,0,0,3⟩,⟨4,0,1,4,2,0,0,3⟩,⟨4,0,3,1,0,4,0,2⟩,⟨4,2,0,0,3,1,4,0⟩,⟨4,2,0,1,0,4,3,0⟩] else []
  else
    if k < 444259 then
      if k < 444257 then
        if k = 444255 then [⟨2,4,0,4,0,0,1,3⟩,⟨4,0,3,2,0,0,4,1⟩,⟨4,0,4,0,0,2,3,1⟩,⟨4,2,0,0,4,0,3,1⟩] else []
      else
        if k = 444257 then [⟨3,4,0,0,0,4,2,1⟩,⟨4,0,4,0,0,3,1,2⟩,⟨4,2,1,0,0,3,4,0⟩] else []
    else
      if k < 444261 then
        if k = 444259 then [⟨4,0,2,4,0,0,1,3⟩] else []
      else
        if k = 444261 then [⟨3,4,0,0,2,0,4,1⟩,⟨4,0,4,0,1,2,0,3⟩] else []

def index1475Part277 (k : ℕ) : List Row :=
  if k < 444275 then
    if k < 444271 then
      if k < 444269 then
        if k = 444263 then [⟨2,3,4,0,1,0,0,4⟩,⟨2,4,1,3,0,0,0,4⟩,⟨3,1,4,2,0,0,0,4⟩,⟨4,0,4,0,2,0,1,3⟩,⟨4,0,4,1,0,0,3,2⟩] else []
      else
        if k = 444269 then [⟨2,4,3,0,0,1,0,4⟩,⟨4,3,0,0,0,4,1,2⟩] else []
    else
      if k < 444273 then
        if k = 444271 then [⟨3,2,4,0,0,1,0,4⟩] else []
      else
        if k = 444273 then [⟨3,4,0,1,2,0,0,4⟩,⟨4,1,3,0,2,0,0,4⟩,⟨4,2,0,3,1,0,0,4⟩] else []
  else
    if k < 444285 then
      if k < 444281 then
        if k = 444275 then [⟨3,4,0,2,0,1,0,4⟩] else []
      else
        if k = 444281 then [⟨4,3,1,0,0,0,4,2⟩] else []
    else
      if k < 445214 then
        if k = 444285 then [⟨4,3,0,2,0,0,1,4⟩,⟨4,3,1,0,0,2,0,4⟩] else []
      else
        if k = 445214 then [⟨0,1,4,3,4,2,0,0⟩] else []

def index1475Part278 (k : ℕ) : List Row :=
  if k < 445228 then
    if k < 445222 then
      if k < 445218 then
        if k = 445216 then [⟨0,1,4,4,2,3,0,0⟩,⟨0,2,2,4,4,2,0,0⟩] else []
      else
        if k = 445218 then [⟨1,0,3,4,4,2,0,0⟩] else []
    else
      if k < 445224 then
        if k = 445222 then [⟨0,2,3,4,1,4,0,0⟩,⟨0,2,4,1,4,3,0,0⟩] else []
      else
        if k = 445224 then [⟨0,2,4,2,2,4,0,0⟩] else []
  else
    if k < 445232 then
      if k < 445230 then
        if k = 445228 then [⟨0,2,4,2,4,0,2,0⟩,⟨1,0,4,4,3,0,2,0⟩] else []
      else
        if k = 445230 then [⟨0,4,0,4,3,2,1,0⟩,⟨0,4,1,2,3,4,0,0⟩] else []
    else
      if k < 445234 then
        if k = 445232 then [⟨0,2,4,4,0,2,2,0⟩,⟨2,0,2,4,2,4,0,0⟩,⟨2,1,0,4,4,3,0,0⟩] else []
      else
        if k = 445234 then [⟨0,2,4,4,0,3,0,1⟩,⟨0,2,4,4,1,0,3,0⟩,⟨1,2,3,0,4,4,0,0⟩] else []

def index1475Part279 (k : ℕ) : List Row :=
  if k < 445244 then
    if k < 445240 then
      if k < 445238 then
        if k = 445236 then [⟨0,3,4,0,4,1,2,0⟩,⟨2,0,2,4,4,0,2,0⟩] else []
      else
        if k = 445238 then [⟨0,3,4,0,4,2,0,1⟩] else []
    else
      if k < 445242 then
        if k = 445240 then [⟨0,2,4,4,2,0,0,2⟩,⟨0,4,1,4,2,0,3,0⟩,⟨0,4,3,0,2,4,1,0⟩,⟨2,0,3,4,0,4,1,0⟩,⟨2,2,0,2,4,4,0,0⟩] else []
      else
        if k = 445242 then [⟨0,3,4,2,0,4,0,1⟩,⟨3,0,0,4,4,2,1,0⟩,⟨3,0,1,2,4,4,0,0⟩] else []
  else
    if k < 445248 then
      if k < 445246 then
        if k = 445244 then [⟨0,4,2,3,0,4,0,1⟩] else []
      else
        if k = 445246 then [⟨0,3,4,1,4,0,0,2⟩,⟨0,4,1,4,3,0,0,2⟩,⟨1,2,4,0,4,0,3,0⟩] else []
    else
      if k < 445250 then
        if k = 445248 then [⟨0,4,2,2,4,0,0,2⟩,⟨2,0,4,3,0,4,0,1⟩] else []
      else
        if k = 445250 then [⟨0,4,3,2,1,0,4,0⟩,⟨0,4,4,0,1,2,3,0⟩,⟨1,2,3,4,0,0,4,0⟩,⟨1,4,0,2,4,0,3,0⟩] else []

def index1475Part280 (k : ℕ) : List Row :=
  if k < 445260 then
    if k < 445256 then
      if k < 445254 then
        if k = 445252 then [⟨0,4,2,4,0,2,0,2⟩,⟨2,0,4,2,4,0,0,2⟩] else []
      else
        if k = 445254 then [⟨1,4,0,4,0,2,3,0⟩] else []
    else
      if k < 445258 then
        if k = 445256 then [⟨0,4,4,0,2,2,0,2⟩,⟨2,0,4,4,0,2,0,2⟩,⟨2,2,0,4,4,0,0,2⟩] else []
      else
        if k = 445258 then [⟨0,4,4,0,3,0,1,2⟩,⟨0,4,4,1,0,3,0,2⟩,⟨3,0,1,4,4,0,0,2⟩,⟨3,2,0,0,4,4,1,0⟩,⟨4,0,0,2,3,4,1,0⟩] else []
  else
    if k < 445264 then
      if k < 445262 then
        if k = 445260 then [⟨1,4,2,0,3,0,4,0⟩,⟨3,0,2,4,1,0,4,0⟩,⟨3,0,4,0,1,4,2,0⟩,⟨4,0,0,2,4,2,2,0⟩] else []
      else
        if k = 445262 then [⟨4,0,0,2,4,3,0,1⟩] else []
    else
      if k < 445266 then
        if k = 445264 then [⟨0,4,4,1,2,0,0,3⟩,⟨0,4,4,2,0,0,2,2⟩,⟨2,3,0,4,0,1,4,0⟩,⟨2,4,0,0,2,4,2,0⟩,⟨4,0,0,3,2,4,0,1⟩] else []
      else
        if k = 445266 then [⟨0,4,4,2,0,1,0,3⟩,⟨1,4,3,0,0,2,4,0⟩,⟨4,0,0,4,1,2,3,0⟩] else []

def index1475Part281 (k : ℕ) : List Row :=
  if k < 445276 then
    if k < 445272 then
      if k < 445270 then
        if k = 445268 then [⟨2,2,4,0,0,2,4,0⟩,⟨4,0,0,3,4,0,2,1⟩,⟨4,0,2,0,2,4,2,0⟩,⟨4,1,0,0,4,3,2,0⟩] else []
      else
        if k = 445270 then [⟨1,4,3,0,0,4,0,2⟩,⟨3,0,4,0,4,0,1,2⟩,⟨3,2,1,0,4,0,4,0⟩,⟨4,0,0,3,4,1,0,2⟩,⟨4,0,1,2,3,0,4,0⟩] else []
    else
      if k < 445274 then
        if k = 445272 then [⟨2,2,4,0,0,4,0,2⟩,⟨2,4,0,0,4,2,0,2⟩,⟨2,4,0,2,0,2,4,0⟩,⟨2,4,1,0,0,4,3,0⟩,⟨4,0,0,4,2,2,0,2⟩] else []
      else
        if k = 445274 then [⟨4,0,0,4,3,0,1,2⟩] else []
  else
    if k < 445280 then
      if k < 445278 then
        if k = 445276 then [⟨2,4,0,2,0,4,0,2⟩,⟨4,0,2,0,4,2,0,2⟩,⟨4,0,2,2,0,2,4,0⟩] else []
      else
        if k = 445278 then [⟨4,0,3,0,1,2,4,0⟩,⟨4,1,0,3,0,2,4,0⟩] else []
    else
      if k < 445282 then
        if k = 445280 then [⟨2,4,0,1,4,0,0,3⟩,⟨2,4,0,3,0,0,4,1⟩,⟨4,0,2,2,0,4,0,2⟩] else []
      else
        if k = 445282 then [⟨1,4,4,0,0,0,3,2⟩,⟨4,0,3,0,1,4,0,2⟩,⟨4,1,0,3,0,4,0,2⟩,⟨4,2,0,0,1,4,3,0⟩] else []

def index1475Part282 (k : ℕ) : List Row :=
  if k < 445292 then
    if k < 445288 then
      if k < 445286 then
        if k = 445284 then [⟨4,0,2,1,4,0,0,3⟩,⟨4,0,2,3,0,0,4,1⟩,⟨4,1,2,0,0,3,4,0⟩,⟨4,2,0,0,2,2,4,0⟩] else []
      else
        if k = 445286 then [⟨1,4,3,2,0,0,0,4⟩,⟨4,1,0,2,4,0,0,3⟩,⟨4,2,0,1,0,3,4,0⟩] else []
    else
      if k < 445290 then
        if k = 445288 then [⟨2,2,4,2,0,0,0,4⟩,⟨4,2,0,0,2,4,0,2⟩] else []
      else
        if k = 445290 then [⟨4,1,0,4,0,2,0,3⟩] else []
  else
    if k < 445296 then
      if k < 445294 then
        if k = 445292 then [⟨4,0,4,0,0,2,2,2⟩,⟨4,2,0,0,4,0,2,2⟩] else []
      else
        if k = 445294 then [⟨3,2,1,4,0,0,0,4⟩,⟨3,4,0,0,0,4,1,2⟩,⟨4,0,4,0,1,0,3,2⟩,⟨4,2,0,0,4,1,0,3⟩] else []
    else
      if k < 445298 then
        if k = 445296 then [⟨2,3,4,0,0,1,0,4⟩,⟨2,4,2,0,2,0,0,4⟩] else []
      else
        if k = 445298 then [⟨4,0,3,2,1,0,0,4⟩] else []

def index1475Part283 (k : ℕ) : List Row :=
  if k < 445308 then
    if k < 445304 then
      if k < 445302 then
        if k = 445300 then [⟨4,0,4,1,0,0,2,3⟩] else []
      else
        if k = 445302 then [⟨4,3,0,0,0,2,4,1⟩] else []
    else
      if k < 445306 then
        if k = 445304 then [⟨2,4,3,0,0,0,1,4⟩,⟨4,2,0,2,2,0,0,4⟩] else []
      else
        if k = 445306 then [⟨3,2,4,0,0,0,1,4⟩,⟨3,4,1,0,0,0,4,2⟩,⟨4,2,0,3,0,1,0,4⟩,⟨4,2,1,0,3,0,0,4⟩] else []
  else
    if k < 445312 then
      if k < 445310 then
        if k = 445308 then [⟨4,2,2,0,0,0,4,2⟩] else []
      else
        if k = 445310 then [⟨3,4,0,2,0,0,1,4⟩,⟨3,4,1,0,0,2,0,4⟩,⟨4,3,0,1,0,0,4,2⟩] else []
    else
      if k < 445314 then
        if k = 445312 then [⟨4,2,2,0,0,2,0,4⟩,⟨4,3,0,0,2,1,0,4⟩] else []
      else
        if k = 445314 then [⟨4,3,0,1,0,2,0,4⟩] else []

def index1475Part284 (k : ℕ) : List Row :=
  if k < 446259 then
    if k < 446255 then
      if k < 446253 then
        if k = 446243 then [⟨0,1,3,4,4,2,0,0⟩] else []
      else
        if k = 446253 then [⟨0,1,4,4,3,0,2,0⟩,⟨1,0,4,2,4,3,0,0⟩] else []
    else
      if k < 446257 then
        if k = 446255 then [⟨0,2,4,1,3,4,0,0⟩,⟨0,3,1,4,2,4,0,0⟩,⟨1,0,4,3,2,4,0,0⟩] else []
      else
        if k = 446257 then [⟨1,2,0,4,4,3,0,0⟩] else []
  else
    if k < 446263 then
      if k < 446261 then
        if k = 446259 then [⟨0,3,1,4,4,0,2,0⟩,⟨1,0,4,3,4,0,2,0⟩,⟨2,0,1,4,4,3,0,0⟩] else []
      else
        if k = 446261 then [⟨0,2,4,3,0,4,1,0⟩,⟨0,4,0,3,4,2,1,0⟩] else []
    else
      if k < 446265 then
        if k = 446263 then [⟨0,3,2,4,0,4,1,0⟩,⟨0,4,0,4,2,3,1,0⟩] else []
      else
        if k = 446265 then [⟨0,4,0,4,3,1,2,0⟩,⟨1,3,0,2,4,4,0,0⟩,⟨2,0,3,1,4,4,0,0⟩,⟨2,1,0,4,3,4,0,0⟩] else []

def index1475Part285 (k : ℕ) : List Row :=
  if k < 446279 then
    if k < 446273 then
      if k < 446271 then
        if k = 446267 then [⟨0,2,4,4,0,1,3,0⟩,⟨0,3,4,0,2,4,1,0⟩,⟨0,4,0,4,3,2,0,1⟩,⟨0,4,2,0,4,3,1,0⟩] else []
      else
        if k = 446271 then [⟨0,4,1,4,0,3,2,0⟩,⟨2,0,4,0,4,3,1,0⟩] else []
    else
      if k < 446277 then
        if k = 446273 then [⟨0,4,2,1,4,0,3,0⟩] else []
      else
        if k = 446277 then [⟨0,3,4,2,1,0,4,0⟩,⟨0,4,1,3,4,0,0,2⟩,⟨0,4,3,0,2,4,0,1⟩,⟨0,4,3,1,0,4,2,0⟩,⟨2,0,3,4,0,4,0,1⟩,⟨2,0,4,1,4,0,3,0⟩,⟨3,0,0,4,4,1,2,0⟩] else []
  else
    if k < 446283 then
      if k < 446281 then
        if k = 446279 then [⟨0,4,2,3,1,0,4,0⟩,⟨3,0,0,4,4,2,0,1⟩] else []
      else
        if k = 446281 then [⟨0,4,3,0,4,0,2,1⟩,⟨0,4,3,1,2,0,4,0⟩,⟨1,3,0,4,4,0,0,2⟩] else []
    else
      if k < 446285 then
        if k = 446283 then [⟨0,4,3,0,4,1,0,2⟩,⟨0,4,3,2,0,1,4,0⟩,⟨1,4,0,3,0,4,2,0⟩,⟨2,0,4,3,1,0,4,0⟩,⟨2,3,0,0,4,4,1,0⟩] else []
      else
        if k = 446285 then [⟨0,4,2,4,0,0,3,1⟩] else []

def index1475Part286 (k : ℕ) : List Row :=
  if k < 446295 then
    if k < 446291 then
      if k < 446289 then
        if k = 446287 then [⟨1,4,0,3,2,0,4,0⟩] else []
      else
        if k = 446289 then [⟨0,4,4,0,1,3,0,2⟩,⟨0,4,4,0,2,0,3,1⟩,⟨2,0,4,4,0,0,3,1⟩,⟨2,1,4,0,3,0,4,0⟩,⟨3,1,0,4,0,4,2,0⟩] else []
    else
      if k < 446293 then
        if k = 446291 then [⟨0,4,2,4,1,0,0,3⟩] else []
      else
        if k = 446293 then [⟨1,3,4,0,0,2,4,0⟩,⟨1,4,0,4,0,3,0,2⟩,⟨3,0,2,4,0,1,4,0⟩,⟨3,1,0,4,2,0,4,0⟩] else []
  else
    if k < 446299 then
      if k < 446297 then
        if k = 446295 then [⟨2,0,4,4,1,0,0,3⟩,⟨2,3,1,0,4,0,4,0⟩,⟨3,2,0,0,4,4,0,1⟩,⟨4,0,0,2,3,4,0,1⟩,⟨4,0,0,2,4,1,3,0⟩,⟨4,0,0,3,1,4,2,0⟩,⟨4,0,1,0,4,3,2,0⟩] else []
      else
        if k = 446297 then [⟨1,3,4,0,0,4,0,2⟩,⟨3,0,4,0,2,1,4,0⟩,⟨3,1,2,0,4,0,4,0⟩] else []
    else
      if k < 446301 then
        if k = 446299 then [⟨1,4,0,4,2,0,0,3⟩,⟨3,0,4,1,0,2,4,0⟩,⟨3,2,0,1,4,0,4,0⟩] else []
      else
        if k = 446301 then [⟨0,4,4,2,0,0,1,3⟩,⟨2,4,0,0,3,1,4,0⟩,⟨2,4,0,1,0,4,3,0⟩,⟨4,1,0,0,3,4,2,0⟩] else []

def index1475Part287 (k : ℕ) : List Row :=
  if k < 446311 then
    if k < 446307 then
      if k < 446305 then
        if k = 446303 then [⟨1,4,2,0,4,0,0,3⟩,⟨3,0,4,1,0,4,0,2⟩,⟨4,1,0,0,4,2,3,0⟩] else []
      else
        if k = 446305 then [⟨2,4,0,0,4,0,3,1⟩,⟨4,0,0,3,4,0,1,2⟩,⟨4,0,0,4,1,3,0,2⟩,⟨4,0,0,4,2,0,3,1⟩,⟨4,0,1,3,0,2,4,0⟩,⟨4,0,2,0,3,1,4,0⟩,⟨4,0,2,1,0,4,3,0⟩] else []
    else
      if k < 446309 then
        if k = 446307 then [⟨2,4,1,0,0,3,4,0⟩,⟨3,0,4,2,0,0,4,1⟩,⟨4,1,0,2,0,4,3,0⟩] else []
      else
        if k = 446309 then [⟨4,0,1,3,0,4,0,2⟩,⟨4,0,2,0,4,0,3,1⟩] else []
  else
    if k < 446315 then
      if k < 446313 then
        if k = 446311 then [⟨3,2,0,4,0,0,4,1⟩] else []
      else
        if k = 446313 then [⟨1,3,4,2,0,0,0,4⟩,⟨4,0,1,2,4,0,0,3⟩,⟨4,0,3,0,0,4,2,1⟩] else []
    else
      if k < 446317 then
        if k = 446315 then [⟨1,4,2,3,0,0,0,4⟩] else []
      else
        if k = 446317 then [⟨4,0,1,4,0,2,0,3⟩,⟨4,0,3,0,2,0,4,1⟩,⟨4,2,0,0,1,3,4,0⟩] else []

def index1475Part288 (k : ℕ) : List Row :=
  if k < 446327 then
    if k < 446323 then
      if k < 446321 then
        if k = 446319 then [⟨1,4,4,0,0,0,2,3⟩,⟨2,3,1,4,0,0,0,4⟩] else []
      else
        if k = 446321 then [⟨3,1,2,4,0,0,0,4⟩] else []
    else
      if k < 446325 then
        if k = 446323 then [⟨2,4,0,3,1,0,0,4⟩,⟨4,1,0,4,0,0,3,2⟩,⟨4,2,0,0,3,0,4,1⟩] else []
      else
        if k = 446325 then [⟨3,1,4,0,2,0,0,4⟩] else []
  else
    if k < 446331 then
      if k < 446329 then
        if k = 446327 then [⟨3,4,0,0,0,2,4,1⟩,⟨4,0,2,3,1,0,0,4⟩,⟨4,0,4,0,0,1,3,2⟩] else []
      else
        if k = 446329 then [⟨4,0,3,1,2,0,0,4⟩,⟨4,0,4,0,0,2,1,3⟩,⟨4,2,0,0,4,0,1,3⟩] else []
    else
      if k < 446333 then
        if k = 446331 then [⟨2,3,4,0,0,0,1,4⟩,⟨4,0,3,2,0,1,0,4⟩,⟨4,0,4,0,1,0,2,3⟩] else []
      else
        if k = 446333 then [⟨4,1,2,0,3,0,0,4⟩,⟨4,2,1,0,0,4,0,3⟩] else []

def index1475Part289 (k : ℕ) : List Row :=
  if k < 446345 then
    if k < 446339 then
      if k < 446337 then
        if k = 446335 then [⟨3,4,0,1,0,0,4,2⟩,⟨4,1,3,0,0,0,4,2⟩,⟨4,2,0,1,3,0,0,4⟩] else []
      else
        if k = 446337 then [⟨3,4,0,0,2,1,0,4⟩] else []
    else
      if k < 446341 then
        if k = 446339 then [⟨3,4,0,1,0,2,0,4⟩,⟨4,1,3,0,0,2,0,4⟩] else []
      else
        if k = 446341 then [⟨4,2,0,3,0,0,1,4⟩,⟨4,3,0,0,1,0,4,2⟩] else []
  else
    if k < 446355 then
      if k < 446347 then
        if k = 446345 then [⟨4,3,0,0,1,2,0,4⟩] else []
      else
        if k = 446347 then [⟨4,3,0,0,2,0,1,4⟩] else []
    else
      if k < 447278 then
        if k = 446355 then [⟨4,3,1,0,0,0,2,4⟩] else []
      else
        if k = 447278 then [⟨0,1,4,2,4,3,0,0⟩] else []

def index1475Part290 (k : ℕ) : List Row :=
  if k < 447288 then
    if k < 447284 then
      if k < 447282 then
        if k = 447280 then [⟨0,1,4,3,2,4,0,0⟩] else []
      else
        if k = 447282 then [⟨0,2,2,4,2,4,0,0⟩] else []
    else
      if k < 447286 then
        if k = 447284 then [⟨0,1,4,3,4,0,2,0⟩,⟨1,0,3,4,2,4,0,0⟩] else []
      else
        if k = 447286 then [⟨0,2,2,4,4,0,2,0⟩,⟨1,0,4,2,3,4,0,0⟩] else []
  else
    if k < 447292 then
      if k < 447290 then
        if k = 447288 then [⟨0,3,2,1,4,4,0,0⟩,⟨1,0,3,4,4,0,2,0⟩] else []
      else
        if k = 447290 then [⟨0,2,3,4,0,4,1,0⟩,⟨1,2,0,4,3,4,0,0⟩] else []
    else
      if k < 447294 then
        if k = 447292 then [⟨2,0,1,4,3,4,0,0⟩] else []
      else
        if k = 447294 then [⟨2,0,2,2,4,4,0,0⟩] else []

def index1475Part291 (k : ℕ) : List Row :=
  if k < 447304 then
    if k < 447300 then
      if k < 447298 then
        if k = 447296 then [⟨0,4,0,3,4,1,2,0⟩,⟨1,0,4,4,2,0,3,0⟩,⟨2,1,0,3,4,4,0,0⟩] else []
      else
        if k = 447298 then [⟨0,2,4,3,0,4,0,1⟩,⟨0,4,0,3,4,2,0,1⟩,⟨0,4,0,4,2,2,2,0⟩] else []
    else
      if k < 447302 then
        if k = 447300 then [⟨0,3,2,4,0,4,0,1⟩,⟨0,4,0,4,2,3,0,1⟩,⟨0,4,2,0,3,4,1,0⟩] else []
      else
        if k = 447302 then [⟨0,2,4,2,4,0,0,2⟩,⟨0,4,1,2,4,0,3,0⟩,⟨0,4,2,0,4,2,2,0⟩,⟨1,0,4,4,3,0,0,2⟩] else []
  else
    if k < 447308 then
      if k < 447306 then
        if k = 447304 then [⟨0,3,4,0,2,4,0,1⟩,⟨0,3,4,1,0,4,2,0⟩,⟨0,4,2,0,4,3,0,1⟩,⟨2,0,4,0,3,4,1,0⟩] else []
      else
        if k = 447306 then [⟨0,2,4,4,0,2,0,2⟩,⟨0,4,1,4,0,2,3,0⟩,⟨0,4,2,2,0,4,2,0⟩,⟨2,0,4,0,4,2,2,0⟩] else []
    else
      if k < 447310 then
        if k = 447308 then [⟨0,3,4,0,4,0,2,1⟩,⟨0,3,4,1,2,0,4,0⟩,⟨0,4,3,0,1,4,2,0⟩,⟨2,0,4,0,4,3,0,1⟩,⟨3,0,0,4,2,4,1,0⟩] else []
      else
        if k = 447310 then [⟨0,3,4,0,4,1,0,2⟩,⟨0,3,4,2,0,1,4,0⟩,⟨0,4,2,2,2,0,4,0⟩,⟨2,0,2,4,4,0,0,2⟩,⟨2,0,4,2,0,4,2,0⟩] else []

def index1475Part292 (k : ℕ) : List Row :=
  if k < 447320 then
    if k < 447316 then
      if k < 447314 then
        if k = 447312 then [⟨0,4,2,3,0,1,4,0⟩,⟨2,0,3,4,1,0,4,0⟩,⟨3,0,2,0,4,4,1,0⟩] else []
      else
        if k = 447314 then [⟨1,2,4,0,3,0,4,0⟩,⟨2,0,4,2,2,0,4,0⟩,⟨2,2,0,4,0,4,2,0⟩] else []
    else
      if k < 447318 then
        if k = 447316 then [⟨2,0,4,3,0,1,4,0⟩,⟨3,0,1,4,0,4,2,0⟩] else []
      else
        if k = 447318 then [⟨0,4,3,0,4,0,1,2⟩,⟨1,4,0,2,3,0,4,0⟩,⟨2,2,0,4,2,0,4,0⟩] else []
  else
    if k < 447324 then
      if k < 447322 then
        if k = 447320 then [⟨0,4,4,0,0,3,2,1⟩,⟨2,3,0,0,4,4,0,1⟩,⟨3,0,1,4,2,0,4,0⟩] else []
      else
        if k = 447322 then [⟨0,4,2,4,0,0,2,2⟩,⟨2,2,2,0,4,0,4,0⟩] else []
    else
      if k < 447326 then
        if k = 447324 then [⟨0,4,2,4,0,1,0,3⟩,⟨1,4,2,0,0,4,3,0⟩,⟨2,3,0,1,4,0,4,0⟩,⟨4,0,0,1,4,3,2,0⟩] else []
      else
        if k = 447326 then [⟨0,4,4,0,2,0,2,2⟩,⟨2,0,4,4,0,0,2,2⟩,⟨4,0,0,2,2,4,2,0⟩] else []

def index1475Part293 (k : ℕ) : List Row :=
  if k < 447336 then
    if k < 447332 then
      if k < 447330 then
        if k = 447328 then [⟨0,4,4,0,2,1,0,3⟩,⟨2,0,4,4,0,1,0,3⟩,⟨4,0,1,0,3,4,2,0⟩] else []
      else
        if k = 447330 then [⟨0,4,4,1,0,2,0,3⟩,⟨3,0,4,0,1,2,4,0⟩,⟨4,0,1,0,4,2,3,0⟩] else []
    else
      if k < 447334 then
        if k = 447332 then [⟨2,1,4,0,4,0,0,3⟩,⟨2,4,0,0,1,4,3,0⟩,⟨4,0,0,3,2,1,4,0⟩] else []
      else
        if k = 447334 then [⟨2,4,0,0,2,2,4,0⟩,⟨3,0,4,0,1,4,0,2⟩,⟨4,0,0,2,4,2,0,2⟩,⟨4,0,1,2,0,4,3,0⟩] else []
  else
    if k < 447340 then
      if k < 447338 then
        if k = 447336 then [⟨2,3,0,4,0,0,4,1⟩,⟨2,4,0,1,0,3,4,0⟩,⟨4,0,0,4,0,3,2,1⟩,⟨4,0,2,0,1,4,3,0⟩] else []
      else
        if k = 447338 then [⟨2,4,0,0,2,4,0,2⟩,⟨4,0,2,0,2,2,4,0⟩] else []
    else
      if k < 447342 then
        if k = 447340 then [⟨4,0,2,1,0,3,4,0⟩] else []
      else
        if k = 447342 then [⟨2,4,0,0,4,0,2,2⟩,⟨4,0,0,4,2,0,2,2⟩,⟨4,0,2,0,2,4,0,2⟩,⟨4,1,0,0,4,3,0,2⟩,⟨4,1,0,2,0,3,4,0⟩] else []

def index1475Part294 (k : ℕ) : List Row :=
  if k < 447354 then
    if k < 447348 then
      if k < 447346 then
        if k = 447344 then [⟨2,1,4,3,0,0,0,4⟩,⟨2,4,0,0,4,1,0,3⟩,⟨4,0,0,4,2,1,0,3⟩] else []
      else
        if k = 447346 then [⟨2,2,2,4,0,0,0,4⟩,⟨4,0,2,0,4,0,2,2⟩] else []
    else
      if k < 447350 then
        if k = 447348 then [⟨1,4,3,0,2,0,0,4⟩,⟨4,0,2,0,4,1,0,3⟩] else []
      else
        if k = 447350 then [⟨2,2,4,0,2,0,0,4⟩,⟨3,0,4,2,1,0,0,4⟩,⟨4,0,1,4,0,0,3,2⟩,⟨4,0,3,0,0,4,1,2⟩] else []
  else
    if k < 447358 then
      if k < 447356 then
        if k = 447354 then [⟨2,4,0,2,2,0,0,4⟩,⟨3,2,0,4,1,0,0,4⟩] else []
      else
        if k = 447356 then [⟨2,4,0,3,0,1,0,4⟩,⟨2,4,1,0,3,0,0,4⟩] else []
    else
      if k < 447360 then
        if k = 447358 then [⟨2,4,2,0,0,0,4,2⟩,⟨4,0,2,2,2,0,0,4⟩] else []
      else
        if k = 447360 then [⟨4,0,2,3,0,1,0,4⟩,⟨4,1,0,3,2,0,0,4⟩,⟨4,1,0,4,0,0,2,3⟩,⟨4,1,2,0,0,4,0,3⟩] else []

def index1475Part295 (k : ℕ) : List Row :=
  if k < 447372 then
    if k < 447366 then
      if k < 447364 then
        if k = 447362 then [⟨2,4,2,0,0,2,0,4⟩,⟨4,2,0,1,0,4,0,3⟩] else []
      else
        if k = 447364 then [⟨4,0,4,0,0,1,2,3⟩] else []
    else
      if k < 447370 then
        if k = 447366 then [⟨3,4,0,0,1,0,4,2⟩,⟨4,0,3,2,0,0,1,4⟩,⟨4,2,0,2,0,0,4,2⟩] else []
      else
        if k = 447370 then [⟨3,4,0,0,1,2,0,4⟩,⟨4,2,0,2,0,2,0,4⟩] else []
  else
    if k < 447380 then
      if k < 447374 then
        if k = 447372 then [⟨3,4,0,0,2,0,1,4⟩] else []
      else
        if k = 447374 then [⟨4,3,0,0,0,1,4,2⟩] else []
    else
      if k < 447382 then
        if k = 447380 then [⟨3,4,1,0,0,0,2,4⟩] else []
      else
        if k = 447382 then [⟨4,2,2,0,0,0,2,4⟩] else []

def index1475Part296 (k : ℕ) : List Row :=
  if k < 448315 then
    if k < 448311 then
      if k < 448309 then
        if k = 447384 then [⟨4,3,0,1,0,0,2,4⟩] else []
      else
        if k = 448309 then [⟨0,1,3,4,2,4,0,0⟩,⟨0,2,1,4,4,3,0,0⟩] else []
    else
      if k < 448313 then
        if k = 448311 then [⟨0,1,4,2,3,4,0,0⟩,⟨1,0,2,4,4,3,0,0⟩] else []
      else
        if k = 448313 then [⟨0,1,3,4,4,0,2,0⟩] else []
  else
    if k < 448321 then
      if k < 448317 then
        if k = 448315 then [⟨0,2,3,1,4,4,0,0⟩] else []
      else
        if k = 448317 then [⟨0,3,0,4,4,2,1,0⟩,⟨0,3,1,2,4,4,0,0⟩] else []
    else
      if k < 448323 then
        if k = 448321 then [⟨0,1,4,4,2,0,3,0⟩,⟨0,2,4,0,4,3,1,0⟩,⟨1,2,0,3,4,4,0,0⟩] else []
      else
        if k = 448323 then [⟨2,0,1,3,4,4,0,0⟩] else []

def index1475Part297 (k : ℕ) : List Row :=
  if k < 448335 then
    if k < 448331 then
      if k < 448327 then
        if k = 448325 then [⟨0,4,0,2,4,3,1,0⟩] else []
      else
        if k = 448327 then [⟨0,1,4,4,3,0,0,2⟩,⟨0,2,3,4,0,4,0,1⟩,⟨0,2,4,1,4,0,3,0⟩,⟨0,4,0,3,2,4,1,0⟩,⟨1,0,4,4,0,3,2,0⟩] else []
    else
      if k < 448333 then
        if k = 448331 then [⟨0,4,0,4,1,3,2,0⟩] else []
      else
        if k = 448333 then [⟨0,2,4,3,1,0,4,0⟩,⟨0,3,1,4,4,0,0,2⟩,⟨0,4,0,4,2,1,3,0⟩,⟨1,0,4,3,4,0,0,2⟩] else []
  else
    if k < 448339 then
      if k < 448337 then
        if k = 448335 then [⟨0,3,2,4,1,0,4,0⟩,⟨0,3,4,0,1,4,2,0⟩,⟨0,4,1,3,0,4,2,0⟩] else []
      else
        if k = 448337 then [⟨0,4,0,4,3,0,2,1⟩,⟨0,4,2,0,3,4,0,1⟩,⟨0,4,2,0,4,1,3,0⟩,⟨2,1,0,4,4,0,3,0⟩] else []
    else
      if k < 448341 then
        if k = 448339 then [⟨0,2,4,4,0,0,3,1⟩,⟨0,4,0,4,3,1,0,2⟩,⟨0,4,1,3,2,0,4,0⟩,⟨1,3,0,4,0,4,2,0⟩] else []
      else
        if k = 448341 then [⟨0,4,2,1,3,0,4,0⟩,⟨2,0,4,0,3,4,0,1⟩,⟨2,0,4,0,4,1,3,0⟩] else []

def index1475Part298 (k : ℕ) : List Row :=
  if k < 448351 then
    if k < 448347 then
      if k < 448345 then
        if k = 448343 then [⟨1,3,0,4,2,0,4,0⟩,⟨1,4,0,0,4,3,2,0⟩] else []
      else
        if k = 448345 then [⟨0,2,4,4,1,0,0,3⟩,⟨0,3,4,0,4,0,1,2⟩,⟨0,4,1,4,0,3,0,2⟩,⟨0,4,3,0,2,1,4,0⟩,⟨2,0,3,4,0,1,4,0⟩,⟨2,0,4,1,3,0,4,0⟩,⟨3,0,0,4,2,4,0,1⟩] else []
    else
      if k < 448349 then
        if k = 448347 then [⟨0,4,3,1,0,2,4,0⟩,⟨1,3,2,0,4,0,4,0⟩] else []
      else
        if k = 448349 then [⟨2,1,3,0,4,0,4,0⟩,⟨3,0,0,4,4,0,2,1⟩,⟨3,0,2,0,4,4,0,1⟩] else []
  else
    if k < 448355 then
      if k < 448353 then
        if k = 448351 then [⟨0,4,1,4,2,0,0,3⟩,⟨0,4,3,1,0,4,0,2⟩,⟨3,0,0,4,4,1,0,2⟩] else []
      else
        if k = 448353 then [⟨1,4,0,3,0,2,4,0⟩,⟨2,1,4,0,0,4,3,0⟩,⟨3,0,2,1,4,0,4,0⟩] else []
    else
      if k < 448357 then
        if k = 448355 then [⟨0,4,3,2,0,0,4,1⟩,⟨0,4,4,0,0,2,3,1⟩,⟨3,1,0,2,4,0,4,0⟩] else []
      else
        if k = 448357 then [⟨0,4,4,0,0,3,1,2⟩,⟨1,2,4,0,4,0,0,3⟩,⟨1,4,0,3,0,4,0,2⟩,⟨4,0,0,1,3,4,2,0⟩] else []

def index1475Part299 (k : ℕ) : List Row :=
  if k < 448367 then
    if k < 448363 then
      if k < 448361 then
        if k = 448359 then [⟨0,4,2,4,0,0,1,3⟩,⟨1,4,2,0,0,3,4,0⟩,⟨3,1,0,4,0,2,4,0⟩,⟨4,0,0,1,4,2,3,0⟩] else []
      else
        if k = 448361 then [⟨0,4,4,0,1,2,0,3⟩,⟨1,4,0,2,4,0,0,3⟩] else []
    else
      if k < 448365 then
        if k = 448363 then [⟨0,4,4,0,2,0,1,3⟩,⟨0,4,4,1,0,0,3,2⟩,⟨2,0,4,4,0,0,1,3⟩,⟨3,1,0,4,0,4,0,2⟩,⟨3,2,0,0,4,1,4,0⟩,⟨4,0,0,2,3,1,4,0⟩] else []
      else
        if k = 448365 then [⟨1,4,0,4,0,2,0,3⟩,⟨3,0,2,4,0,0,4,1⟩,⟨3,0,4,0,0,4,2,1⟩,⟨4,0,0,3,1,2,4,0⟩] else []
  else
    if k < 448371 then
      if k < 448369 then
        if k = 448367 then [⟨2,4,0,0,1,3,4,0⟩,⟨4,0,0,2,4,0,3,1⟩] else []
      else
        if k = 448369 then [⟨1,2,4,3,0,0,0,4⟩,⟨3,0,4,0,2,0,4,1⟩,⟨4,0,0,3,1,4,0,2⟩,⟨4,0,1,0,4,3,0,2⟩,⟨4,0,1,2,0,3,4,0⟩,⟨4,1,0,0,2,4,3,0⟩] else []
    else
      if k < 448373 then
        if k = 448371 then [⟨1,3,2,4,0,0,0,4⟩,⟨4,0,0,4,0,2,3,1⟩,⟨4,0,2,0,1,3,4,0⟩,⟨4,1,0,0,3,2,4,0⟩] else []
      else
        if k = 448373 then [⟨2,1,3,4,0,0,0,4⟩,⟨2,4,0,0,3,0,4,1⟩,⟨4,0,0,4,0,3,1,2⟩] else []

def index1475Part300 (k : ℕ) : List Row :=
  if k < 448383 then
    if k < 448379 then
      if k < 448377 then
        if k = 448375 then [⟨1,3,4,0,2,0,0,4⟩,⟨4,1,0,0,3,4,0,2⟩] else []
      else
        if k = 448377 then [⟨4,0,0,4,1,2,0,3⟩,⟨4,0,2,0,3,0,4,1⟩] else []
    else
      if k < 448381 then
        if k = 448379 then [⟨2,3,0,4,1,0,0,4⟩,⟨2,4,0,0,4,0,1,3⟩,⟨4,0,0,4,2,0,1,3⟩] else []
      else
        if k = 448381 then [⟨3,0,4,1,2,0,0,4⟩] else []
  else
    if k < 448387 then
      if k < 448385 then
        if k = 448383 then [⟨2,4,1,0,0,4,0,3⟩,⟨3,0,4,2,0,1,0,4⟩,⟨4,0,2,0,4,0,1,3⟩,⟨4,0,3,0,0,2,4,1⟩] else []
      else
        if k = 448385 then [⟨2,4,0,1,3,0,0,4⟩] else []
    else
      if k < 448389 then
        if k = 448387 then [⟨3,1,4,0,0,0,4,2⟩,⟨3,2,0,4,0,1,0,4⟩,⟨4,0,1,3,2,0,0,4⟩,⟨4,0,1,4,0,0,2,3⟩,⟨4,2,0,0,0,4,3,1⟩] else []
      else
        if k = 448389 then [⟨4,0,2,1,3,0,0,4⟩] else []

def index1475Part301 (k : ℕ) : List Row :=
  if k < 448405 then
    if k < 448395 then
      if k < 448393 then
        if k = 448391 then [⟨2,4,0,3,0,0,1,4⟩,⟨3,1,4,0,0,2,0,4⟩,⟨4,0,3,1,0,0,4,2⟩,⟨4,1,0,2,3,0,0,4⟩] else []
      else
        if k = 448393 then [⟨4,0,3,0,2,1,0,4⟩,⟨4,2,0,0,1,4,0,3⟩] else []
    else
      if k < 448399 then
        if k = 448395 then [⟨4,0,2,3,0,0,1,4⟩,⟨4,0,3,1,0,2,0,4⟩] else []
      else
        if k = 448399 then [⟨3,4,0,0,0,1,4,2⟩,⟨4,2,0,0,3,1,0,4⟩] else []
  else
    if k < 448413 then
      if k < 448409 then
        if k = 448405 then [⟨4,2,1,0,0,3,0,4⟩] else []
      else
        if k = 448409 then [⟨3,4,0,1,0,0,2,4⟩,⟨4,1,3,0,0,0,2,4⟩] else []
    else
      if k < 448415 then
        if k = 448413 then [⟨4,3,0,0,0,2,1,4⟩] else []
      else
        if k = 448415 then [⟨4,3,0,0,1,0,2,4⟩] else []

def index1475Part302 (k : ℕ) : List Row :=
  if k < 449346 then
    if k < 449342 then
      if k < 449338 then
        if k = 449336 then [⟨0,1,2,4,4,3,0,0⟩] else []
      else
        if k = 449338 then [⟨0,0,4,4,3,2,1,0⟩] else []
    else
      if k < 449344 then
        if k = 449342 then [⟨0,2,1,4,3,4,0,0⟩] else []
      else
        if k = 449344 then [⟨0,2,2,2,4,4,0,0⟩,⟨1,0,2,4,3,4,0,0⟩] else []
  else
    if k < 449354 then
      if k < 449352 then
        if k = 449346 then [⟨1,0,3,2,4,4,0,0⟩] else []
      else
        if k = 449352 then [⟨0,1,4,4,0,3,2,0⟩,⟨0,3,0,4,4,1,2,0⟩] else []
    else
      if k < 449356 then
        if k = 449354 then [⟨0,2,4,0,3,4,1,0⟩,⟨0,3,0,4,4,2,0,1⟩] else []
      else
        if k = 449356 then [⟨0,2,4,0,4,2,2,0⟩] else []

def index1475Part303 (k : ℕ) : List Row :=
  if k < 449366 then
    if k < 449362 then
      if k < 449360 then
        if k = 449358 then [⟨0,1,4,3,4,0,0,2⟩,⟨0,2,4,0,4,3,0,1⟩,⟨0,4,0,2,3,4,1,0⟩,⟨1,0,4,2,4,0,3,0⟩] else []
      else
        if k = 449360 then [⟨0,2,2,4,4,0,0,2⟩,⟨0,2,4,2,0,4,2,0⟩,⟨0,4,0,2,4,2,2,0⟩] else []
    else
      if k < 449364 then
        if k = 449362 then [⟨0,2,3,4,1,0,4,0⟩,⟨0,4,0,2,4,3,0,1⟩,⟨1,0,3,4,4,0,0,2⟩,⟨1,0,4,4,0,2,3,0⟩,⟨1,2,0,4,4,0,3,0⟩] else []
      else
        if k = 449364 then [⟨0,2,4,2,2,0,4,0⟩,⟨0,4,0,3,2,4,0,1⟩,⟨2,0,1,4,4,0,3,0⟩,⟨2,0,3,0,4,4,1,0⟩] else []
  else
    if k < 449370 then
      if k < 449368 then
        if k = 449366 then [⟨0,2,4,3,0,1,4,0⟩,⟨0,4,0,4,1,2,3,0⟩] else []
      else
        if k = 449368 then [⟨0,3,2,4,0,1,4,0⟩,⟨0,4,0,3,4,0,2,1⟩,⟨0,4,2,0,2,4,2,0⟩,⟨2,0,2,4,0,4,2,0⟩] else []
    else
      if k < 449372 then
        if k = 449370 then [⟨0,4,0,3,4,1,0,2⟩,⟨0,4,1,2,3,0,4,0⟩,⟨3,0,0,2,4,4,1,0⟩] else []
      else
        if k = 449372 then [⟨0,3,4,0,2,1,4,0⟩,⟨0,4,0,4,2,2,0,2⟩,⟨2,0,2,4,2,0,4,0⟩,⟨2,0,4,0,2,4,2,0⟩] else []

def index1475Part304 (k : ℕ) : List Row :=
  if k < 449382 then
    if k < 449378 then
      if k < 449376 then
        if k = 449374 then [⟨0,3,4,1,0,2,4,0⟩,⟨0,4,0,4,3,0,1,2⟩,⟨1,2,3,0,4,0,4,0⟩] else []
      else
        if k = 449376 then [⟨0,2,4,4,0,0,2,2⟩,⟨0,4,2,0,4,2,0,2⟩,⟨0,4,2,2,0,2,4,0⟩,⟨1,4,0,0,3,4,2,0⟩,⟨3,0,0,4,1,4,2,0⟩] else []
    else
      if k < 449380 then
        if k = 449378 then [⟨0,2,4,4,0,1,0,3⟩,⟨0,3,4,1,0,4,0,2⟩,⟨0,4,3,0,1,2,4,0⟩,⟨1,2,4,0,0,4,3,0⟩,⟨1,4,0,0,4,2,3,0⟩] else []
      else
        if k = 449380 then [⟨0,4,2,2,0,4,0,2⟩,⟨2,0,4,0,4,2,0,2⟩,⟨2,0,4,2,0,2,4,0⟩,⟨2,2,0,2,4,0,4,0⟩] else []
  else
    if k < 449386 then
      if k < 449384 then
        if k = 449382 then [⟨0,3,4,2,0,0,4,1⟩,⟨0,4,3,0,1,4,0,2⟩,⟨1,4,0,2,0,4,3,0⟩,⟨3,0,1,2,4,0,4,0⟩] else []
      else
        if k = 449384 then [⟨0,4,2,1,4,0,0,3⟩,⟨0,4,2,3,0,0,4,1⟩,⟨2,0,4,2,0,4,0,2⟩,⟨2,2,0,4,0,2,4,0⟩] else []
    else
      if k < 449388 then
        if k = 449386 then [⟨3,0,0,4,4,0,1,2⟩,⟨3,0,1,4,0,2,4,0⟩] else []
      else
        if k = 449388 then [⟨2,0,4,1,4,0,0,3⟩,⟨2,0,4,3,0,0,4,1⟩,⟨2,1,4,0,0,3,4,0⟩,⟨2,2,0,4,0,4,0,2⟩,⟨2,3,0,0,4,1,4,0⟩] else []

def index1475Part305 (k : ℕ) : List Row :=
  if k < 449398 then
    if k < 449394 then
      if k < 449392 then
        if k = 449390 then [⟨3,0,1,4,0,4,0,2⟩] else []
      else
        if k = 449392 then [⟨0,4,4,0,0,2,2,2⟩] else []
    else
      if k < 449396 then
        if k = 449394 then [⟨0,4,4,0,1,0,3,2⟩,⟨4,0,0,2,1,4,3,0⟩] else []
      else
        if k = 449396 then [⟨4,0,0,2,2,2,4,0⟩,⟨4,0,1,0,2,4,3,0⟩] else []
  else
    if k < 449402 then
      if k < 449400 then
        if k = 449398 then [⟨0,4,3,2,1,0,0,4⟩,⟨1,2,3,4,0,0,0,4⟩,⟨1,4,0,4,0,0,3,2⟩,⟨4,0,0,1,4,3,0,2⟩,⟨4,0,1,0,3,2,4,0⟩] else []
      else
        if k = 449400 then [⟨0,4,4,1,0,0,2,3⟩,⟨4,0,0,2,2,4,0,2⟩,⟨4,0,0,3,0,4,2,1⟩] else []
    else
      if k < 449404 then
        if k = 449402 then [⟨3,0,4,0,0,4,1,2⟩,⟨3,2,1,0,0,4,4,0⟩,⟨4,0,1,0,3,4,0,2⟩] else []
      else
        if k = 449404 then [⟨4,0,0,2,4,0,2,2⟩,⟨4,0,0,3,2,0,4,1⟩,⟨4,1,0,0,2,3,4,0⟩] else []

def index1475Part306 (k : ℕ) : List Row :=
  if k < 449414 then
    if k < 449410 then
      if k < 449408 then
        if k = 449406 then [⟨4,0,0,2,4,1,0,3⟩] else []
      else
        if k = 449408 then [⟨1,4,2,0,3,0,0,4⟩,⟨3,0,2,4,1,0,0,4⟩,⟨4,0,0,4,0,2,2,2⟩] else []
    else
      if k < 449412 then
        if k = 449410 then [⟨1,4,3,0,0,0,4,2⟩,⟨4,0,0,4,1,0,3,2⟩] else []
      else
        if k = 449412 then [⟨2,2,4,0,0,0,4,2⟩,⟨2,3,0,4,0,1,0,4⟩,⟨2,4,0,1,0,4,0,3⟩] else []
  else
    if k < 449418 then
      if k < 449416 then
        if k = 449414 then [⟨1,4,3,0,0,2,0,4⟩,⟨4,1,0,0,4,2,0,3⟩] else []
      else
        if k = 449416 then [⟨2,2,4,0,0,2,0,4⟩,⟨2,4,0,2,0,0,4,2⟩,⟨4,0,2,1,0,4,0,3⟩] else []
    else
      if k < 449420 then
        if k = 449418 then [⟨3,0,4,2,0,0,1,4⟩,⟨3,2,1,0,4,0,0,4⟩,⟨4,0,1,2,3,0,0,4⟩,⟨4,1,0,2,0,4,0,3⟩] else []
      else
        if k = 449420 then [⟨2,4,0,2,0,2,0,4⟩,⟨4,0,2,2,0,0,4,2⟩] else []

def index1475Part307 (k : ℕ) : List Row :=
  if k < 449432 then
    if k < 449426 then
      if k < 449424 then
        if k = 449422 then [⟨3,2,0,4,0,0,1,4⟩,⟨4,0,3,0,1,0,4,2⟩,⟨4,1,0,3,0,0,4,2⟩,⟨4,2,0,0,0,3,4,1⟩] else []
      else
        if k = 449424 then [⟨4,0,2,2,0,2,0,4⟩,⟨4,2,0,0,0,4,2,2⟩] else []
    else
      if k < 449428 then
        if k = 449426 then [⟨4,0,3,0,1,2,0,4⟩,⟨4,1,0,3,0,2,0,4⟩] else []
      else
        if k = 449428 then [⟨4,0,3,0,2,0,1,4⟩,⟨4,2,0,0,2,0,4,2⟩] else []
  else
    if k < 449438 then
      if k < 449434 then
        if k = 449432 then [⟨2,4,2,0,0,0,2,4⟩,⟨4,1,2,0,0,3,0,4⟩,⟨4,2,0,0,2,2,0,4⟩] else []
      else
        if k = 449434 then [⟨4,2,0,0,3,0,1,4⟩,⟨4,2,0,1,0,3,0,4⟩] else []
    else
      if k < 449440 then
        if k = 449438 then [⟨3,4,0,0,0,2,1,4⟩] else []
      else
        if k = 449440 then [⟨3,4,0,0,1,0,2,4⟩,⟨4,2,0,2,0,0,2,4⟩] else []

def index1475Part308 (k : ℕ) : List Row :=
  if k < 450375 then
    if k < 450371 then
      if k < 450369 then
        if k = 449448 then [⟨4,3,0,0,0,1,2,4⟩] else []
      else
        if k = 450369 then [⟨0,0,4,3,4,2,1,0⟩,⟨0,1,2,4,3,4,0,0⟩] else []
    else
      if k < 450373 then
        if k = 450371 then [⟨0,0,4,4,2,3,1,0⟩,⟨0,1,3,2,4,4,0,0⟩] else []
      else
        if k = 450373 then [⟨0,0,4,4,3,1,2,0⟩,⟨0,2,1,3,4,4,0,0⟩] else []
  else
    if k < 450387 then
      if k < 450383 then
        if k = 450375 then [⟨0,0,4,4,3,2,0,1⟩,⟨1,0,2,3,4,4,0,0⟩] else []
      else
        if k = 450383 then [⟨0,1,4,2,4,0,3,0⟩,⟨0,3,0,4,2,4,1,0⟩] else []
    else
      if k < 450391 then
        if k = 450387 then [⟨0,1,3,4,4,0,0,2⟩,⟨0,1,4,4,0,2,3,0⟩,⟨0,3,2,0,4,4,1,0⟩,⟨2,0,0,4,4,3,1,0⟩] else []
      else
        if k = 450391 then [⟨0,2,4,0,3,4,0,1⟩,⟨0,2,4,0,4,1,3,0⟩,⟨0,3,1,4,0,4,2,0⟩,⟨1,0,4,3,0,4,2,0⟩] else []

def index1475Part309 (k : ℕ) : List Row :=
  if k < 450409 then
    if k < 450405 then
      if k < 450401 then
        if k = 450395 then [⟨0,2,3,4,0,1,4,0⟩,⟨0,2,4,1,3,0,4,0⟩,⟨0,3,1,4,2,0,4,0⟩,⟨0,4,0,2,3,4,0,1⟩,⟨0,4,0,2,4,1,3,0⟩,⟨0,4,0,3,1,4,2,0⟩,⟨0,4,1,0,4,3,2,0⟩,⟨1,0,4,3,2,0,4,0⟩] else []
      else
        if k = 450401 then [⟨1,0,4,4,0,3,0,2⟩,⟨2,0,3,0,4,4,0,1⟩] else []
    else
      if k < 450407 then
        if k = 450405 then [⟨0,3,4,0,1,2,4,0⟩,⟨0,4,0,3,4,0,1,2⟩,⟨0,4,0,4,1,3,0,2⟩,⟨0,4,0,4,2,0,3,1⟩,⟨0,4,1,3,0,2,4,0⟩,⟨0,4,2,0,3,1,4,0⟩,⟨0,4,2,1,0,4,3,0⟩,⟨1,3,0,2,4,0,4,0⟩,⟨2,0,3,1,4,0,4,0⟩,⟨2,1,0,4,3,0,4,0⟩] else []
      else
        if k = 450407 then [⟨1,0,4,4,2,0,0,3⟩,⟨3,0,0,2,4,4,0,1⟩] else []
  else
    if k < 450417 then
      if k < 450413 then
        if k = 450409 then [⟨0,3,4,0,1,4,0,2⟩,⟨0,4,1,3,0,4,0,2⟩,⟨0,4,2,0,4,0,3,1⟩,⟨1,3,0,4,0,2,4,0⟩,⟨2,0,4,0,3,1,4,0⟩,⟨2,0,4,1,0,4,3,0⟩] else []
      else
        if k = 450413 then [⟨0,2,4,4,0,0,1,3⟩,⟨0,4,1,2,4,0,0,3⟩,⟨0,4,3,0,0,4,2,1⟩,⟨1,2,4,0,0,3,4,0⟩,⟨1,3,0,4,0,4,0,2⟩,⟨2,0,4,0,4,0,3,1⟩,⟨3,0,0,4,2,1,4,0⟩,⟨3,1,0,0,4,4,2,0⟩] else []
    else
      if k < 450425 then
        if k = 450417 then [⟨0,4,1,4,0,2,0,3⟩,⟨0,4,3,0,2,0,4,1⟩,⟨1,4,0,0,4,3,0,2⟩,⟨1,4,0,2,0,3,4,0⟩,⟨2,0,3,4,0,0,4,1⟩,⟨3,0,2,0,4,1,4,0⟩] else []
      else
        if k = 450425 then [⟨0,3,4,2,1,0,0,4⟩,⟨4,0,0,1,2,4,3,0⟩] else []

def index1475Part310 (k : ℕ) : List Row :=
  if k < 450437 then
    if k < 450431 then
      if k < 450429 then
        if k = 450427 then [⟨0,4,2,3,1,0,0,4⟩,⟨0,4,4,0,0,1,3,2⟩,⟨2,3,1,0,0,4,4,0⟩,⟨4,0,0,1,3,2,4,0⟩] else []
      else
        if k = 450429 then [⟨0,4,3,1,2,0,0,4⟩,⟨0,4,4,0,0,2,1,3⟩,⟨3,1,2,0,0,4,4,0⟩,⟨4,0,0,2,1,3,4,0⟩] else []
    else
      if k < 450435 then
        if k = 450431 then [⟨0,4,3,2,0,1,0,4⟩,⟨0,4,4,0,1,0,2,3⟩,⟨2,0,4,3,1,0,0,4⟩,⟨3,2,0,1,0,4,4,0⟩,⟨4,0,0,1,3,4,0,2⟩,⟨4,0,1,0,2,3,4,0⟩] else []
      else
        if k = 450435 then [⟨1,4,0,3,2,0,0,4⟩,⟨1,4,0,4,0,0,2,3⟩,⟨1,4,2,0,0,4,0,3⟩,⟨3,0,4,0,0,2,4,1⟩,⟨3,2,0,0,4,0,4,1⟩,⟨4,0,0,2,3,0,4,1⟩] else []
  else
    if k < 450443 then
      if k < 450441 then
        if k = 450437 then [⟨1,3,4,0,0,0,4,2⟩,⟨2,1,4,0,3,0,0,4⟩,⟨2,4,0,0,0,4,3,1⟩,⟨4,0,0,3,0,4,1,2⟩] else []
      else
        if k = 450441 then [⟨1,3,4,0,0,2,0,4⟩,⟨3,0,2,4,0,1,0,4⟩,⟨3,1,0,4,2,0,0,4⟩,⟨4,0,0,2,4,0,1,3⟩,⟨4,0,1,0,4,2,0,3⟩,⟨4,0,2,0,0,4,3,1⟩] else []
    else
      if k < 450445 then
        if k = 450443 then [⟨2,3,1,0,4,0,0,4⟩,⟨2,4,0,0,1,4,0,3⟩,⟨3,0,4,1,0,0,4,2⟩,⟨4,0,0,4,0,1,3,2⟩] else []
      else
        if k = 450445 then [⟨3,0,4,0,2,1,0,4⟩,⟨3,1,2,0,4,0,0,4⟩,⟨4,0,0,4,0,2,1,3⟩,⟨4,0,1,2,0,4,0,3⟩] else []

def index1475Part311 (k : ℕ) : List Row :=
  if k < 450461 then
    if k < 450453 then
      if k < 450449 then
        if k = 450447 then [⟨2,3,0,4,0,0,1,4⟩,⟨3,0,4,1,0,2,0,4⟩,⟨3,2,0,1,4,0,0,4⟩,⟨4,0,0,4,1,0,2,3⟩,⟨4,0,2,0,1,4,0,3⟩,⟨4,1,0,0,4,0,3,2⟩] else []
      else
        if k = 450449 then [⟨2,4,0,0,3,1,0,4⟩,⟨4,0,1,3,0,0,4,2⟩] else []
    else
      if k < 450455 then
        if k = 450453 then [⟨4,0,1,3,0,2,0,4⟩,⟨4,0,2,0,3,1,0,4⟩] else []
      else
        if k = 450455 then [⟨2,4,1,0,0,3,0,4⟩,⟨4,0,3,0,0,1,4,2⟩] else []
  else
    if k < 450473 then
      if k < 450465 then
        if k = 450461 then [⟨3,1,4,0,0,0,2,4⟩,⟨4,2,0,0,0,4,1,3⟩] else []
      else
        if k = 450465 then [⟨4,0,3,1,0,0,2,4⟩,⟨4,2,0,0,1,3,0,4⟩] else []
    else
      if k < 451398 then
        if k = 450473 then [⟨3,4,0,0,0,1,2,4⟩,⟨4,2,1,0,0,0,4,3⟩] else []
      else
        if k = 451398 then [⟨0,0,3,4,4,2,1,0⟩] else []

def index1475Part312 (k : ℕ) : List Row :=
  if k < 451414 then
    if k < 451406 then
      if k < 451404 then
        if k = 451400 then [⟨0,1,2,3,4,4,0,0⟩] else []
      else
        if k = 451404 then [⟨0,0,4,3,4,1,2,0⟩] else []
    else
      if k < 451408 then
        if k = 451406 then [⟨0,0,4,3,4,2,0,1⟩,⟨0,0,4,4,2,2,2,0⟩] else []
      else
        if k = 451408 then [⟨0,0,4,4,2,3,0,1⟩] else []
  else
    if k < 451418 then
      if k < 451416 then
        if k = 451414 then [⟨0,2,1,4,4,0,3,0⟩,⟨0,2,3,0,4,4,1,0⟩] else []
      else
        if k = 451416 then [⟨0,1,4,3,0,4,2,0⟩,⟨1,0,2,4,4,0,3,0⟩] else []
    else
      if k < 451420 then
        if k = 451418 then [⟨0,2,2,4,0,4,2,0⟩] else []
      else
        if k = 451420 then [⟨0,1,4,3,2,0,4,0⟩,⟨0,3,0,4,2,4,0,1⟩,⟨1,0,3,4,0,4,2,0⟩,⟨2,0,0,4,3,4,1,0⟩] else []

def index1475Part313 (k : ℕ) : List Row :=
  if k < 451430 then
    if k < 451426 then
      if k < 451424 then
        if k = 451422 then [⟨0,2,2,4,2,0,4,0⟩,⟨0,2,4,0,2,4,2,0⟩,⟨2,0,0,4,4,2,2,0⟩] else []
      else
        if k = 451424 then [⟨0,3,0,4,4,0,2,1⟩,⟨0,3,2,0,4,4,0,1⟩,⟨0,4,0,1,4,3,2,0⟩,⟨1,0,3,4,2,0,4,0⟩,⟨2,0,0,4,4,3,0,1⟩] else []
    else
      if k < 451428 then
        if k = 451426 then [⟨0,1,4,4,0,3,0,2⟩,⟨0,3,0,4,4,1,0,2⟩,⟨0,4,0,2,2,4,2,0⟩,⟨1,0,4,2,3,0,4,0⟩] else []
      else
        if k = 451428 then [⟨0,3,2,1,4,0,4,0⟩,⟨0,4,1,0,3,4,2,0⟩] else []
  else
    if k < 451434 then
      if k < 451432 then
        if k = 451430 then [⟨0,2,4,0,4,2,0,2⟩,⟨0,2,4,2,0,2,4,0⟩,⟨0,4,1,0,4,2,3,0⟩,⟨1,2,0,4,3,0,4,0⟩] else []
      else
        if k = 451432 then [⟨0,1,4,4,2,0,0,3⟩,⟨0,4,0,3,2,1,4,0⟩,⟨2,0,1,4,3,0,4,0⟩] else []
    else
      if k < 451436 then
        if k = 451434 then [⟨0,2,4,2,0,4,0,2⟩,⟨0,4,0,2,4,2,0,2⟩,⟨0,4,1,2,0,4,3,0⟩,⟨2,0,2,2,4,0,4,0⟩] else []
      else
        if k = 451436 then [⟨0,4,0,4,0,3,2,1⟩,⟨0,4,2,0,1,4,3,0⟩,⟨2,1,0,3,4,0,4,0⟩] else []

def index1475Part314 (k : ℕ) : List Row :=
  if k < 451446 then
    if k < 451442 then
      if k < 451440 then
        if k = 451438 then [⟨0,2,4,1,4,0,0,3⟩,⟨0,2,4,3,0,0,4,1⟩,⟨0,4,2,0,2,2,4,0⟩,⟨2,0,2,4,0,2,4,0⟩,⟨2,2,0,0,4,4,2,0⟩] else []
      else
        if k = 451440 then [⟨0,3,2,4,0,0,4,1⟩,⟨0,3,4,0,0,4,2,1⟩,⟨0,4,2,1,0,3,4,0⟩,⟨2,0,4,0,1,4,3,0⟩,⟨3,0,1,0,4,4,2,0⟩] else []
    else
      if k < 451444 then
        if k = 451442 then [⟨0,4,0,4,2,0,2,2⟩,⟨0,4,2,0,2,4,0,2⟩,⟨2,0,2,4,0,4,0,2⟩,⟨2,0,4,0,2,2,4,0⟩] else []
      else
        if k = 451444 then [⟨0,3,4,0,2,0,4,1⟩,⟨0,4,0,4,2,1,0,3⟩,⟨1,4,0,0,2,4,3,0⟩,⟨2,0,4,1,0,3,4,0⟩] else []
  else
    if k < 451450 then
      if k < 451448 then
        if k = 451446 then [⟨0,4,2,0,4,0,2,2⟩,⟨1,4,0,0,3,2,4,0⟩,⟨2,0,4,0,2,4,0,2⟩,⟨3,0,0,4,1,2,4,0⟩] else []
      else
        if k = 451448 then [⟨0,4,2,0,4,1,0,3⟩,⟨2,1,0,4,4,0,0,3⟩] else []
    else
      if k < 451452 then
        if k = 451450 then [⟨0,4,1,4,0,0,3,2⟩,⟨0,4,3,0,0,4,1,2⟩,⟨1,4,0,0,3,4,0,2⟩,⟨2,0,4,0,4,0,2,2⟩,⟨3,0,0,4,1,4,0,2⟩] else []
      else
        if k = 451452 then [⟨2,0,4,0,4,1,0,3⟩] else []

def index1475Part315 (k : ℕ) : List Row :=
  if k < 451462 then
    if k < 451458 then
      if k < 451456 then
        if k = 451454 then [⟨2,2,2,0,0,4,4,0⟩] else []
      else
        if k = 451456 then [⟨0,3,4,1,2,0,0,4⟩,⟨2,3,0,1,0,4,4,0⟩] else []
    else
      if k < 451460 then
        if k = 451458 then [⟨0,3,4,2,0,1,0,4⟩,⟨0,4,2,2,2,0,0,4⟩] else []
      else
        if k = 451460 then [⟨0,4,2,3,0,1,0,4⟩,⟨2,0,3,4,1,0,0,4⟩,⟨2,3,0,0,4,0,4,1⟩,⟨4,0,0,0,4,3,2,1⟩,⟨4,0,0,1,2,3,4,0⟩] else []
  else
    if k < 451466 then
      if k < 451464 then
        if k = 451462 then [⟨1,2,4,0,3,0,0,4⟩,⟨2,0,4,2,2,0,0,4⟩,⟨3,2,0,0,1,4,4,0⟩] else []
      else
        if k = 451464 then [⟨0,4,4,0,0,1,2,3⟩,⟨2,0,4,3,0,1,0,4⟩,⟨2,1,4,0,0,4,0,3⟩] else []
    else
      if k < 451468 then
        if k = 451466 then [⟨0,4,3,2,0,0,1,4⟩,⟨1,4,0,2,3,0,0,4⟩,⟨2,2,0,4,2,0,0,4⟩] else []
      else
        if k = 451468 then [⟨3,0,1,4,2,0,0,4⟩] else []

def index1475Part316 (k : ℕ) : List Row :=
  if k < 451478 then
    if k < 451474 then
      if k < 451472 then
        if k = 451470 then [⟨2,2,2,0,4,0,0,4⟩,⟨4,0,0,1,4,2,0,3⟩,⟨4,0,0,3,0,2,4,1⟩] else []
      else
        if k = 451472 then [⟨2,3,0,1,4,0,0,4⟩,⟨2,4,0,0,0,3,4,1⟩] else []
    else
      if k < 451476 then
        if k = 451474 then [⟨2,4,0,0,0,4,2,2⟩,⟨3,0,4,0,1,0,4,2⟩,⟨4,0,1,0,4,0,3,2⟩] else []
      else
        if k = 451476 then [⟨3,0,2,4,0,0,1,4⟩,⟨4,0,2,0,0,3,4,1⟩] else []
  else
    if k < 451482 then
      if k < 451480 then
        if k = 451478 then [⟨2,4,0,0,2,0,4,2⟩,⟨3,0,4,0,1,2,0,4⟩,⟨4,0,2,0,0,4,2,2⟩] else []
      else
        if k = 451480 then [⟨3,0,4,0,2,0,1,4⟩,⟨4,0,0,3,2,1,0,4⟩,⟨4,0,0,4,0,1,2,3⟩,⟨4,1,0,0,2,4,0,3⟩] else []
    else
      if k < 451484 then
        if k = 451482 then [⟨2,4,0,0,2,2,0,4⟩,⟨4,0,2,0,2,0,4,2⟩] else []
      else
        if k = 451484 then [⟨1,4,3,0,0,0,2,4⟩,⟨2,4,0,0,3,0,1,4⟩,⟨2,4,0,1,0,3,0,4⟩,⟨4,1,0,0,4,0,2,3⟩] else []

def index1475Part317 (k : ℕ) : List Row :=
  if k < 451496 then
    if k < 451490 then
      if k < 451488 then
        if k = 451486 then [⟨2,2,4,0,0,0,2,4⟩,⟨4,0,2,0,2,2,0,4⟩] else []
      else
        if k = 451488 then [⟨4,0,2,0,3,0,1,4⟩,⟨4,0,2,1,0,3,0,4⟩] else []
    else
      if k < 451494 then
        if k = 451490 then [⟨2,4,0,2,0,0,2,4⟩,⟨4,1,0,2,0,3,0,4⟩] else []
      else
        if k = 451494 then [⟨4,0,2,2,0,0,2,4⟩,⟨4,0,3,0,0,2,1,4⟩,⟨4,2,0,0,0,2,4,2⟩] else []
  else
    if k < 451502 then
      if k < 451500 then
        if k = 451496 then [⟨4,0,3,0,1,0,2,4⟩,⟨4,1,0,3,0,0,2,4⟩] else []
      else
        if k = 451500 then [⟨4,1,2,0,0,0,4,3⟩] else []
    else
      if k < 451510 then
        if k = 451502 then [⟨4,2,0,0,2,0,2,4⟩,⟨4,2,0,1,0,0,4,3⟩] else []
      else
        if k = 451510 then [⟨4,2,1,0,0,0,3,4⟩] else []

def index1475Part318 (k : ℕ) : List Row :=
  if k < 452441 then
    if k < 452437 then
      if k < 452435 then
        if k = 452433 then [⟨0,0,3,4,4,1,2,0⟩,⟨0,0,4,2,4,3,1,0⟩] else []
      else
        if k = 452435 then [⟨0,0,3,4,4,2,0,1⟩,⟨0,0,4,3,2,4,1,0⟩] else []
    else
      if k < 452439 then
        if k = 452437 then [⟨0,2,0,4,4,3,1,0⟩] else []
      else
        if k = 452439 then [⟨0,0,4,4,1,3,2,0⟩] else []
  else
    if k < 452447 then
      if k < 452445 then
        if k = 452441 then [⟨0,0,4,4,2,1,3,0⟩,⟨0,1,2,4,4,0,3,0⟩] else []
      else
        if k = 452445 then [⟨0,0,4,4,3,0,2,1⟩,⟨0,1,3,4,0,4,2,0⟩,⟨0,3,0,2,4,4,1,0⟩] else []
    else
      if k < 452449 then
        if k = 452447 then [⟨0,0,4,4,3,1,0,2⟩] else []
      else
        if k = 452449 then [⟨0,1,3,4,2,0,4,0⟩] else []

def index1475Part319 (k : ℕ) : List Row :=
  if k < 452461 then
    if k < 452457 then
      if k < 452455 then
        if k = 452451 then [⟨0,1,4,2,3,0,4,0⟩,⟨0,2,3,0,4,4,0,1⟩,⟨0,3,0,4,1,4,2,0⟩,⟨1,0,4,0,4,3,2,0⟩,⟨2,0,0,3,4,4,1,0⟩] else []
      else
        if k = 452455 then [⟨0,2,3,1,4,0,4,0⟩] else []
    else
      if k < 452459 then
        if k = 452457 then [⟨0,3,1,2,4,0,4,0⟩,⟨0,4,0,1,3,4,2,0⟩,⟨2,0,0,4,3,4,0,1⟩,⟨2,0,0,4,4,1,3,0⟩] else []
      else
        if k = 452459 then [⟨0,2,4,0,3,1,4,0⟩,⟨0,2,4,1,0,4,3,0⟩,⟨0,4,0,1,4,2,3,0⟩] else []
  else
    if k < 452465 then
      if k < 452463 then
        if k = 452461 then [⟨0,3,0,4,4,0,1,2⟩,⟨0,3,1,4,0,2,4,0⟩,⟨1,0,4,3,0,2,4,0⟩,⟨1,2,0,3,4,0,4,0⟩] else []
      else
        if k = 452463 then [⟨0,2,4,0,4,0,3,1⟩,⟨0,4,0,2,3,1,4,0⟩,⟨1,3,0,0,4,4,2,0⟩,⟨2,0,1,3,4,0,4,0⟩] else []
    else
      if k < 452467 then
        if k = 452465 then [⟨0,3,1,4,0,4,0,2⟩,⟨0,4,0,3,1,2,4,0⟩,⟨1,0,4,3,0,4,0,2⟩] else []
      else
        if k = 452467 then [⟨0,2,3,4,0,0,4,1⟩,⟨0,4,0,2,4,0,3,1⟩] else []

def index1475Part320 (k : ℕ) : List Row :=
  if k < 452477 then
    if k < 452473 then
      if k < 452471 then
        if k = 452469 then [⟨0,4,0,3,1,4,0,2⟩,⟨0,4,1,0,4,3,0,2⟩,⟨0,4,1,2,0,3,4,0⟩,⟨1,0,4,2,4,0,0,3⟩,⟨2,0,3,0,4,1,4,0⟩,⟨2,1,0,4,0,4,3,0⟩,⟨3,0,0,1,4,4,2,0⟩] else []
      else
        if k = 452471 then [⟨0,4,0,4,0,2,3,1⟩,⟨0,4,2,0,1,3,4,0⟩] else []
    else
      if k < 452475 then
        if k = 452473 then [⟨0,4,0,4,0,3,1,2⟩,⟨1,0,4,4,0,2,0,3⟩,⟨1,2,0,4,4,0,0,3⟩] else []
      else
        if k = 452475 then [⟨2,0,1,4,4,0,0,3⟩,⟨2,0,4,0,1,3,4,0⟩,⟨3,0,0,2,4,1,4,0⟩] else []
  else
    if k < 452481 then
      if k < 452479 then
        if k = 452477 then [⟨0,3,4,0,0,4,1,2⟩,⟨0,4,0,4,1,2,0,3⟩,⟨0,4,2,0,3,0,4,1⟩] else []
      else
        if k = 452479 then [⟨0,4,0,4,2,0,1,3⟩,⟨1,3,2,0,0,4,4,0⟩,⟨1,4,0,0,2,3,4,0⟩] else []
    else
      if k < 452483 then
        if k = 452481 then [⟨0,2,4,3,1,0,0,4⟩,⟨2,0,4,0,3,0,4,1⟩,⟨2,1,3,0,0,4,4,0⟩,⟨3,0,0,4,0,4,2,1⟩] else []
      else
        if k = 452483 then [⟨0,3,2,4,1,0,0,4⟩,⟨0,4,2,0,4,0,1,3⟩,⟨0,4,3,0,0,2,4,1⟩,⟨3,1,0,0,4,2,4,0⟩] else []

def index1475Part321 (k : ℕ) : List Row :=
  if k < 452493 then
    if k < 452489 then
      if k < 452487 then
        if k = 452485 then [⟨3,0,0,4,2,0,4,1⟩,⟨3,0,2,1,0,4,4,0⟩] else []
      else
        if k = 452487 then [⟨0,4,1,3,2,0,0,4⟩,⟨0,4,1,4,0,0,2,3⟩,⟨2,0,4,0,4,0,1,3⟩,⟨2,3,0,0,1,4,4,0⟩,⟨3,1,0,0,4,4,0,2⟩,⟨3,1,0,2,0,4,4,0⟩] else []
    else
      if k < 452491 then
        if k = 452489 then [⟨0,4,2,1,3,0,0,4⟩,⟨1,2,4,0,0,4,0,3⟩,⟨1,4,0,0,4,2,0,3⟩,⟨3,0,2,0,4,0,4,1⟩] else []
      else
        if k = 452491 then [⟨0,4,3,1,0,0,4,2⟩,⟨1,3,0,4,2,0,0,4⟩] else []
  else
    if k < 452497 then
      if k < 452495 then
        if k = 452493 then [⟨0,3,4,2,0,0,1,4⟩,⟨0,4,3,0,2,1,0,4⟩,⟨1,4,0,2,0,4,0,3⟩,⟨2,0,3,4,0,1,0,4⟩,⟨2,0,4,1,3,0,0,4⟩,⟨4,0,0,0,3,4,2,1⟩] else []
      else
        if k = 452495 then [⟨0,4,2,3,0,0,1,4⟩,⟨0,4,3,1,0,2,0,4⟩,⟨1,3,2,0,4,0,0,4⟩,⟨4,0,0,0,4,2,3,1⟩] else []
    else
      if k < 452499 then
        if k = 452497 then [⟨1,4,0,3,0,0,4,2⟩,⟨2,1,3,0,4,0,0,4⟩,⟨4,0,0,0,4,3,1,2⟩] else []
      else
        if k = 452499 then [⟨2,0,4,3,0,0,1,4⟩,⟨4,0,0,2,0,4,3,1⟩] else []

def index1475Part322 (k : ℕ) : List Row :=
  if k < 452509 then
    if k < 452505 then
      if k < 452503 then
        if k = 452501 then [⟨1,4,0,3,0,2,0,4⟩,⟨3,0,2,1,4,0,0,4⟩] else []
      else
        if k = 452503 then [⟨3,1,0,2,4,0,0,4⟩,⟨3,1,0,4,0,0,4,2⟩,⟨4,0,0,1,4,0,3,2⟩] else []
    else
      if k < 452507 then
        if k = 452505 then [⟨4,0,0,2,1,4,0,3⟩] else []
      else
        if k = 452507 then [⟨1,4,2,0,0,3,0,4⟩,⟨3,0,4,0,0,1,4,2⟩,⟨3,1,0,4,0,2,0,4⟩,⟨4,0,1,0,2,4,0,3⟩] else []
  else
    if k < 452513 then
      if k < 452511 then
        if k = 452509 then [⟨4,0,0,3,1,0,4,2⟩] else []
      else
        if k = 452511 then [⟨1,3,4,0,0,0,2,4⟩,⟨2,4,0,0,0,4,1,3⟩,⟨3,2,0,0,4,1,0,4⟩,⟨4,0,0,2,3,1,0,4⟩,⟨4,0,1,0,4,0,2,3⟩] else []
    else
      if k < 452515 then
        if k = 452513 then [⟨4,0,0,3,1,2,0,4⟩] else []
      else
        if k = 452515 then [⟨2,4,0,0,1,3,0,4⟩,⟨4,0,0,3,2,0,1,4⟩,⟨4,0,2,0,0,4,1,3⟩,⟨4,1,0,0,3,0,4,2⟩] else []

def index1475Part323 (k : ℕ) : List Row :=
  if k < 452533 then
    if k < 452523 then
      if k < 452519 then
        if k = 452517 then [⟨3,0,4,1,0,0,2,4⟩,⟨4,0,1,2,0,3,0,4⟩] else []
      else
        if k = 452519 then [⟨4,0,2,0,1,3,0,4⟩,⟨4,1,0,0,3,2,0,4⟩] else []
    else
      if k < 452529 then
        if k = 452523 then [⟨2,4,1,0,0,0,4,3⟩,⟨4,0,1,3,0,0,2,4⟩] else []
      else
        if k = 452529 then [⟨4,0,3,0,0,1,2,4⟩] else []
  else
    if k < 452539 then
      if k < 452537 then
        if k = 452533 then [⟨4,2,0,0,0,3,1,4⟩,⟨4,2,0,0,1,0,4,3⟩] else []
      else
        if k = 452537 then [⟨4,1,2,0,0,0,3,4⟩] else []
    else
      if k < 453464 then
        if k = 452539 then [⟨4,2,0,1,0,0,3,4⟩] else []
      else
        if k = 453464 then [⟨0,0,3,4,2,4,1,0⟩] else []

def index1475Part324 (k : ℕ) : List Row :=
  if k < 453474 then
    if k < 453470 then
      if k < 453468 then
        if k = 453466 then [⟨0,0,4,2,3,4,1,0⟩] else []
      else
        if k = 453468 then [⟨0,0,4,2,4,2,2,0⟩] else []
    else
      if k < 453472 then
        if k = 453470 then [⟨0,0,4,2,4,3,0,1⟩,⟨0,2,0,4,3,4,1,0⟩] else []
      else
        if k = 453472 then [⟨0,0,4,3,2,4,0,1⟩,⟨0,2,0,4,4,2,2,0⟩] else []
  else
    if k < 453478 then
      if k < 453476 then
        if k = 453474 then [⟨0,0,4,4,1,2,3,0⟩,⟨0,2,0,4,4,3,0,1⟩] else []
      else
        if k = 453476 then [⟨0,0,4,3,4,0,2,1⟩,⟨0,1,4,0,4,3,2,0⟩] else []
    else
      if k < 453480 then
        if k = 453478 then [⟨0,0,4,3,4,1,0,2⟩] else []
      else
        if k = 453480 then [⟨0,0,4,4,2,2,0,2⟩] else []

def index1475Part325 (k : ℕ) : List Row :=
  if k < 453490 then
    if k < 453486 then
      if k < 453484 then
        if k = 453482 then [⟨0,0,4,4,3,0,1,2⟩,⟨0,2,1,4,3,0,4,0⟩,⟨0,3,0,2,4,4,0,1⟩] else []
      else
        if k = 453484 then [⟨0,2,2,2,4,0,4,0⟩,⟨1,0,2,4,3,0,4,0⟩,⟨1,0,4,0,3,4,2,0⟩] else []
    else
      if k < 453488 then
        if k = 453486 then [⟨0,1,4,3,0,2,4,0⟩,⟨1,0,3,2,4,0,4,0⟩,⟨1,0,4,0,4,2,3,0⟩] else []
      else
        if k = 453488 then [⟨0,2,2,4,0,2,4,0⟩,⟨0,3,0,4,2,1,4,0⟩,⟨2,0,0,3,4,4,0,1⟩,⟨2,0,0,4,2,4,2,0⟩] else []
  else
    if k < 453494 then
      if k < 453492 then
        if k = 453490 then [⟨0,1,4,3,0,4,0,2⟩,⟨0,2,4,0,1,4,3,0⟩,⟨1,0,3,4,0,2,4,0⟩,⟨1,0,4,2,0,4,3,0⟩] else []
      else
        if k = 453492 then [⟨0,2,2,4,0,4,0,2⟩,⟨0,2,4,0,2,2,4,0⟩,⟨0,3,2,0,4,1,4,0⟩,⟨2,0,2,0,4,4,2,0⟩] else []
    else
      if k < 453496 then
        if k = 453494 then [⟨0,1,4,2,4,0,0,3⟩,⟨0,2,4,1,0,3,4,0⟩,⟨0,4,0,2,1,4,3,0⟩,⟨1,0,3,4,0,4,0,2⟩,⟨1,2,0,4,0,4,3,0⟩] else []
      else
        if k = 453496 then [⟨0,2,4,0,2,4,0,2⟩,⟨0,4,0,2,2,2,4,0⟩,⟨0,4,1,0,2,4,3,0⟩,⟨2,0,0,4,4,2,0,2⟩,⟨2,0,1,4,0,4,3,0⟩] else []

def index1475Part326 (k : ℕ) : List Row :=
  if k < 453506 then
    if k < 453502 then
      if k < 453500 then
        if k = 453498 then [⟨0,1,4,4,0,2,0,3⟩,⟨0,4,0,1,4,3,0,2⟩,⟨0,4,1,0,3,2,4,0⟩] else []
      else
        if k = 453500 then [⟨0,2,4,0,4,0,2,2⟩,⟨0,4,0,2,2,4,0,2⟩,⟨0,4,0,3,0,4,2,1⟩] else []
    else
      if k < 453504 then
        if k = 453502 then [⟨0,2,4,0,4,1,0,3⟩,⟨0,4,1,0,3,4,0,2⟩] else []
      else
        if k = 453504 then [⟨0,4,0,2,4,0,2,2⟩,⟨0,4,0,3,2,0,4,1⟩,⟨2,1,0,4,0,3,4,0⟩] else []
  else
    if k < 453510 then
      if k < 453508 then
        if k = 453506 then [⟨0,4,0,2,4,1,0,3⟩,⟨1,0,4,4,0,0,3,2⟩,⟨1,2,3,0,0,4,4,0⟩] else []
      else
        if k = 453508 then [⟨0,4,0,4,0,2,2,2⟩,⟨2,2,0,0,4,2,4,0⟩] else []
    else
      if k < 453512 then
        if k = 453510 then [⟨0,2,3,4,1,0,0,4⟩,⟨0,3,4,0,0,2,4,1⟩,⟨0,4,0,4,1,0,3,2⟩,⟨3,0,1,0,4,2,4,0⟩] else []
      else
        if k = 453512 then [⟨0,2,4,2,2,0,0,4⟩,⟨2,2,0,0,4,4,0,2⟩,⟨2,2,0,2,0,4,4,0⟩] else []

def index1475Part327 (k : ℕ) : List Row :=
  if k < 453522 then
    if k < 453518 then
      if k < 453516 then
        if k = 453514 then [⟨0,2,4,3,0,1,0,4⟩,⟨3,0,1,0,4,4,0,2⟩,⟨3,0,1,2,0,4,4,0⟩] else []
      else
        if k = 453516 then [⟨0,3,2,4,0,1,0,4⟩,⟨0,4,2,1,0,4,0,3⟩,⟨3,0,2,0,1,4,4,0⟩] else []
    else
      if k < 453520 then
        if k = 453518 then [⟨0,3,4,1,0,0,4,2⟩,⟨0,4,1,2,3,0,0,4⟩,⟨3,0,0,4,0,4,1,2⟩] else []
      else
        if k = 453520 then [⟨0,3,4,0,2,1,0,4⟩,⟨0,4,2,2,0,0,4,2⟩,⟨2,0,2,4,2,0,0,4⟩,⟨2,0,4,1,0,4,0,3⟩] else []
  else
    if k < 453526 then
      if k < 453524 then
        if k = 453522 then [⟨0,3,4,1,0,2,0,4⟩,⟨0,4,3,0,1,0,4,2⟩,⟨1,2,3,0,4,0,0,4⟩,⟨1,4,0,0,4,0,3,2⟩] else []
      else
        if k = 453524 then [⟨0,4,2,2,0,2,0,4⟩,⟨2,0,4,2,0,0,4,2⟩] else []
    else
      if k < 453528 then
        if k = 453526 then [⟨0,4,3,0,1,2,0,4⟩] else []
      else
        if k = 453528 then [⟨0,4,3,0,2,0,1,4⟩,⟨2,0,3,4,0,0,1,4⟩,⟨2,0,4,2,0,2,0,4⟩,⟨2,2,0,2,4,0,0,4⟩,⟨2,2,0,4,0,0,4,2⟩] else []

def index1475Part328 (k : ℕ) : List Row :=
  if k < 453540 then
    if k < 453534 then
      if k < 453532 then
        if k = 453530 then [⟨3,0,1,2,4,0,0,4⟩,⟨3,0,1,4,0,0,4,2⟩,⟨4,0,0,0,3,4,1,2⟩] else []
      else
        if k = 453532 then [⟨2,2,0,4,0,2,0,4⟩,⟨4,0,0,0,4,2,2,2⟩] else []
    else
      if k < 453536 then
        if k = 453534 then [⟨3,0,1,4,0,2,0,4⟩,⟨4,0,0,2,0,3,4,1⟩] else []
      else
        if k = 453536 then [⟨2,1,4,0,0,3,0,4⟩,⟨2,3,0,0,4,1,0,4⟩,⟨4,0,0,1,2,4,0,3⟩,⟨4,0,0,2,0,4,2,2⟩] else []
  else
    if k < 453544 then
      if k < 453542 then
        if k = 453540 then [⟨4,0,0,1,4,0,2,3⟩,⟨4,0,0,2,2,0,4,2⟩] else []
      else
        if k = 453542 then [⟨4,0,0,3,0,1,4,2⟩,⟨4,0,1,0,3,0,4,2⟩] else []
    else
      if k < 453546 then
        if k = 453544 then [⟨2,4,0,0,0,2,4,2⟩,⟨4,0,0,2,2,2,0,4⟩] else []
      else
        if k = 453546 then [⟨3,0,4,0,0,2,1,4⟩,⟨3,2,0,0,4,0,1,4⟩,⟨4,0,0,2,3,0,1,4⟩,⟨4,0,1,0,3,2,0,4⟩] else []

def index1475Part329 (k : ℕ) : List Row :=
  if k < 453558 then
    if k < 453552 then
      if k < 453550 then
        if k = 453548 then [⟨3,0,4,0,1,0,2,4⟩,⟨4,0,2,0,0,2,4,2⟩] else []
      else
        if k = 453550 then [⟨3,2,1,0,0,4,0,4⟩] else []
    else
      if k < 453556 then
        if k = 453552 then [⟨2,4,0,0,2,0,2,4⟩,⟨2,4,0,1,0,0,4,3⟩,⟨4,1,0,0,2,3,0,4⟩] else []
      else
        if k = 453556 then [⟨4,0,2,0,2,0,2,4⟩,⟨4,0,2,1,0,0,4,3⟩] else []
  else
    if k < 453566 then
      if k < 453560 then
        if k = 453558 then [⟨4,1,0,2,0,0,4,3⟩] else []
      else
        if k = 453560 then [⟨2,4,1,0,0,0,3,4⟩] else []
    else
      if k < 453568 then
        if k = 453566 then [⟨4,2,0,0,0,1,4,3⟩] else []
      else
        if k = 453568 then [⟨4,2,0,0,0,2,2,4⟩] else []

def index1475Part330 (k : ℕ) : List Row :=
  if k < 454505 then
    if k < 454501 then
      if k < 454491 then
        if k = 453570 then [⟨4,2,0,0,1,0,3,4⟩] else []
      else
        if k = 454491 then [⟨0,0,2,4,4,3,1,0⟩] else []
    else
      if k < 454503 then
        if k = 454501 then [⟨0,0,3,4,2,4,0,1⟩,⟨0,2,0,3,4,4,1,0⟩] else []
      else
        if k = 454503 then [⟨0,0,4,2,3,4,0,1⟩,⟨0,0,4,2,4,1,3,0⟩,⟨0,0,4,3,1,4,2,0⟩] else []
  else
    if k < 454509 then
      if k < 454507 then
        if k = 454505 then [⟨0,0,3,4,4,0,2,1⟩] else []
      else
        if k = 454507 then [⟨0,0,3,4,4,1,0,2⟩,⟨0,2,0,4,3,4,0,1⟩,⟨0,2,0,4,4,1,3,0⟩] else []
    else
      if k < 454511 then
        if k = 454509 then [⟨0,1,2,4,3,0,4,0⟩,⟨0,1,4,0,3,4,2,0⟩] else []
      else
        if k = 454511 then [⟨0,1,3,2,4,0,4,0⟩,⟨0,1,4,0,4,2,3,0⟩] else []

def index1475Part331 (k : ℕ) : List Row :=
  if k < 454525 then
    if k < 454519 then
      if k < 454515 then
        if k = 454513 then [⟨0,0,4,3,4,0,1,2⟩,⟨0,0,4,4,1,3,0,2⟩,⟨0,0,4,4,2,0,3,1⟩,⟨0,2,1,3,4,0,4,0⟩] else []
      else
        if k = 454515 then [⟨0,1,3,4,0,2,4,0⟩,⟨0,1,4,2,0,4,3,0⟩,⟨0,3,1,0,4,4,2,0⟩,⟨1,0,2,3,4,0,4,0⟩] else []
    else
      if k < 454521 then
        if k = 454519 then [⟨0,1,3,4,0,4,0,2⟩,⟨0,2,3,0,4,1,4,0⟩] else []
      else
        if k = 454521 then [⟨0,3,0,4,1,2,4,0⟩] else []
  else
    if k < 454529 then
      if k < 454527 then
        if k = 454525 then [⟨0,2,1,4,4,0,0,3⟩,⟨0,2,4,0,1,3,4,0⟩,⟨0,3,0,4,1,4,0,2⟩,⟨0,4,0,1,2,4,3,0⟩,⟨1,0,4,0,4,3,0,2⟩,⟨1,0,4,2,0,3,4,0⟩,⟨2,0,0,4,3,1,4,0⟩] else []
      else
        if k = 454527 then [⟨0,4,0,1,3,2,4,0⟩,⟨1,0,2,4,4,0,0,3⟩] else []
    else
      if k < 454531 then
        if k = 454529 then [⟨0,4,0,2,1,3,4,0⟩,⟨1,2,0,4,0,3,4,0⟩,⟨2,0,0,4,4,0,3,1⟩] else []
      else
        if k = 454531 then [⟨0,1,4,4,0,0,3,2⟩,⟨0,2,4,0,3,0,4,1⟩,⟨0,4,0,1,3,4,0,2⟩,⟨0,4,1,0,2,3,4,0⟩,⟨2,0,1,4,0,3,4,0⟩] else []

def index1475Part332 (k : ℕ) : List Row :=
  if k < 454541 then
    if k < 454537 then
      if k < 454535 then
        if k = 454533 then [⟨1,3,0,0,4,2,4,0⟩] else []
      else
        if k = 454535 then [⟨0,4,0,2,3,0,4,1⟩] else []
    else
      if k < 454539 then
        if k = 454537 then [⟨0,2,4,0,4,0,1,3⟩,⟨0,4,0,3,0,4,1,2⟩,⟨1,3,0,0,4,4,0,2⟩,⟨1,3,0,2,0,4,4,0⟩,⟨2,0,3,1,0,4,4,0⟩] else []
      else
        if k = 454539 then [⟨3,0,0,1,4,2,4,0⟩] else []
  else
    if k < 454545 then
      if k < 454543 then
        if k = 454541 then [⟨0,4,0,2,4,0,1,3⟩,⟨0,4,1,0,4,2,0,3⟩,⟨0,4,2,0,0,4,3,1⟩,⟨2,0,3,0,4,0,4,1⟩] else []
      else
        if k = 454543 then [⟨0,2,3,4,0,1,0,4⟩,⟨0,2,4,1,3,0,0,4⟩,⟨0,3,1,4,2,0,0,4⟩,⟨0,4,0,4,0,1,3,2⟩,⟨1,0,4,3,2,0,0,4⟩,⟨1,0,4,4,0,0,2,3⟩,⟨3,0,0,1,4,4,0,2⟩] else []
    else
      if k < 454547 then
        if k = 454545 then [⟨0,4,0,4,0,2,1,3⟩,⟨0,4,1,2,0,4,0,3⟩,⟨2,0,4,0,0,4,3,1⟩] else []
      else
        if k = 454547 then [⟨0,4,0,4,1,0,2,3⟩,⟨0,4,2,0,1,4,0,3⟩,⟨3,0,0,2,4,0,4,1⟩] else []

def index1475Part333 (k : ℕ) : List Row :=
  if k < 454557 then
    if k < 454553 then
      if k < 454551 then
        if k = 454549 then [⟨0,2,4,3,0,0,1,4⟩,⟨0,3,4,0,1,0,4,2⟩,⟨0,4,1,3,0,0,4,2⟩,⟨3,1,0,0,2,4,4,0⟩] else []
      else
        if k = 454551 then [⟨0,3,2,4,0,0,1,4⟩,⟨2,0,4,0,1,4,0,3⟩,⟨3,0,0,4,0,2,4,1⟩] else []
    else
      if k < 454555 then
        if k = 454553 then [⟨0,3,4,0,1,2,0,4⟩,⟨0,4,1,3,0,2,0,4⟩,⟨0,4,2,0,3,1,0,4⟩,⟨1,3,0,2,4,0,0,4⟩,⟨1,3,0,4,0,0,4,2⟩,⟨2,0,3,1,4,0,0,4⟩,⟨2,1,0,4,3,0,0,4⟩] else []
      else
        if k = 454555 then [⟨0,3,4,0,2,0,1,4⟩,⟨0,4,3,0,0,1,4,2⟩,⟨1,4,0,0,2,4,0,3⟩] else []
  else
    if k < 454561 then
      if k < 454559 then
        if k = 454557 then [⟨1,3,0,4,0,2,0,4⟩,⟨2,0,4,0,3,1,0,4⟩] else []
      else
        if k = 454559 then [⟨1,4,0,0,4,0,2,3⟩] else []
    else
      if k < 454563 then
        if k = 454561 then [⟨1,2,4,0,0,3,0,4⟩,⟨3,0,0,4,2,1,0,4⟩,⟨4,0,0,0,2,4,3,1⟩] else []
      else
        if k = 454563 then [⟨4,0,0,0,3,2,4,1⟩] else []

def index1475Part334 (k : ℕ) : List Row :=
  if k < 454573 then
    if k < 454569 then
      if k < 454567 then
        if k = 454565 then [⟨0,4,3,1,0,0,2,4⟩,⟨1,4,0,2,0,3,0,4⟩,⟨3,0,2,0,4,1,0,4⟩] else []
      else
        if k = 454567 then [⟨3,2,0,0,0,4,4,1⟩,⟨4,0,0,0,4,1,3,2⟩] else []
    else
      if k < 454571 then
        if k = 454569 then [⟨4,0,0,0,4,2,1,3⟩] else []
      else
        if k = 454571 then [⟨1,4,0,3,0,0,2,4⟩,⟨2,3,0,0,4,0,1,4⟩,⟨4,0,0,1,3,0,4,2⟩] else []
  else
    if k < 454577 then
      if k < 454575 then
        if k = 454573 then [⟨4,0,0,2,0,4,1,3⟩] else []
      else
        if k = 454575 then [⟨1,4,2,0,0,0,4,3⟩,⟨2,3,1,0,0,4,0,4⟩,⟨4,0,0,1,3,2,0,4⟩] else []
    else
      if k < 454579 then
        if k = 454577 then [⟨3,1,0,4,0,0,2,4⟩,⟨3,1,2,0,0,4,0,4⟩,⟨4,0,0,2,1,3,0,4⟩] else []
      else
        if k = 454579 then [⟨3,2,0,1,0,4,0,4⟩,⟨4,0,1,0,2,3,0,4⟩,⟨4,1,0,0,0,4,3,2⟩] else []

def index1475Part335 (k : ℕ) : List Row :=
  if k < 454589 then
    if k < 454585 then
      if k < 454583 then
        if k = 454581 then [⟨3,0,4,0,0,1,2,4⟩,⟨4,0,0,3,0,2,1,4⟩] else []
      else
        if k = 454583 then [⟨2,4,0,0,0,3,1,4⟩,⟨2,4,0,0,1,0,4,3⟩,⟨4,0,0,3,1,0,2,4⟩] else []
    else
      if k < 454587 then
        if k = 454585 then [⟨4,0,1,2,0,0,4,3⟩] else []
      else
        if k = 454587 then [⟨4,0,2,0,0,3,1,4⟩,⟨4,0,2,0,1,0,4,3⟩] else []
  else
    if k < 454595 then
      if k < 454593 then
        if k = 454589 then [⟨2,4,0,1,0,0,3,4⟩,⟨4,1,0,0,3,0,2,4⟩] else []
      else
        if k = 454593 then [⟨4,0,2,1,0,0,3,4⟩] else []
    else
      if k < 454603 then
        if k = 454595 then [⟨4,1,0,2,0,0,3,4⟩] else []
      else
        if k = 454603 then [⟨4,2,0,0,0,1,3,4⟩] else []

def index1475Part336 (k : ℕ) : List Row :=
  if k < 455534 then
    if k < 455528 then
      if k < 455526 then
        if k = 455524 then [⟨0,0,2,4,3,4,1,0⟩] else []
      else
        if k = 455526 then [⟨0,0,2,4,4,2,2,0⟩,⟨0,0,3,2,4,4,1,0⟩] else []
    else
      if k < 455532 then
        if k = 455528 then [⟨0,0,2,4,4,3,0,1⟩] else []
      else
        if k = 455532 then [⟨0,0,3,4,1,4,2,0⟩,⟨0,0,4,1,4,3,2,0⟩] else []
  else
    if k < 455540 then
      if k < 455538 then
        if k = 455534 then [⟨0,0,4,2,2,4,2,0⟩] else []
      else
        if k = 455538 then [⟨0,2,0,3,4,4,0,1⟩,⟨0,2,0,4,2,4,2,0⟩] else []
    else
      if k < 455542 then
        if k = 455540 then [⟨0,0,4,3,2,1,4,0⟩,⟨0,1,2,3,4,0,4,0⟩] else []
      else
        if k = 455542 then [⟨0,0,3,4,4,0,1,2⟩,⟨0,0,4,2,4,2,0,2⟩,⟨0,2,2,0,4,4,2,0⟩] else []

def index1475Part337 (k : ℕ) : List Row :=
  if k < 455552 then
    if k < 455548 then
      if k < 455546 then
        if k = 455544 then [⟨0,0,4,4,0,3,2,1⟩,⟨0,3,0,1,4,4,2,0⟩,⟨1,0,3,0,4,4,2,0⟩] else []
      else
        if k = 455546 then [⟨0,2,0,4,4,2,0,2⟩,⟨0,2,1,4,0,4,3,0⟩] else []
    else
      if k < 455550 then
        if k = 455548 then [⟨1,0,2,4,0,4,3,0⟩] else []
      else
        if k = 455550 then [⟨0,0,4,4,2,0,2,2⟩,⟨0,1,4,0,4,3,0,2⟩,⟨0,1,4,2,0,3,4,0⟩,⟨0,3,0,2,4,1,4,0⟩,⟨2,0,0,2,4,4,2,0⟩] else []
  else
    if k < 455556 then
      if k < 455554 then
        if k = 455552 then [⟨0,0,4,4,2,1,0,3⟩,⟨0,1,2,4,4,0,0,3⟩,⟨1,0,4,0,2,4,3,0⟩] else []
      else
        if k = 455554 then [⟨1,0,4,0,3,2,4,0⟩] else []
    else
      if k < 455558 then
        if k = 455556 then [⟨0,3,0,4,0,4,2,1⟩,⟨2,0,0,3,4,1,4,0⟩,⟨2,0,0,4,1,4,3,0⟩] else []
      else
        if k = 455558 then [⟨1,0,4,0,3,4,0,2⟩,⟨2,0,0,4,2,2,4,0⟩] else []

def index1475Part338 (k : ℕ) : List Row :=
  if k < 455568 then
    if k < 455564 then
      if k < 455562 then
        if k = 455560 then [⟨0,3,0,4,2,0,4,1⟩,⟨0,3,2,1,0,4,4,0⟩,⟨0,4,0,0,4,3,2,1⟩,⟨0,4,0,1,2,3,4,0⟩] else []
      else
        if k = 455562 then [⟨2,0,0,4,2,4,0,2⟩,⟨2,0,2,0,4,2,4,0⟩] else []
    else
      if k < 455566 then
        if k = 455564 then [⟨0,3,2,0,4,0,4,1⟩] else []
      else
        if k = 455566 then [⟨2,0,0,4,4,0,2,2⟩,⟨2,0,2,0,4,4,0,2⟩,⟨2,0,2,2,0,4,4,0⟩] else []
  else
    if k < 455572 then
      if k < 455570 then
        if k = 455568 then [⟨0,1,4,3,2,0,0,4⟩,⟨0,1,4,4,0,0,2,3⟩,⟨2,0,0,4,4,1,0,3⟩,⟨2,0,3,0,1,4,4,0⟩,⟨2,1,0,3,0,4,4,0⟩] else []
      else
        if k = 455570 then [⟨0,2,2,4,2,0,0,4⟩,⟨0,2,4,1,0,4,0,3⟩,⟨0,4,0,1,4,2,0,3⟩,⟨0,4,0,3,0,2,4,1⟩] else []
    else
      if k < 455574 then
        if k = 455572 then [⟨1,0,3,4,2,0,0,4⟩] else []
      else
        if k = 455574 then [⟨0,2,4,2,0,0,4,2⟩,⟨0,4,1,0,4,0,3,2⟩,⟨1,0,4,2,3,0,0,4⟩,⟨2,2,0,0,2,4,4,0⟩,⟨3,0,0,2,1,4,4,0⟩] else []

def index1475Part339 (k : ℕ) : List Row :=
  if k < 455584 then
    if k < 455580 then
      if k < 455578 then
        if k = 455576 then [⟨0,3,2,1,4,0,0,4⟩,⟨0,4,2,0,0,3,4,1⟩,⟨3,0,1,0,2,4,4,0⟩] else []
      else
        if k = 455578 then [⟨0,2,3,4,0,0,1,4⟩,⟨0,2,4,2,0,2,0,4⟩,⟨0,4,2,0,0,4,2,2⟩,⟨1,2,0,4,3,0,0,4⟩] else []
    else
      if k < 455582 then
        if k = 455580 then [⟨0,4,0,3,2,1,0,4⟩,⟨0,4,0,4,0,1,2,3⟩,⟨2,0,1,4,3,0,0,4⟩,⟨2,0,4,0,0,3,4,1⟩,⟨2,1,0,4,0,4,0,3⟩] else []
      else
        if k = 455582 then [⟨0,3,4,0,0,1,4,2⟩,⟨0,4,2,0,2,0,4,2⟩,⟨2,0,2,2,4,0,0,4⟩,⟨2,0,2,4,0,0,4,2⟩,⟨2,0,4,0,0,4,2,2⟩] else []
  else
    if k < 455588 then
      if k < 455586 then
        if k = 455584 then [⟨2,1,0,3,4,0,0,4⟩] else []
      else
        if k = 455586 then [⟨0,4,2,0,2,2,0,4⟩,⟨2,0,2,4,0,2,0,4⟩,⟨2,0,4,0,2,0,4,2⟩] else []
    else
      if k < 455590 then
        if k = 455588 then [⟨0,4,2,0,3,0,1,4⟩,⟨0,4,2,1,0,3,0,4⟩] else []
      else
        if k = 455590 then [⟨1,4,0,0,3,0,4,2⟩,⟨2,0,4,0,2,2,0,4⟩,⟨3,0,0,4,1,0,4,2⟩] else []

def index1475Part340 (k : ℕ) : List Row :=
  if k < 455600 then
    if k < 455596 then
      if k < 455594 then
        if k = 455592 then [⟨0,3,4,1,0,0,2,4⟩,⟨2,0,4,0,3,0,1,4⟩,⟨2,0,4,1,0,3,0,4⟩,⟨2,3,0,0,0,4,4,1⟩] else []
      else
        if k = 455594 then [⟨0,4,2,2,0,0,2,4⟩,⟨0,4,3,0,0,2,1,4⟩,⟨1,4,0,0,3,2,0,4⟩,⟨3,0,0,4,1,2,0,4⟩] else []
    else
      if k < 455598 then
        if k = 455596 then [⟨0,4,3,0,1,0,2,4⟩,⟨3,0,0,4,2,0,1,4⟩,⟨4,0,0,0,2,3,4,1⟩] else []
      else
        if k = 455598 then [⟨2,0,4,2,0,0,2,4⟩,⟨4,0,0,0,2,4,2,2⟩] else []
  else
    if k < 455604 then
      if k < 455602 then
        if k = 455600 then [⟨3,0,2,0,4,0,1,4⟩] else []
      else
        if k = 455602 then [⟨2,2,0,4,0,0,2,4⟩,⟨2,2,2,0,0,4,0,4⟩] else []
    else
      if k < 455606 then
        if k = 455604 then [⟨2,1,4,0,0,0,4,3⟩,⟨2,3,0,1,0,4,0,4⟩,⟨3,0,1,4,0,0,2,4⟩,⟨4,0,0,0,4,1,2,3⟩] else []
      else
        if k = 455606 then [⟨4,0,0,2,0,2,4,2⟩,⟨4,0,1,0,0,4,3,2⟩] else []

def index1475Part341 (k : ℕ) : List Row :=
  if k < 455616 then
    if k < 455612 then
      if k < 455610 then
        if k = 455608 then [⟨4,0,0,1,2,3,0,4⟩] else []
      else
        if k = 455610 then [⟨3,2,0,0,1,4,0,4⟩] else []
    else
      if k < 455614 then
        if k = 455612 then [⟨1,4,2,0,0,0,3,4⟩] else []
      else
        if k = 455614 then [⟨4,0,0,2,2,0,2,4⟩,⟨4,1,0,0,0,3,4,2⟩] else []
  else
    if k < 455620 then
      if k < 455618 then
        if k = 455616 then [⟨2,4,0,0,0,1,4,3⟩,⟨4,0,0,3,0,1,2,4⟩,⟨4,0,1,0,3,0,2,4⟩,⟨4,1,0,0,0,4,2,3⟩] else []
      else
        if k = 455618 then [⟨2,4,0,0,0,2,2,4⟩] else []
    else
      if k < 455622 then
        if k = 455620 then [⟨2,4,0,0,1,0,3,4⟩,⟨4,0,2,0,0,1,4,3⟩,⟨4,1,0,0,2,0,4,3⟩] else []
      else
        if k = 455622 then [⟨4,0,1,2,0,0,3,4⟩,⟨4,0,2,0,0,2,2,4⟩] else []

def index1475Part342 (k : ℕ) : List Row :=
  if k < 456565 then
    if k < 456561 then
      if k < 456555 then
        if k = 455624 then [⟨4,0,2,0,1,0,3,4⟩] else []
      else
        if k = 456555 then [⟨0,0,2,3,4,4,1,0⟩] else []
    else
      if k < 456563 then
        if k = 456561 then [⟨0,0,2,4,3,4,0,1⟩,⟨0,0,2,4,4,1,3,0⟩] else []
      else
        if k = 456563 then [⟨0,0,3,2,4,4,0,1⟩] else []
  else
    if k < 456569 then
      if k < 456567 then
        if k = 456565 then [⟨0,0,4,1,3,4,2,0⟩] else []
      else
        if k = 456567 then [⟨0,0,4,1,4,2,3,0⟩,⟨1,0,0,4,4,3,2,0⟩] else []
    else
      if k < 456571 then
        if k = 456569 then [⟨0,0,3,4,2,1,4,0⟩,⟨0,1,3,0,4,4,2,0⟩] else []
      else
        if k = 456571 then [⟨0,0,4,2,3,1,4,0⟩] else []

def index1475Part343 (k : ℕ) : List Row :=
  if k < 456581 then
    if k < 456577 then
      if k < 456575 then
        if k = 456573 then [⟨0,0,4,3,1,2,4,0⟩,⟨0,1,2,4,0,4,3,0⟩] else []
      else
        if k = 456575 then [⟨0,0,4,2,4,0,3,1⟩,⟨0,2,0,4,3,1,4,0⟩] else []
    else
      if k < 456579 then
        if k = 456577 then [⟨0,0,4,3,1,4,0,2⟩,⟨0,1,4,0,2,4,3,0⟩] else []
      else
        if k = 456579 then [⟨0,0,4,4,0,2,3,1⟩,⟨0,1,4,0,3,2,4,0⟩,⟨0,2,0,4,4,0,3,1⟩] else []
  else
    if k < 456585 then
      if k < 456583 then
        if k = 456581 then [⟨0,0,4,4,0,3,1,2⟩,⟨0,2,1,4,0,3,4,0⟩] else []
      else
        if k = 456583 then [⟨0,1,4,0,3,4,0,2⟩,⟨1,0,2,4,0,3,4,0⟩] else []
    else
      if k < 456587 then
        if k = 456585 then [⟨0,0,4,4,1,2,0,3⟩,⟨0,3,1,0,4,2,4,0⟩] else []
      else
        if k = 456587 then [⟨0,0,4,4,2,0,1,3⟩,⟨0,2,3,1,0,4,4,0⟩,⟨1,0,4,0,2,3,4,0⟩] else []

def index1475Part344 (k : ℕ) : List Row :=
  if k < 456597 then
    if k < 456593 then
      if k < 456591 then
        if k = 456589 then [⟨0,3,1,0,4,4,0,2⟩,⟨0,3,1,2,0,4,4,0⟩] else []
      else
        if k = 456591 then [⟨0,2,3,0,4,0,4,1⟩,⟨0,3,2,0,1,4,4,0⟩,⟨2,0,0,4,1,3,4,0⟩] else []
    else
      if k < 456595 then
        if k = 456593 then [⟨0,3,0,4,0,4,1,2⟩,⟨0,4,0,0,3,4,2,1⟩,⟨1,2,0,3,0,4,4,0⟩,⟨2,1,0,0,4,4,3,0⟩] else []
      else
        if k = 456595 then [⟨0,2,4,0,0,4,3,1⟩,⟨0,4,0,0,4,2,3,1⟩,⟨2,0,1,3,0,4,4,0⟩] else []
  else
    if k < 456601 then
      if k < 456599 then
        if k = 456597 then [⟨0,1,3,4,2,0,0,4⟩,⟨0,4,0,0,4,3,1,2⟩,⟨1,0,4,0,4,2,0,3⟩,⟨2,0,0,4,3,0,4,1⟩] else []
      else
        if k = 456599 then [⟨0,1,4,2,3,0,0,4⟩,⟨0,4,0,2,0,4,3,1⟩,⟨1,3,0,0,2,4,4,0⟩] else []
    else
      if k < 456603 then
        if k = 456601 then [⟨0,2,4,0,1,4,0,3⟩,⟨1,0,4,2,0,4,0,3⟩] else []
      else
        if k = 456603 then [⟨0,2,3,1,4,0,0,4⟩,⟨0,4,0,1,4,0,3,2⟩,⟨2,0,0,4,4,0,1,3⟩] else []

def index1475Part345 (k : ℕ) : List Row :=
  if k < 456613 then
    if k < 456609 then
      if k < 456607 then
        if k = 456605 then [⟨0,3,1,2,4,0,0,4⟩,⟨0,3,1,4,0,0,4,2⟩,⟨0,4,0,2,1,4,0,3⟩,⟨1,0,4,3,0,0,4,2⟩,⟨1,2,0,4,0,4,0,3⟩,⟨3,0,0,0,4,4,2,1⟩,⟨3,0,0,1,2,4,4,0⟩] else []
      else
        if k = 456607 then [⟨0,2,4,0,3,1,0,4⟩,⟨0,4,1,0,2,4,0,3⟩,⟨2,0,1,4,0,4,0,3⟩] else []
    else
      if k < 456611 then
        if k = 456609 then [⟨0,3,1,4,0,2,0,4⟩,⟨0,4,0,3,1,0,4,2⟩,⟨1,0,4,3,0,2,0,4⟩,⟨1,2,0,3,4,0,0,4⟩] else []
      else
        if k = 456611 then [⟨0,4,0,2,3,1,0,4⟩,⟨0,4,1,0,4,0,2,3⟩,⟨2,0,1,3,4,0,0,4⟩] else []
  else
    if k < 456617 then
      if k < 456615 then
        if k = 456613 then [⟨0,4,0,3,1,2,0,4⟩] else []
      else
        if k = 456615 then [⟨0,4,0,3,2,0,1,4⟩,⟨0,4,2,0,0,4,1,3⟩] else []
    else
      if k < 456619 then
        if k = 456617 then [⟨0,4,1,2,0,3,0,4⟩,⟨2,0,3,0,4,1,0,4⟩] else []
      else
        if k = 456619 then [⟨0,4,2,0,1,3,0,4⟩,⟨2,0,4,0,0,4,1,3⟩] else []

def index1475Part346 (k : ℕ) : List Row :=
  if k < 456631 then
    if k < 456627 then
      if k < 456623 then
        if k = 456621 then [⟨0,3,4,0,0,2,1,4⟩,⟨3,0,2,0,0,4,4,1⟩] else []
      else
        if k = 456623 then [⟨0,3,4,0,1,0,2,4⟩,⟨0,4,1,3,0,0,2,4⟩,⟨2,0,4,0,1,3,0,4⟩,⟨3,0,0,2,4,1,0,4⟩,⟨3,0,0,4,0,1,4,2⟩] else []
    else
      if k < 456629 then
        if k = 456627 then [⟨1,3,0,4,0,0,2,4⟩,⟨1,3,2,0,0,4,0,4⟩,⟨1,4,0,0,2,3,0,4⟩,⟨3,1,0,0,4,0,4,2⟩] else []
      else
        if k = 456629 then [⟨0,4,3,0,0,1,2,4⟩,⟨1,2,4,0,0,0,4,3⟩,⟨2,1,3,0,0,4,0,4⟩] else []
  else
    if k < 456635 then
      if k < 456633 then
        if k = 456631 then [⟨3,1,0,0,4,2,0,4⟩] else []
      else
        if k = 456633 then [⟨1,4,0,2,0,0,4,3⟩,⟨3,0,2,1,0,4,0,4⟩] else []
    else
      if k < 456641 then
        if k = 456635 then [⟨2,3,0,0,1,4,0,4⟩,⟨3,1,0,2,0,4,0,4⟩,⟨4,0,0,0,2,4,1,3⟩,⟨4,0,0,0,3,1,4,2⟩,⟨4,0,0,1,0,4,3,2⟩] else []
      else
        if k = 456641 then [⟨2,1,4,0,0,0,3,4⟩,⟨4,0,1,0,0,3,4,2⟩] else []

def index1475Part347 (k : ℕ) : List Row :=
  if k < 456657 then
    if k < 456647 then
      if k < 456645 then
        if k = 456643 then [⟨4,0,1,0,0,4,2,3⟩] else []
      else
        if k = 456645 then [⟨4,0,0,1,3,0,2,4⟩,⟨4,0,0,2,0,3,1,4⟩,⟨4,0,0,2,1,0,4,3⟩] else []
    else
      if k < 456653 then
        if k = 456647 then [⟨4,0,1,0,2,0,4,3⟩] else []
      else
        if k = 456653 then [⟨2,4,0,0,0,1,3,4⟩] else []
  else
    if k < 457600 then
      if k < 457592 then
        if k = 456657 then [⟨4,0,2,0,0,1,3,4⟩,⟨4,1,0,0,2,0,3,4⟩] else []
      else
        if k = 457592 then [⟨0,0,2,3,4,4,0,1⟩,⟨0,0,2,4,2,4,2,0⟩,⟨0,1,0,4,4,3,2,0⟩] else []
    else
      if k < 457602 then
        if k = 457600 then [⟨0,0,2,4,4,2,0,2⟩,⟨0,2,0,2,4,4,2,0⟩,⟨1,0,0,4,3,4,2,0⟩] else []
      else
        if k = 457602 then [⟨0,0,3,4,1,2,4,0⟩,⟨0,0,4,2,1,4,3,0⟩,⟨1,0,0,4,4,2,3,0⟩] else []

def index1475Part348 (k : ℕ) : List Row :=
  if k < 457614 then
    if k < 457608 then
      if k < 457606 then
        if k = 457604 then [⟨0,0,4,2,2,2,4,0⟩] else []
      else
        if k = 457606 then [⟨0,0,3,4,1,4,0,2⟩,⟨0,0,4,1,4,3,0,2⟩,⟨0,2,0,3,4,1,4,0⟩,⟨0,2,0,4,1,4,3,0⟩] else []
    else
      if k < 457612 then
        if k = 457608 then [⟨0,0,4,2,2,4,0,2⟩,⟨0,0,4,3,0,4,2,1⟩,⟨0,1,2,4,0,3,4,0⟩,⟨0,2,0,4,2,2,4,0⟩] else []
      else
        if k = 457612 then [⟨0,0,4,2,4,0,2,2⟩,⟨0,0,4,3,2,0,4,1⟩,⟨0,1,4,0,2,3,4,0⟩,⟨0,2,0,4,2,4,0,2⟩,⟨0,2,2,0,4,2,4,0⟩] else []
  else
    if k < 457618 then
      if k < 457616 then
        if k = 457614 then [⟨0,0,4,2,4,1,0,3⟩,⟨0,3,0,1,4,2,4,0⟩,⟨1,0,3,0,4,2,4,0⟩] else []
      else
        if k = 457616 then [⟨0,0,4,4,0,2,2,2⟩,⟨0,2,0,4,4,0,2,2⟩,⟨0,2,2,0,4,4,0,2⟩,⟨0,2,2,2,0,4,4,0⟩] else []
    else
      if k < 457620 then
        if k = 457618 then [⟨0,0,4,4,1,0,3,2⟩,⟨0,2,0,4,4,1,0,3⟩,⟨0,2,3,0,1,4,4,0⟩,⟨0,3,0,1,4,4,0,2⟩,⟨1,0,3,0,4,4,0,2⟩,⟨1,0,3,2,0,4,4,0⟩,⟨1,2,0,0,4,4,3,0⟩] else []
      else
        if k = 457620 then [⟨2,0,0,2,4,2,4,0⟩,⟨2,0,1,0,4,4,3,0⟩] else []

def index1475Part349 (k : ℕ) : List Row :=
  if k < 457630 then
    if k < 457626 then
      if k < 457624 then
        if k = 457622 then [⟨0,1,4,0,4,2,0,3⟩,⟨0,3,0,2,4,0,4,1⟩] else []
      else
        if k = 457624 then [⟨2,0,0,2,4,4,0,2⟩] else []
    else
      if k < 457628 then
        if k = 457626 then [⟨0,1,4,2,0,4,0,3⟩,⟨0,3,0,4,0,2,4,1⟩] else []
      else
        if k = 457628 then [⟨2,0,0,3,4,0,4,1⟩,⟨2,0,2,0,2,4,4,0⟩,⟨2,1,0,0,4,3,4,0⟩] else []
  else
    if k < 457634 then
      if k < 457632 then
        if k = 457630 then [⟨0,1,4,3,0,0,4,2⟩,⟨0,2,1,4,3,0,0,4⟩,⟨0,2,4,0,0,3,4,1⟩,⟨0,4,0,0,3,4,1,2⟩,⟨1,0,4,0,4,0,3,2⟩] else []
      else
        if k = 457632 then [⟨0,2,2,2,4,0,0,4⟩,⟨0,2,2,4,0,0,4,2⟩,⟨0,2,4,0,0,4,2,2⟩,⟨0,4,0,0,4,2,2,2⟩,⟨1,0,2,4,3,0,0,4⟩] else []
    else
      if k < 457636 then
        if k = 457634 then [⟨0,1,4,3,0,2,0,4⟩,⟨0,4,0,2,0,3,4,1⟩,⟨1,0,3,2,4,0,0,4⟩,⟨1,0,3,4,0,0,4,2⟩] else []
      else
        if k = 457636 then [⟨0,2,2,4,0,2,0,4⟩,⟨0,2,4,0,2,0,4,2⟩,⟨0,3,0,4,2,1,0,4⟩,⟨0,4,0,1,2,4,0,3⟩,⟨0,4,0,2,0,4,2,2⟩] else []

def index1475Part350 (k : ℕ) : List Row :=
  if k < 457646 then
    if k < 457642 then
      if k < 457640 then
        if k = 457638 then [⟨1,0,3,4,0,2,0,4⟩] else []
      else
        if k = 457640 then [⟨0,2,4,0,2,2,0,4⟩,⟨0,3,2,0,4,1,0,4⟩,⟨0,4,0,1,4,0,2,3⟩,⟨0,4,0,2,2,0,4,2⟩] else []
    else
      if k < 457644 then
        if k = 457642 then [⟨0,2,4,0,3,0,1,4⟩,⟨0,2,4,1,0,3,0,4⟩,⟨0,4,0,3,0,1,4,2⟩,⟨0,4,1,0,3,0,4,2⟩,⟨3,0,0,0,4,4,1,2⟩] else []
      else
        if k = 457644 then [⟨0,4,0,2,2,2,0,4⟩] else []
  else
    if k < 457652 then
      if k < 457648 then
        if k = 457646 then [⟨0,4,0,2,3,0,1,4⟩,⟨0,4,1,0,3,2,0,4⟩] else []
      else
        if k = 457648 then [⟨0,2,4,2,0,0,2,4⟩,⟨0,4,2,0,0,2,4,2⟩] else []
    else
      if k < 457654 then
        if k = 457652 then [⟨2,0,3,0,4,0,1,4⟩,⟨2,0,4,0,0,2,4,2⟩,⟨2,1,0,4,0,3,0,4⟩,⟨2,2,0,0,4,0,4,2⟩] else []
      else
        if k = 457654 then [⟨1,2,3,0,0,4,0,4⟩,⟨1,4,0,0,0,4,3,2⟩,⟨3,0,1,0,4,0,4,2⟩] else []

def index1475Part351 (k : ℕ) : List Row :=
  if k < 457664 then
    if k < 457660 then
      if k < 457658 then
        if k = 457656 then [⟨0,3,4,0,0,1,2,4⟩,⟨0,4,2,0,2,0,2,4⟩,⟨0,4,2,1,0,0,4,3⟩,⟨2,0,2,4,0,0,2,4⟩,⟨2,2,0,0,4,2,0,4⟩] else []
      else
        if k = 457658 then [⟨3,0,0,2,4,0,1,4⟩,⟨3,0,1,0,4,2,0,4⟩] else []
    else
      if k < 457662 then
        if k = 457660 then [⟨2,0,4,0,2,0,2,4⟩,⟨2,0,4,1,0,0,4,3⟩,⟨2,2,0,2,0,4,0,4⟩] else []
      else
        if k = 457662 then [⟨3,0,0,4,0,2,1,4⟩,⟨3,0,1,2,0,4,0,4⟩] else []
  else
    if k < 457668 then
      if k < 457666 then
        if k = 457664 then [⟨1,4,0,0,3,0,2,4⟩,⟨3,0,0,4,1,0,2,4⟩,⟨3,0,2,0,1,4,0,4⟩] else []
      else
        if k = 457666 then [⟨1,2,4,0,0,0,3,4⟩,⟨4,0,0,0,1,4,3,2⟩] else []
    else
      if k < 457670 then
        if k = 457668 then [⟨4,0,0,0,2,2,4,2⟩] else []
      else
        if k = 457670 then [⟨1,4,0,2,0,0,3,4⟩,⟨4,0,0,1,0,3,4,2⟩] else []

def index1475Part352 (k : ℕ) : List Row :=
  if k < 457680 then
    if k < 457676 then
      if k < 457674 then
        if k = 457672 then [⟨4,0,0,1,0,4,2,3⟩] else []
      else
        if k = 457674 then [⟨4,0,0,0,3,2,1,4⟩] else []
    else
      if k < 457678 then
        if k = 457676 then [⟨4,0,0,1,2,0,4,3⟩] else []
      else
        if k = 457678 then [⟨3,2,0,0,0,4,1,4⟩,⟨4,0,0,2,0,1,4,3⟩] else []
  else
    if k < 457684 then
      if k < 457682 then
        if k = 457680 then [⟨4,0,0,2,0,2,2,4⟩] else []
      else
        if k = 457682 then [⟨4,0,0,2,1,0,3,4⟩] else []
    else
      if k < 457686 then
        if k = 457684 then [⟨4,0,1,0,2,0,3,4⟩] else []
      else
        if k = 457686 then [⟨4,1,0,0,0,2,4,3⟩] else []

def index1475Part353 (k : ℕ) : List Row :=
  if k < 458627 then
    if k < 458619 then
      if k < 457690 then
        if k = 457688 then [⟨4,1,0,0,0,3,2,4⟩] else []
      else
        if k = 457690 then [⟨3,2,1,0,0,0,4,4⟩] else []
    else
      if k < 458625 then
        if k = 458619 then [⟨0,0,1,4,4,3,2,0⟩] else []
      else
        if k = 458625 then [⟨0,0,3,1,4,4,2,0⟩,⟨0,1,0,4,3,4,2,0⟩] else []
  else
    if k < 458631 then
      if k < 458629 then
        if k = 458627 then [⟨0,1,0,4,4,2,3,0⟩] else []
      else
        if k = 458629 then [⟨0,0,2,4,3,1,4,0⟩] else []
    else
      if k < 458633 then
        if k = 458631 then [⟨0,0,3,2,4,1,4,0⟩,⟨1,0,0,3,4,4,2,0⟩] else []
      else
        if k = 458633 then [⟨0,0,2,4,4,0,3,1⟩,⟨0,0,4,1,2,4,3,0⟩] else []

def index1475Part354 (k : ℕ) : List Row :=
  if k < 458643 then
    if k < 458639 then
      if k < 458637 then
        if k = 458635 then [⟨0,0,4,1,3,2,4,0⟩] else []
      else
        if k = 458637 then [⟨0,0,3,4,0,4,2,1⟩,⟨0,0,4,2,1,3,4,0⟩] else []
    else
      if k < 458641 then
        if k = 458639 then [⟨0,0,4,1,3,4,0,2⟩,⟨0,1,3,0,4,2,4,0⟩] else []
      else
        if k = 458641 then [⟨0,0,3,4,2,0,4,1⟩,⟨0,2,0,4,1,3,4,0⟩,⟨1,0,0,4,4,3,0,2⟩] else []
  else
    if k < 458647 then
      if k < 458645 then
        if k = 458643 then [⟨0,0,4,2,3,0,4,1⟩,⟨0,1,3,0,4,4,0,2⟩,⟨0,1,3,2,0,4,4,0⟩] else []
      else
        if k = 458645 then [⟨0,0,4,3,0,4,1,2⟩,⟨0,2,1,3,0,4,4,0⟩] else []
    else
      if k < 458649 then
        if k = 458647 then [⟨0,2,0,4,3,0,4,1⟩,⟨1,0,2,3,0,4,4,0⟩] else []
      else
        if k = 458649 then [⟨0,0,4,2,4,0,1,3⟩,⟨0,3,0,2,1,4,4,0⟩,⟨2,0,0,1,4,4,3,0⟩] else []

def index1475Part355 (k : ℕ) : List Row :=
  if k < 458659 then
    if k < 458655 then
      if k < 458653 then
        if k = 458651 then [⟨0,0,4,4,0,1,3,2⟩,⟨0,3,1,0,2,4,4,0⟩] else []
      else
        if k = 458653 then [⟨0,0,4,4,0,2,1,3⟩,⟨0,2,0,4,4,0,1,3⟩,⟨1,2,0,0,4,3,4,0⟩] else []
    else
      if k < 458657 then
        if k = 458655 then [⟨0,0,4,4,1,0,2,3⟩,⟨0,1,4,0,4,0,3,2⟩,⟨2,0,0,3,1,4,4,0⟩,⟨2,0,1,0,4,3,4,0⟩] else []
      else
        if k = 458657 then [⟨0,1,2,4,3,0,0,4⟩,⟨0,2,1,4,0,4,0,3⟩] else []
  else
    if k < 458663 then
      if k < 458661 then
        if k = 458659 then [⟨0,1,3,2,4,0,0,4⟩,⟨0,1,3,4,0,0,4,2⟩,⟨1,0,2,4,0,4,0,3⟩] else []
      else
        if k = 458661 then [⟨0,2,1,3,4,0,0,4⟩,⟨0,4,0,0,2,4,3,1⟩,⟨2,0,0,4,0,4,3,1⟩,⟨2,1,0,0,3,4,4,0⟩] else []
    else
      if k < 458665 then
        if k = 458663 then [⟨0,1,3,4,0,2,0,4⟩,⟨0,4,0,0,3,2,4,1⟩,⟨1,0,2,3,4,0,0,4⟩,⟨1,0,4,0,2,4,0,3⟩] else []
      else
        if k = 458665 then [⟨0,3,0,4,1,0,4,2⟩] else []

def index1475Part356 (k : ℕ) : List Row :=
  if k < 458675 then
    if k < 458671 then
      if k < 458669 then
        if k = 458667 then [⟨0,2,3,0,4,1,0,4⟩,⟨0,4,0,0,4,1,3,2⟩,⟨1,0,4,0,4,0,2,3⟩,⟨2,0,0,4,1,4,0,3⟩] else []
      else
        if k = 458669 then [⟨0,2,4,0,0,4,1,3⟩,⟨0,3,0,4,1,2,0,4⟩,⟨0,4,0,0,4,2,1,3⟩] else []
    else
      if k < 458673 then
        if k = 458671 then [⟨0,3,0,4,2,0,1,4⟩,⟨0,4,0,1,3,0,4,2⟩] else []
      else
        if k = 458673 then [⟨0,2,4,0,1,3,0,4⟩,⟨0,4,0,2,0,4,1,3⟩,⟨1,0,4,2,0,3,0,4⟩,⟨2,0,0,4,3,1,0,4⟩,⟨2,0,3,0,0,4,4,1⟩] else []
  else
    if k < 458679 then
      if k < 458677 then
        if k = 458675 then [⟨0,3,2,0,4,0,1,4⟩,⟨0,4,0,1,3,2,0,4⟩,⟨3,0,0,0,4,2,4,1⟩] else []
      else
        if k = 458677 then [⟨0,4,0,2,1,3,0,4⟩,⟨1,2,0,4,0,3,0,4⟩,⟨1,3,0,0,4,0,4,2⟩] else []
    else
      if k < 458681 then
        if k = 458679 then [⟨0,3,1,4,0,0,2,4⟩,⟨0,4,1,0,2,3,0,4⟩,⟨1,0,4,3,0,0,2,4⟩,⟨2,0,1,4,0,3,0,4⟩,⟨3,0,0,2,0,4,4,1⟩] else []
      else
        if k = 458681 then [⟨0,4,0,3,0,2,1,4⟩,⟨1,3,0,0,4,2,0,4⟩] else []

def index1475Part357 (k : ℕ) : List Row :=
  if k < 458691 then
    if k < 458687 then
      if k < 458685 then
        if k = 458683 then [⟨0,4,0,3,1,0,2,4⟩,⟨3,0,0,1,4,0,4,2⟩] else []
      else
        if k = 458685 then [⟨0,4,1,2,0,0,4,3⟩,⟨1,3,0,2,0,4,0,4⟩,⟨2,0,3,1,0,4,0,4⟩] else []
    else
      if k < 458689 then
        if k = 458687 then [⟨0,4,2,0,0,3,1,4⟩,⟨0,4,2,0,1,0,4,3⟩,⟨3,0,0,1,4,2,0,4⟩] else []
      else
        if k = 458689 then [⟨1,4,0,0,0,3,4,2⟩] else []
  else
    if k < 458695 then
      if k < 458693 then
        if k = 458691 then [⟨1,4,0,0,0,4,2,3⟩,⟨2,0,4,0,0,3,1,4⟩,⟨2,0,4,0,1,0,4,3⟩] else []
      else
        if k = 458693 then [⟨0,4,2,1,0,0,3,4⟩] else []
    else
      if k < 458697 then
        if k = 458695 then [⟨1,4,0,0,2,0,4,3⟩] else []
      else
        if k = 458697 then [⟨2,0,4,1,0,0,3,4⟩,⟨3,0,0,4,0,1,2,4⟩,⟨3,1,0,0,2,4,0,4⟩] else []

def index1475Part358 (k : ℕ) : List Row :=
  if k < 458713 then
    if k < 458707 then
      if k < 458703 then
        if k = 458701 then [⟨3,1,0,0,4,0,2,4⟩,⟨4,0,0,0,1,3,4,2⟩] else []
      else
        if k = 458703 then [⟨2,3,0,0,0,4,1,4⟩,⟨4,0,0,0,1,4,2,3⟩] else []
    else
      if k < 458709 then
        if k = 458707 then [⟨4,0,0,0,2,3,1,4⟩] else []
      else
        if k = 458709 then [⟨4,0,0,0,3,1,2,4⟩] else []
  else
    if k < 458717 then
      if k < 458715 then
        if k = 458713 then [⟨4,0,0,1,2,0,3,4⟩,⟨4,0,1,0,0,2,4,3⟩] else []
      else
        if k = 458715 then [⟨2,3,1,0,0,0,4,4⟩,⟨4,0,0,2,0,1,3,4⟩,⟨4,0,1,0,0,3,2,4⟩] else []
    else
      if k < 458719 then
        if k = 458717 then [⟨3,1,2,0,0,0,4,4⟩] else []
      else
        if k = 458719 then [⟨3,2,0,1,0,0,4,4⟩] else []

def index1475Part359 (k : ℕ) : List Row :=
  if k < 459660 then
    if k < 459654 then
      if k < 459652 then
        if k = 458723 then [⟨4,1,0,0,0,2,3,4⟩] else []
      else
        if k = 459652 then [⟨0,0,1,4,3,4,2,0⟩] else []
    else
      if k < 459656 then
        if k = 459654 then [⟨0,0,1,4,4,2,3,0⟩,⟨0,0,2,2,4,4,2,0⟩] else []
      else
        if k = 459656 then [⟨0,1,0,3,4,4,2,0⟩] else []
  else
    if k < 459666 then
      if k < 459662 then
        if k = 459660 then [⟨0,0,2,3,4,1,4,0⟩,⟨0,0,2,4,1,4,3,0⟩] else []
      else
        if k = 459662 then [⟨0,0,2,4,2,2,4,0⟩] else []
    else
      if k < 459668 then
        if k = 459666 then [⟨0,0,2,4,2,4,0,2⟩,⟨0,1,0,4,4,3,0,2⟩] else []
      else
        if k = 459668 then [⟨0,0,4,0,4,3,2,1⟩,⟨0,0,4,1,2,3,4,0⟩,⟨1,0,0,4,2,4,3,0⟩] else []

def index1475Part360 (k : ℕ) : List Row :=
  if k < 459680 then
    if k < 459674 then
      if k < 459672 then
        if k = 459670 then [⟨0,0,2,4,4,0,2,2⟩,⟨0,2,0,2,4,2,4,0⟩,⟨0,2,1,0,4,4,3,0⟩,⟨1,0,0,4,3,2,4,0⟩] else []
      else
        if k = 459672 then [⟨0,0,2,4,4,1,0,3⟩,⟨0,1,2,3,0,4,4,0⟩,⟨1,0,2,0,4,4,3,0⟩] else []
    else
      if k < 459678 then
        if k = 459674 then [⟨0,0,3,4,0,4,1,2⟩,⟨0,2,0,2,4,4,0,2⟩,⟨1,0,0,4,3,4,0,2⟩] else []
      else
        if k = 459678 then [⟨0,0,4,1,4,2,0,3⟩,⟨0,0,4,3,0,2,4,1⟩,⟨0,2,0,3,4,0,4,1⟩,⟨0,2,2,0,2,4,4,0⟩] else []
  else
    if k < 459686 then
      if k < 459684 then
        if k = 459680 then [⟨0,3,0,0,4,4,2,1⟩,⟨0,3,0,1,2,4,4,0⟩,⟨1,0,3,0,2,4,4,0⟩] else []
      else
        if k = 459684 then [⟨0,1,2,4,0,4,0,3⟩,⟨2,0,0,1,4,3,4,0⟩] else []
    else
      if k < 459688 then
        if k = 459686 then [⟨1,2,0,0,3,4,4,0⟩,⟨2,0,0,2,2,4,4,0⟩] else []
      else
        if k = 459688 then [⟨0,0,4,3,2,1,0,4⟩,⟨0,0,4,4,0,1,2,3⟩,⟨0,1,2,3,4,0,0,4⟩,⟨0,1,4,0,2,4,0,3⟩,⟨2,0,1,0,3,4,4,0⟩] else []

def index1475Part361 (k : ℕ) : List Row :=
  if k < 459704 then
    if k < 459698 then
      if k < 459696 then
        if k = 459692 then [⟨0,1,4,0,4,0,2,3⟩] else []
      else
        if k = 459696 then [⟨0,3,2,0,0,4,4,1⟩,⟨0,4,0,0,2,3,4,1⟩,⟨2,0,0,4,0,3,4,1⟩] else []
    else
      if k < 459702 then
        if k = 459698 then [⟨0,1,4,2,0,3,0,4⟩,⟨0,3,0,2,4,1,0,4⟩,⟨0,3,0,4,0,1,4,2⟩,⟨0,4,0,0,2,4,2,2⟩,⟨1,0,4,0,3,0,4,2⟩,⟨2,0,0,4,0,4,2,2⟩] else []
      else
        if k = 459702 then [⟨0,2,3,0,4,0,1,4⟩,⟨0,2,4,0,0,2,4,2⟩,⟨1,0,4,0,3,2,0,4⟩,⟨2,0,0,4,2,0,4,2⟩] else []
  else
    if k < 459708 then
      if k < 459706 then
        if k = 459704 then [⟨0,1,4,3,0,0,2,4⟩,⟨0,4,0,0,4,1,2,3⟩,⟨2,0,0,3,4,1,0,4⟩,⟨2,1,0,0,4,4,0,3⟩] else []
      else
        if k = 459706 then [⟨0,2,2,4,0,0,2,4⟩,⟨0,4,0,2,0,2,4,2⟩,⟨0,4,1,0,0,4,3,2⟩,⟨2,0,0,4,2,2,0,4⟩,⟨2,0,2,0,4,0,4,2⟩] else []
    else
      if k < 459710 then
        if k = 459708 then [⟨0,3,2,1,0,4,0,4⟩,⟨0,4,0,1,2,3,0,4⟩,⟨1,0,3,4,0,0,2,4⟩,⟨2,0,0,4,3,0,1,4⟩] else []
      else
        if k = 459710 then [⟨0,2,4,0,2,0,2,4⟩,⟨0,2,4,1,0,0,4,3⟩,⟨2,0,2,0,4,2,0,4⟩] else []

def index1475Part362 (k : ℕ) : List Row :=
  if k < 459724 then
    if k < 459720 then
      if k < 459716 then
        if k = 459714 then [⟨0,4,0,2,2,0,2,4⟩,⟨2,0,2,2,0,4,0,4⟩] else []
      else
        if k = 459716 then [⟨0,4,0,3,0,1,2,4⟩,⟨0,4,1,0,3,0,2,4⟩,⟨2,0,3,0,1,4,0,4⟩,⟨2,1,0,3,0,4,0,4⟩] else []
    else
      if k < 459722 then
        if k = 459720 then [⟨0,4,2,0,0,1,4,3⟩,⟨2,1,0,4,0,0,4,3⟩] else []
      else
        if k = 459722 then [⟨0,4,1,2,0,0,3,4⟩,⟨0,4,2,0,0,2,2,4⟩,⟨2,2,0,0,2,4,0,4⟩,⟨3,0,0,2,1,4,0,4⟩] else []
  else
    if k < 459728 then
      if k < 459726 then
        if k = 459724 then [⟨0,4,2,0,1,0,3,4⟩,⟨2,0,4,0,0,1,4,3⟩,⟨3,0,1,0,2,4,0,4⟩] else []
      else
        if k = 459726 then [⟨2,0,4,0,0,2,2,4⟩,⟨2,2,0,0,4,0,2,4⟩] else []
    else
      if k < 459732 then
        if k = 459728 then [⟨2,0,4,0,1,0,3,4⟩,⟨3,0,1,0,4,0,2,4⟩] else []
      else
        if k = 459732 then [⟨1,4,0,0,2,0,3,4⟩,⟨3,0,2,0,0,4,1,4⟩] else []

def index1475Part363 (k : ℕ) : List Row :=
  if k < 460683 then
    if k < 459744 then
      if k < 459742 then
        if k = 459740 then [⟨4,0,0,0,2,1,4,3⟩] else []
      else
        if k = 459742 then [⟨2,2,2,0,0,0,4,4⟩,⟨4,0,0,0,2,2,2,4⟩,⟨4,0,0,1,0,2,4,3⟩] else []
    else
      if k < 459750 then
        if k = 459744 then [⟨2,3,0,1,0,0,4,4⟩,⟨4,0,0,1,0,3,2,4⟩] else []
      else
        if k = 459750 then [⟨3,2,0,0,1,0,4,4⟩,⟨4,0,1,0,0,2,3,4⟩] else []
  else
    if k < 460695 then
      if k < 460693 then
        if k = 460683 then [⟨0,0,1,3,4,4,2,0⟩] else []
      else
        if k = 460693 then [⟨0,0,1,4,4,3,0,2⟩,⟨0,1,0,4,2,4,3,0⟩] else []
    else
      if k < 460697 then
        if k = 460695 then [⟨0,0,2,4,1,3,4,0⟩,⟨0,0,3,1,4,2,4,0⟩,⟨0,1,0,4,3,2,4,0⟩] else []
      else
        if k = 460697 then [⟨0,1,2,0,4,4,3,0⟩] else []

def index1475Part364 (k : ℕ) : List Row :=
  if k < 460707 then
    if k < 460703 then
      if k < 460701 then
        if k = 460699 then [⟨0,0,3,1,4,4,0,2⟩,⟨0,1,0,4,3,4,0,2⟩,⟨0,2,0,1,4,4,3,0⟩] else []
      else
        if k = 460701 then [⟨0,0,2,4,3,0,4,1⟩,⟨0,0,4,0,3,4,2,1⟩,⟨1,0,0,3,4,2,4,0⟩] else []
    else
      if k < 460705 then
        if k = 460703 then [⟨0,0,3,2,4,0,4,1⟩,⟨0,0,4,0,4,2,3,1⟩,⟨1,0,0,4,2,3,4,0⟩] else []
      else
        if k = 460705 then [⟨0,0,4,0,4,3,1,2⟩,⟨0,1,3,0,2,4,4,0⟩,⟨0,2,0,3,1,4,4,0⟩,⟨0,2,1,0,4,3,4,0⟩,⟨1,0,0,3,4,4,0,2⟩] else []
  else
    if k < 460713 then
      if k < 460711 then
        if k = 460707 then [⟨0,0,2,4,4,0,1,3⟩,⟨0,0,3,4,0,2,4,1⟩,⟨0,0,4,2,0,4,3,1⟩,⟨1,0,2,0,4,3,4,0⟩] else []
      else
        if k = 460711 then [⟨0,0,4,1,4,0,3,2⟩,⟨0,2,0,4,0,4,3,1⟩] else []
    else
      if k < 460717 then
        if k = 460713 then [⟨0,0,4,2,1,4,0,3⟩,⟨1,0,0,4,4,2,0,3⟩] else []
      else
        if k = 460717 then [⟨0,0,3,4,2,1,0,4⟩,⟨0,0,4,3,1,0,4,2⟩,⟨0,2,0,4,1,4,0,3⟩,⟨0,3,0,0,4,4,1,2⟩,⟨2,0,0,1,3,4,4,0⟩] else []

def index1475Part365 (k : ℕ) : List Row :=
  if k < 460729 then
    if k < 460723 then
      if k < 460721 then
        if k = 460719 then [⟨0,0,4,2,3,1,0,4⟩] else []
      else
        if k = 460721 then [⟨0,0,4,3,1,2,0,4⟩] else []
    else
      if k < 460727 then
        if k = 460723 then [⟨0,0,4,3,2,0,1,4⟩,⟨0,1,4,0,3,0,4,2⟩,⟨0,2,0,4,3,1,0,4⟩,⟨0,2,3,0,0,4,4,1⟩] else []
      else
        if k = 460727 then [⟨0,1,4,0,3,2,0,4⟩] else []
  else
    if k < 460733 then
      if k < 460731 then
        if k = 460729 then [⟨0,2,1,4,0,3,0,4⟩,⟨0,3,1,0,4,0,4,2⟩,⟨1,2,0,0,4,4,0,3⟩] else []
      else
        if k = 460731 then [⟨1,0,2,4,0,3,0,4⟩,⟨2,0,1,0,4,4,0,3⟩] else []
    else
      if k < 460735 then
        if k = 460733 then [⟨0,1,3,4,0,0,2,4⟩,⟨0,3,0,2,4,0,1,4⟩,⟨0,3,1,0,4,2,0,4⟩] else []
      else
        if k = 460735 then [⟨0,2,3,1,0,4,0,4⟩,⟨0,4,0,0,2,4,1,3⟩,⟨0,4,0,0,3,1,4,2⟩,⟨0,4,0,1,0,4,3,2⟩,⟨1,0,4,0,2,3,0,4⟩,⟨2,0,0,4,0,4,1,3⟩] else []

def index1475Part366 (k : ℕ) : List Row :=
  if k < 460745 then
    if k < 460741 then
      if k < 460739 then
        if k = 460737 then [⟨0,3,0,4,0,2,1,4⟩,⟨0,3,1,2,0,4,0,4⟩] else []
      else
        if k = 460739 then [⟨0,3,0,4,1,0,2,4⟩,⟨0,3,2,0,1,4,0,4⟩,⟨2,0,0,3,4,0,1,4⟩,⟨2,0,0,4,1,3,0,4⟩] else []
    else
      if k < 460743 then
        if k = 460741 then [⟨0,2,4,0,0,3,1,4⟩,⟨0,2,4,0,1,0,4,3⟩,⟨0,4,1,0,0,3,4,2⟩,⟨1,0,4,2,0,0,4,3⟩,⟨1,2,0,3,0,4,0,4⟩,⟨3,0,0,0,2,4,4,1⟩] else []
      else
        if k = 460743 then [⟨0,4,1,0,0,4,2,3⟩,⟨2,0,1,3,0,4,0,4⟩] else []
  else
    if k < 460751 then
      if k < 460747 then
        if k = 460745 then [⟨0,4,0,1,3,0,2,4⟩,⟨0,4,0,2,0,3,1,4⟩,⟨0,4,0,2,1,0,4,3⟩,⟨1,2,0,4,0,0,4,3⟩] else []
      else
        if k = 460747 then [⟨0,2,4,1,0,0,3,4⟩,⟨0,4,1,0,2,0,4,3⟩,⟨1,3,0,0,2,4,0,4⟩,⟨2,0,1,4,0,0,4,3⟩,⟨3,0,0,0,4,1,4,2⟩] else []
    else
      if k < 460753 then
        if k = 460751 then [⟨1,3,0,0,4,0,2,4⟩] else []
      else
        if k = 460753 then [⟨3,0,0,1,2,4,0,4⟩] else []

def index1475Part367 (k : ℕ) : List Row :=
  if k < 460767 then
    if k < 460761 then
      if k < 460759 then
        if k = 460757 then [⟨0,4,2,0,0,1,3,4⟩,⟨2,1,0,4,0,0,3,4⟩,⟨3,0,0,1,4,0,2,4⟩] else []
      else
        if k = 460759 then [⟨3,1,0,0,0,4,4,2⟩] else []
    else
      if k < 460763 then
        if k = 460761 then [⟨1,4,0,0,0,2,4,3⟩,⟨2,0,4,0,0,1,3,4⟩] else []
      else
        if k = 460763 then [⟨1,4,0,0,0,3,2,4⟩] else []
  else
    if k < 460773 then
      if k < 460769 then
        if k = 460767 then [⟨1,3,2,0,0,0,4,4⟩] else []
      else
        if k = 460769 then [⟨2,1,3,0,0,0,4,4⟩] else []
    else
      if k < 460775 then
        if k = 460773 then [⟨3,0,2,1,0,0,4,4⟩,⟨4,0,0,0,1,2,4,3⟩] else []
      else
        if k = 460775 then [⟨2,3,0,0,1,0,4,4⟩,⟨3,1,0,2,0,0,4,4⟩,⟨4,0,0,0,1,3,2,4⟩] else []

def index1475Part368 (k : ℕ) : List Row :=
  if k < 461722 then
    if k < 460783 then
      if k < 460779 then
        if k = 460777 then [⟨4,0,0,0,2,1,3,4⟩] else []
      else
        if k = 460779 then [⟨4,0,0,1,0,2,3,4⟩] else []
    else
      if k < 461720 then
        if k = 460783 then [⟨3,2,0,0,0,1,4,4⟩] else []
      else
        if k = 461720 then [⟨0,0,1,4,2,4,3,0⟩] else []
  else
    if k < 461726 then
      if k < 461724 then
        if k = 461722 then [⟨0,0,1,4,3,2,4,0⟩] else []
      else
        if k = 461724 then [⟨0,0,2,2,4,2,4,0⟩] else []
    else
      if k < 461728 then
        if k = 461726 then [⟨0,0,1,4,3,4,0,2⟩,⟨0,1,0,3,4,2,4,0⟩] else []
      else
        if k = 461728 then [⟨0,0,2,2,4,4,0,2⟩,⟨0,1,0,4,2,3,4,0⟩] else []

def index1475Part369 (k : ℕ) : List Row :=
  if k < 461738 then
    if k < 461734 then
      if k < 461732 then
        if k = 461730 then [⟨0,0,3,2,1,4,4,0⟩,⟨0,1,0,3,4,4,0,2⟩,⟨1,0,0,2,4,4,3,0⟩] else []
      else
        if k = 461732 then [⟨0,0,2,3,4,0,4,1⟩,⟨0,1,2,0,4,3,4,0⟩] else []
    else
      if k < 461736 then
        if k = 461734 then [⟨0,2,0,1,4,3,4,0⟩] else []
      else
        if k = 461736 then [⟨0,2,0,2,2,4,4,0⟩] else []
  else
    if k < 461742 then
      if k < 461740 then
        if k = 461738 then [⟨0,0,4,0,3,4,1,2⟩,⟨0,1,0,4,4,2,0,3⟩,⟨0,2,1,0,3,4,4,0⟩] else []
      else
        if k = 461740 then [⟨0,0,4,0,4,2,2,2⟩,⟨1,0,2,0,3,4,4,0⟩] else []
    else
      if k < 461744 then
        if k = 461742 then [⟨0,0,4,2,0,3,4,1⟩] else []
      else
        if k = 461744 then [⟨0,0,4,1,2,4,0,3⟩,⟨0,0,4,2,0,4,2,2⟩] else []

def index1475Part370 (k : ℕ) : List Row :=
  if k < 461754 then
    if k < 461750 then
      if k < 461748 then
        if k = 461746 then [⟨0,0,3,4,1,0,4,2⟩,⟨0,2,0,4,0,3,4,1⟩,⟨1,0,0,4,4,0,3,2⟩] else []
      else
        if k = 461748 then [⟨0,0,4,1,4,0,2,3⟩,⟨0,0,4,2,2,0,4,2⟩,⟨0,2,0,4,0,4,2,2⟩] else []
    else
      if k < 461752 then
        if k = 461750 then [⟨0,0,3,4,1,2,0,4⟩,⟨0,0,4,3,0,1,4,2⟩,⟨0,3,0,0,4,2,4,1⟩] else []
      else
        if k = 461752 then [⟨0,0,3,4,2,0,1,4⟩,⟨0,0,4,2,2,2,0,4⟩,⟨0,2,0,4,2,0,4,2⟩] else []
  else
    if k < 461758 then
      if k < 461756 then
        if k = 461754 then [⟨0,0,4,2,3,0,1,4⟩,⟨0,2,0,3,4,1,0,4⟩,⟨0,3,0,2,0,4,4,1⟩] else []
      else
        if k = 461756 then [⟨0,1,2,4,0,3,0,4⟩,⟨0,2,0,4,2,2,0,4⟩,⟨0,2,2,0,4,0,4,2⟩] else []
    else
      if k < 461760 then
        if k = 461758 then [⟨0,2,0,4,3,0,1,4⟩,⟨0,3,0,1,4,0,4,2⟩,⟨1,0,3,0,4,0,4,2⟩] else []
      else
        if k = 461760 then [⟨0,1,4,0,2,3,0,4⟩,⟨0,2,2,0,4,2,0,4⟩,⟨2,0,0,1,4,4,0,3⟩,⟨2,0,0,3,0,4,4,1⟩] else []

def index1475Part371 (k : ℕ) : List Row :=
  if k < 461770 then
    if k < 461766 then
      if k < 461764 then
        if k = 461762 then [⟨0,3,0,1,4,2,0,4⟩,⟨1,0,3,0,4,2,0,4⟩,⟨1,0,4,0,0,4,3,2⟩] else []
      else
        if k = 461764 then [⟨0,2,2,2,0,4,0,4⟩,⟨2,0,0,2,4,0,4,2⟩] else []
    else
      if k < 461768 then
        if k = 461766 then [⟨0,1,4,2,0,0,4,3⟩,⟨0,2,3,0,1,4,0,4⟩,⟨0,4,0,0,1,4,3,2⟩,⟨1,0,3,2,0,4,0,4⟩] else []
      else
        if k = 461768 then [⟨0,4,0,0,2,2,4,2⟩,⟨2,0,0,2,4,2,0,4⟩,⟨2,0,0,4,0,2,4,2⟩] else []
  else
    if k < 461774 then
      if k < 461772 then
        if k = 461770 then [⟨0,4,0,1,0,3,4,2⟩] else []
      else
        if k = 461772 then [⟨0,3,0,4,0,1,2,4⟩,⟨0,4,0,1,0,4,2,3⟩,⟨1,0,4,0,3,0,2,4⟩] else []
    else
      if k < 461776 then
        if k = 461774 then [⟨0,2,4,0,0,1,4,3⟩,⟨0,4,0,0,3,2,1,4⟩] else []
      else
        if k = 461776 then [⟨0,2,4,0,0,2,2,4⟩,⟨0,4,0,1,2,0,4,3⟩,⟨2,0,0,4,2,0,2,4⟩,⟨2,0,2,0,2,4,0,4⟩,⟨2,1,0,0,4,3,0,4⟩] else []

def index1475Part372 (k : ℕ) : List Row :=
  if k < 461786 then
    if k < 461782 then
      if k < 461780 then
        if k = 461778 then [⟨0,2,4,0,1,0,3,4⟩,⟨0,4,0,2,0,1,4,3⟩,⟨1,0,4,2,0,0,3,4⟩] else []
      else
        if k = 461780 then [⟨0,4,0,2,0,2,2,4⟩,⟨2,0,2,0,4,0,2,4⟩] else []
    else
      if k < 461784 then
        if k = 461782 then [⟨0,4,0,2,1,0,3,4⟩,⟨1,2,0,4,0,0,3,4⟩] else []
      else
        if k = 461784 then [⟨0,4,1,0,2,0,3,4⟩,⟨2,0,1,4,0,0,3,4⟩,⟨2,0,3,0,0,4,1,4⟩,⟨2,2,0,0,0,4,4,2⟩] else []
  else
    if k < 461794 then
      if k < 461790 then
        if k = 461786 then [⟨3,0,0,0,4,2,1,4⟩,⟨3,0,1,0,0,4,4,2⟩] else []
      else
        if k = 461790 then [⟨3,0,0,2,0,4,1,4⟩] else []
    else
      if k < 461798 then
        if k = 461794 then [⟨1,2,3,0,0,0,4,4⟩] else []
      else
        if k = 461798 then [⟨1,4,0,0,0,2,3,4⟩] else []

def index1475Part373 (k : ℕ) : List Row :=
  if k < 461810 then
    if k < 461804 then
      if k < 461802 then
        if k = 461800 then [⟨2,2,0,2,0,0,4,4⟩] else []
      else
        if k = 461802 then [⟨3,0,1,2,0,0,4,4⟩] else []
    else
      if k < 461808 then
        if k = 461804 then [⟨3,0,2,0,1,0,4,4⟩] else []
      else
        if k = 461808 then [⟨2,3,0,0,0,1,4,4⟩] else []
  else
    if k < 462755 then
      if k < 462753 then
        if k = 461810 then [⟨4,0,0,0,1,2,3,4⟩] else []
      else
        if k = 462753 then [⟨0,0,1,3,4,2,4,0⟩,⟨0,0,2,1,4,4,3,0⟩] else []
    else
      if k < 462757 then
        if k = 462755 then [⟨0,0,1,4,2,3,4,0⟩,⟨0,1,0,2,4,4,3,0⟩] else []
      else
        if k = 462757 then [⟨0,0,1,3,4,4,0,2⟩] else []

def index1475Part374 (k : ℕ) : List Row :=
  if k < 462769 then
    if k < 462765 then
      if k < 462761 then
        if k = 462759 then [⟨0,0,2,3,1,4,4,0⟩] else []
      else
        if k = 462761 then [⟨0,0,3,0,4,4,2,1⟩,⟨0,0,3,1,2,4,4,0⟩] else []
    else
      if k < 462767 then
        if k = 462765 then [⟨0,0,1,4,4,2,0,3⟩,⟨0,0,2,4,0,4,3,1⟩,⟨0,1,2,0,3,4,4,0⟩,⟨1,0,0,2,4,3,4,0⟩] else []
      else
        if k = 462767 then [⟨0,2,0,1,3,4,4,0⟩,⟨1,0,0,3,2,4,4,0⟩] else []
  else
    if k < 462775 then
      if k < 462771 then
        if k = 462769 then [⟨0,0,4,0,2,4,3,1⟩] else []
      else
        if k = 462771 then [⟨0,0,2,4,1,4,0,3⟩,⟨0,0,4,0,3,2,4,1⟩,⟨0,1,0,4,4,0,3,2⟩] else []
    else
      if k < 462777 then
        if k = 462775 then [⟨0,0,4,0,4,1,3,2⟩] else []
      else
        if k = 462777 then [⟨0,0,2,4,3,1,0,4⟩,⟨0,0,4,0,4,2,1,3⟩] else []

def index1475Part375 (k : ℕ) : List Row :=
  if k < 462787 then
    if k < 462783 then
      if k < 462781 then
        if k = 462779 then [⟨0,0,3,2,4,1,0,4⟩,⟨0,0,3,4,0,1,4,2⟩,⟨0,0,4,1,3,0,4,2⟩,⟨1,0,0,4,2,4,0,3⟩] else []
      else
        if k = 462781 then [⟨0,0,4,2,0,4,1,3⟩,⟨0,2,1,0,4,4,0,3⟩] else []
    else
      if k < 462785 then
        if k = 462783 then [⟨0,0,4,1,3,2,0,4⟩,⟨0,1,3,0,4,0,4,2⟩,⟨1,0,0,4,4,0,2,3⟩,⟨1,0,2,0,4,4,0,3⟩] else []
      else
        if k = 462785 then [⟨0,0,4,2,1,3,0,4⟩,⟨0,2,0,4,0,4,1,3⟩,⟨2,0,0,0,4,4,3,1⟩] else []
  else
    if k < 462791 then
      if k < 462789 then
        if k = 462787 then [⟨0,1,3,0,4,2,0,4⟩,⟨0,1,4,0,0,4,3,2⟩] else []
      else
        if k = 462789 then [⟨0,0,4,3,0,2,1,4⟩,⟨0,2,0,3,4,0,1,4⟩,⟨0,2,0,4,1,3,0,4⟩] else []
    else
      if k < 462793 then
        if k = 462791 then [⟨0,0,4,3,1,0,2,4⟩,⟨0,1,3,2,0,4,0,4⟩] else []
      else
        if k = 462793 then [⟨0,2,1,3,0,4,0,4⟩] else []

def index1475Part376 (k : ℕ) : List Row :=
  if k < 462803 then
    if k < 462799 then
      if k < 462797 then
        if k = 462795 then [⟨1,0,2,3,0,4,0,4⟩] else []
      else
        if k = 462797 then [⟨0,1,4,0,3,0,2,4⟩,⟨0,2,1,4,0,0,4,3⟩,⟨0,3,0,2,1,4,0,4⟩,⟨1,0,4,0,0,3,4,2⟩] else []
    else
      if k < 462801 then
        if k = 462799 then [⟨0,3,1,0,2,4,0,4⟩,⟨1,0,2,4,0,0,4,3⟩,⟨1,0,4,0,0,4,2,3⟩] else []
      else
        if k = 462801 then [⟨0,4,0,0,1,3,4,2⟩,⟨1,2,0,0,4,3,0,4⟩] else []
  else
    if k < 462809 then
      if k < 462807 then
        if k = 462803 then [⟨0,1,4,2,0,0,3,4⟩,⟨0,3,1,0,4,0,2,4⟩,⟨0,4,0,0,1,4,2,3⟩,⟨1,0,4,0,2,0,4,3⟩,⟨2,0,0,3,1,4,0,4⟩,⟨2,0,1,0,4,3,0,4⟩] else []
      else
        if k = 462807 then [⟨0,3,2,0,0,4,1,4⟩,⟨0,4,0,0,2,3,1,4⟩,⟨2,0,0,4,0,3,1,4⟩,⟨2,0,0,4,1,0,4,3⟩] else []
    else
      if k < 462811 then
        if k = 462809 then [⟨0,4,0,0,3,1,2,4⟩,⟨1,3,0,0,0,4,4,2⟩,⟨2,1,0,0,3,4,0,4⟩] else []
      else
        if k = 462811 then [⟨0,2,4,0,0,1,3,4⟩] else []

def index1475Part377 (k : ℕ) : List Row :=
  if k < 462833 then
    if k < 462821 then
      if k < 462815 then
        if k = 462813 then [⟨0,4,0,1,2,0,3,4⟩,⟨0,4,1,0,0,2,4,3⟩] else []
      else
        if k = 462815 then [⟨0,4,0,2,0,1,3,4⟩,⟨0,4,1,0,0,3,2,4⟩,⟨3,0,0,1,0,4,4,2⟩] else []
    else
      if k < 462825 then
        if k = 462821 then [⟨3,0,0,0,4,1,2,4⟩] else []
      else
        if k = 462825 then [⟨1,3,0,2,0,0,4,4⟩,⟨2,0,3,1,0,0,4,4⟩] else []
  else
    if k < 463782 then
      if k < 462837 then
        if k = 462833 then [⟨3,1,0,0,0,4,2,4⟩] else []
      else
        if k = 462837 then [⟨3,0,2,0,0,1,4,4⟩,⟨3,1,0,0,2,0,4,4⟩] else []
    else
      if k < 463784 then
        if k = 463782 then [⟨0,0,1,2,4,4,3,0⟩] else []
      else
        if k = 463784 then [⟨0,0,0,4,4,3,2,1⟩] else []

def index1475Part378 (k : ℕ) : List Row :=
  if k < 463800 then
    if k < 463792 then
      if k < 463790 then
        if k = 463788 then [⟨0,0,2,1,4,3,4,0⟩] else []
      else
        if k = 463790 then [⟨0,0,2,2,2,4,4,0⟩,⟨0,1,0,2,4,3,4,0⟩] else []
    else
      if k < 463798 then
        if k = 463792 then [⟨0,1,0,3,2,4,4,0⟩] else []
      else
        if k = 463798 then [⟨0,0,1,4,4,0,3,2⟩,⟨0,0,3,0,4,4,1,2⟩,⟨1,0,0,2,3,4,4,0⟩] else []
  else
    if k < 463804 then
      if k < 463802 then
        if k = 463800 then [⟨0,0,2,4,0,3,4,1⟩] else []
      else
        if k = 463802 then [⟨0,0,2,4,0,4,2,2⟩] else []
    else
      if k < 463806 then
        if k = 463804 then [⟨0,0,4,0,2,3,4,1⟩,⟨0,1,0,4,2,4,0,3⟩] else []
      else
        if k = 463806 then [⟨0,0,2,4,2,0,4,2⟩,⟨0,0,4,0,2,4,2,2⟩] else []

def index1475Part379 (k : ℕ) : List Row :=
  if k < 463816 then
    if k < 463812 then
      if k < 463810 then
        if k = 463808 then [⟨0,0,2,3,4,1,0,4⟩,⟨0,1,0,4,4,0,2,3⟩,⟨0,1,2,0,4,4,0,3⟩] else []
      else
        if k = 463810 then [⟨0,0,2,4,2,2,0,4⟩,⟨0,2,0,1,4,4,0,3⟩,⟨0,2,0,3,0,4,4,1⟩] else []
    else
      if k < 463814 then
        if k = 463812 then [⟨0,0,2,4,3,0,1,4⟩,⟨0,0,4,0,4,1,2,3⟩] else []
      else
        if k = 463814 then [⟨0,0,3,2,4,0,1,4⟩,⟨0,0,4,2,0,2,4,2⟩,⟨0,2,0,2,4,0,4,2⟩,⟨1,0,0,4,3,0,4,2⟩] else []
  else
    if k < 463820 then
      if k < 463818 then
        if k = 463816 then [⟨0,0,4,1,2,3,0,4⟩,⟨0,3,0,0,2,4,4,1⟩] else []
      else
        if k = 463818 then [⟨0,0,3,4,0,2,1,4⟩,⟨0,2,0,2,4,2,0,4⟩,⟨0,2,0,4,0,2,4,2⟩,⟨1,0,0,4,3,2,0,4⟩] else []
    else
      if k < 463822 then
        if k = 463820 then [⟨0,0,3,4,1,0,2,4⟩,⟨0,1,2,3,0,4,0,4⟩,⟨2,0,0,0,4,3,4,1⟩] else []
      else
        if k = 463822 then [⟨0,0,4,2,2,0,2,4⟩,⟨0,1,4,0,0,3,4,2⟩,⟨0,3,0,0,4,1,4,2⟩,⟨2,0,0,0,4,4,2,2⟩] else []

def index1475Part380 (k : ℕ) : List Row :=
  if k < 463832 then
    if k < 463828 then
      if k < 463826 then
        if k = 463824 then [⟨0,0,4,3,0,1,2,4⟩,⟨0,1,2,4,0,0,4,3⟩,⟨0,1,4,0,0,4,2,3⟩] else []
      else
        if k = 463826 then [⟨0,2,0,4,2,0,2,4⟩,⟨0,2,2,0,2,4,0,4⟩] else []
    else
      if k < 463830 then
        if k = 463828 then [⟨0,1,4,0,2,0,4,3⟩,⟨0,3,0,1,2,4,0,4⟩,⟨1,0,3,0,2,4,0,4⟩] else []
      else
        if k = 463830 then [⟨0,2,2,0,4,0,2,4⟩] else []
  else
    if k < 463836 then
      if k < 463834 then
        if k = 463832 then [⟨0,3,0,1,4,0,2,4⟩,⟨1,0,3,0,4,0,2,4⟩,⟨2,0,0,1,4,3,0,4⟩] else []
      else
        if k = 463834 then [⟨0,2,1,4,0,0,3,4⟩,⟨0,2,3,0,0,4,1,4⟩,⟨1,2,0,0,3,4,0,4⟩,⟨2,0,0,2,2,4,0,4⟩] else []
    else
      if k < 463838 then
        if k = 463836 then [⟨1,0,2,4,0,0,3,4⟩,⟨2,0,1,0,3,4,0,4⟩] else []
      else
        if k = 463838 then [⟨2,0,0,2,4,0,2,4⟩,⟨2,0,2,0,0,4,4,2⟩] else []

def index1475Part381 (k : ℕ) : List Row :=
  if k < 463848 then
    if k < 463844 then
      if k < 463842 then
        if k = 463840 then [⟨0,4,0,0,2,1,4,3⟩,⟨1,0,4,0,2,0,3,4⟩,⟨2,0,0,4,0,1,4,3⟩] else []
      else
        if k = 463842 then [⟨0,4,0,0,2,2,2,4⟩,⟨0,4,0,1,0,2,4,3⟩,⟨2,0,0,4,0,2,2,4⟩] else []
    else
      if k < 463846 then
        if k = 463844 then [⟨0,4,0,1,0,3,2,4⟩,⟨2,0,0,4,1,0,3,4⟩,⟨2,1,0,0,4,0,4,3⟩] else []
      else
        if k = 463846 then [⟨3,0,0,0,1,4,4,2⟩] else []
  else
    if k < 463852 then
      if k < 463850 then
        if k = 463848 then [⟨0,3,2,1,0,0,4,4⟩] else []
      else
        if k = 463850 then [⟨0,4,1,0,0,2,3,4⟩] else []
    else
      if k < 463854 then
        if k = 463852 then [⟨3,0,0,0,2,4,1,4⟩] else []
      else
        if k = 463854 then [⟨2,0,2,2,0,0,4,4⟩] else []

def index1475Part382 (k : ℕ) : List Row :=
  if k < 463864 then
    if k < 463860 then
      if k < 463858 then
        if k = 463856 then [⟨2,0,3,0,1,0,4,4⟩,⟨2,1,0,3,0,0,4,4⟩] else []
      else
        if k = 463858 then [⟨2,2,0,0,0,4,2,4⟩] else []
    else
      if k < 463862 then
        if k = 463860 then [⟨3,0,1,0,0,4,2,4⟩] else []
      else
        if k = 463862 then [⟨2,2,0,0,2,0,4,4⟩,⟨3,0,0,2,1,0,4,4⟩] else []
  else
    if k < 464819 then
      if k < 464817 then
        if k = 463864 then [⟨3,0,1,0,2,0,4,4⟩] else []
      else
        if k = 464817 then [⟨0,0,0,4,3,4,2,1⟩,⟨0,0,1,2,4,3,4,0⟩] else []
    else
      if k < 464821 then
        if k = 464819 then [⟨0,0,0,4,4,2,3,1⟩,⟨0,0,1,3,2,4,4,0⟩] else []
      else
        if k = 464821 then [⟨0,0,0,4,4,3,1,2⟩,⟨0,0,2,1,3,4,4,0⟩] else []

def index1475Part383 (k : ℕ) : List Row :=
  if k < 464841 then
    if k < 464835 then
      if k < 464831 then
        if k = 464823 then [⟨0,1,0,2,3,4,4,0⟩] else []
      else
        if k = 464831 then [⟨0,0,1,4,2,4,0,3⟩,⟨0,0,3,0,4,2,4,1⟩] else []
    else
      if k < 464839 then
        if k = 464835 then [⟨0,0,1,4,4,0,2,3⟩,⟨0,0,3,2,0,4,4,1⟩,⟨0,2,0,0,4,4,3,1⟩] else []
      else
        if k = 464839 then [⟨0,0,2,4,0,4,1,3⟩,⟨0,0,3,1,4,0,4,2⟩,⟨0,1,0,4,3,0,4,2⟩] else []
  else
    if k < 464845 then
      if k < 464843 then
        if k = 464841 then [⟨1,0,0,2,4,4,0,3⟩] else []
      else
        if k = 464843 then [⟨0,0,2,3,4,0,1,4⟩,⟨0,0,2,4,1,3,0,4⟩,⟨0,0,3,1,4,2,0,4⟩,⟨0,0,4,0,2,4,1,3⟩,⟨0,0,4,0,3,1,4,2⟩,⟨0,0,4,1,0,4,3,2⟩,⟨0,1,0,4,3,2,0,4⟩] else []
    else
      if k < 464849 then
        if k = 464845 then [⟨1,0,0,3,4,0,4,2⟩] else []
      else
        if k = 464849 then [⟨1,0,0,3,4,2,0,4⟩] else []

def index1475Part384 (k : ℕ) : List Row :=
  if k < 464859 then
    if k < 464855 then
      if k < 464853 then
        if k = 464851 then [⟨1,0,0,4,2,3,0,4⟩] else []
      else
        if k = 464853 then [⟨0,0,3,4,0,1,2,4⟩,⟨0,0,4,1,3,0,2,4⟩,⟨0,0,4,2,0,3,1,4⟩,⟨0,0,4,2,1,0,4,3⟩,⟨0,1,3,0,2,4,0,4⟩,⟨0,2,0,3,1,4,0,4⟩,⟨0,2,1,0,4,3,0,4⟩,⟨2,0,0,0,3,4,4,1⟩] else []
    else
      if k < 464857 then
        if k = 464855 then [⟨1,0,2,0,4,3,0,4⟩] else []
      else
        if k = 464857 then [⟨0,1,3,0,4,0,2,4⟩,⟨0,2,0,4,0,3,1,4⟩,⟨0,2,0,4,1,0,4,3⟩] else []
  else
    if k < 464865 then
      if k < 464861 then
        if k = 464859 then [⟨2,0,0,0,4,4,1,3⟩] else []
      else
        if k = 464861 then [⟨0,1,2,4,0,0,3,4⟩,⟨0,3,0,0,4,2,1,4⟩,⟨0,3,1,0,0,4,4,2⟩] else []
    else
      if k < 464869 then
        if k = 464865 then [⟨0,1,4,0,2,0,3,4⟩,⟨0,3,0,2,0,4,1,4⟩,⟨2,0,0,1,3,4,0,4⟩] else []
      else
        if k = 464869 then [⟨1,0,4,0,0,2,4,3⟩,⟨1,2,0,0,4,0,4,3⟩] else []

def index1475Part385 (k : ℕ) : List Row :=
  if k < 464879 then
    if k < 464875 then
      if k < 464873 then
        if k = 464871 then [⟨1,0,4,0,0,3,2,4⟩,⟨2,0,0,3,0,4,1,4⟩,⟨2,0,1,0,4,0,4,3⟩] else []
      else
        if k = 464873 then [⟨0,4,0,0,1,2,4,3⟩] else []
    else
      if k < 464877 then
        if k = 464875 then [⟨0,2,3,1,0,0,4,4⟩,⟨0,4,0,0,1,3,2,4⟩] else []
      else
        if k = 464877 then [⟨0,3,1,2,0,0,4,4⟩,⟨0,4,0,0,2,1,3,4⟩,⟨2,0,0,4,0,1,3,4⟩] else []
  else
    if k < 464883 then
      if k < 464881 then
        if k = 464879 then [⟨0,3,2,0,1,0,4,4⟩,⟨0,4,0,1,0,2,3,4⟩] else []
      else
        if k = 464881 then [⟨1,2,0,3,0,0,4,4⟩,⟨2,1,0,0,4,0,3,4⟩] else []
    else
      if k < 464887 then
        if k = 464883 then [⟨1,3,0,0,0,4,2,4⟩,⟨2,0,1,3,0,0,4,4⟩] else []
      else
        if k = 464887 then [⟨1,3,0,0,2,0,4,4⟩] else []

def index1475Part386 (k : ℕ) : List Row :=
  if k < 465848 then
    if k < 464895 then
      if k < 464893 then
        if k = 464889 then [⟨2,0,3,0,0,1,4,4⟩,⟨3,0,0,1,0,4,2,4⟩] else []
      else
        if k = 464893 then [⟨3,0,0,1,2,0,4,4⟩] else []
    else
      if k < 464903 then
        if k = 464895 then [⟨3,0,0,2,0,1,4,4⟩] else []
      else
        if k = 464903 then [⟨3,1,0,0,0,2,4,4⟩] else []
  else
    if k < 465854 then
      if k < 465850 then
        if k = 465848 then [⟨0,0,0,3,4,4,2,1⟩] else []
      else
        if k = 465850 then [⟨0,0,1,2,3,4,4,0⟩] else []
    else
      if k < 465856 then
        if k = 465854 then [⟨0,0,0,4,3,4,1,2⟩] else []
      else
        if k = 465856 then [⟨0,0,0,4,4,2,2,2⟩] else []

def index1475Part387 (k : ℕ) : List Row :=
  if k < 465872 then
    if k < 465868 then
      if k < 465866 then
        if k = 465864 then [⟨0,0,2,1,4,4,0,3⟩,⟨0,0,2,3,0,4,4,1⟩] else []
      else
        if k = 465866 then [⟨0,0,1,4,3,0,4,2⟩,⟨0,1,0,2,4,4,0,3⟩] else []
    else
      if k < 465870 then
        if k = 465868 then [⟨0,0,2,2,4,0,4,2⟩] else []
      else
        if k = 465870 then [⟨0,0,1,4,3,2,0,4⟩,⟨0,1,0,3,4,0,4,2⟩,⟨0,2,0,0,4,3,4,1⟩] else []
  else
    if k < 465876 then
      if k < 465874 then
        if k = 465872 then [⟨0,0,2,2,4,2,0,4⟩,⟨0,0,2,4,0,2,4,2⟩,⟨0,2,0,0,4,4,2,2⟩] else []
      else
        if k = 465874 then [⟨0,0,4,0,1,4,3,2⟩,⟨0,1,0,3,4,2,0,4⟩] else []
    else
      if k < 465878 then
        if k = 465876 then [⟨0,0,4,0,2,2,4,2⟩,⟨0,1,0,4,2,3,0,4⟩] else []
      else
        if k = 465878 then [⟨0,0,3,2,1,4,0,4⟩,⟨0,0,4,1,0,3,4,2⟩,⟨1,0,0,4,0,4,3,2⟩] else []

def index1475Part388 (k : ℕ) : List Row :=
  if k < 465888 then
    if k < 465884 then
      if k < 465882 then
        if k = 465880 then [⟨0,0,2,4,2,0,2,4⟩,⟨0,0,4,1,0,4,2,3⟩,⟨0,1,2,0,4,3,0,4⟩] else []
      else
        if k = 465882 then [⟨0,0,4,0,3,2,1,4⟩,⟨0,2,0,1,4,3,0,4⟩] else []
    else
      if k < 465886 then
        if k = 465884 then [⟨0,0,4,1,2,0,4,3⟩,⟨0,2,0,2,2,4,0,4⟩] else []
      else
        if k = 465886 then [⟨0,0,4,2,0,1,4,3⟩,⟨0,2,1,0,3,4,0,4⟩] else []
  else
    if k < 465892 then
      if k < 465890 then
        if k = 465888 then [⟨0,0,4,2,0,2,2,4⟩,⟨0,2,0,2,4,0,2,4⟩,⟨0,2,2,0,0,4,4,2⟩,⟨1,0,0,4,3,0,2,4⟩,⟨1,0,2,0,3,4,0,4⟩] else []
      else
        if k = 465890 then [⟨0,0,4,2,1,0,3,4⟩,⟨0,2,0,4,0,1,4,3⟩,⟨0,3,0,1,0,4,4,2⟩,⟨1,0,3,0,0,4,4,2⟩] else []
    else
      if k < 465894 then
        if k = 465892 then [⟨0,2,0,4,0,2,2,4⟩,⟨2,0,0,0,4,2,4,2⟩] else []
      else
        if k = 465894 then [⟨0,1,4,0,0,2,4,3⟩,⟨0,2,0,4,1,0,3,4⟩] else []

def index1475Part389 (k : ℕ) : List Row :=
  if k < 465908 then
    if k < 465904 then
      if k < 465900 then
        if k = 465896 then [⟨0,1,4,0,0,3,2,4⟩,⟨0,3,0,0,4,1,2,4⟩,⟨2,0,0,2,0,4,4,2⟩] else []
      else
        if k = 465900 then [⟨2,0,0,1,4,0,4,3⟩] else []
    else
      if k < 465906 then
        if k = 465904 then [⟨0,2,2,2,0,0,4,4⟩] else []
      else
        if k = 465906 then [⟨0,2,3,0,1,0,4,4⟩,⟨1,0,3,2,0,0,4,4⟩,⟨1,0,4,0,0,2,3,4⟩,⟨1,2,0,0,4,0,3,4⟩] else []
  else
    if k < 465912 then
      if k < 465910 then
        if k = 465908 then [⟨2,0,1,0,4,0,3,4⟩] else []
      else
        if k = 465910 then [⟨0,4,0,0,1,2,3,4⟩] else []
    else
      if k < 465916 then
        if k = 465912 then [⟨0,3,2,0,0,1,4,4⟩,⟨2,0,2,0,0,4,2,4⟩] else []
      else
        if k = 465916 then [⟨2,0,2,0,2,0,4,4⟩] else []

def index1475Part390 (k : ℕ) : List Row :=
  if k < 466887 then
    if k < 465930 then
      if k < 465928 then
        if k = 465920 then [⟨3,0,0,0,1,4,2,4⟩] else []
      else
        if k = 465928 then [⟨2,2,0,0,0,2,4,4⟩] else []
    else
      if k < 466885 then
        if k = 465930 then [⟨3,0,1,0,0,2,4,4⟩] else []
      else
        if k = 466885 then [⟨0,0,0,3,4,4,1,2⟩,⟨0,0,0,4,2,4,3,1⟩] else []
  else
    if k < 466891 then
      if k < 466889 then
        if k = 466887 then [⟨0,0,0,4,3,2,4,1⟩] else []
      else
        if k = 466889 then [⟨0,0,2,0,4,4,3,1⟩] else []
    else
      if k < 466893 then
        if k = 466891 then [⟨0,0,0,4,4,1,3,2⟩] else []
      else
        if k = 466893 then [⟨0,0,0,4,4,2,1,3⟩,⟨0,0,1,2,4,4,0,3⟩] else []

def index1475Part391 (k : ℕ) : List Row :=
  if k < 466909 then
    if k < 466903 then
      if k < 466901 then
        if k = 466897 then [⟨0,0,1,3,4,0,4,2⟩,⟨0,0,3,0,2,4,4,1⟩] else []
      else
        if k = 466901 then [⟨0,0,1,3,4,2,0,4⟩] else []
    else
      if k < 466907 then
        if k = 466903 then [⟨0,0,1,4,2,3,0,4⟩,⟨0,0,3,0,4,1,4,2⟩,⟨0,1,0,4,0,4,3,2⟩,⟨0,2,0,0,3,4,4,1⟩] else []
      else
        if k = 466907 then [⟨0,0,2,3,1,4,0,4⟩] else []
  else
    if k < 466913 then
      if k < 466911 then
        if k = 466909 then [⟨0,0,3,1,2,4,0,4⟩,⟨0,0,4,0,1,3,4,2⟩,⟨0,2,0,0,4,4,1,3⟩] else []
      else
        if k = 466911 then [⟨0,0,2,4,0,3,1,4⟩,⟨0,0,2,4,1,0,4,3⟩,⟨0,0,4,0,1,4,2,3⟩] else []
    else
      if k < 466915 then
        if k = 466913 then [⟨0,0,3,1,4,0,2,4⟩,⟨0,1,0,4,3,0,2,4⟩,⟨0,1,2,0,3,4,0,4⟩,⟨1,0,0,2,4,3,0,4⟩,⟨1,0,0,4,0,3,4,2⟩] else []
      else
        if k = 466915 then [⟨0,0,4,0,2,3,1,4⟩,⟨0,1,3,0,0,4,4,2⟩,⟨0,2,0,1,3,4,0,4⟩,⟨1,0,0,3,2,4,0,4⟩,⟨1,0,0,4,0,4,2,3⟩] else []

def index1475Part392 (k : ℕ) : List Row :=
  if k < 466927 then
    if k < 466921 then
      if k < 466919 then
        if k = 466917 then [⟨0,0,4,0,3,1,2,4⟩] else []
      else
        if k = 466919 then [⟨1,0,0,3,4,0,2,4⟩,⟨1,0,0,4,2,0,4,3⟩] else []
    else
      if k < 466923 then
        if k = 466921 then [⟨0,0,4,1,2,0,3,4⟩,⟨0,2,0,3,0,4,1,4⟩,⟨0,2,1,0,4,0,4,3⟩,⟨0,3,0,0,1,4,4,2⟩] else []
      else
        if k = 466923 then [⟨0,0,4,2,0,1,3,4⟩,⟨1,0,2,0,4,0,4,3⟩] else []
  else
    if k < 466933 then
      if k < 466931 then
        if k = 466927 then [⟨0,2,0,4,0,1,3,4⟩,⟨0,3,0,0,2,4,1,4⟩] else []
      else
        if k = 466931 then [⟨0,1,3,2,0,0,4,4⟩,⟨0,1,4,0,0,2,3,4⟩,⟨2,0,0,0,4,3,1,4⟩] else []
    else
      if k < 466935 then
        if k = 466933 then [⟨0,2,1,3,0,0,4,4⟩] else []
      else
        if k = 466935 then [⟨0,3,1,0,0,4,2,4⟩,⟨1,0,2,3,0,0,4,4⟩] else []

def index1475Part393 (k : ℕ) : List Row :=
  if k < 466953 then
    if k < 466943 then
      if k < 466939 then
        if k = 466937 then [⟨0,3,0,2,1,0,4,4⟩,⟨2,0,0,1,4,0,3,4⟩] else []
      else
        if k = 466939 then [⟨0,2,3,0,0,1,4,4⟩,⟨0,3,1,0,2,0,4,4⟩] else []
    else
      if k < 466949 then
        if k = 466943 then [⟨2,0,0,3,1,0,4,4⟩] else []
      else
        if k = 466949 then [⟨2,1,0,0,3,0,4,4⟩] else []
  else
    if k < 466959 then
      if k < 466957 then
        if k = 466953 then [⟨1,3,0,0,0,2,4,4⟩] else []
      else
        if k = 466957 then [⟨3,0,0,0,2,1,4,4⟩] else []
    else
      if k < 467918 then
        if k = 466959 then [⟨3,0,0,1,0,2,4,4⟩] else []
      else
        if k = 467918 then [⟨0,0,0,3,4,2,4,1⟩] else []

def index1475Part394 (k : ℕ) : List Row :=
  if k < 467928 then
    if k < 467924 then
      if k < 467922 then
        if k = 467920 then [⟨0,0,0,4,2,3,4,1⟩] else []
      else
        if k = 467922 then [⟨0,0,0,4,2,4,2,2⟩] else []
    else
      if k < 467926 then
        if k = 467924 then [⟨0,0,2,0,4,3,4,1⟩] else []
      else
        if k = 467926 then [⟨0,0,2,0,4,4,2,2⟩] else []
  else
    if k < 467936 then
      if k < 467930 then
        if k = 467928 then [⟨0,0,0,4,4,1,2,3⟩] else []
      else
        if k = 467930 then [⟨0,0,1,4,0,4,3,2⟩] else []
    else
      if k < 467938 then
        if k = 467936 then [⟨0,0,2,1,4,3,0,4⟩] else []
      else
        if k = 467938 then [⟨0,0,2,2,2,4,0,4⟩,⟨0,1,0,2,4,3,0,4⟩,⟨0,1,0,4,0,3,4,2⟩] else []

def index1475Part395 (k : ℕ) : List Row :=
  if k < 467948 then
    if k < 467944 then
      if k < 467942 then
        if k = 467940 then [⟨0,0,1,4,3,0,2,4⟩,⟨0,1,0,3,2,4,0,4⟩,⟨0,1,0,4,0,4,2,3⟩] else []
      else
        if k = 467942 then [⟨0,0,2,2,4,0,2,4⟩,⟨0,0,3,0,4,2,1,4⟩,⟨0,2,0,0,4,2,4,2⟩] else []
    else
      if k < 467946 then
        if k = 467944 then [⟨0,0,2,4,0,1,4,3⟩,⟨0,1,0,3,4,0,2,4⟩,⟨0,1,0,4,2,0,4,3⟩] else []
      else
        if k = 467946 then [⟨0,0,2,4,0,2,2,4⟩,⟨0,0,3,2,0,4,1,4⟩,⟨0,2,0,2,0,4,4,2⟩,⟨1,0,0,2,3,4,0,4⟩] else []
  else
    if k < 467952 then
      if k < 467950 then
        if k = 467948 then [⟨0,0,2,4,1,0,3,4⟩,⟨0,0,4,0,2,1,4,3⟩,⟨0,1,2,0,4,0,4,3⟩] else []
      else
        if k = 467950 then [⟨0,0,4,0,2,2,2,4⟩,⟨0,0,4,1,0,2,4,3⟩,⟨0,2,0,1,4,0,4,3⟩] else []
    else
      if k < 467956 then
        if k = 467952 then [⟨0,0,4,1,0,3,2,4⟩] else []
      else
        if k = 467956 then [⟨1,0,0,4,2,0,3,4⟩] else []

def index1475Part396 (k : ℕ) : List Row :=
  if k < 467966 then
    if k < 467962 then
      if k < 467960 then
        if k = 467958 then [⟨0,2,1,0,4,0,3,4⟩,⟨2,0,0,0,2,4,4,2⟩] else []
      else
        if k = 467960 then [⟨0,1,2,3,0,0,4,4⟩,⟨1,0,2,0,4,0,3,4⟩] else []
    else
      if k < 467964 then
        if k = 467962 then [⟨0,2,2,0,0,4,2,4⟩] else []
      else
        if k = 467964 then [⟨0,3,0,1,0,4,2,4⟩,⟨1,0,3,0,0,4,2,4⟩,⟨2,0,0,0,3,4,1,4⟩,⟨2,0,0,0,4,1,4,3⟩] else []
  else
    if k < 467970 then
      if k < 467968 then
        if k = 467966 then [⟨0,2,2,0,2,0,4,4⟩,⟨2,0,0,0,4,2,2,4⟩] else []
      else
        if k = 467968 then [⟨0,3,0,1,2,0,4,4⟩,⟨1,0,3,0,2,0,4,4⟩] else []
    else
      if k < 467974 then
        if k = 467970 then [⟨0,3,0,2,0,1,4,4⟩,⟨2,0,0,2,0,4,2,4⟩] else []
      else
        if k = 467974 then [⟨1,2,0,0,3,0,4,4⟩,⟨2,0,0,2,2,0,4,4⟩] else []

def index1475Part397 (k : ℕ) : List Row :=
  if k < 468957 then
    if k < 467990 then
      if k < 467982 then
        if k = 467976 then [⟨2,0,0,3,0,1,4,4⟩,⟨2,0,1,0,3,0,4,4⟩,⟨2,1,0,0,0,4,4,3⟩] else []
      else
        if k = 467982 then [⟨2,0,2,0,0,2,4,4⟩] else []
    else
      if k < 468947 then
        if k = 467990 then [⟨3,0,0,0,1,2,4,4⟩] else []
      else
        if k = 468947 then [⟨0,0,0,2,4,4,3,1⟩] else []
  else
    if k < 468963 then
      if k < 468959 then
        if k = 468957 then [⟨0,0,2,0,3,4,4,1⟩] else []
      else
        if k = 468959 then [⟨0,0,0,4,2,4,1,3⟩,⟨0,0,0,4,3,1,4,2⟩] else []
    else
      if k < 468965 then
        if k = 468963 then [⟨0,0,2,0,4,4,1,3⟩] else []
      else
        if k = 468965 then [⟨0,0,1,2,4,3,0,4⟩,⟨0,0,1,4,0,3,4,2⟩] else []

def index1475Part398 (k : ℕ) : List Row :=
  if k < 468977 then
    if k < 468971 then
      if k < 468969 then
        if k = 468967 then [⟨0,0,1,3,2,4,0,4⟩,⟨0,0,1,4,0,4,2,3⟩] else []
      else
        if k = 468969 then [⟨0,0,2,1,3,4,0,4⟩] else []
    else
      if k < 468975 then
        if k = 468971 then [⟨0,0,1,3,4,0,2,4⟩,⟨0,0,1,4,2,0,4,3⟩,⟨0,0,3,1,0,4,4,2⟩,⟨0,1,0,2,3,4,0,4⟩] else []
      else
        if k = 468975 then [⟨0,0,2,3,0,4,1,4⟩] else []
  else
    if k < 468983 then
      if k < 468981 then
        if k = 468977 then [⟨0,0,3,0,4,1,2,4⟩,⟨1,0,0,3,0,4,4,2⟩] else []
      else
        if k = 468981 then [⟨0,0,2,4,0,1,3,4⟩,⟨0,0,4,0,1,2,4,3⟩,⟨0,1,0,4,2,0,3,4⟩,⟨0,2,0,0,4,3,1,4⟩,⟨1,0,0,2,4,0,4,3⟩] else []
    else
      if k < 468985 then
        if k = 468983 then [⟨0,0,4,0,1,3,2,4⟩] else []
      else
        if k = 468985 then [⟨0,0,4,0,2,1,3,4⟩,⟨0,1,2,0,4,0,3,4⟩,⟨1,0,0,4,0,2,4,3⟩] else []

def index1475Part399 (k : ℕ) : List Row :=
  if k < 469001 then
    if k < 468993 then
      if k < 468989 then
        if k = 468987 then [⟨0,0,4,1,0,2,3,4⟩,⟨0,2,0,1,4,0,3,4⟩,⟨1,0,0,4,0,3,2,4⟩] else []
      else
        if k = 468989 then [⟨0,1,3,0,0,4,2,4⟩] else []
    else
      if k < 468995 then
        if k = 468993 then [⟨0,1,3,0,2,0,4,4⟩,⟨0,2,0,3,1,0,4,4⟩] else []
      else
        if k = 468995 then [⟨0,3,0,0,1,4,2,4⟩] else []
  else
    if k < 469005 then
      if k < 469003 then
        if k = 469001 then [⟨1,2,0,0,0,4,4,3⟩,⟨2,0,0,0,4,1,3,4⟩] else []
      else
        if k = 469003 then [⟨2,0,1,0,0,4,4,3⟩] else []
    else
      if k < 469013 then
        if k = 469005 then [⟨0,3,1,0,0,2,4,4⟩,⟨2,0,0,1,3,0,4,4⟩] else []
      else
        if k = 469013 then [⟨2,1,0,0,0,4,3,4⟩] else []

def index1475Part400 (k : ℕ) : List Row :=
  if k < 469996 then
    if k < 469990 then
      if k < 469984 then
        if k = 469982 then [⟨0,0,0,2,4,3,4,1⟩] else []
      else
        if k = 469984 then [⟨0,0,0,2,4,4,2,2⟩,⟨0,0,0,3,2,4,4,1⟩] else []
    else
      if k < 469992 then
        if k = 469990 then [⟨0,0,0,3,4,1,4,2⟩,⟨0,0,0,4,1,4,3,2⟩] else []
      else
        if k = 469992 then [⟨0,0,0,4,2,2,4,2⟩] else []
  else
    if k < 470000 then
      if k < 469998 then
        if k = 469996 then [⟨0,0,2,0,4,2,4,2⟩] else []
      else
        if k = 469998 then [⟨0,0,0,4,3,2,1,4⟩,⟨0,0,1,2,3,4,0,4⟩] else []
    else
      if k < 470002 then
        if k = 470000 then [⟨0,0,2,2,0,4,4,2⟩] else []
      else
        if k = 470002 then [⟨0,0,3,0,1,4,4,2⟩,⟨0,1,0,3,0,4,4,2⟩,⟨1,0,0,0,4,4,3,2⟩] else []

def index1475Part401 (k : ℕ) : List Row :=
  if k < 470012 then
    if k < 470008 then
      if k < 470006 then
        if k = 470004 then [⟨0,0,2,1,4,0,4,3⟩] else []
      else
        if k = 470006 then [⟨0,1,0,2,4,0,4,3⟩] else []
    else
      if k < 470010 then
        if k = 470008 then [⟨0,0,1,4,2,0,3,4⟩,⟨0,0,3,0,2,4,1,4⟩,⟨0,2,0,0,2,4,4,2⟩] else []
      else
        if k = 470010 then [⟨0,1,0,4,0,2,4,3⟩] else []
  else
    if k < 470016 then
      if k < 470014 then
        if k = 470012 then [⟨0,1,0,4,0,3,2,4⟩] else []
      else
        if k = 470014 then [⟨0,2,0,0,3,4,1,4⟩,⟨0,2,0,0,4,1,4,3⟩] else []
    else
      if k < 470018 then
        if k = 470016 then [⟨0,2,0,0,4,2,2,4⟩] else []
      else
        if k = 470018 then [⟨0,0,3,2,1,0,4,4⟩,⟨0,0,4,0,1,2,3,4⟩,⟨1,0,0,2,4,0,3,4⟩] else []

def index1475Part402 (k : ℕ) : List Row :=
  if k < 470028 then
    if k < 470024 then
      if k < 470022 then
        if k = 470020 then [⟨0,2,0,2,0,4,2,4⟩] else []
      else
        if k = 470022 then [⟨1,0,0,4,0,2,3,4⟩] else []
    else
      if k < 470026 then
        if k = 470024 then [⟨0,2,0,2,2,0,4,4⟩] else []
      else
        if k = 470026 then [⟨0,2,0,3,0,1,4,4⟩,⟨0,2,1,0,3,0,4,4⟩] else []
  else
    if k < 470034 then
      if k < 470032 then
        if k = 470028 then [⟨1,0,2,0,3,0,4,4⟩] else []
      else
        if k = 470032 then [⟨0,2,2,0,0,2,4,4⟩,⟨0,3,0,0,2,1,4,4⟩,⟨2,0,0,0,2,4,2,4⟩,⟨2,0,0,1,0,4,4,3⟩] else []
    else
      if k < 470038 then
        if k = 470034 then [⟨0,3,0,1,0,2,4,4⟩,⟨1,0,3,0,0,2,4,4⟩] else []
      else
        if k = 470038 then [⟨1,2,0,0,0,4,3,4⟩] else []

def index1475Part403 (k : ℕ) : List Row :=
  if k < 471025 then
    if k < 471015 then
      if k < 470048 then
        if k = 470040 then [⟨2,0,0,2,0,2,4,4⟩,⟨2,0,1,0,0,4,3,4⟩] else []
      else
        if k = 470048 then [⟨2,1,0,0,0,3,4,4⟩] else []
    else
      if k < 471021 then
        if k = 471015 then [⟨0,0,0,2,3,4,4,1⟩] else []
      else
        if k = 471021 then [⟨0,0,0,2,4,4,1,3⟩] else []
  else
    if k < 471029 then
      if k < 471027 then
        if k = 471025 then [⟨0,0,0,4,1,3,4,2⟩] else []
      else
        if k = 471027 then [⟨0,0,0,4,1,4,2,3⟩,⟨0,1,0,0,4,4,3,2⟩] else []
    else
      if k < 471031 then
        if k = 471029 then [⟨0,0,0,3,4,2,1,4⟩,⟨0,0,1,3,0,4,4,2⟩] else []
      else
        if k = 471031 then [⟨0,0,0,4,2,3,1,4⟩] else []

def index1475Part404 (k : ℕ) : List Row :=
  if k < 471041 then
    if k < 471037 then
      if k < 471035 then
        if k = 471033 then [⟨0,0,0,4,3,1,2,4⟩,⟨0,0,1,2,4,0,4,3⟩] else []
      else
        if k = 471035 then [⟨0,0,2,0,4,3,1,4⟩] else []
    else
      if k < 471039 then
        if k = 471037 then [⟨0,0,1,4,0,2,4,3⟩,⟨1,0,0,0,4,3,4,2⟩] else []
      else
        if k = 471039 then [⟨0,0,1,4,0,3,2,4⟩,⟨1,0,0,0,4,4,2,3⟩] else []
  else
    if k < 471045 then
      if k < 471043 then
        if k = 471041 then [⟨0,0,2,1,4,0,3,4⟩] else []
      else
        if k = 471043 then [⟨0,1,0,2,4,0,3,4⟩] else []
    else
      if k < 471047 then
        if k = 471045 then [⟨0,0,3,1,0,4,2,4⟩] else []
      else
        if k = 471047 then [⟨0,0,2,3,1,0,4,4⟩,⟨0,1,0,4,0,2,3,4⟩] else []

def index1475Part405 (k : ℕ) : List Row :=
  if k < 471059 then
    if k < 471053 then
      if k < 471051 then
        if k = 471049 then [⟨0,0,3,1,2,0,4,4⟩] else []
      else
        if k = 471051 then [⟨0,0,3,2,0,1,4,4⟩,⟨0,2,0,0,4,1,3,4⟩,⟨1,0,0,3,0,4,2,4⟩] else []
    else
      if k < 471055 then
        if k = 471053 then [⟨0,1,2,0,3,0,4,4⟩,⟨0,2,1,0,0,4,4,3⟩] else []
      else
        if k = 471055 then [⟨0,2,0,1,3,0,4,4⟩,⟨1,0,0,3,2,0,4,4⟩,⟨1,0,2,0,0,4,4,3⟩] else []
  else
    if k < 471065 then
      if k < 471063 then
        if k = 471059 then [⟨0,1,3,0,0,2,4,4⟩] else []
      else
        if k = 471063 then [⟨2,0,0,0,1,4,4,3⟩] else []
    else
      if k < 471069 then
        if k = 471065 then [⟨0,3,0,0,1,2,4,4⟩] else []
      else
        if k = 471069 then [⟨2,0,0,0,3,1,4,4⟩,⟨2,0,0,1,0,4,3,4⟩] else []

def index1475Part406 (k : ℕ) : List Row :=
  if k < 472064 then
    if k < 472054 then
      if k < 471075 then
        if k = 471073 then [⟨1,2,0,0,0,3,4,4⟩] else []
      else
        if k = 471075 then [⟨2,0,1,0,0,3,4,4⟩] else []
    else
      if k < 472062 then
        if k = 472054 then [⟨0,0,0,2,4,2,4,2⟩,⟨0,0,1,0,4,4,3,2⟩] else []
      else
        if k = 472062 then [⟨0,0,2,0,2,4,4,2⟩,⟨0,1,0,0,4,3,4,2⟩] else []
  else
    if k < 472068 then
      if k < 472066 then
        if k = 472064 then [⟨0,0,0,3,4,1,2,4⟩,⟨0,0,0,4,2,1,4,3⟩,⟨0,1,0,0,4,4,2,3⟩] else []
      else
        if k = 472066 then [⟨0,0,0,4,2,2,2,4⟩] else []
    else
      if k < 472070 then
        if k = 472068 then [⟨0,0,2,0,3,4,1,4⟩,⟨0,0,2,0,4,1,4,3⟩] else []
      else
        if k = 472070 then [⟨0,0,1,2,4,0,3,4⟩,⟨0,0,2,0,4,2,2,4⟩,⟨1,0,0,0,3,4,4,2⟩] else []

def index1475Part407 (k : ℕ) : List Row :=
  if k < 472082 then
    if k < 472078 then
      if k < 472076 then
        if k = 472074 then [⟨0,0,1,4,0,2,3,4⟩,⟨0,0,2,2,0,4,2,4⟩] else []
      else
        if k = 472076 then [⟨0,0,3,0,1,4,2,4⟩,⟨0,1,0,3,0,4,2,4⟩] else []
    else
      if k < 472080 then
        if k = 472078 then [⟨0,0,2,2,2,0,4,4⟩] else []
      else
        if k = 472080 then [⟨0,0,2,3,0,1,4,4⟩,⟨0,1,0,3,2,0,4,4⟩,⟨0,1,2,0,0,4,4,3⟩] else []
  else
    if k < 472090 then
      if k < 472086 then
        if k = 472082 then [⟨0,2,0,0,2,4,2,4⟩,⟨0,2,0,1,0,4,4,3⟩] else []
      else
        if k = 472086 then [⟨1,0,0,2,3,0,4,4⟩] else []
    else
      if k < 472092 then
        if k = 472090 then [⟨0,2,0,2,0,2,4,4⟩,⟨0,2,1,0,0,4,3,4⟩] else []
      else
        if k = 472092 then [⟨1,0,2,0,0,4,3,4⟩] else []

def index1475Part408 (k : ℕ) : List Row :=
  if k < 473089 then
    if k < 472104 then
      if k < 472102 then
        if k = 472100 then [⟨2,0,0,0,1,4,3,4⟩] else []
      else
        if k = 472102 then [⟨2,0,0,0,2,2,4,4⟩] else []
    else
      if k < 473083 then
        if k = 472104 then [⟨2,0,0,1,0,3,4,4⟩] else []
      else
        if k = 473083 then [⟨0,0,0,1,4,4,3,2⟩] else []
  else
    if k < 473093 then
      if k < 473091 then
        if k = 473089 then [⟨0,0,0,3,1,4,4,2⟩,⟨0,0,1,0,4,3,4,2⟩] else []
      else
        if k = 473091 then [⟨0,0,1,0,4,4,2,3⟩] else []
    else
      if k < 473095 then
        if k = 473093 then [⟨0,0,0,2,4,3,1,4⟩] else []
      else
        if k = 473095 then [⟨0,0,0,3,2,4,1,4⟩,⟨0,1,0,0,3,4,4,2⟩] else []

def index1475Part409 (k : ℕ) : List Row :=
  if k < 473105 then
    if k < 473101 then
      if k < 473099 then
        if k = 473097 then [⟨0,0,0,4,1,2,4,3⟩] else []
      else
        if k = 473099 then [⟨0,0,0,4,1,3,2,4⟩] else []
    else
      if k < 473103 then
        if k = 473101 then [⟨0,0,0,4,2,1,3,4⟩] else []
      else
        if k = 473103 then [⟨0,0,1,3,0,4,2,4⟩] else []
  else
    if k < 473109 then
      if k < 473107 then
        if k = 473105 then [⟨0,0,2,0,4,1,3,4⟩] else []
      else
        if k = 473107 then [⟨0,0,1,3,2,0,4,4⟩] else []
    else
      if k < 473111 then
        if k = 473109 then [⟨0,0,2,1,3,0,4,4⟩,⟨1,0,0,0,4,2,4,3⟩] else []
      else
        if k = 473111 then [⟨0,1,0,2,3,0,4,4⟩,⟨1,0,0,0,4,3,2,4⟩] else []

def index1475Part410 (k : ℕ) : List Row :=
  if k < 473121 then
    if k < 473117 then
      if k < 473115 then
        if k = 473113 then [⟨0,0,3,0,2,1,4,4⟩,⟨0,2,0,0,1,4,4,3⟩,⟨1,0,0,2,0,4,4,3⟩] else []
      else
        if k = 473115 then [⟨0,0,3,1,0,2,4,4⟩] else []
    else
      if k < 473119 then
        if k = 473117 then [⟨0,1,2,0,0,4,3,4⟩] else []
      else
        if k = 473119 then [⟨0,2,0,0,3,1,4,4⟩,⟨0,2,0,1,0,4,3,4⟩] else []
  else
    if k < 473127 then
      if k < 473125 then
        if k = 473121 then [⟨1,0,0,3,0,2,4,4⟩] else []
      else
        if k = 473125 then [⟨0,2,1,0,0,3,4,4⟩] else []
    else
      if k < 473135 then
        if k = 473127 then [⟨1,0,2,0,0,3,4,4⟩] else []
      else
        if k = 473135 then [⟨2,0,0,0,1,3,4,4⟩] else []

def index1475Part411 (k : ℕ) : List Row :=
  if k < 474128 then
    if k < 474122 then
      if k < 474120 then
        if k = 474118 then [⟨0,0,0,1,4,3,4,2⟩] else []
      else
        if k = 474120 then [⟨0,0,0,1,4,4,2,3⟩,⟨0,0,0,2,2,4,4,2⟩] else []
    else
      if k < 474126 then
        if k = 474122 then [⟨0,0,1,0,3,4,4,2⟩] else []
      else
        if k = 474126 then [⟨0,0,0,2,3,4,1,4⟩,⟨0,0,0,2,4,1,4,3⟩] else []
  else
    if k < 474136 then
      if k < 474134 then
        if k = 474128 then [⟨0,0,0,2,4,2,2,4⟩] else []
      else
        if k = 474134 then [⟨0,0,0,4,1,2,3,4⟩,⟨0,1,0,0,4,2,4,3⟩] else []
    else
      if k < 474138 then
        if k = 474136 then [⟨0,0,2,0,2,4,2,4⟩,⟨0,0,2,1,0,4,4,3⟩,⟨0,1,0,0,4,3,2,4⟩] else []
      else
        if k = 474138 then [⟨0,0,1,2,3,0,4,4⟩,⟨0,1,0,2,0,4,4,3⟩] else []

def index1475Part412 (k : ℕ) : List Row :=
  if k < 474154 then
    if k < 474150 then
      if k < 474146 then
        if k = 474144 then [⟨0,0,2,2,0,2,4,4⟩,⟨1,0,0,0,3,4,2,4⟩] else []
      else
        if k = 474146 then [⟨0,0,3,0,1,2,4,4⟩,⟨0,1,0,3,0,2,4,4⟩,⟨1,0,0,0,4,2,3,4⟩] else []
    else
      if k < 474152 then
        if k = 474150 then [⟨0,2,0,0,1,4,3,4⟩,⟨1,0,0,2,0,4,3,4⟩] else []
      else
        if k = 474152 then [⟨0,1,2,0,0,3,4,4⟩,⟨0,2,0,0,2,2,4,4⟩] else []
  else
    if k < 475161 then
      if k < 475151 then
        if k = 474154 then [⟨0,2,0,1,0,3,4,4⟩] else []
      else
        if k = 475151 then [⟨0,0,0,1,3,4,4,2⟩] else []
    else
      if k < 475163 then
        if k = 475161 then [⟨0,0,1,0,4,2,4,3⟩] else []
      else
        if k = 475163 then [⟨0,0,0,2,4,1,3,4⟩,⟨0,0,0,3,1,4,2,4⟩,⟨0,0,1,0,4,3,2,4⟩] else []

def index1475Part413 (k : ℕ) : List Row :=
  if k < 475173 then
    if k < 475169 then
      if k < 475167 then
        if k = 475165 then [⟨0,0,1,2,0,4,4,3⟩] else []
      else
        if k = 475167 then [⟨0,0,2,0,1,4,4,3⟩] else []
    else
      if k < 475171 then
        if k = 475169 then [⟨0,1,0,0,3,4,2,4⟩] else []
      else
        if k = 475171 then [⟨0,1,0,0,4,2,3,4⟩] else []
  else
    if k < 475185 then
      if k < 475175 then
        if k = 475173 then [⟨0,0,1,3,0,2,4,4⟩,⟨0,0,2,0,3,1,4,4⟩,⟨0,0,2,1,0,4,3,4⟩] else []
      else
        if k = 475175 then [⟨0,1,0,2,0,4,3,4⟩,⟨1,0,0,0,2,4,4,3⟩] else []
    else
      if k < 476190 then
        if k = 475185 then [⟨0,2,0,0,1,3,4,4⟩,⟨1,0,0,2,0,3,4,4⟩] else []
      else
        if k = 476190 then [⟨0,0,0,1,4,2,4,3⟩] else []

def index1475Part414 (k : ℕ) : List Row :=
  if k < 476200 then
    if k < 476196 then
      if k < 476194 then
        if k = 476192 then [⟨0,0,0,1,4,3,2,4⟩] else []
      else
        if k = 476194 then [⟨0,0,0,2,2,4,2,4⟩] else []
    else
      if k < 476198 then
        if k = 476196 then [⟨0,0,1,0,3,4,2,4⟩] else []
      else
        if k = 476198 then [⟨0,0,1,0,4,2,3,4⟩] else []
  else
    if k < 476204 then
      if k < 476202 then
        if k = 476200 then [⟨0,0,0,3,2,1,4,4⟩,⟨0,1,0,0,2,4,4,3⟩] else []
      else
        if k = 476202 then [⟨0,0,1,2,0,4,3,4⟩] else []
    else
      if k < 476206 then
        if k = 476204 then [⟨0,0,2,0,1,4,3,4⟩] else []
      else
        if k = 476206 then [⟨0,0,2,0,2,2,4,4⟩] else []

def index1475Part415 (k : ℕ) : List Row :=
  if k < 477225 then
    if k < 476212 then
      if k < 476210 then
        if k = 476208 then [⟨0,0,2,1,0,3,4,4⟩] else []
      else
        if k = 476210 then [⟨0,1,0,2,0,3,4,4⟩] else []
    else
      if k < 476214 then
        if k = 476212 then [⟨1,0,0,0,2,4,3,4⟩] else []
      else
        if k = 476214 then [⟨1,0,0,0,3,2,4,4⟩] else []
  else
    if k < 477231 then
      if k < 477227 then
        if k = 477225 then [⟨0,0,0,1,3,4,2,4⟩,⟨0,0,0,2,1,4,4,3⟩] else []
      else
        if k = 477227 then [⟨0,0,0,1,4,2,3,4⟩,⟨0,0,1,0,2,4,4,3⟩] else []
    else
      if k < 477233 then
        if k = 477231 then [⟨0,0,0,2,3,1,4,4⟩] else []
      else
        if k = 477233 then [⟨0,0,0,3,1,2,4,4⟩] else []

def index1475Part416 (k : ℕ) : List Row :=
  if k < 478262 then
    if k < 477247 then
      if k < 477239 then
        if k = 477237 then [⟨0,0,1,2,0,3,4,4⟩,⟨0,1,0,0,2,4,3,4⟩] else []
      else
        if k = 477239 then [⟨0,0,2,0,1,3,4,4⟩,⟨0,1,0,0,3,2,4,4⟩] else []
    else
      if k < 478256 then
        if k = 477247 then [⟨1,0,0,0,2,3,4,4⟩] else []
      else
        if k = 478256 then [⟨0,0,0,1,2,4,4,3⟩] else []
  else
    if k < 478266 then
      if k < 478264 then
        if k = 478262 then [⟨0,0,0,2,1,4,3,4⟩] else []
      else
        if k = 478264 then [⟨0,0,0,2,2,2,4,4⟩,⟨0,0,1,0,2,4,3,4⟩] else []
    else
      if k < 478272 then
        if k = 478266 then [⟨0,0,1,0,3,2,4,4⟩] else []
      else
        if k = 478272 then [⟨0,1,0,0,2,3,4,4⟩] else []

def index1475Part417 (k : ℕ) : List Row :=
  if k < 479297 then
    if k < 479295 then
      if k = 479293 then [⟨0,0,0,1,2,4,3,4⟩] else []
    else
      if k = 479295 then [⟨0,0,0,1,3,2,4,4⟩] else []
  else
    if k < 479299 then
      if k = 479297 then [⟨0,0,0,2,1,3,4,4⟩] else []
    else
      if k < 480328 then
        if k = 479299 then [⟨0,0,1,0,2,3,4,4⟩] else []
      else
        if k = 480328 then [⟨0,0,0,1,2,3,4,4⟩] else []

def index1475 (k : ℕ) : List Row :=
  if k < 427719 then
    if k < 248343 then
      if k < 236994 then
        if k < 66919 then
          if k < 49386 then
            if k < 42133 then
              if k < 37014 then
                if k < 31857 then
                  index1475Part0 k
                else
                  if k < 34950 then
                    index1475Part1 k
                  else
                    index1475Part2 k
              else
                if k < 39064 then
                  index1475Part3 k
                else
                  if k < 40113 then
                    index1475Part4 k
                  else
                    index1475Part5 k
            else
              if k < 45268 then
                if k < 43170 then
                  index1475Part6 k
                else
                  if k < 44223 then
                    index1475Part7 k
                  else
                    index1475Part8 k
              else
                if k < 47340 then
                  if k < 46305 then
                    index1475Part9 k
                  else
                    index1475Part10 k
                else
                  if k < 48373 then
                    index1475Part11 k
                  else
                    index1475Part12 k
          else
            if k < 55602 then
              if k < 52503 then
                if k < 50433 then
                  index1475Part13 k
                else
                  if k < 51484 then
                    index1475Part14 k
                  else
                    index1475Part15 k
              else
                if k < 53538 then
                  index1475Part16 k
                else
                  if k < 54571 then
                    index1475Part17 k
                  else
                    index1475Part18 k
            else
              if k < 59706 then
                if k < 57604 then
                  index1475Part19 k
                else
                  if k < 58659 then
                    index1475Part20 k
                  else
                    index1475Part21 k
              else
                if k < 62799 then
                  if k < 60745 then
                    index1475Part22 k
                  else
                    index1475Part23 k
                else
                  if k < 64845 then
                    index1475Part24 k
                  else
                    index1475Part25 k
        else
          if k < 231865 then
            if k < 227745 then
              if k < 225667 then
                if k < 70012 then
                  index1475Part26 k
                else
                  if k < 223617 then
                    index1475Part27 k
                  else
                    index1475Part28 k
              else
                if k < 226700 then
                  index1475Part29 k
                else
                  if k < 227725 then
                    index1475Part30 k
                  else
                    index1475Part31 k
            else
              if k < 229803 then
                if k < 228770 then
                  index1475Part32 k
                else
                  if k < 229783 then
                    index1475Part33 k
                  else
                    index1475Part34 k
              else
                if k < 230838 then
                  if k < 230816 then
                    index1475Part35 k
                  else
                    index1475Part36 k
                else
                  if k < 231841 then
                    index1475Part37 k
                  else
                    index1475Part38 k
          else
            if k < 233955 then
              if k < 232904 then
                if k < 231889 then
                  index1475Part39 k
                else
                  if k < 232886 then
                    index1475Part40 k
                  else
                    index1475Part41 k
              else
                if k < 233909 then
                  index1475Part42 k
                else
                  if k < 233925 then
                    index1475Part43 k
                  else
                    index1475Part44 k
            else
              if k < 234992 then
                if k < 234942 then
                  index1475Part45 k
                else
                  if k < 234960 then
                    index1475Part46 k
                  else
                    index1475Part47 k
              else
                if k < 235995 then
                  if k < 235977 then
                    index1475Part48 k
                  else
                    index1475Part49 k
                else
                  if k < 236017 then
                    index1475Part50 k
                  else
                    index1475Part51 k
      else
        if k < 243176 then
          if k < 240103 then
            if k < 238063 then
              if k < 237050 then
                if k < 237010 then
                  index1475Part52 k
                else
                  if k < 237030 then
                    index1475Part53 k
                  else
                    index1475Part54 k
              else
                if k < 238027 then
                  index1475Part55 k
                else
                  if k < 238043 then
                    index1475Part56 k
                  else
                    index1475Part57 k
            else
              if k < 239072 then
                if k < 238081 then
                  index1475Part58 k
                else
                  if k < 239054 then
                    index1475Part59 k
                  else
                    index1475Part60 k
              else
                if k < 239114 then
                  if k < 239092 then
                    index1475Part61 k
                  else
                    index1475Part62 k
                else
                  if k < 240083 then
                    index1475Part63 k
                  else
                    index1475Part64 k
          else
            if k < 241156 then
              if k < 241102 then
                if k < 240121 then
                  index1475Part65 k
                else
                  if k < 240137 then
                    index1475Part66 k
                  else
                    index1475Part67 k
              else
                if k < 241124 then
                  index1475Part68 k
                else
                  if k < 241140 then
                    index1475Part69 k
                  else
                    index1475Part70 k
            else
              if k < 242159 then
                if k < 241190 then
                  index1475Part71 k
                else
                  if k < 242143 then
                    index1475Part72 k
                  else
                    index1475Part73 k
              else
                if k < 242195 then
                  if k < 242177 then
                    index1475Part74 k
                  else
                    index1475Part75 k
                else
                  if k < 242213 then
                    index1475Part76 k
                  else
                    index1475Part77 k
        else
          if k < 245292 then
            if k < 244223 then
              if k < 243234 then
                if k < 243198 then
                  index1475Part78 k
                else
                  if k < 243216 then
                    index1475Part79 k
                  else
                    index1475Part80 k
              else
                if k < 244189 then
                  index1475Part81 k
                else
                  if k < 244207 then
                    index1475Part82 k
                  else
                    index1475Part83 k
            else
              if k < 244273 then
                if k < 244239 then
                  index1475Part84 k
                else
                  if k < 244255 then
                    index1475Part85 k
                  else
                    index1475Part86 k
              else
                if k < 245256 then
                  if k < 245240 then
                    index1475Part87 k
                  else
                    index1475Part88 k
                else
                  if k < 245276 then
                    index1475Part89 k
                  else
                    index1475Part90 k
          else
            if k < 246341 then
              if k < 246291 then
                if k < 246251 then
                  index1475Part91 k
                else
                  if k < 246273 then
                    index1475Part92 k
                  else
                    index1475Part93 k
              else
                if k < 246307 then
                  index1475Part94 k
                else
                  if k < 246323 then
                    index1475Part95 k
                  else
                    index1475Part96 k
            else
              if k < 247326 then
                if k < 247286 then
                  index1475Part97 k
                else
                  if k < 247310 then
                    index1475Part98 k
                  else
                    index1475Part99 k
              else
                if k < 247366 then
                  if k < 247342 then
                    index1475Part100 k
                  else
                    index1475Part101 k
                else
                  if k < 248327 then
                    index1475Part102 k
                  else
                    index1475Part103 k
    else
      if k < 258679 then
        if k < 253510 then
          if k < 250465 then
            if k < 249384 then
              if k < 248395 then
                if k < 248359 then
                  index1475Part104 k
                else
                  if k < 248377 then
                    index1475Part105 k
                  else
                    index1475Part106 k
              else
                if k < 249352 then
                  index1475Part107 k
                else
                  if k < 249368 then
                    index1475Part108 k
                  else
                    index1475Part109 k
            else
              if k < 250381 then
                if k < 249400 then
                  index1475Part110 k
                else
                  if k < 249418 then
                    index1475Part111 k
                  else
                    index1475Part112 k
              else
                if k < 250419 then
                  if k < 250403 then
                    index1475Part113 k
                  else
                    index1475Part114 k
                else
                  if k < 250441 then
                    index1475Part115 k
                  else
                    index1475Part116 k
          else
            if k < 252453 then
              if k < 251456 then
                if k < 251424 then
                  index1475Part117 k
                else
                  if k < 251440 then
                    index1475Part118 k
                  else
                    index1475Part119 k
              else
                if k < 251474 then
                  index1475Part120 k
                else
                  if k < 251492 then
                    index1475Part121 k
                  else
                    index1475Part122 k
            else
              if k < 252503 then
                if k < 252469 then
                  index1475Part123 k
                else
                  if k < 252485 then
                    index1475Part124 k
                  else
                    index1475Part125 k
              else
                if k < 253470 then
                  if k < 252521 then
                    index1475Part126 k
                  else
                    index1475Part127 k
                else
                  if k < 253492 then
                    index1475Part128 k
                  else
                    index1475Part129 k
        else
          if k < 256561 then
            if k < 254557 then
              if k < 254501 then
                if k < 253526 then
                  index1475Part130 k
                else
                  if k < 253550 then
                    index1475Part131 k
                  else
                    index1475Part132 k
              else
                if k < 254523 then
                  index1475Part133 k
                else
                  if k < 254541 then
                    index1475Part134 k
                  else
                    index1475Part135 k
            else
              if k < 255544 then
                if k < 254575 then
                  index1475Part136 k
                else
                  if k < 254591 then
                    index1475Part137 k
                  else
                    index1475Part138 k
              else
                if k < 255584 then
                  if k < 255564 then
                    index1475Part139 k
                  else
                    index1475Part140 k
                else
                  if k < 255600 then
                    index1475Part141 k
                  else
                    index1475Part142 k
          else
            if k < 257612 then
              if k < 256611 then
                if k < 256579 then
                  index1475Part143 k
                else
                  if k < 256595 then
                    index1475Part144 k
                  else
                    index1475Part145 k
              else
                if k < 256627 then
                  index1475Part146 k
                else
                  if k < 256645 then
                    index1475Part147 k
                  else
                    index1475Part148 k
            else
              if k < 257670 then
                if k < 257634 then
                  index1475Part149 k
                else
                  if k < 257652 then
                    index1475Part150 k
                  else
                    index1475Part151 k
              else
                if k < 258645 then
                  if k < 258627 then
                    index1475Part152 k
                  else
                    index1475Part153 k
                else
                  if k < 258663 then
                    index1475Part154 k
                  else
                    index1475Part155 k
      else
        if k < 265862 then
          if k < 261764 then
            if k < 259748 then
              if k < 259682 then
                if k < 258699 then
                  index1475Part156 k
                else
                  if k < 259660 then
                    index1475Part157 k
                  else
                    index1475Part158 k
              else
                if k < 259698 then
                  index1475Part159 k
                else
                  if k < 259714 then
                    index1475Part160 k
                  else
                    index1475Part161 k
            else
              if k < 260743 then
                if k < 260705 then
                  index1475Part162 k
                else
                  if k < 260727 then
                    index1475Part163 k
                  else
                    index1475Part164 k
              else
                if k < 261722 then
                  if k < 260759 then
                    index1475Part165 k
                  else
                    index1475Part166 k
                else
                  if k < 261742 then
                    index1475Part167 k
                  else
                    index1475Part168 k
          else
            if k < 263800 then
              if k < 262781 then
                if k < 261780 then
                  index1475Part169 k
                else
                  if k < 262757 then
                    index1475Part170 k
                  else
                    index1475Part171 k
              else
                if k < 262797 then
                  index1475Part172 k
                else
                  if k < 262819 then
                    index1475Part173 k
                  else
                    index1475Part174 k
            else
              if k < 263856 then
                if k < 263816 then
                  index1475Part175 k
                else
                  if k < 263836 then
                    index1475Part176 k
                  else
                    index1475Part177 k
              else
                if k < 264859 then
                  if k < 264841 then
                    index1475Part178 k
                  else
                    index1475Part179 k
                else
                  if k < 264881 then
                    index1475Part180 k
                  else
                    index1475Part181 k
        else
          if k < 271031 then
            if k < 267936 then
              if k < 266889 then
                if k < 265878 then
                  index1475Part182 k
                else
                  if k < 265900 then
                    index1475Part183 k
                  else
                    index1475Part184 k
              else
                if k < 266915 then
                  index1475Part185 k
                else
                  if k < 266941 then
                    index1475Part186 k
                  else
                    index1475Part187 k
            else
              if k < 268975 then
                if k < 267954 then
                  index1475Part188 k
                else
                  if k < 268951 then
                    index1475Part189 k
                  else
                    index1475Part190 k
              else
                if k < 269998 then
                  if k < 268995 then
                    index1475Part191 k
                  else
                    index1475Part192 k
                else
                  if k < 270024 then
                    index1475Part193 k
                  else
                    index1475Part194 k
          else
            if k < 277229 then
              if k < 273091 then
                if k < 271049 then
                  index1475Part195 k
                else
                  if k < 272072 then
                    index1475Part196 k
                  else
                    index1475Part197 k
              else
                if k < 274142 then
                  if k < 273111 then
                    index1475Part198 k
                  else
                    index1475Part199 k
                else
                  if k < 275179 then
                    index1475Part200 k
                  else
                    index1475Part201 k
            else
              if k < 424648 then
                if k < 422582 then
                  index1475Part202 k
                else
                  if k < 423621 then
                    index1475Part203 k
                  else
                    index1475Part204 k
              else
                if k < 425685 then
                  if k < 424664 then
                    index1475Part205 k
                  else
                    index1475Part206 k
                else
                  if k < 426708 then
                    index1475Part207 k
                  else
                    index1475Part208 k
  else
    if k < 451422 then
      if k < 442129 then
        if k < 435985 then
          if k < 431879 then
            if k < 429801 then
              if k < 428764 then
                if k < 427739 then
                  index1475Part209 k
                else
                  if k < 427755 then
                    index1475Part210 k
                  else
                    index1475Part211 k
              else
                if k < 428784 then
                  index1475Part212 k
                else
                  if k < 429785 then
                    index1475Part213 k
                  else
                    index1475Part214 k
            else
              if k < 430830 then
                if k < 429819 then
                  index1475Part215 k
                else
                  if k < 430812 then
                    index1475Part216 k
                  else
                    index1475Part217 k
              else
                if k < 431831 then
                  if k < 430846 then
                    index1475Part218 k
                  else
                    index1475Part219 k
                else
                  if k < 431859 then
                    index1475Part220 k
                  else
                    index1475Part221 k
          else
            if k < 433929 then
              if k < 432908 then
                if k < 432870 then
                  index1475Part222 k
                else
                  if k < 432890 then
                    index1475Part223 k
                  else
                    index1475Part224 k
              else
                if k < 432936 then
                  index1475Part225 k
                else
                  if k < 433911 then
                    index1475Part226 k
                  else
                    index1475Part227 k
            else
              if k < 434948 then
                if k < 433951 then
                  index1475Part228 k
                else
                  if k < 434926 then
                    index1475Part229 k
                  else
                    index1475Part230 k
              else
                if k < 434986 then
                  if k < 434964 then
                    index1475Part231 k
                  else
                    index1475Part232 k
                else
                  if k < 435963 then
                    index1475Part233 k
                  else
                    index1475Part234 k
        else
          if k < 439064 then
            if k < 437040 then
              if k < 436992 then
                if k < 436005 then
                  index1475Part235 k
                else
                  if k < 436025 then
                    index1475Part236 k
                  else
                    index1475Part237 k
              else
                if k < 437008 then
                  index1475Part238 k
                else
                  if k < 437024 then
                    index1475Part239 k
                  else
                    index1475Part240 k
            else
              if k < 438041 then
                if k < 437056 then
                  index1475Part241 k
                else
                  if k < 438023 then
                    index1475Part242 k
                  else
                    index1475Part243 k
              else
                if k < 438081 then
                  if k < 438057 then
                    index1475Part244 k
                  else
                    index1475Part245 k
                else
                  if k < 439048 then
                    index1475Part246 k
                  else
                    index1475Part247 k
          else
            if k < 440115 then
              if k < 439118 then
                if k < 439080 then
                  index1475Part248 k
                else
                  if k < 439096 then
                    index1475Part249 k
                  else
                    index1475Part250 k
              else
                if k < 440077 then
                  index1475Part251 k
                else
                  if k < 440097 then
                    index1475Part252 k
                  else
                    index1475Part253 k
            else
              if k < 441104 then
                if k < 440133 then
                  index1475Part254 k
                else
                  if k < 440155 then
                    index1475Part255 k
                  else
                    index1475Part256 k
              else
                if k < 441148 then
                  if k < 441126 then
                    index1475Part257 k
                  else
                    index1475Part258 k
                else
                  if k < 441168 then
                    index1475Part259 k
                  else
                    index1475Part260 k
      else
        if k < 446303 then
          if k < 444213 then
            if k < 443168 then
              if k < 442177 then
                if k < 442145 then
                  index1475Part261 k
                else
                  if k < 442161 then
                    index1475Part262 k
                  else
                    index1475Part263 k
              else
                if k < 442193 then
                  index1475Part264 k
                else
                  if k < 442213 then
                    index1475Part265 k
                  else
                    index1475Part266 k
            else
              if k < 443220 then
                if k < 443186 then
                  index1475Part267 k
                else
                  if k < 443202 then
                    index1475Part268 k
                  else
                    index1475Part269 k
              else
                if k < 443252 then
                  if k < 443236 then
                    index1475Part270 k
                  else
                    index1475Part271 k
                else
                  if k < 444197 then
                    index1475Part272 k
                  else
                    index1475Part273 k
          else
            if k < 445252 then
              if k < 444263 then
                if k < 444229 then
                  index1475Part274 k
                else
                  if k < 444245 then
                    index1475Part275 k
                  else
                    index1475Part276 k
              else
                if k < 445216 then
                  index1475Part277 k
                else
                  if k < 445236 then
                    index1475Part278 k
                  else
                    index1475Part279 k
            else
              if k < 445300 then
                if k < 445268 then
                  index1475Part280 k
                else
                  if k < 445284 then
                    index1475Part281 k
                  else
                    index1475Part282 k
              else
                if k < 446267 then
                  if k < 446243 then
                    index1475Part283 k
                  else
                    index1475Part284 k
                else
                  if k < 446287 then
                    index1475Part285 k
                  else
                    index1475Part286 k
        else
          if k < 448375 then
            if k < 447328 then
              if k < 447280 then
                if k < 446319 then
                  index1475Part287 k
                else
                  if k < 446335 then
                    index1475Part288 k
                  else
                    index1475Part289 k
              else
                if k < 447296 then
                  index1475Part290 k
                else
                  if k < 447312 then
                    index1475Part291 k
                  else
                    index1475Part292 k
            else
              if k < 447384 then
                if k < 447344 then
                  index1475Part293 k
                else
                  if k < 447362 then
                    index1475Part294 k
                  else
                    index1475Part295 k
              else
                if k < 448343 then
                  if k < 448325 then
                    index1475Part296 k
                  else
                    index1475Part297 k
                else
                  if k < 448359 then
                    index1475Part298 k
                  else
                    index1475Part299 k
          else
            if k < 449406 then
              if k < 449358 then
                if k < 448391 then
                  index1475Part300 k
                else
                  if k < 449336 then
                    index1475Part301 k
                  else
                    index1475Part302 k
              else
                if k < 449374 then
                  index1475Part303 k
                else
                  if k < 449390 then
                    index1475Part304 k
                  else
                    index1475Part305 k
            else
              if k < 450395 then
                if k < 449422 then
                  index1475Part306 k
                else
                  if k < 449448 then
                    index1475Part307 k
                  else
                    index1475Part308 k
              else
                if k < 450447 then
                  if k < 450427 then
                    index1475Part309 k
                  else
                    index1475Part310 k
                else
                  if k < 451400 then
                    index1475Part311 k
                  else
                    index1475Part312 k
    else
      if k < 460719 then
        if k < 455576 then
          if k < 453498 then
            if k < 452451 then
              if k < 451470 then
                if k < 451438 then
                  index1475Part313 k
                else
                  if k < 451454 then
                    index1475Part314 k
                  else
                    index1475Part315 k
              else
                if k < 451486 then
                  index1475Part316 k
                else
                  if k < 452433 then
                    index1475Part317 k
                  else
                    index1475Part318 k
            else
              if k < 452501 then
                if k < 452469 then
                  index1475Part319 k
                else
                  if k < 452485 then
                    index1475Part320 k
                  else
                    index1475Part321 k
              else
                if k < 453466 then
                  if k < 452517 then
                    index1475Part322 k
                  else
                    index1475Part323 k
                else
                  if k < 453482 then
                    index1475Part324 k
                  else
                    index1475Part325 k
          else
            if k < 454533 then
              if k < 453548 then
                if k < 453514 then
                  index1475Part326 k
                else
                  if k < 453530 then
                    index1475Part327 k
                  else
                    index1475Part328 k
              else
                if k < 453570 then
                  index1475Part329 k
                else
                  if k < 454513 then
                    index1475Part330 k
                  else
                    index1475Part331 k
            else
              if k < 454581 then
                if k < 454549 then
                  index1475Part332 k
                else
                  if k < 454565 then
                    index1475Part333 k
                  else
                    index1475Part334 k
              else
                if k < 455544 then
                  if k < 455524 then
                    index1475Part335 k
                  else
                    index1475Part336 k
                else
                  if k < 455560 then
                    index1475Part337 k
                  else
                    index1475Part338 k
        else
          if k < 457672 then
            if k < 456605 then
              if k < 455624 then
                if k < 455592 then
                  index1475Part339 k
                else
                  if k < 455608 then
                    index1475Part340 k
                  else
                    index1475Part341 k
              else
                if k < 456573 then
                  index1475Part342 k
                else
                  if k < 456589 then
                    index1475Part343 k
                  else
                    index1475Part344 k
            else
              if k < 457604 then
                if k < 456621 then
                  index1475Part345 k
                else
                  if k < 456643 then
                    index1475Part346 k
                  else
                    index1475Part347 k
              else
                if k < 457638 then
                  if k < 457622 then
                    index1475Part348 k
                  else
                    index1475Part349 k
                else
                  if k < 457656 then
                    index1475Part350 k
                  else
                    index1475Part351 k
          else
            if k < 458701 then
              if k < 458651 then
                if k < 457688 then
                  index1475Part352 k
                else
                  if k < 458635 then
                    index1475Part353 k
                  else
                    index1475Part354 k
              else
                if k < 458667 then
                  index1475Part355 k
                else
                  if k < 458683 then
                    index1475Part356 k
                  else
                    index1475Part357 k
            else
              if k < 459692 then
                if k < 458723 then
                  index1475Part358 k
                else
                  if k < 459670 then
                    index1475Part359 k
                  else
                    index1475Part360 k
              else
                if k < 459740 then
                  if k < 459714 then
                    index1475Part361 k
                  else
                    index1475Part362 k
                else
                  if k < 460699 then
                    index1475Part363 k
                  else
                    index1475Part364 k
      else
        if k < 466897 then
          if k < 463788 then
            if k < 461762 then
              if k < 460777 then
                if k < 460737 then
                  index1475Part365 k
                else
                  if k < 460757 then
                    index1475Part366 k
                  else
                    index1475Part367 k
              else
                if k < 461730 then
                  index1475Part368 k
                else
                  if k < 461746 then
                    index1475Part369 k
                  else
                    index1475Part370 k
            else
              if k < 462759 then
                if k < 461778 then
                  index1475Part371 k
                else
                  if k < 461800 then
                    index1475Part372 k
                  else
                    index1475Part373 k
              else
                if k < 462795 then
                  if k < 462779 then
                    index1475Part374 k
                  else
                    index1475Part375 k
                else
                  if k < 462813 then
                    index1475Part376 k
                  else
                    index1475Part377 k
          else
            if k < 464851 then
              if k < 463840 then
                if k < 463808 then
                  index1475Part378 k
                else
                  if k < 463824 then
                    index1475Part379 k
                  else
                    index1475Part380 k
              else
                if k < 463856 then
                  index1475Part381 k
                else
                  if k < 464823 then
                    index1475Part382 k
                  else
                    index1475Part383 k
            else
              if k < 465864 then
                if k < 464871 then
                  index1475Part384 k
                else
                  if k < 464889 then
                    index1475Part385 k
                  else
                    index1475Part386 k
              else
                if k < 465896 then
                  if k < 465880 then
                    index1475Part387 k
                  else
                    index1475Part388 k
                else
                  if k < 465920 then
                    index1475Part389 k
                  else
                    index1475Part390 k
        else
          if k < 471033 then
            if k < 467976 then
              if k < 467920 then
                if k < 466917 then
                  index1475Part391 k
                else
                  if k < 466937 then
                    index1475Part392 k
                  else
                    index1475Part393 k
              else
                if k < 467940 then
                  index1475Part394 k
                else
                  if k < 467958 then
                    index1475Part395 k
                  else
                    index1475Part396 k
            else
              if k < 469982 then
                if k < 468967 then
                  index1475Part397 k
                else
                  if k < 468987 then
                    index1475Part398 k
                  else
                    index1475Part399 k
              else
                if k < 470020 then
                  if k < 470004 then
                    index1475Part400 k
                  else
                    index1475Part401 k
                else
                  if k < 470040 then
                    index1475Part402 k
                  else
                    index1475Part403 k
          else
            if k < 474118 then
              if k < 472074 then
                if k < 471049 then
                  index1475Part404 k
                else
                  if k < 471073 then
                    index1475Part405 k
                  else
                    index1475Part406 k
              else
                if k < 473097 then
                  if k < 472100 then
                    index1475Part407 k
                  else
                    index1475Part408 k
                else
                  if k < 473113 then
                    index1475Part409 k
                  else
                    index1475Part410 k
            else
              if k < 476192 then
                if k < 474144 then
                  index1475Part411 k
                else
                  if k < 475165 then
                    index1475Part412 k
                  else
                    index1475Part413 k
              else
                if k < 477237 then
                  if k < 476208 then
                    index1475Part414 k
                  else
                    index1475Part415 k
                else
                  if k < 479293 then
                    index1475Part416 k
                  else
                    index1475Part417 k

private theorem coverage :
    (rowList 14 7 5 2).all (fun r => (index1475 (200000 * weight 14 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1475 {r : Row} (h : OnRow 14 7 5 2 r) :
    r ∈ index1475 (200000 * weight 14 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
