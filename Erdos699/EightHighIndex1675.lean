module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 16, row 7 with 5 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1675Part0 (k : ℕ) : List Row :=
  if k < 33909 then
    if k < 32862 then
      if k < 31835 then
        if k = 30810 then [⟨4,3,3,3,3,0,0,0⟩] else []
      else
        if k = 31835 then [⟨3,4,3,3,3,0,0,0⟩] else []
    else
      if k < 33891 then
        if k = 32862 then [⟨3,3,4,3,3,0,0,0⟩] else []
      else
        if k = 33891 then [⟨3,3,3,4,3,0,0,0⟩] else []
  else
    if k < 34934 then
      if k < 34922 then
        if k = 33909 then [⟨4,3,3,3,0,3,0,0⟩] else []
      else
        if k = 34922 then [⟨3,3,3,3,4,0,0,0⟩] else []
    else
      if k < 35961 then
        if k = 34934 then [⟨3,4,3,3,0,3,0,0⟩] else []
      else
        if k = 35961 then [⟨3,3,4,3,0,3,0,0⟩] else []

def index1675Part1 (k : ℕ) : List Row :=
  if k < 38039 then
    if k < 37014 then
      if k < 37002 then
        if k = 36990 then [⟨3,3,3,4,0,3,0,0⟩] else []
      else
        if k = 37002 then [⟨4,3,3,0,3,3,0,0⟩] else []
    else
      if k < 38027 then
        if k = 37014 then [⟨4,3,3,3,0,0,3,0⟩] else []
      else
        if k = 38027 then [⟨3,4,3,0,3,3,0,0⟩] else []
  else
    if k < 39066 then
      if k < 39054 then
        if k = 38039 then [⟨3,4,3,3,0,0,3,0⟩] else []
      else
        if k = 39054 then [⟨3,3,3,3,0,4,0,0⟩,⟨3,3,4,0,3,3,0,0⟩] else []
    else
      if k < 40089 then
        if k = 39066 then [⟨3,3,4,3,0,0,3,0⟩] else []
      else
        if k = 40089 then [⟨4,3,0,3,3,3,0,0⟩] else []

def index1675Part2 (k : ℕ) : List Row :=
  if k < 41132 then
    if k < 40125 then
      if k < 40107 then
        if k = 40095 then [⟨3,3,3,4,0,0,3,0⟩] else []
      else
        if k = 40107 then [⟨4,3,3,0,3,0,3,0⟩] else []
    else
      if k < 41114 then
        if k = 40125 then [⟨4,3,3,3,0,0,0,3⟩] else []
      else
        if k = 41114 then [⟨3,3,3,0,4,3,0,0⟩,⟨3,4,0,3,3,3,0,0⟩] else []
  else
    if k < 42147 then
      if k < 41150 then
        if k = 41132 then [⟨3,4,3,0,3,0,3,0⟩] else []
      else
        if k = 41150 then [⟨3,4,3,3,0,0,0,3⟩] else []
    else
      if k < 42159 then
        if k = 42147 then [⟨3,3,3,0,3,4,0,0⟩] else []
      else
        if k = 42159 then [⟨3,3,4,0,3,0,3,0⟩] else []

def index1675Part3 (k : ℕ) : List Row :=
  if k < 43218 then
    if k < 43194 then
      if k < 43170 then
        if k = 42177 then [⟨3,3,4,3,0,0,0,3⟩] else []
      else
        if k = 43170 then [⟨3,3,0,4,3,3,0,0⟩,⟨4,0,3,3,3,3,0,0⟩] else []
    else
      if k < 43206 then
        if k = 43194 then [⟨3,3,3,3,0,0,4,0⟩,⟨4,3,0,3,3,0,3,0⟩] else []
      else
        if k = 43206 then [⟨3,3,3,4,0,0,0,3⟩,⟨4,3,3,0,0,3,3,0⟩] else []
  else
    if k < 44219 then
      if k < 44201 then
        if k = 43218 then [⟨4,3,3,0,3,0,0,3⟩] else []
      else
        if k = 44201 then [⟨3,3,0,3,4,3,0,0⟩] else []
    else
      if k < 44231 then
        if k = 44219 then [⟨3,3,3,0,4,0,3,0⟩,⟨3,4,0,3,3,0,3,0⟩] else []
      else
        if k = 44231 then [⟨3,4,3,0,0,3,3,0⟩] else []

def index1675Part4 (k : ℕ) : List Row :=
  if k < 45270 then
    if k < 45234 then
      if k < 45222 then
        if k = 44243 then [⟨3,4,3,0,3,0,0,3⟩] else []
      else
        if k = 45222 then [⟨3,0,4,3,3,3,0,0⟩] else []
    else
      if k < 45258 then
        if k = 45234 then [⟨3,3,0,3,3,4,0,0⟩] else []
      else
        if k = 45258 then [⟨3,3,4,0,0,3,3,0⟩] else []
  else
    if k < 46275 then
      if k < 46251 then
        if k = 45270 then [⟨3,3,4,0,3,0,0,3⟩] else []
      else
        if k = 46251 then [⟨3,0,3,4,3,3,0,0⟩] else []
    else
      if k < 46287 then
        if k = 46275 then [⟨3,3,0,4,3,0,3,0⟩,⟨4,0,3,3,3,0,3,0⟩] else []
      else
        if k = 46287 then [⟨3,3,3,0,3,0,4,0⟩] else []

def index1675Part5 (k : ℕ) : List Row :=
  if k < 47282 then
    if k < 46317 then
      if k < 46305 then
        if k = 46293 then [⟨4,3,0,3,0,3,3,0⟩] else []
      else
        if k = 46305 then [⟨4,3,0,3,3,0,0,3⟩] else []
    else
      if k < 47270 then
        if k = 46317 then [⟨4,3,3,0,0,3,0,3⟩] else []
      else
        if k = 47270 then [⟨0,4,3,3,3,3,0,0⟩] else []
  else
    if k < 47318 then
      if k < 47306 then
        if k = 47282 then [⟨3,0,3,3,4,3,0,0⟩] else []
      else
        if k = 47306 then [⟨3,3,0,3,4,0,3,0⟩] else []
    else
      if k < 47330 then
        if k = 47318 then [⟨3,4,0,3,0,3,3,0⟩] else []
      else
        if k = 47330 then [⟨3,3,3,0,4,0,0,3⟩,⟨3,4,0,3,3,0,0,3⟩] else []

def index1675Part6 (k : ℕ) : List Row :=
  if k < 48351 then
    if k < 48315 then
      if k < 48297 then
        if k = 47342 then [⟨3,3,3,3,0,0,0,4⟩,⟨3,4,3,0,0,3,0,3⟩] else []
      else
        if k = 48297 then [⟨0,3,4,3,3,3,0,0⟩] else []
    else
      if k < 48327 then
        if k = 48315 then [⟨3,0,3,3,3,4,0,0⟩] else []
      else
        if k = 48327 then [⟨3,0,4,3,3,0,3,0⟩] else []
  else
    if k < 49326 then
      if k < 48369 then
        if k = 48351 then [⟨3,3,3,0,0,4,3,0⟩] else []
      else
        if k = 48369 then [⟨3,3,4,0,0,3,0,3⟩] else []
    else
      if k < 49356 then
        if k = 49326 then [⟨0,3,3,4,3,3,0,0⟩] else []
      else
        if k = 49356 then [⟨3,0,3,4,3,0,3,0⟩] else []

def index1675Part7 (k : ℕ) : List Row :=
  if k < 50357 then
    if k < 49404 then
      if k < 49386 then
        if k = 49374 then [⟨3,3,0,3,3,0,4,0⟩,⟨3,3,0,4,0,3,3,0⟩,⟨4,0,3,3,0,3,3,0⟩] else []
      else
        if k = 49386 then [⟨3,3,0,4,3,0,0,3⟩,⟨3,3,3,0,0,3,4,0⟩,⟨4,0,3,3,3,0,0,3⟩,⟨4,3,0,0,3,3,3,0⟩] else []
    else
      if k < 49422 then
        if k = 49404 then [⟨4,3,0,3,0,3,0,3⟩] else []
      else
        if k = 49422 then [⟨4,3,3,0,0,0,3,3⟩] else []
  else
    if k < 50387 then
      if k < 50375 then
        if k = 50357 then [⟨0,3,3,3,4,3,0,0⟩] else []
      else
        if k = 50375 then [⟨0,4,3,3,3,0,3,0⟩] else []
    else
      if k < 50411 then
        if k = 50387 then [⟨3,0,3,3,4,0,3,0⟩] else []
      else
        if k = 50411 then [⟨3,4,0,0,3,3,3,0⟩] else []

def index1675Part8 (k : ℕ) : List Row :=
  if k < 51390 then
    if k < 50435 then
      if k < 50429 then
        if k = 50417 then [⟨3,3,0,3,4,0,0,3⟩] else []
      else
        if k = 50429 then [⟨3,4,0,3,0,3,0,3⟩] else []
    else
      if k < 50447 then
        if k = 50435 then [⟨3,3,3,0,3,0,0,4⟩] else []
      else
        if k = 50447 then [⟨3,4,3,0,0,0,3,3⟩] else []
  else
    if k < 51426 then
      if k < 51402 then
        if k = 51390 then [⟨0,3,3,3,3,4,0,0⟩] else []
      else
        if k = 51402 then [⟨0,3,4,3,3,0,3,0⟩] else []
    else
      if k < 51438 then
        if k = 51426 then [⟨3,0,4,3,0,3,3,0⟩] else []
      else
        if k = 51438 then [⟨3,0,4,3,3,0,0,3⟩,⟨3,3,0,3,0,4,3,0⟩] else []

def index1675Part9 (k : ℕ) : List Row :=
  if k < 52467 then
    if k < 52431 then
      if k < 51474 then
        if k = 51462 then [⟨3,3,3,0,0,4,0,3⟩] else []
      else
        if k = 51474 then [⟨3,3,4,0,0,0,3,3⟩] else []
    else
      if k < 52455 then
        if k = 52431 then [⟨0,3,3,4,3,0,3,0⟩] else []
      else
        if k = 52455 then [⟨3,0,3,3,3,0,4,0⟩,⟨3,0,3,4,0,3,3,0⟩] else []
  else
    if k < 52485 then
      if k < 52473 then
        if k = 52467 then [⟨3,0,3,4,3,0,0,3⟩,⟨4,0,3,0,3,3,3,0⟩] else []
      else
        if k = 52473 then [⟨3,3,0,3,0,3,4,0⟩] else []
    else
      if k < 52497 then
        if k = 52485 then [⟨3,3,0,4,0,3,0,3⟩,⟨4,0,3,3,0,3,0,3⟩] else []
      else
        if k = 52497 then [⟨4,3,0,0,3,3,0,3⟩] else []

def index1675Part10 (k : ℕ) : List Row :=
  if k < 53498 then
    if k < 53474 then
      if k < 53462 then
        if k = 52509 then [⟨4,3,0,3,0,0,3,3⟩] else []
      else
        if k = 53462 then [⟨0,3,3,3,4,0,3,0⟩] else []
    else
      if k < 53486 then
        if k = 53474 then [⟨0,4,3,3,0,3,3,0⟩] else []
      else
        if k = 53486 then [⟨0,4,3,3,3,0,0,3⟩] else []
  else
    if k < 53534 then
      if k < 53522 then
        if k = 53498 then [⟨3,0,3,3,4,0,0,3⟩,⟨3,3,0,0,4,3,3,0⟩] else []
      else
        if k = 53522 then [⟨3,3,0,3,3,0,0,4⟩,⟨3,4,0,0,3,3,0,3⟩] else []
    else
      if k < 54501 then
        if k = 53534 then [⟨3,3,3,0,0,3,0,4⟩,⟨3,4,0,3,0,0,3,3⟩] else []
      else
        if k = 54501 then [⟨0,3,4,3,0,3,3,0⟩] else []

def index1675Part11 (k : ℕ) : List Row :=
  if k < 54549 then
    if k < 54531 then
      if k < 54519 then
        if k = 54513 then [⟨0,3,4,3,3,0,0,3⟩] else []
      else
        if k = 54519 then [⟨3,0,3,3,0,4,3,0⟩,⟨3,0,4,0,3,3,3,0⟩] else []
    else
      if k < 54537 then
        if k = 54531 then [⟨3,3,0,0,3,4,3,0⟩] else []
      else
        if k = 54537 then [⟨3,0,4,3,0,3,0,3⟩] else []
  else
    if k < 55542 then
      if k < 55530 then
        if k = 54549 then [⟨3,3,0,3,0,4,0,3⟩] else []
      else
        if k = 55530 then [⟨0,3,3,3,3,0,4,0⟩,⟨0,3,3,4,0,3,3,0⟩] else []
    else
      if k < 55554 then
        if k = 55542 then [⟨0,3,3,4,3,0,0,3⟩] else []
      else
        if k = 55554 then [⟨3,0,3,3,0,3,4,0⟩,⟨4,0,0,3,3,3,3,0⟩] else []

def index1675Part12 (k : ℕ) : List Row :=
  if k < 56567 then
    if k < 55590 then
      if k < 55578 then
        if k = 55566 then [⟨3,0,3,4,0,3,0,3⟩,⟨3,3,0,0,3,3,4,0⟩] else []
      else
        if k = 55578 then [⟨4,0,3,0,3,3,0,3⟩] else []
    else
      if k < 55602 then
        if k = 55590 then [⟨3,3,0,4,0,0,3,3⟩,⟨4,0,3,3,0,0,3,3⟩] else []
      else
        if k = 55602 then [⟨3,3,3,0,0,0,4,3⟩,⟨4,3,0,0,3,0,3,3⟩] else []
  else
    if k < 56579 then
      if k < 56573 then
        if k = 56567 then [⟨0,4,3,0,3,3,3,0⟩] else []
      else
        if k = 56573 then [⟨0,3,3,3,4,0,0,3⟩] else []
    else
      if k < 56585 then
        if k = 56579 then [⟨3,0,3,0,4,3,3,0⟩] else []
      else
        if k = 56585 then [⟨0,4,3,3,0,3,0,3⟩] else []

def index1675Part13 (k : ℕ) : List Row :=
  if k < 56639 then
    if k < 56621 then
      if k < 56609 then
        if k = 56603 then [⟨3,0,3,3,3,0,0,4⟩] else []
      else
        if k = 56609 then [⟨3,3,0,0,4,3,0,3⟩] else []
    else
      if k < 56627 then
        if k = 56621 then [⟨3,3,0,3,0,3,0,4⟩] else []
      else
        if k = 56627 then [⟨3,4,0,0,3,0,3,3⟩] else []
  else
    if k < 57612 then
      if k < 57594 then
        if k = 56639 then [⟨3,3,3,0,0,0,3,4⟩] else []
      else
        if k = 57594 then [⟨0,3,3,3,0,4,3,0⟩,⟨0,3,4,0,3,3,3,0⟩] else []
    else
      if k < 57630 then
        if k = 57612 then [⟨0,3,4,3,0,3,0,3⟩,⟨3,0,3,0,3,4,3,0⟩] else []
      else
        if k = 57630 then [⟨3,0,3,3,0,4,0,3⟩,⟨3,0,4,0,3,3,0,3⟩] else []

def index1675Part14 (k : ℕ) : List Row :=
  if k < 58647 then
    if k < 58635 then
      if k < 58629 then
        if k = 57642 then [⟨3,0,4,3,0,0,3,3⟩,⟨3,3,0,0,3,4,0,3⟩] else []
      else
        if k = 58629 then [⟨0,3,3,3,0,3,4,0⟩] else []
    else
      if k < 58641 then
        if k = 58635 then [⟨3,0,0,4,3,3,3,0⟩] else []
      else
        if k = 58641 then [⟨0,3,3,4,0,3,0,3⟩] else []
  else
    if k < 58671 then
      if k < 58665 then
        if k = 58647 then [⟨3,0,3,0,3,3,4,0⟩] else []
      else
        if k = 58665 then [⟨4,0,0,3,3,3,0,3⟩] else []
    else
      if k < 58683 then
        if k = 58671 then [⟨3,0,3,4,0,0,3,3⟩] else []
      else
        if k = 58683 then [⟨4,0,3,0,3,0,3,3⟩] else []

def index1675Part15 (k : ℕ) : List Row :=
  if k < 59678 then
    if k < 59654 then
      if k < 58701 then
        if k = 58689 then [⟨3,3,0,3,0,0,4,3⟩] else []
      else
        if k = 58701 then [⟨4,3,0,0,0,3,3,3⟩] else []
    else
      if k < 59666 then
        if k = 59654 then [⟨0,3,3,0,4,3,3,0⟩,⟨0,4,0,3,3,3,3,0⟩] else []
      else
        if k = 59666 then [⟨3,0,0,3,4,3,3,0⟩] else []
  else
    if k < 59702 then
      if k < 59690 then
        if k = 59678 then [⟨0,3,3,3,3,0,0,4⟩,⟨0,4,3,0,3,3,0,3⟩] else []
      else
        if k = 59690 then [⟨0,4,3,3,0,0,3,3⟩,⟨3,0,3,0,4,3,0,3⟩] else []
    else
      if k < 59714 then
        if k = 59702 then [⟨3,0,3,3,0,3,0,4⟩] else []
      else
        if k = 59714 then [⟨3,3,0,0,3,3,0,4⟩,⟨3,3,0,0,4,0,3,3⟩] else []

def index1675Part16 (k : ℕ) : List Row :=
  if k < 60717 then
    if k < 60699 then
      if k < 60687 then
        if k = 59726 then [⟨3,3,0,3,0,0,3,4⟩,⟨3,4,0,0,0,3,3,3⟩] else []
      else
        if k = 60687 then [⟨0,3,3,0,3,4,3,0⟩] else []
    else
      if k < 60705 then
        if k = 60699 then [⟨3,0,0,3,3,4,3,0⟩] else []
      else
        if k = 60705 then [⟨0,3,3,3,0,4,0,3⟩,⟨0,3,4,0,3,3,0,3⟩] else []
  else
    if k < 60735 then
      if k < 60723 then
        if k = 60717 then [⟨0,3,4,3,0,0,3,3⟩] else []
      else
        if k = 60723 then [⟨3,0,3,0,3,4,0,3⟩] else []
    else
      if k < 61710 then
        if k = 60735 then [⟨3,0,4,0,3,0,3,3⟩] else []
      else
        if k = 61710 then [⟨0,3,0,4,3,3,3,0⟩] else []

def index1675Part17 (k : ℕ) : List Row :=
  if k < 61782 then
    if k < 61746 then
      if k < 61734 then
        if k = 61722 then [⟨0,3,3,0,3,3,4,0⟩] else []
      else
        if k = 61734 then [⟨3,0,0,3,3,3,4,0⟩] else []
    else
      if k < 61770 then
        if k = 61746 then [⟨0,3,3,4,0,0,3,3⟩,⟨3,0,0,4,3,3,0,3⟩] else []
      else
        if k = 61770 then [⟨3,0,3,3,0,0,4,3⟩,⟨4,0,0,3,3,0,3,3⟩] else []
  else
    if k < 62765 then
      if k < 62741 then
        if k = 61782 then [⟨3,3,0,0,3,0,4,3⟩,⟨4,0,3,0,0,3,3,3⟩] else []
      else
        if k = 62741 then [⟨0,3,0,3,4,3,3,0⟩] else []
    else
      if k < 62777 then
        if k = 62765 then [⟨0,3,3,0,4,3,0,3⟩,⟨0,4,0,3,3,3,0,3⟩] else []
      else
        if k = 62777 then [⟨0,3,3,3,0,3,0,4⟩,⟨3,0,0,3,4,3,0,3⟩] else []

def index1675Part18 (k : ℕ) : List Row :=
  if k < 63762 then
    if k < 62807 then
      if k < 62795 then
        if k = 62783 then [⟨0,4,3,0,3,0,3,3⟩] else []
      else
        if k = 62795 then [⟨3,0,3,0,3,3,0,4⟩,⟨3,0,3,0,4,0,3,3⟩] else []
    else
      if k < 62819 then
        if k = 62807 then [⟨3,0,3,3,0,0,3,4⟩] else []
      else
        if k = 62819 then [⟨3,3,0,0,3,0,3,4⟩] else []
  else
    if k < 63798 then
      if k < 63774 then
        if k = 63762 then [⟨0,0,4,3,3,3,3,0⟩] else []
      else
        if k = 63774 then [⟨0,3,0,3,3,4,3,0⟩] else []
    else
      if k < 63810 then
        if k = 63798 then [⟨0,3,3,0,3,4,0,3⟩] else []
      else
        if k = 63810 then [⟨0,3,4,0,3,0,3,3⟩,⟨3,0,0,3,3,4,0,3⟩] else []

def index1675Part19 (k : ℕ) : List Row :=
  if k < 64821 then
    if k < 64791 then
      if k < 63846 then
        if k = 63834 then [⟨3,0,4,0,0,3,3,3⟩] else []
      else
        if k = 63846 then [⟨3,3,0,0,0,4,3,3⟩] else []
    else
      if k < 64809 then
        if k = 64791 then [⟨0,0,3,4,3,3,3,0⟩] else []
      else
        if k = 64809 then [⟨0,3,0,3,3,3,4,0⟩] else []
  else
    if k < 64851 then
      if k < 64845 then
        if k = 64821 then [⟨0,3,0,4,3,3,0,3⟩] else []
      else
        if k = 64845 then [⟨0,3,3,3,0,0,4,3⟩] else []
    else
      if k < 64863 then
        if k = 64851 then [⟨3,0,0,4,3,0,3,3⟩] else []
      else
        if k = 64863 then [⟨3,0,3,0,3,0,4,3⟩] else []

def index1675Part20 (k : ℕ) : List Row :=
  if k < 65870 then
    if k < 65822 then
      if k < 64881 then
        if k = 64869 then [⟨4,0,0,3,0,3,3,3⟩] else []
      else
        if k = 64881 then [⟨3,3,0,0,0,3,4,3⟩] else []
    else
      if k < 65852 then
        if k = 65822 then [⟨0,0,3,3,4,3,3,0⟩] else []
      else
        if k = 65852 then [⟨0,3,0,3,4,3,0,3⟩] else []
  else
    if k < 65900 then
      if k < 65882 then
        if k = 65870 then [⟨0,3,3,0,3,3,0,4⟩,⟨0,3,3,0,4,0,3,3⟩,⟨0,4,0,3,3,0,3,3⟩] else []
      else
        if k = 65882 then [⟨0,3,3,3,0,0,3,4⟩,⟨0,4,3,0,0,3,3,3⟩,⟨3,0,0,3,3,3,0,4⟩,⟨3,0,0,3,4,0,3,3⟩] else []
    else
      if k < 65918 then
        if k = 65900 then [⟨3,0,3,0,3,0,3,4⟩] else []
      else
        if k = 65918 then [⟨3,3,0,0,0,3,3,4⟩] else []

def index1675Part21 (k : ℕ) : List Row :=
  if k < 66927 then
    if k < 66885 then
      if k < 66873 then
        if k = 66855 then [⟨0,0,3,3,3,4,3,0⟩] else []
      else
        if k = 66873 then [⟨0,0,4,3,3,3,0,3⟩] else []
    else
      if k < 66909 then
        if k = 66885 then [⟨0,3,0,3,3,4,0,3⟩] else []
      else
        if k = 66909 then [⟨0,3,4,0,0,3,3,3⟩] else []
  else
    if k < 67902 then
      if k < 67890 then
        if k = 66927 then [⟨3,0,3,0,0,4,3,3⟩] else []
      else
        if k = 67890 then [⟨0,0,3,3,3,3,4,0⟩] else []
    else
      if k < 67926 then
        if k = 67902 then [⟨0,0,3,4,3,3,0,3⟩] else []
      else
        if k = 67926 then [⟨0,3,0,4,3,0,3,3⟩] else []

def index1675Part22 (k : ℕ) : List Row :=
  if k < 68957 then
    if k < 67962 then
      if k < 67950 then
        if k = 67938 then [⟨0,3,3,0,3,0,4,3⟩] else []
      else
        if k = 67950 then [⟨3,0,0,3,3,0,4,3⟩,⟨3,0,0,4,0,3,3,3⟩] else []
    else
      if k < 68933 then
        if k = 67962 then [⟨3,0,3,0,0,3,4,3⟩,⟨4,0,0,0,3,3,3,3⟩] else []
      else
        if k = 68933 then [⟨0,0,3,3,4,3,0,3⟩] else []
  else
    if k < 68975 then
      if k < 68969 then
        if k = 68957 then [⟨0,3,0,3,3,3,0,4⟩,⟨0,3,0,3,4,0,3,3⟩] else []
      else
        if k = 68969 then [⟨0,4,0,3,0,3,3,3⟩] else []
    else
      if k < 68987 then
        if k = 68975 then [⟨0,3,3,0,3,0,3,4⟩] else []
      else
        if k = 68987 then [⟨3,0,0,3,3,0,3,4⟩] else []

def index1675Part23 (k : ℕ) : List Row :=
  if k < 70014 then
    if k < 69978 then
      if k < 69966 then
        if k = 68999 then [⟨3,0,3,0,0,3,3,4⟩] else []
      else
        if k = 69966 then [⟨0,0,3,3,3,4,0,3⟩] else []
    else
      if k < 70002 then
        if k = 69978 then [⟨0,0,4,3,3,0,3,3⟩] else []
      else
        if k = 70002 then [⟨0,3,3,0,0,4,3,3⟩] else []
  else
    if k < 71025 then
      if k < 71007 then
        if k = 70014 then [⟨3,0,0,3,0,4,3,3⟩] else []
      else
        if k = 71007 then [⟨0,0,3,4,3,0,3,3⟩] else []
    else
      if k < 71037 then
        if k = 71025 then [⟨0,3,0,3,3,0,4,3⟩,⟨0,3,0,4,0,3,3,3⟩] else []
      else
        if k = 71037 then [⟨0,3,3,0,0,3,4,3⟩] else []

def index1675Part24 (k : ℕ) : List Row :=
  if k < 72086 then
    if k < 72062 then
      if k < 72038 then
        if k = 71049 then [⟨3,0,0,3,0,3,4,3⟩] else []
      else
        if k = 72038 then [⟨0,0,3,3,3,3,0,4⟩,⟨0,0,3,3,4,0,3,3⟩] else []
    else
      if k < 72074 then
        if k = 72062 then [⟨0,3,0,3,3,0,3,4⟩,⟨0,4,0,0,3,3,3,3⟩] else []
      else
        if k = 72074 then [⟨0,3,3,0,0,3,3,4⟩,⟨3,0,0,0,4,3,3,3⟩] else []
  else
    if k < 73089 then
      if k < 73077 then
        if k = 72086 then [⟨3,0,0,3,0,3,3,4⟩] else []
      else
        if k = 73077 then [⟨0,0,4,3,0,3,3,3⟩] else []
    else
      if k < 73107 then
        if k = 73089 then [⟨0,3,0,3,0,4,3,3⟩] else []
      else
        if k = 73107 then [⟨3,0,0,0,3,4,3,3⟩] else []

def index1675Part25 (k : ℕ) : List Row :=
  if k < 75149 then
    if k < 74142 then
      if k < 74124 then
        if k = 74106 then [⟨0,0,3,3,3,0,4,3⟩,⟨0,0,3,4,0,3,3,3⟩] else []
      else
        if k = 74124 then [⟨0,3,0,3,0,3,4,3⟩] else []
    else
      if k < 75143 then
        if k = 74142 then [⟨3,0,0,0,3,3,4,3⟩] else []
      else
        if k = 75143 then [⟨0,0,3,3,3,0,3,4⟩] else []
  else
    if k < 75179 then
      if k < 75161 then
        if k = 75149 then [⟨0,3,0,0,4,3,3,3⟩] else []
      else
        if k = 75161 then [⟨0,3,0,3,0,3,3,4⟩] else []
    else
      if k < 76170 then
        if k = 75179 then [⟨3,0,0,0,3,3,3,4⟩] else []
      else
        if k = 76170 then [⟨0,0,3,3,0,4,3,3⟩,⟨0,0,4,0,3,3,3,3⟩] else []

def index1675Part26 (k : ℕ) : List Row :=
  if k < 78242 then
    if k < 77217 then
      if k < 77205 then
        if k = 76182 then [⟨0,3,0,0,3,4,3,3⟩] else []
      else
        if k = 77205 then [⟨0,0,3,3,0,3,4,3⟩] else []
    else
      if k < 78230 then
        if k = 77217 then [⟨0,3,0,0,3,3,4,3⟩] else []
      else
        if k = 78230 then [⟨0,0,3,0,4,3,3,3⟩] else []
  else
    if k < 79263 then
      if k < 78254 then
        if k = 78242 then [⟨0,0,3,3,0,3,3,4⟩] else []
      else
        if k = 78254 then [⟨0,3,0,0,3,3,3,4⟩] else []
    else
      if k < 80286 then
        if k = 79263 then [⟨0,0,3,0,3,4,3,3⟩] else []
      else
        if k = 80286 then [⟨0,0,0,4,3,3,3,3⟩] else []

def index1675Part27 (k : ℕ) : List Row :=
  if k < 83385 then
    if k < 81335 then
      if k < 81317 then
        if k = 80298 then [⟨0,0,3,0,3,3,4,3⟩] else []
      else
        if k = 81317 then [⟨0,0,0,3,4,3,3,3⟩] else []
    else
      if k < 82350 then
        if k = 81335 then [⟨0,0,3,0,3,3,3,4⟩] else []
      else
        if k = 82350 then [⟨0,0,0,3,3,4,3,3⟩] else []
  else
    if k < 227723 then
      if k < 84422 then
        if k = 83385 then [⟨0,0,0,3,3,3,4,3⟩] else []
      else
        if k = 84422 then [⟨0,0,0,3,3,3,3,4⟩] else []
    else
      if k < 228750 then
        if k = 227723 then [⟨4,4,3,3,2,0,0,0⟩] else []
      else
        if k = 228750 then [⟨4,3,4,3,2,0,0,0⟩] else []

def index1675Part28 (k : ℕ) : List Row :=
  if k < 229783 then
    if k < 229779 then
      if k < 229775 then
        if k = 228754 then [⟨4,4,3,2,3,0,0,0⟩] else []
      else
        if k = 229775 then [⟨3,4,4,3,2,0,0,0⟩] else []
    else
      if k < 229781 then
        if k = 229779 then [⟨4,3,3,4,2,0,0,0⟩] else []
      else
        if k = 229781 then [⟨4,3,4,2,3,0,0,0⟩] else []
  else
    if k < 230804 then
      if k < 229789 then
        if k = 229783 then [⟨4,4,2,3,3,0,0,0⟩] else []
      else
        if k = 229789 then [⟨4,4,3,3,0,2,0,0⟩] else []
    else
      if k < 230806 then
        if k = 230804 then [⟨3,4,3,4,2,0,0,0⟩] else []
      else
        if k = 230806 then [⟨3,4,4,2,3,0,0,0⟩] else []

def index1675Part29 (k : ℕ) : List Row :=
  if k < 231841 then
    if k < 231837 then
      if k < 231831 then
        if k = 230816 then [⟨4,3,4,3,0,2,0,0⟩] else []
      else
        if k = 231831 then [⟨3,3,4,4,2,0,0,0⟩] else []
    else
      if k < 231839 then
        if k = 231837 then [⟨4,2,4,3,3,0,0,0⟩] else []
      else
        if k = 231839 then [⟨4,3,2,4,3,0,0,0⟩] else []
  else
    if k < 231853 then
      if k < 231845 then
        if k = 231841 then [⟨3,4,4,3,0,2,0,0⟩,⟨4,3,3,2,4,0,0,0⟩] else []
      else
        if k = 231845 then [⟨4,3,3,4,0,2,0,0⟩] else []
    else
      if k < 231859 then
        if k = 231853 then [⟨4,4,3,2,0,3,0,0⟩] else []
      else
        if k = 231859 then [⟨4,4,3,3,0,0,2,0⟩] else []

def index1675Part30 (k : ℕ) : List Row :=
  if k < 232882 then
    if k < 232870 then
      if k < 232866 then
        if k = 232864 then [⟨3,4,2,4,3,0,0,0⟩] else []
      else
        if k = 232866 then [⟨3,4,3,2,4,0,0,0⟩,⟨4,2,3,4,3,0,0,0⟩] else []
    else
      if k < 232880 then
        if k = 232870 then [⟨3,4,3,4,0,2,0,0⟩,⟨4,3,2,3,4,0,0,0⟩] else []
      else
        if k = 232880 then [⟨4,3,4,2,0,3,0,0⟩] else []
  else
    if k < 233887 then
      if k < 232886 then
        if k = 232882 then [⟨4,4,2,3,0,3,0,0⟩,⟨4,4,3,0,3,2,0,0⟩] else []
      else
        if k = 232886 then [⟨4,3,4,3,0,0,2,0⟩] else []
    else
      if k < 233893 then
        if k = 233887 then [⟨2,4,4,3,3,0,0,0⟩] else []
      else
        if k = 233893 then [⟨3,3,4,2,4,0,0,0⟩] else []

def index1675Part31 (k : ℕ) : List Row :=
  if k < 233911 then
    if k < 233905 then
      if k < 233897 then
        if k = 233895 then [⟨3,4,2,3,4,0,0,0⟩] else []
      else
        if k = 233897 then [⟨3,3,4,4,0,2,0,0⟩,⟨4,2,3,3,4,0,0,0⟩] else []
    else
      if k < 233909 then
        if k = 233905 then [⟨3,4,4,2,0,3,0,0⟩] else []
      else
        if k = 233909 then [⟨4,3,4,0,3,2,0,0⟩] else []
  else
    if k < 233933 then
      if k < 233915 then
        if k = 233911 then [⟨3,4,4,3,0,0,2,0⟩] else []
      else
        if k = 233915 then [⟨4,3,3,4,0,0,2,0⟩,⟨4,4,3,0,2,3,0,0⟩] else []
    else
      if k < 234916 then
        if k = 233933 then [⟨4,4,3,3,0,0,0,2⟩] else []
      else
        if k = 234916 then [⟨2,4,3,4,3,0,0,0⟩] else []

def index1675Part32 (k : ℕ) : List Row :=
  if k < 234940 then
    if k < 234936 then
      if k < 234934 then
        if k = 234918 then [⟨3,2,4,4,3,0,0,0⟩] else []
      else
        if k = 234934 then [⟨3,4,4,0,3,2,0,0⟩] else []
    else
      if k < 234938 then
        if k = 234936 then [⟨4,2,4,3,0,3,0,0⟩] else []
      else
        if k = 234938 then [⟨4,3,2,4,0,3,0,0⟩] else []
  else
    if k < 234952 then
      if k < 234942 then
        if k = 234940 then [⟨3,4,3,4,0,0,2,0⟩] else []
      else
        if k = 234942 then [⟨4,3,4,0,2,3,0,0⟩] else []
    else
      if k < 234958 then
        if k = 234952 then [⟨4,4,3,0,3,0,2,0⟩] else []
      else
        if k = 234958 then [⟨4,4,3,2,0,0,3,0⟩] else []

def index1675Part33 (k : ℕ) : List Row :=
  if k < 235951 then
    if k < 235947 then
      if k < 235943 then
        if k = 234960 then [⟨4,3,4,3,0,0,0,2⟩] else []
      else
        if k = 235943 then [⟨2,3,4,4,3,0,0,0⟩] else []
    else
      if k < 235949 then
        if k = 235947 then [⟨2,4,3,3,4,0,0,0⟩] else []
      else
        if k = 235949 then [⟨3,2,4,3,4,0,0,0⟩] else []
  else
    if k < 235965 then
      if k < 235963 then
        if k = 235951 then [⟨3,3,2,4,4,0,0,0⟩] else []
      else
        if k = 235963 then [⟨3,4,2,4,0,3,0,0⟩] else []
    else
      if k < 235967 then
        if k = 235965 then [⟨4,2,3,4,0,3,0,0⟩] else []
      else
        if k = 235967 then [⟨3,3,4,4,0,0,2,0⟩,⟨3,4,4,0,2,3,0,0⟩] else []

def index1675Part34 (k : ℕ) : List Row :=
  if k < 235985 then
    if k < 235975 then
      if k < 235973 then
        if k = 235969 then [⟨4,3,3,0,4,2,0,0⟩,⟨4,4,0,3,3,2,0,0⟩] else []
      else
        if k = 235973 then [⟨4,3,3,2,0,4,0,0⟩] else []
    else
      if k < 235979 then
        if k = 235975 then [⟨4,4,2,0,3,3,0,0⟩] else []
      else
        if k = 235979 then [⟨4,3,4,0,3,0,2,0⟩] else []
  else
    if k < 235989 then
      if k < 235987 then
        if k = 235985 then [⟨3,4,4,3,0,0,0,2⟩,⟨4,3,4,2,0,0,3,0⟩] else []
      else
        if k = 235987 then [⟨4,4,2,3,0,0,3,0⟩] else []
    else
      if k < 236974 then
        if k = 235989 then [⟨4,3,3,4,0,0,0,2⟩] else []
      else
        if k = 236974 then [⟨2,3,4,3,4,0,0,0⟩] else []

def index1675Part35 (k : ℕ) : List Row :=
  if k < 237002 then
    if k < 236994 then
      if k < 236986 then
        if k = 236978 then [⟨3,2,3,4,4,0,0,0⟩] else []
      else
        if k = 236986 then [⟨2,4,4,3,0,3,0,0⟩] else []
    else
      if k < 236998 then
        if k = 236994 then [⟨3,4,3,0,4,2,0,0⟩] else []
      else
        if k = 236998 then [⟨3,4,3,2,0,4,0,0⟩] else []
  else
    if k < 237010 then
      if k < 237004 then
        if k = 237002 then [⟨4,3,2,3,0,4,0,0⟩,⟨4,4,0,3,2,3,0,0⟩] else []
      else
        if k = 237004 then [⟨3,4,4,0,3,0,2,0⟩] else []
    else
      if k < 237014 then
        if k = 237010 then [⟨3,4,4,2,0,0,3,0⟩] else []
      else
        if k = 237014 then [⟨3,4,3,4,0,0,0,2⟩] else []

def index1675Part36 (k : ℕ) : List Row :=
  if k < 238017 then
    if k < 238003 then
      if k < 237026 then
        if k = 237020 then [⟨4,4,3,0,2,0,3,0⟩] else []
      else
        if k = 237026 then [⟨4,4,3,0,3,0,0,2⟩] else []
    else
      if k < 238015 then
        if k = 238003 then [⟨2,3,3,4,4,0,0,0⟩] else []
      else
        if k = 238015 then [⟨2,4,3,4,0,3,0,0⟩] else []
  else
    if k < 238025 then
      if k < 238021 then
        if k = 238017 then [⟨3,2,4,4,0,3,0,0⟩] else []
      else
        if k = 238021 then [⟨3,3,4,0,4,2,0,0⟩] else []
    else
      if k < 238027 then
        if k = 238025 then [⟨3,3,4,2,0,4,0,0⟩,⟨4,3,0,4,3,2,0,0⟩] else []
      else
        if k = 238027 then [⟨3,4,2,3,0,4,0,0⟩] else []

def index1675Part37 (k : ℕ) : List Row :=
  if k < 238041 then
    if k < 238035 then
      if k < 238033 then
        if k = 238029 then [⟨4,2,3,3,0,4,0,0⟩,⟨4,2,4,0,3,3,0,0⟩] else []
      else
        if k = 238033 then [⟨4,4,0,2,3,3,0,0⟩] else []
    else
      if k < 238039 then
        if k = 238035 then [⟨4,3,3,0,2,4,0,0⟩] else []
      else
        if k = 238039 then [⟨4,3,3,0,4,0,2,0⟩,⟨4,4,0,3,3,0,2,0⟩] else []
  else
    if k < 238047 then
      if k < 238043 then
        if k = 238041 then [⟨3,3,4,4,0,0,0,2⟩,⟨4,2,4,3,0,0,3,0⟩] else []
      else
        if k = 238043 then [⟨4,3,2,4,0,0,3,0⟩] else []
    else
      if k < 238051 then
        if k = 238047 then [⟨4,3,4,0,2,0,3,0⟩] else []
      else
        if k = 238051 then [⟨4,4,3,0,0,3,2,0⟩] else []

def index1675Part38 (k : ℕ) : List Row :=
  if k < 239056 then
    if k < 239042 then
      if k < 238069 then
        if k = 238053 then [⟨4,3,4,0,3,0,0,2⟩] else []
      else
        if k = 238069 then [⟨4,4,3,2,0,0,0,3⟩] else []
    else
      if k < 239050 then
        if k = 239042 then [⟨2,3,4,4,0,3,0,0⟩] else []
      else
        if k = 239050 then [⟨3,4,0,4,3,2,0,0⟩] else []
  else
    if k < 239060 then
      if k < 239058 then
        if k = 239056 then [⟨4,3,0,3,4,2,0,0⟩] else []
      else
        if k = 239058 then [⟨4,3,0,4,2,3,0,0⟩] else []
    else
      if k < 239062 then
        if k = 239060 then [⟨3,4,3,0,2,4,0,0⟩] else []
      else
        if k = 239062 then [⟨4,3,2,0,4,3,0,0⟩] else []

def index1675Part39 (k : ℕ) : List Row :=
  if k < 239078 then
    if k < 239070 then
      if k < 239068 then
        if k = 239064 then [⟨3,4,3,0,4,0,2,0⟩] else []
      else
        if k = 239068 then [⟨3,4,2,4,0,0,3,0⟩] else []
    else
      if k < 239072 then
        if k = 239070 then [⟨4,2,3,4,0,0,3,0⟩] else []
      else
        if k = 239072 then [⟨3,4,4,0,2,0,3,0⟩] else []
  else
    if k < 239086 then
      if k < 239080 then
        if k = 239078 then [⟨3,4,4,0,3,0,0,2⟩,⟨4,3,4,0,0,3,2,0⟩] else []
      else
        if k = 239080 then [⟨4,4,2,0,3,0,3,0⟩] else []
    else
      if k < 239096 then
        if k = 239086 then [⟨4,4,3,0,0,2,3,0⟩] else []
      else
        if k = 239096 then [⟨4,3,4,2,0,0,0,3⟩] else []

def index1675Part40 (k : ℕ) : List Row :=
  if k < 240083 then
    if k < 240079 then
      if k < 240077 then
        if k = 239098 then [⟨4,4,2,3,0,0,0,3⟩] else []
      else
        if k = 240077 then [⟨4,0,4,3,3,2,0,0⟩] else []
    else
      if k < 240081 then
        if k = 240079 then [⟨2,4,3,3,0,4,0,0⟩,⟨2,4,4,0,3,3,0,0⟩] else []
      else
        if k = 240081 then [⟨3,2,4,3,0,4,0,0⟩,⟨3,4,0,3,4,2,0,0⟩] else []
  else
    if k < 240089 then
      if k < 240087 then
        if k = 240083 then [⟨3,3,2,4,0,4,0,0⟩,⟨3,4,0,4,2,3,0,0⟩] else []
      else
        if k = 240087 then [⟨3,3,4,0,2,4,0,0⟩,⟨3,4,2,0,4,3,0,0⟩] else []
    else
      if k < 240091 then
        if k = 240089 then [⟨4,2,3,0,4,3,0,0⟩] else []
      else
        if k = 240091 then [⟨2,4,4,3,0,0,3,0⟩,⟨3,3,4,0,4,0,2,0⟩] else []

def index1675Part41 (k : ℕ) : List Row :=
  if k < 240121 then
    if k < 240107 then
      if k < 240103 then
        if k = 240095 then [⟨4,3,0,4,3,0,2,0⟩,⟨4,3,2,0,3,4,0,0⟩] else []
      else
        if k = 240103 then [⟨3,4,4,0,0,3,2,0⟩] else []
    else
      if k < 240113 then
        if k = 240107 then [⟨4,4,0,3,2,0,3,0⟩] else []
      else
        if k = 240113 then [⟨4,3,3,0,4,0,0,2⟩,⟨4,3,3,2,0,0,4,0⟩,⟨4,3,4,0,0,2,3,0⟩,⟨4,4,0,3,3,0,0,2⟩] else []
  else
    if k < 240131 then
      if k < 240125 then
        if k = 240121 then [⟨3,4,4,2,0,0,0,3⟩] else []
      else
        if k = 240125 then [⟨4,4,3,0,0,3,0,2⟩] else []
    else
      if k < 241106 then
        if k = 240131 then [⟨4,4,3,0,2,0,0,3⟩] else []
      else
        if k = 241106 then [⟨2,3,4,3,0,4,0,0⟩,⟨4,0,3,4,3,2,0,0⟩] else []

def index1675Part42 (k : ℕ) : List Row :=
  if k < 241134 then
    if k < 241122 then
      if k < 241120 then
        if k = 241110 then [⟨3,2,3,4,0,4,0,0⟩,⟨4,0,4,3,2,3,0,0⟩] else []
      else
        if k = 241120 then [⟨2,4,3,4,0,0,3,0⟩,⟨3,4,0,4,3,0,2,0⟩,⟨3,4,2,0,3,4,0,0⟩,⟨4,3,0,2,4,3,0,0⟩] else []
    else
      if k < 241126 then
        if k = 241122 then [⟨3,2,4,4,0,0,3,0⟩,⟨4,2,3,0,3,4,0,0⟩,⟨4,3,0,3,2,4,0,0⟩] else []
      else
        if k = 241126 then [⟨4,3,0,3,4,0,2,0⟩] else []
  else
    if k < 241142 then
      if k < 241138 then
        if k = 241134 then [⟨4,2,4,0,3,0,3,0⟩] else []
      else
        if k = 241138 then [⟨3,4,3,0,4,0,0,2⟩,⟨3,4,3,2,0,0,4,0⟩,⟨3,4,4,0,0,2,3,0⟩,⟨4,4,0,2,3,0,3,0⟩,⟨4,4,0,3,0,3,2,0⟩] else []
    else
      if k < 241152 then
        if k = 241142 then [⟨4,3,2,3,0,0,4,0⟩] else []
      else
        if k = 241152 then [⟨4,2,4,3,0,0,0,3⟩,⟨4,3,4,0,0,3,0,2⟩] else []

def index1675Part43 (k : ℕ) : List Row :=
  if k < 242139 then
    if k < 242135 then
      if k < 241158 then
        if k = 241154 then [⟨4,3,2,4,0,0,0,3⟩] else []
      else
        if k = 241158 then [⟨4,3,4,0,2,0,0,3⟩] else []
    else
      if k < 242137 then
        if k = 242135 then [⟨2,3,3,4,0,4,0,0⟩] else []
      else
        if k = 242137 then [⟨3,3,0,4,4,2,0,0⟩,⟨4,0,3,3,4,2,0,0⟩] else []
  else
    if k < 242145 then
      if k < 242141 then
        if k = 242139 then [⟨2,4,3,0,4,3,0,0⟩,⟨4,0,3,4,2,3,0,0⟩] else []
      else
        if k = 242141 then [⟨3,2,4,0,4,3,0,0⟩,⟨4,0,4,2,3,3,0,0⟩] else []
    else
      if k < 242147 then
        if k = 242145 then [⟨3,4,0,2,4,3,0,0⟩,⟨4,2,0,4,3,3,0,0⟩] else []
      else
        if k = 242147 then [⟨2,3,4,4,0,0,3,0⟩,⟨3,4,0,3,2,4,0,0⟩,⟨4,0,4,3,3,0,2,0⟩] else []

def index1675Part44 (k : ℕ) : List Row :=
  if k < 242167 then
    if k < 242163 then
      if k < 242153 then
        if k = 242151 then [⟨3,4,0,3,4,0,2,0⟩] else []
      else
        if k = 242153 then [⟨4,3,0,2,3,4,0,0⟩] else []
    else
      if k < 242165 then
        if k = 242163 then [⟨4,3,0,4,2,0,3,0⟩] else []
      else
        if k = 242165 then [⟨3,3,4,0,4,0,0,2⟩,⟨3,3,4,2,0,0,4,0⟩] else []
  else
    if k < 242171 then
      if k < 242169 then
        if k = 242167 then [⟨3,4,2,3,0,0,4,0⟩,⟨4,3,2,0,4,0,3,0⟩] else []
      else
        if k = 242169 then [⟨4,2,3,3,0,0,4,0⟩,⟨4,3,0,4,3,0,0,2⟩] else []
    else
      if k < 242173 then
        if k = 242171 then [⟨4,3,3,0,0,4,2,0⟩] else []
      else
        if k = 242173 then [⟨4,4,0,3,0,2,3,0⟩] else []

def index1675Part45 (k : ℕ) : List Row :=
  if k < 242183 then
    if k < 242179 then
      if k < 242177 then
        if k = 242175 then [⟨4,3,3,0,2,0,4,0⟩] else []
      else
        if k = 242177 then [⟨3,4,4,0,0,3,0,2⟩] else []
    else
      if k < 242181 then
        if k = 242179 then [⟨3,4,2,4,0,0,0,3⟩,⟨4,4,2,0,0,3,3,0⟩] else []
      else
        if k = 242181 then [⟨4,2,3,4,0,0,0,3⟩] else []
  else
    if k < 242197 then
      if k < 242191 then
        if k = 242183 then [⟨3,4,4,0,2,0,0,3⟩] else []
      else
        if k = 242191 then [⟨4,4,2,0,3,0,0,3⟩] else []
    else
      if k < 243158 then
        if k = 242197 then [⟨4,4,3,0,0,2,0,3⟩] else []
      else
        if k = 243158 then [⟨3,0,4,4,3,2,0,0⟩] else []

def index1675Part46 (k : ℕ) : List Row :=
  if k < 243178 then
    if k < 243174 then
      if k < 243172 then
        if k = 243166 then [⟨2,3,4,0,4,3,0,0⟩] else []
      else
        if k = 243172 then [⟨2,4,3,0,3,4,0,0⟩] else []
    else
      if k < 243176 then
        if k = 243174 then [⟨3,2,4,0,3,4,0,0⟩] else []
      else
        if k = 243176 then [⟨4,0,3,4,3,0,2,0⟩,⟨4,2,0,3,4,3,0,0⟩] else []
  else
    if k < 243188 then
      if k < 243184 then
        if k = 243178 then [⟨3,4,0,2,3,4,0,0⟩] else []
      else
        if k = 243184 then [⟨2,4,4,0,3,0,3,0⟩] else []
    else
      if k < 243192 then
        if k = 243188 then [⟨3,4,0,4,2,0,3,0⟩] else []
      else
        if k = 243192 then [⟨3,4,2,0,4,0,3,0⟩] else []

def index1675Part47 (k : ℕ) : List Row :=
  if k < 243212 then
    if k < 243200 then
      if k < 243196 then
        if k = 243194 then [⟨3,4,0,4,3,0,0,2⟩,⟨4,2,3,0,4,0,3,0⟩,⟨4,3,0,4,0,3,2,0⟩] else []
      else
        if k = 243196 then [⟨3,4,3,0,0,4,2,0⟩] else []
    else
      if k < 243202 then
        if k = 243200 then [⟨3,4,3,0,2,0,4,0⟩,⟨4,3,0,3,4,0,0,2⟩] else []
      else
        if k = 243202 then [⟨2,4,4,3,0,0,0,3⟩] else []
  else
    if k < 243224 then
      if k < 243218 then
        if k = 243212 then [⟨4,4,0,3,0,3,0,2⟩] else []
      else
        if k = 243218 then [⟨4,4,0,3,2,0,0,3⟩] else []
    else
      if k < 243230 then
        if k = 243224 then [⟨4,3,4,0,0,2,0,3⟩] else []
      else
        if k = 243230 then [⟨4,4,3,0,0,0,3,2⟩] else []

def index1675Part48 (k : ℕ) : List Row :=
  if k < 244199 then
    if k < 244191 then
      if k < 244189 then
        if k = 244177 then [⟨0,4,4,3,3,2,0,0⟩] else []
      else
        if k = 244189 then [⟨3,0,4,3,4,2,0,0⟩] else []
    else
      if k < 244195 then
        if k = 244191 then [⟨3,0,4,4,2,3,0,0⟩] else []
      else
        if k = 244195 then [⟨2,4,0,4,3,3,0,0⟩] else []
  else
    if k < 244203 then
      if k < 244201 then
        if k = 244199 then [⟨2,3,4,0,3,4,0,0⟩,⟨4,0,2,4,3,3,0,0⟩] else []
      else
        if k = 244201 then [⟨4,0,3,2,4,3,0,0⟩] else []
    else
      if k < 244207 then
        if k = 244203 then [⟨3,3,0,4,2,4,0,0⟩,⟨4,0,3,3,2,4,0,0⟩] else []
      else
        if k = 244207 then [⟨3,3,0,4,4,0,2,0⟩,⟨3,3,2,0,4,4,0,0⟩,⟨4,0,3,3,4,0,2,0⟩] else []

def index1675Part49 (k : ℕ) : List Row :=
  if k < 244223 then
    if k < 244219 then
      if k < 244215 then
        if k = 244209 then [⟨4,2,0,3,3,4,0,0⟩] else []
      else
        if k = 244215 then [⟨4,0,4,3,2,0,3,0⟩] else []
    else
      if k < 244221 then
        if k = 244219 then [⟨2,4,3,3,0,0,4,0⟩,⟨3,4,0,4,0,3,2,0⟩] else []
      else
        if k = 244221 then [⟨3,2,4,3,0,0,4,0⟩,⟨4,0,4,3,3,0,0,2⟩] else []
  else
    if k < 244227 then
      if k < 244225 then
        if k = 244223 then [⟨3,3,2,4,0,0,4,0⟩,⟨3,3,4,0,0,4,2,0⟩] else []
      else
        if k = 244225 then [⟨3,4,0,3,4,0,0,2⟩,⟨4,3,0,2,4,0,3,0⟩] else []
    else
      if k < 244229 then
        if k = 244227 then [⟨3,3,4,0,2,0,4,0⟩] else []
      else
        if k = 244229 then [⟨4,3,0,4,0,2,3,0⟩] else []

def index1675Part50 (k : ℕ) : List Row :=
  if k < 244241 then
    if k < 244235 then
      if k < 244233 then
        if k = 244231 then [⟨2,4,3,4,0,0,0,3⟩,⟨4,4,0,0,3,3,2,0⟩] else []
      else
        if k = 244233 then [⟨3,2,4,4,0,0,0,3⟩,⟨4,2,4,0,0,3,3,0⟩] else []
    else
      if k < 244237 then
        if k = 244235 then [⟨4,3,2,0,3,0,4,0⟩] else []
      else
        if k = 244237 then [⟨4,4,0,2,0,3,3,0⟩] else []
  else
    if k < 244249 then
      if k < 244245 then
        if k = 244241 then [⟨4,3,3,0,0,2,4,0⟩] else []
      else
        if k = 244245 then [⟨4,2,4,0,3,0,0,3⟩,⟨4,3,3,0,0,4,0,2⟩] else []
    else
      if k < 244257 then
        if k = 244249 then [⟨3,4,4,0,0,2,0,3⟩,⟨4,4,0,2,3,0,0,3⟩] else []
      else
        if k = 244257 then [⟨4,3,4,0,0,0,3,2⟩] else []

def index1675Part51 (k : ℕ) : List Row :=
  if k < 245218 then
    if k < 245206 then
      if k < 244267 then
        if k = 244261 then [⟨4,3,3,2,0,0,0,4⟩] else []
      else
        if k = 244267 then [⟨4,4,3,0,0,0,2,3⟩] else []
    else
      if k < 245210 then
        if k = 245206 then [⟨0,4,3,4,3,2,0,0⟩] else []
      else
        if k = 245210 then [⟨0,4,4,3,2,3,0,0⟩] else []
  else
    if k < 245228 then
      if k < 245226 then
        if k = 245218 then [⟨3,0,3,4,4,2,0,0⟩] else []
      else
        if k = 245226 then [⟨2,4,0,3,4,3,0,0⟩] else []
    else
      if k < 245230 then
        if k = 245228 then [⟨3,0,4,4,3,0,2,0⟩] else []
      else
        if k = 245230 then [⟨4,0,2,3,4,3,0,0⟩] else []

def index1675Part52 (k : ℕ) : List Row :=
  if k < 245254 then
    if k < 245246 then
      if k < 245244 then
        if k = 245234 then [⟨3,2,3,0,4,4,0,0⟩,⟨4,0,3,2,3,4,0,0⟩] else []
      else
        if k = 245244 then [⟨2,4,3,0,4,0,3,0⟩,⟨4,0,3,4,2,0,3,0⟩] else []
    else
      if k < 245250 then
        if k = 245246 then [⟨2,3,4,3,0,0,4,0⟩,⟨3,2,4,0,4,0,3,0⟩,⟨4,0,4,2,3,0,3,0⟩,⟨4,0,4,3,0,3,2,0⟩] else []
      else
        if k = 245250 then [⟨3,2,3,4,0,0,4,0⟩,⟨3,4,0,2,4,0,3,0⟩,⟨4,0,3,4,3,0,0,2⟩,⟨4,2,0,4,3,0,3,0⟩] else []
  else
    if k < 245260 then
      if k < 245258 then
        if k = 245254 then [⟨3,4,0,4,0,2,3,0⟩] else []
      else
        if k = 245258 then [⟨2,3,4,4,0,0,0,3⟩,⟨4,3,0,3,0,4,2,0⟩] else []
    else
      if k < 245262 then
        if k = 245260 then [⟨3,4,2,0,3,0,4,0⟩] else []
      else
        if k = 245262 then [⟨4,2,3,0,3,0,4,0⟩,⟨4,3,0,3,2,0,4,0⟩] else []

def index1675Part53 (k : ℕ) : List Row :=
  if k < 245278 then
    if k < 245270 then
      if k < 245268 then
        if k = 245266 then [⟨3,4,3,0,0,2,4,0⟩,⟨4,4,0,0,3,2,3,0⟩] else []
      else
        if k = 245268 then [⟨4,3,0,4,0,3,0,2⟩] else []
    else
      if k < 245274 then
        if k = 245270 then [⟨3,4,3,0,0,4,0,2⟩] else []
      else
        if k = 245274 then [⟨4,3,0,4,2,0,0,3⟩] else []
  else
    if k < 245284 then
      if k < 245282 then
        if k = 245278 then [⟨4,3,2,0,4,0,0,3⟩] else []
      else
        if k = 245282 then [⟨3,4,4,0,0,0,3,2⟩] else []
    else
      if k < 245286 then
        if k = 245284 then [⟨4,4,0,3,0,2,0,3⟩] else []
      else
        if k = 245286 then [⟨3,4,3,2,0,0,0,4⟩] else []

def index1675Part54 (k : ℕ) : List Row :=
  if k < 246239 then
    if k < 246233 then
      if k < 245294 then
        if k = 245290 then [⟨4,3,2,3,0,0,0,4⟩,⟨4,4,2,0,0,3,0,3⟩] else []
      else
        if k = 245294 then [⟨4,3,4,0,0,0,2,3⟩] else []
    else
      if k < 246237 then
        if k = 246233 then [⟨0,3,4,4,3,2,0,0⟩] else []
      else
        if k = 246237 then [⟨0,4,3,3,4,2,0,0⟩] else []
  else
    if k < 246247 then
      if k < 246241 then
        if k = 246239 then [⟨0,4,3,4,2,3,0,0⟩] else []
      else
        if k = 246241 then [⟨0,4,4,2,3,3,0,0⟩] else []
    else
      if k < 246253 then
        if k = 246247 then [⟨0,4,4,3,3,0,2,0⟩] else []
      else
        if k = 246253 then [⟨3,0,4,2,4,3,0,0⟩] else []

def index1675Part55 (k : ℕ) : List Row :=
  if k < 246265 then
    if k < 246259 then
      if k < 246257 then
        if k = 246255 then [⟨3,0,4,3,2,4,0,0⟩] else []
      else
        if k = 246257 then [⟨3,2,0,4,4,3,0,0⟩] else []
    else
      if k < 246263 then
        if k = 246259 then [⟨2,3,3,0,4,4,0,0⟩,⟨2,4,0,3,3,4,0,0⟩,⟨3,0,4,3,4,0,2,0⟩] else []
      else
        if k = 246263 then [⟨4,0,2,3,3,4,0,0⟩] else []
  else
    if k < 246275 then
      if k < 246271 then
        if k = 246265 then [⟨3,3,0,2,4,4,0,0⟩] else []
      else
        if k = 246271 then [⟨2,3,4,0,4,0,3,0⟩] else []
    else
      if k < 246281 then
        if k = 246275 then [⟨2,3,3,4,0,0,4,0⟩,⟨4,0,3,4,0,3,2,0⟩] else []
      else
        if k = 246281 then [⟨3,3,0,4,4,0,0,2⟩,⟨4,0,3,3,4,0,0,2⟩,⟨4,0,4,3,0,2,3,0⟩,⟨4,2,0,3,4,0,3,0⟩] else []

def index1675Part56 (k : ℕ) : List Row :=
  if k < 246297 then
    if k < 246293 then
      if k < 246287 then
        if k = 246283 then [⟨2,4,4,0,0,3,3,0⟩,⟨3,4,0,3,0,4,2,0⟩] else []
      else
        if k = 246287 then [⟨3,4,0,3,2,0,4,0⟩] else []
    else
      if k < 246295 then
        if k = 246293 then [⟨3,3,4,0,0,2,4,0⟩,⟨3,4,0,4,0,3,0,2⟩,⟨4,3,0,2,3,0,4,0⟩] else []
      else
        if k = 246295 then [⟨2,4,4,0,3,0,0,3⟩] else []
  else
    if k < 246303 then
      if k < 246299 then
        if k = 246297 then [⟨3,3,4,0,0,4,0,2⟩] else []
      else
        if k = 246299 then [⟨3,4,0,4,2,0,0,3⟩,⟨4,3,2,0,0,4,3,0⟩,⟨4,4,0,0,2,3,3,0⟩] else []
    else
      if k < 246305 then
        if k = 246303 then [⟨3,4,2,0,4,0,0,3⟩] else []
      else
        if k = 246305 then [⟨4,2,3,0,4,0,0,3⟩,⟨4,4,0,0,3,3,0,2⟩] else []

def index1675Part57 (k : ℕ) : List Row :=
  if k < 246323 then
    if k < 246317 then
      if k < 246315 then
        if k = 246313 then [⟨3,3,4,2,0,0,0,4⟩] else []
      else
        if k = 246315 then [⟨3,4,2,3,0,0,0,4⟩] else []
    else
      if k < 246319 then
        if k = 246317 then [⟨4,2,3,3,0,0,0,4⟩,⟨4,4,0,3,0,0,3,2⟩] else []
      else
        if k = 246319 then [⟨3,4,4,0,0,0,2,3⟩] else []
  else
    if k < 247266 then
      if k < 247264 then
        if k = 246323 then [⟨4,3,3,0,2,0,0,4⟩] else []
      else
        if k = 247264 then [⟨0,3,4,3,4,2,0,0⟩] else []
    else
      if k < 247276 then
        if k = 247266 then [⟨0,3,4,4,2,3,0,0⟩] else []
      else
        if k = 247276 then [⟨0,4,3,4,3,0,2,0⟩] else []

def index1675Part58 (k : ℕ) : List Row :=
  if k < 247290 then
    if k < 247286 then
      if k < 247284 then
        if k = 247282 then [⟨2,3,0,4,4,3,0,0⟩] else []
      else
        if k = 247284 then [⟨3,0,3,4,2,4,0,0⟩] else []
    else
      if k < 247288 then
        if k = 247286 then [⟨3,0,4,2,3,4,0,0⟩] else []
      else
        if k = 247288 then [⟨3,0,3,4,4,0,2,0⟩] else []
  else
    if k < 247300 then
      if k < 247296 then
        if k = 247290 then [⟨3,2,0,4,3,4,0,0⟩] else []
      else
        if k = 247296 then [⟨3,0,4,4,2,0,3,0⟩] else []
    else
      if k < 247302 then
        if k = 247300 then [⟨2,4,0,4,3,0,3,0⟩] else []
      else
        if k = 247302 then [⟨3,0,4,4,3,0,0,2⟩] else []

def index1675Part59 (k : ℕ) : List Row :=
  if k < 247314 then
    if k < 247310 then
      if k < 247306 then
        if k = 247304 then [⟨4,0,2,4,3,0,3,0⟩] else []
      else
        if k = 247306 then [⟨4,0,3,2,4,0,3,0⟩] else []
    else
      if k < 247312 then
        if k = 247310 then [⟨4,0,3,4,0,2,3,0⟩] else []
      else
        if k = 247312 then [⟨2,4,3,0,3,0,4,0⟩] else []
  else
    if k < 247320 then
      if k < 247318 then
        if k = 247314 then [⟨3,2,4,0,3,0,4,0⟩] else []
      else
        if k = 247318 then [⟨3,4,0,2,3,0,4,0⟩,⟨4,3,0,0,4,3,2,0⟩] else []
    else
      if k < 247324 then
        if k = 247320 then [⟨4,0,4,3,0,3,0,2⟩] else []
      else
        if k = 247324 then [⟨3,4,2,0,0,4,3,0⟩] else []

def index1675Part60 (k : ℕ) : List Row :=
  if k < 247336 then
    if k < 247332 then
      if k < 247328 then
        if k = 247326 then [⟨4,0,4,3,2,0,0,3⟩,⟨4,2,3,0,0,4,3,0⟩] else []
      else
        if k = 247328 then [⟨4,3,0,3,0,2,4,0⟩] else []
    else
      if k < 247334 then
        if k = 247332 then [⟨4,3,0,3,0,4,0,2⟩] else []
      else
        if k = 247334 then [⟨4,3,2,0,0,3,4,0⟩] else []
  else
    if k < 247344 then
      if k < 247340 then
        if k = 247336 then [⟨4,3,0,2,4,0,0,3⟩] else []
      else
        if k = 247340 then [⟨4,3,0,4,0,2,0,3⟩] else []
    else
      if k < 247348 then
        if k = 247344 then [⟨4,2,4,0,0,3,0,3⟩] else []
      else
        if k = 247348 then [⟨3,4,3,0,2,0,0,4⟩,⟨4,4,0,2,0,3,0,3⟩] else []

def index1675Part61 (k : ℕ) : List Row :=
  if k < 248303 then
    if k < 248299 then
      if k < 248293 then
        if k = 247354 then [⟨4,4,0,3,0,0,2,3⟩] else []
      else
        if k = 248293 then [⟨0,3,3,4,4,2,0,0⟩] else []
    else
      if k < 248301 then
        if k = 248299 then [⟨0,4,2,4,3,3,0,0⟩] else []
      else
        if k = 248301 then [⟨0,4,3,2,4,3,0,0⟩] else []
  else
    if k < 248311 then
      if k < 248307 then
        if k = 248303 then [⟨0,3,4,4,3,0,2,0⟩,⟨0,4,3,3,2,4,0,0⟩,⟨2,0,4,4,3,3,0,0⟩] else []
      else
        if k = 248307 then [⟨0,4,3,3,4,0,2,0⟩] else []
    else
      if k < 248315 then
        if k = 248311 then [⟨3,0,2,4,4,3,0,0⟩] else []
      else
        if k = 248315 then [⟨0,4,4,3,2,0,3,0⟩,⟨2,3,0,4,3,4,0,0⟩] else []

def index1675Part62 (k : ℕ) : List Row :=
  if k < 248335 then
    if k < 248331 then
      if k < 248327 then
        if k = 248321 then [⟨0,4,4,3,3,0,0,2⟩,⟨3,2,0,3,4,4,0,0⟩] else []
      else
        if k = 248327 then [⟨3,0,4,4,0,3,2,0⟩] else []
    else
      if k < 248333 then
        if k = 248331 then [⟨2,4,0,3,4,0,3,0⟩] else []
      else
        if k = 248333 then [⟨3,0,4,3,4,0,0,2⟩] else []
  else
    if k < 248343 then
      if k < 248339 then
        if k = 248335 then [⟨4,0,2,3,4,0,3,0⟩] else []
      else
        if k = 248339 then [⟨2,3,4,0,3,0,4,0⟩,⟨3,3,0,4,0,4,2,0⟩,⟨4,0,3,3,0,4,2,0⟩,⟨4,0,4,0,3,3,2,0⟩] else []
    else
      if k < 248345 then
        if k = 248343 then [⟨3,3,0,4,2,0,4,0⟩,⟨3,4,0,0,4,3,2,0⟩,⟨4,0,3,3,2,0,4,0⟩] else []
      else
        if k = 248345 then [⟨4,0,4,2,0,3,3,0⟩] else []

def index1675Part63 (k : ℕ) : List Row :=
  if k < 248355 then
    if k < 248351 then
      if k < 248349 then
        if k = 248347 then [⟨3,3,2,0,4,0,4,0⟩] else []
      else
        if k = 248349 then [⟨4,0,3,4,0,3,0,2⟩,⟨4,2,0,3,3,0,4,0⟩,⟨4,2,0,4,0,3,3,0⟩] else []
    else
      if k < 248353 then
        if k = 248351 then [⟨4,3,0,0,3,4,2,0⟩] else []
      else
        if k = 248353 then [⟨3,4,0,3,0,2,4,0⟩,⟨4,3,0,0,4,2,3,0⟩] else []
  else
    if k < 248359 then
      if k < 248357 then
        if k = 248355 then [⟨2,4,3,0,4,0,0,3⟩,⟨4,0,3,4,2,0,0,3⟩] else []
      else
        if k = 248357 then [⟨3,2,4,0,4,0,0,3⟩,⟨3,4,0,3,0,4,0,2⟩,⟨4,0,4,2,3,0,0,3⟩,⟨4,3,0,2,0,4,3,0⟩] else []
    else
      if k < 248361 then
        if k = 248359 then [⟨3,4,2,0,0,3,4,0⟩] else []
      else
        if k = 248361 then [⟨3,4,0,2,4,0,0,3⟩,⟨4,2,0,4,3,0,0,3⟩,⟨4,2,3,0,0,3,4,0⟩] else []

def index1675Part64 (k : ℕ) : List Row :=
  if k < 248373 then
    if k < 248369 then
      if k < 248367 then
        if k = 248365 then [⟨3,4,0,4,0,2,0,3⟩] else []
      else
        if k = 248367 then [⟨2,4,3,3,0,0,0,4⟩] else []
    else
      if k < 248371 then
        if k = 248369 then [⟨3,2,4,3,0,0,0,4⟩] else []
      else
        if k = 248371 then [⟨3,3,2,4,0,0,0,4⟩] else []
  else
    if k < 248377 then
      if k < 248375 then
        if k = 248373 then [⟨4,3,0,4,0,0,3,2⟩] else []
      else
        if k = 248375 then [⟨3,3,4,0,2,0,0,4⟩] else []
    else
      if k < 248383 then
        if k = 248377 then [⟨4,4,0,0,3,2,0,3⟩] else []
      else
        if k = 248383 then [⟨4,3,2,0,3,0,0,4⟩] else []

def index1675Part65 (k : ℕ) : List Row :=
  if k < 249330 then
    if k < 248395 then
      if k < 248389 then
        if k = 248385 then [⟨4,3,3,0,0,0,4,2⟩] else []
      else
        if k = 248389 then [⟨4,3,3,0,0,2,0,4⟩] else []
    else
      if k < 249328 then
        if k = 248395 then [⟨4,4,2,0,0,0,3,3⟩] else []
      else
        if k = 249328 then [⟨0,3,4,2,4,3,0,0⟩] else []
  else
    if k < 249344 then
      if k < 249334 then
        if k = 249330 then [⟨0,3,4,3,2,4,0,0⟩,⟨0,4,2,3,4,3,0,0⟩] else []
      else
        if k = 249334 then [⟨0,3,4,3,4,0,2,0⟩,⟨0,4,3,2,3,4,0,0⟩,⟨2,0,4,3,4,3,0,0⟩] else []
    else
      if k < 249346 then
        if k = 249344 then [⟨0,4,3,4,2,0,3,0⟩,⟨3,0,2,4,3,4,0,0⟩] else []
      else
        if k = 249346 then [⟨0,4,4,2,3,0,3,0⟩,⟨0,4,4,3,0,3,2,0⟩,⟨2,3,0,3,4,4,0,0⟩,⟨3,0,3,2,4,4,0,0⟩] else []

def index1675Part66 (k : ℕ) : List Row :=
  if k < 249376 then
    if k < 249362 then
      if k < 249358 then
        if k = 249350 then [⟨0,4,3,4,3,0,0,2⟩] else []
      else
        if k = 249358 then [⟨3,0,4,2,4,0,3,0⟩] else []
    else
      if k < 249374 then
        if k = 249362 then [⟨3,0,3,4,4,0,0,2⟩,⟨3,0,4,4,0,2,3,0⟩,⟨3,2,0,4,4,0,3,0⟩] else []
      else
        if k = 249374 then [⟨3,2,3,0,4,0,4,0⟩,⟨4,0,3,2,3,0,4,0⟩,⟨4,0,4,0,3,2,3,0⟩] else []
  else
    if k < 249382 then
      if k < 249378 then
        if k = 249376 then [⟨2,4,3,0,0,4,3,0⟩,⟨3,4,0,0,3,4,2,0⟩] else []
      else
        if k = 249378 then [⟨3,2,4,0,0,4,3,0⟩,⟨3,4,0,0,4,2,3,0⟩] else []
    else
      if k < 249392 then
        if k = 249382 then [⟨2,3,4,0,4,0,0,3⟩,⟨3,4,0,2,0,4,3,0⟩] else []
      else
        if k = 249392 then [⟨4,0,4,3,0,2,0,3⟩,⟨4,2,0,3,4,0,0,3⟩,⟨4,3,0,0,4,3,0,2⟩,⟨4,3,0,2,0,3,4,0⟩] else []

def index1675Part67 (k : ℕ) : List Row :=
  if k < 249414 then
    if k < 249408 then
      if k < 249398 then
        if k = 249394 then [⟨2,3,4,3,0,0,0,4⟩,⟨2,4,4,0,0,3,0,3⟩] else []
      else
        if k = 249398 then [⟨3,2,3,4,0,0,0,4⟩,⟨3,4,0,4,0,0,3,2⟩] else []
    else
      if k < 249410 then
        if k = 249408 then [⟨3,4,2,0,3,0,0,4⟩] else []
      else
        if k = 249410 then [⟨3,4,3,0,0,0,4,2⟩,⟨4,2,3,0,3,0,0,4⟩,⟨4,3,0,3,2,0,0,4⟩,⟨4,3,0,4,0,0,2,3⟩,⟨4,3,2,0,0,4,0,3⟩,⟨4,4,0,0,2,3,0,3⟩,⟨4,4,0,0,3,0,3,2⟩] else []
  else
    if k < 250359 then
      if k < 250353 then
        if k = 249414 then [⟨3,4,3,0,0,2,0,4⟩] else []
      else
        if k = 250353 then [⟨0,2,4,4,3,3,0,0⟩] else []
    else
      if k < 250361 then
        if k = 250359 then [⟨0,3,3,4,2,4,0,0⟩] else []
      else
        if k = 250361 then [⟨0,3,4,2,3,4,0,0⟩] else []

def index1675Part68 (k : ℕ) : List Row :=
  if k < 250377 then
    if k < 250371 then
      if k < 250367 then
        if k = 250363 then [⟨0,3,3,4,4,0,2,0⟩,⟨0,4,2,3,3,4,0,0⟩,⟨2,0,3,4,4,3,0,0⟩] else []
      else
        if k = 250367 then [⟨2,0,4,3,3,4,0,0⟩] else []
    else
      if k < 250375 then
        if k = 250371 then [⟨0,3,4,4,2,0,3,0⟩] else []
      else
        if k = 250375 then [⟨0,4,3,4,0,3,2,0⟩,⟨3,0,2,3,4,4,0,0⟩] else []
  else
    if k < 250387 then
      if k < 250381 then
        if k = 250377 then [⟨0,3,4,4,3,0,0,2⟩] else []
      else
        if k = 250381 then [⟨0,4,3,3,4,0,0,2⟩,⟨0,4,4,3,0,2,3,0⟩] else []
    else
      if k < 250391 then
        if k = 250387 then [⟨2,3,0,4,4,0,3,0⟩] else []
      else
        if k = 250391 then [⟨3,0,4,3,0,4,2,0⟩] else []

def index1675Part69 (k : ℕ) : List Row :=
  if k < 250405 then
    if k < 250401 then
      if k < 250399 then
        if k = 250395 then [⟨3,0,4,3,2,0,4,0⟩] else []
      else
        if k = 250399 then [⟨2,3,3,0,4,0,4,0⟩,⟨2,4,0,3,3,0,4,0⟩,⟨2,4,0,4,0,3,3,0⟩,⟨4,0,3,0,4,3,2,0⟩] else []
    else
      if k < 250403 then
        if k = 250401 then [⟨3,0,4,4,0,3,0,2⟩] else []
      else
        if k = 250403 then [⟨2,3,4,0,0,4,3,0⟩,⟨4,0,2,3,3,0,4,0⟩,⟨4,0,2,4,0,3,3,0⟩] else []
  else
    if k < 250409 then
      if k < 250407 then
        if k = 250405 then [⟨3,3,0,2,4,0,4,0⟩] else []
      else
        if k = 250407 then [⟨3,0,4,4,2,0,0,3⟩,⟨4,0,4,0,2,3,3,0⟩] else []
    else
      if k < 250411 then
        if k = 250409 then [⟨3,3,0,4,0,2,4,0⟩,⟨4,0,3,3,0,2,4,0⟩] else []
      else
        if k = 250411 then [⟨2,4,0,4,3,0,0,3⟩,⟨2,4,3,0,0,3,4,0⟩] else []

def index1675Part70 (k : ℕ) : List Row :=
  if k < 250421 then
    if k < 250417 then
      if k < 250415 then
        if k = 250413 then [⟨3,2,4,0,0,3,4,0⟩,⟨3,3,0,4,0,4,0,2⟩,⟨4,0,3,3,0,4,0,2⟩,⟨4,0,4,0,3,3,0,2⟩,⟨4,2,0,3,0,4,3,0⟩] else []
      else
        if k = 250415 then [⟨4,0,2,4,3,0,0,3⟩] else []
    else
      if k < 250419 then
        if k = 250417 then [⟨3,4,0,0,4,3,0,2⟩,⟨3,4,0,2,0,3,4,0⟩,⟨4,0,3,2,4,0,0,3⟩] else []
      else
        if k = 250419 then [⟨4,3,0,0,2,4,3,0⟩] else []
  else
    if k < 250425 then
      if k < 250423 then
        if k = 250421 then [⟨4,0,3,4,0,2,0,3⟩,⟨4,3,0,0,3,2,4,0⟩] else []
      else
        if k = 250423 then [⟨2,3,3,4,0,0,0,4⟩] else []
    else
      if k < 250435 then
        if k = 250425 then [⟨4,0,4,3,0,0,3,2⟩,⟨4,3,0,0,3,4,0,2⟩] else []
      else
        if k = 250435 then [⟨3,4,0,3,2,0,0,4⟩,⟨3,4,0,4,0,0,2,3⟩,⟨3,4,2,0,0,4,0,3⟩] else []

def index1675Part71 (k : ℕ) : List Row :=
  if k < 250453 then
    if k < 250447 then
      if k < 250441 then
        if k = 250437 then [⟨3,3,4,0,0,0,4,2⟩,⟨4,2,3,0,0,4,0,3⟩] else []
      else
        if k = 250441 then [⟨3,3,4,0,0,2,0,4⟩,⟨4,3,0,2,3,0,0,4⟩] else []
    else
      if k < 250449 then
        if k = 250447 then [⟨4,4,0,0,3,0,2,3⟩] else []
      else
        if k = 250449 then [⟨4,2,4,0,0,0,3,3⟩] else []
  else
    if k < 251384 then
      if k < 250459 then
        if k = 250453 then [⟨4,4,0,2,0,0,3,3⟩] else []
      else
        if k = 250459 then [⟨4,3,3,0,0,0,2,4⟩] else []
    else
      if k < 251386 then
        if k = 251384 then [⟨0,2,4,3,4,3,0,0⟩] else []
      else
        if k = 251386 then [⟨0,3,2,4,4,3,0,0⟩] else []

def index1675Part72 (k : ℕ) : List Row :=
  if k < 251408 then
    if k < 251404 then
      if k < 251402 then
        if k = 251396 then [⟨2,0,3,4,3,4,0,0⟩] else []
      else
        if k = 251402 then [⟨0,3,4,4,0,3,2,0⟩] else []
    else
      if k < 251406 then
        if k = 251404 then [⟨0,4,2,4,3,0,3,0⟩] else []
      else
        if k = 251406 then [⟨0,4,3,2,4,0,3,0⟩] else []
  else
    if k < 251416 then
      if k < 251410 then
        if k = 251408 then [⟨0,3,4,3,4,0,0,2⟩,⟨2,0,4,4,3,0,3,0⟩] else []
      else
        if k = 251410 then [⟨0,4,3,4,0,2,3,0⟩] else []
    else
      if k < 251420 then
        if k = 251416 then [⟨3,0,2,4,4,0,3,0⟩] else []
      else
        if k = 251420 then [⟨0,4,4,3,0,3,0,2⟩,⟨3,0,3,4,0,4,2,0⟩] else []

def index1675Part73 (k : ℕ) : List Row :=
  if k < 251434 then
    if k < 251430 then
      if k < 251426 then
        if k = 251424 then [⟨3,0,3,4,2,0,4,0⟩] else []
      else
        if k = 251426 then [⟨0,4,4,3,2,0,0,3⟩,⟨3,0,4,2,3,0,4,0⟩] else []
    else
      if k < 251432 then
        if k = 251430 then [⟨3,2,0,4,3,0,4,0⟩] else []
      else
        if k = 251432 then [⟨4,0,3,0,3,4,2,0⟩] else []
  else
    if k < 251442 then
      if k < 251438 then
        if k = 251434 then [⟨4,0,3,0,4,2,3,0⟩] else []
      else
        if k = 251438 then [⟨2,3,4,0,0,3,4,0⟩,⟨4,0,3,2,0,4,3,0⟩] else []
    else
      if k < 251444 then
        if k = 251442 then [⟨2,4,0,3,4,0,0,3⟩] else []
      else
        if k = 251444 then [⟨3,4,0,0,2,4,3,0⟩] else []

def index1675Part74 (k : ℕ) : List Row :=
  if k < 251456 then
    if k < 251450 then
      if k < 251448 then
        if k = 251446 then [⟨3,4,0,0,3,2,4,0⟩,⟨4,0,2,3,4,0,0,3⟩] else []
      else
        if k = 251448 then [⟨4,2,0,3,0,3,4,0⟩] else []
    else
      if k < 251454 then
        if k = 251450 then [⟨3,4,0,0,3,4,0,2⟩] else []
      else
        if k = 251454 then [⟨4,0,3,4,0,0,3,2⟩,⟨4,3,0,0,2,3,4,0⟩] else []
  else
    if k < 251462 then
      if k < 251460 then
        if k = 251456 then [⟨4,0,4,2,0,3,0,3⟩] else []
      else
        if k = 251460 then [⟨2,4,3,0,3,0,0,4⟩,⟨4,2,0,4,0,3,0,3⟩] else []
    else
      if k < 251464 then
        if k = 251462 then [⟨3,2,4,0,3,0,0,4⟩,⟨4,0,4,3,0,0,2,3⟩] else []
      else
        if k = 251464 then [⟨4,3,0,0,4,2,0,3⟩] else []

def index1675Part75 (k : ℕ) : List Row :=
  if k < 251482 then
    if k < 251472 then
      if k < 251468 then
        if k = 251466 then [⟨3,4,0,2,3,0,0,4⟩] else []
      else
        if k = 251468 then [⟨4,3,0,2,0,4,0,3⟩] else []
    else
      if k < 251476 then
        if k = 251472 then [⟨4,3,0,3,0,0,4,2⟩] else []
      else
        if k = 251476 then [⟨4,3,0,3,0,2,0,4⟩] else []
  else
    if k < 252413 then
      if k < 251484 then
        if k = 251482 then [⟨4,3,2,0,0,3,0,4⟩] else []
      else
        if k = 251484 then [⟨3,4,3,0,0,0,2,4⟩] else []
    else
      if k < 252417 then
        if k = 252413 then [⟨0,2,3,4,4,3,0,0⟩] else []
      else
        if k = 252417 then [⟨0,2,4,3,3,4,0,0⟩] else []

def index1675Part76 (k : ℕ) : List Row :=
  if k < 252435 then
    if k < 252427 then
      if k < 252421 then
        if k = 252419 then [⟨0,3,2,4,3,4,0,0⟩] else []
      else
        if k = 252421 then [⟨0,3,3,2,4,4,0,0⟩] else []
    else
      if k < 252433 then
        if k = 252427 then [⟨2,0,3,3,4,4,0,0⟩] else []
      else
        if k = 252433 then [⟨0,3,4,2,4,0,3,0⟩] else []
  else
    if k < 252439 then
      if k < 252437 then
        if k = 252435 then [⟨0,4,2,3,4,0,3,0⟩] else []
      else
        if k = 252437 then [⟨0,3,3,4,4,0,0,2⟩,⟨0,3,4,4,0,2,3,0⟩] else []
    else
      if k < 252443 then
        if k = 252439 then [⟨0,4,3,3,0,4,2,0⟩,⟨0,4,4,0,3,3,2,0⟩,⟨2,0,4,3,4,0,3,0⟩] else []
      else
        if k = 252443 then [⟨0,4,3,3,2,0,4,0⟩] else []

def index1675Part77 (k : ℕ) : List Row :=
  if k < 252457 then
    if k < 252451 then
      if k < 252449 then
        if k = 252445 then [⟨0,4,4,2,0,3,3,0⟩] else []
      else
        if k = 252449 then [⟨0,4,3,4,0,3,0,2⟩] else []
    else
      if k < 252455 then
        if k = 252451 then [⟨3,0,4,0,4,3,2,0⟩] else []
      else
        if k = 252455 then [⟨0,4,3,4,2,0,0,3⟩,⟨2,3,0,4,3,0,4,0⟩,⟨4,0,0,4,3,3,2,0⟩] else []
  else
    if k < 252463 then
      if k < 252461 then
        if k = 252457 then [⟨0,4,4,2,3,0,0,3⟩] else []
      else
        if k = 252461 then [⟨3,0,4,3,0,2,4,0⟩,⟨3,2,0,3,4,0,4,0⟩] else []
    else
      if k < 252465 then
        if k = 252463 then [⟨2,4,0,3,0,4,3,0⟩,⟨3,3,0,0,4,4,2,0⟩] else []
      else
        if k = 252465 then [⟨3,0,4,3,0,4,0,2⟩] else []

def index1675Part78 (k : ℕ) : List Row :=
  if k < 252485 then
    if k < 252473 then
      if k < 252469 then
        if k = 252467 then [⟨4,0,2,3,0,4,3,0⟩] else []
      else
        if k = 252469 then [⟨3,0,4,2,4,0,0,3⟩] else []
    else
      if k < 252479 then
        if k = 252473 then [⟨3,0,4,4,0,2,0,3⟩,⟨3,2,0,4,4,0,0,3⟩,⟨4,0,3,0,4,3,0,2⟩,⟨4,0,3,2,0,3,4,0⟩,⟨4,2,0,0,4,3,3,0⟩] else []
      else
        if k = 252479 then [⟨3,3,2,0,0,4,4,0⟩,⟨3,4,0,0,2,3,4,0⟩] else []
  else
    if k < 252489 then
      if k < 252487 then
        if k = 252485 then [⟨4,0,4,0,3,2,0,3⟩] else []
      else
        if k = 252487 then [⟨2,3,4,0,3,0,0,4⟩,⟨2,4,3,0,0,4,0,3⟩] else []
    else
      if k < 252491 then
        if k = 252489 then [⟨3,2,4,0,0,4,0,3⟩,⟨3,4,0,0,4,2,0,3⟩] else []
      else
        if k = 252491 then [⟨3,3,0,4,2,0,0,4⟩,⟨4,0,3,3,2,0,0,4⟩,⟨4,0,3,4,0,0,2,3⟩] else []

def index1675Part79 (k : ℕ) : List Row :=
  if k < 252501 then
    if k < 252497 then
      if k < 252495 then
        if k = 252493 then [⟨3,4,0,2,0,4,0,3⟩] else []
      else
        if k = 252495 then [⟨3,3,2,0,4,0,0,4⟩] else []
    else
      if k < 252499 then
        if k = 252497 then [⟨3,4,0,3,0,0,4,2⟩,⟨4,2,0,3,3,0,0,4⟩,⟨4,3,0,0,4,0,3,2⟩] else []
      else
        if k = 252499 then [⟨2,4,4,0,0,0,3,3⟩] else []
  else
    if k < 252509 then
      if k < 252507 then
        if k = 252501 then [⟨3,4,0,3,0,2,0,4⟩] else []
      else
        if k = 252507 then [⟨3,4,2,0,0,3,0,4⟩] else []
    else
      if k < 252511 then
        if k = 252509 then [⟨4,2,3,0,0,3,0,4⟩,⟨4,4,0,0,0,3,3,2⟩] else []
      else
        if k = 252511 then [⟨3,3,4,0,0,0,2,4⟩] else []

def index1675Part80 (k : ℕ) : List Row :=
  if k < 253466 then
    if k < 253450 then
      if k < 253446 then
        if k = 252515 then [⟨4,4,0,0,2,0,3,3⟩] else []
      else
        if k = 253446 then [⟨0,2,3,4,3,4,0,0⟩] else []
    else
      if k < 253458 then
        if k = 253450 then [⟨0,3,2,3,4,4,0,0⟩] else []
      else
        if k = 253458 then [⟨0,2,4,4,3,0,3,0⟩] else []
  else
    if k < 253470 then
      if k < 253468 then
        if k = 253466 then [⟨0,3,4,3,0,4,2,0⟩] else []
      else
        if k = 253468 then [⟨2,0,3,4,4,0,3,0⟩] else []
    else
      if k < 253474 then
        if k = 253470 then [⟨0,3,4,3,2,0,4,0⟩] else []
      else
        if k = 253474 then [⟨0,4,3,2,3,0,4,0⟩,⟨0,4,4,0,3,2,3,0⟩] else []

def index1675Part81 (k : ℕ) : List Row :=
  if k < 253490 then
    if k < 253484 then
      if k < 253482 then
        if k = 253476 then [⟨0,3,4,4,0,3,0,2⟩] else []
      else
        if k = 253482 then [⟨0,3,4,4,2,0,0,3⟩] else []
    else
      if k < 253486 then
        if k = 253484 then [⟨3,0,2,4,3,0,4,0⟩,⟨3,0,4,0,3,4,2,0⟩] else []
      else
        if k = 253486 then [⟨2,3,0,3,4,0,4,0⟩,⟨3,0,3,2,4,0,4,0⟩,⟨3,0,4,0,4,2,3,0⟩,⟨4,0,0,3,4,3,2,0⟩] else []
  else
    if k < 253494 then
      if k < 253492 then
        if k = 253490 then [⟨3,0,3,4,0,2,4,0⟩,⟨3,0,4,2,0,4,3,0⟩,⟨4,0,0,4,3,2,3,0⟩] else []
      else
        if k = 253492 then [⟨0,4,4,3,0,2,0,3⟩] else []
    else
      if k < 253498 then
        if k = 253494 then [⟨3,0,3,4,0,4,0,2⟩,⟨3,2,0,4,0,4,3,0⟩] else []
      else
        if k = 253498 then [⟨2,3,0,4,4,0,0,3⟩,⟨2,4,0,3,0,3,4,0⟩] else []

def index1675Part82 (k : ℕ) : List Row :=
  if k < 253514 then
    if k < 253506 then
      if k < 253502 then
        if k = 253500 then [⟨4,0,3,0,2,4,3,0⟩] else []
      else
        if k = 253502 then [⟨4,0,2,3,0,3,4,0⟩,⟨4,0,3,0,3,2,4,0⟩] else []
    else
      if k < 253510 then
        if k = 253506 then [⟨3,0,4,4,0,0,3,2⟩,⟨3,2,3,0,0,4,4,0⟩,⟨4,0,3,0,3,4,0,2⟩,⟨4,2,0,0,3,4,3,0⟩] else []
      else
        if k = 253510 then [⟨2,4,0,4,0,3,0,3⟩] else []
  else
    if k < 253522 then
      if k < 253518 then
        if k = 253514 then [⟨2,3,4,0,0,4,0,3⟩,⟨4,0,2,4,0,3,0,3⟩] else []
      else
        if k = 253518 then [⟨4,0,4,0,2,3,0,3⟩,⟨4,0,4,0,3,0,3,2⟩] else []
    else
      if k < 253524 then
        if k = 253522 then [⟨3,2,3,0,4,0,0,4⟩,⟨3,4,0,0,4,0,3,2⟩,⟨4,0,3,2,3,0,0,4⟩] else []
      else
        if k = 253524 then [⟨4,2,0,3,0,4,0,3⟩] else []

def index1675Part83 (k : ℕ) : List Row :=
  if k < 253550 then
    if k < 253540 then
      if k < 253534 then
        if k = 253530 then [⟨4,3,0,0,2,4,0,3⟩] else []
      else
        if k = 253534 then [⟨4,3,0,0,4,0,2,3⟩] else []
    else
      if k < 253546 then
        if k = 253540 then [⟨4,3,0,2,0,3,0,4⟩] else []
      else
        if k = 253546 then [⟨4,3,0,3,0,0,2,4⟩,⟨4,4,0,0,0,3,2,3⟩] else []
  else
    if k < 254489 then
      if k < 254477 then
        if k = 253550 then [⟨4,3,2,0,0,0,4,3⟩] else []
      else
        if k = 254477 then [⟨0,2,3,3,4,4,0,0⟩] else []
    else
      if k < 254491 then
        if k = 254489 then [⟨0,2,4,3,4,0,3,0⟩] else []
      else
        if k = 254491 then [⟨0,3,2,4,4,0,3,0⟩] else []

def index1675Part84 (k : ℕ) : List Row :=
  if k < 254507 then
    if k < 254501 then
      if k < 254499 then
        if k = 254495 then [⟨0,3,3,4,0,4,2,0⟩] else []
      else
        if k = 254499 then [⟨0,3,3,4,2,0,4,0⟩,⟨0,4,3,0,4,3,2,0⟩] else []
    else
      if k < 254503 then
        if k = 254501 then [⟨0,3,4,2,3,0,4,0⟩] else []
      else
        if k = 254503 then [⟨0,4,2,3,3,0,4,0⟩,⟨0,4,2,4,0,3,3,0⟩] else []
  else
    if k < 254513 then
      if k < 254509 then
        if k = 254507 then [⟨0,4,4,0,2,3,3,0⟩,⟨2,0,4,3,3,0,4,0⟩,⟨2,0,4,4,0,3,3,0⟩] else []
      else
        if k = 254509 then [⟨0,4,3,3,0,2,4,0⟩] else []
    else
      if k < 254515 then
        if k = 254513 then [⟨0,4,3,3,0,4,0,2⟩,⟨0,4,4,0,3,3,0,2⟩] else []
      else
        if k = 254515 then [⟨0,4,2,4,3,0,0,3⟩,⟨3,0,2,3,4,0,4,0⟩] else []

def index1675Part85 (k : ℕ) : List Row :=
  if k < 254525 then
    if k < 254521 then
      if k < 254519 then
        if k = 254517 then [⟨0,4,3,2,4,0,0,3⟩] else []
      else
        if k = 254519 then [⟨2,0,4,4,3,0,0,3⟩,⟨2,3,0,4,0,4,3,0⟩,⟨4,0,0,3,3,4,2,0⟩] else []
    else
      if k < 254523 then
        if k = 254521 then [⟨0,4,3,4,0,2,0,3⟩,⟨4,0,0,3,4,2,3,0⟩] else []
      else
        if k = 254523 then [⟨2,4,0,0,4,3,3,0⟩,⟨4,0,0,4,2,3,3,0⟩] else []
  else
    if k < 254529 then
      if k < 254527 then
        if k = 254525 then [⟨0,4,4,3,0,0,3,2⟩,⟨3,0,4,0,4,3,0,2⟩,⟨3,0,4,2,0,3,4,0⟩] else []
      else
        if k = 254527 then [⟨3,0,2,4,4,0,0,3⟩,⟨4,0,2,0,4,3,3,0⟩] else []
    else
      if k < 254531 then
        if k = 254529 then [⟨3,2,0,4,0,3,4,0⟩,⟨4,0,0,4,3,3,0,2⟩] else []
      else
        if k = 254531 then [⟨2,3,3,0,0,4,4,0⟩] else []

def index1675Part86 (k : ℕ) : List Row :=
  if k < 254543 then
    if k < 254537 then
      if k < 254535 then
        if k = 254533 then [⟨3,3,0,0,4,2,4,0⟩] else []
      else
        if k = 254535 then [⟨4,0,3,0,2,3,4,0⟩] else []
    else
      if k < 254541 then
        if k = 254537 then [⟨3,3,0,0,4,4,0,2⟩,⟨3,3,0,2,0,4,4,0⟩] else []
      else
        if k = 254541 then [⟨4,2,0,0,3,3,4,0⟩] else []
  else
    if k < 254547 then
      if k < 254545 then
        if k = 254543 then [⟨3,0,4,3,2,0,0,4⟩,⟨3,0,4,4,0,0,2,3⟩] else []
      else
        if k = 254545 then [⟨4,0,3,0,4,2,0,3⟩] else []
    else
      if k < 254549 then
        if k = 254547 then [⟨2,3,3,0,4,0,0,4⟩,⟨2,4,0,3,3,0,0,4⟩] else []
      else
        if k = 254549 then [⟨4,0,3,2,0,4,0,3⟩] else []

def index1675Part87 (k : ℕ) : List Row :=
  if k < 254559 then
    if k < 254555 then
      if k < 254553 then
        if k = 254551 then [⟨4,0,2,3,3,0,0,4⟩] else []
      else
        if k = 254553 then [⟨3,3,0,2,4,0,0,4⟩,⟨3,3,0,4,0,0,4,2⟩,⟨4,0,3,3,0,0,4,2⟩] else []
    else
      if k < 254557 then
        if k = 254555 then [⟨3,4,0,0,2,4,0,3⟩,⟨4,0,4,0,3,0,2,3⟩] else []
      else
        if k = 254557 then [⟨3,3,0,4,0,2,0,4⟩,⟨4,0,3,3,0,2,0,4⟩] else []
  else
    if k < 254565 then
      if k < 254561 then
        if k = 254559 then [⟨2,4,3,0,0,3,0,4⟩,⟨3,4,0,0,4,0,2,3⟩] else []
      else
        if k = 254561 then [⟨3,2,4,0,0,3,0,4⟩,⟨4,0,4,2,0,0,3,3⟩] else []
    else
      if k < 254569 then
        if k = 254565 then [⟨3,4,0,2,0,3,0,4⟩,⟨4,2,0,4,0,0,3,3⟩,⟨4,3,0,0,3,0,4,2⟩] else []
      else
        if k = 254569 then [⟨4,3,0,0,3,2,0,4⟩] else []

def index1675Part88 (k : ℕ) : List Row :=
  if k < 254587 then
    if k < 254577 then
      if k < 254575 then
        if k = 254571 then [⟨3,4,0,3,0,0,2,4⟩] else []
      else
        if k = 254575 then [⟨3,4,2,0,0,0,4,3⟩] else []
    else
      if k < 254581 then
        if k = 254577 then [⟨4,2,3,0,0,0,4,3⟩] else []
      else
        if k = 254581 then [⟨4,4,0,0,0,2,3,3⟩] else []
  else
    if k < 255526 then
      if k < 255518 then
        if k = 254587 then [⟨4,3,2,0,0,0,3,4⟩] else []
      else
        if k = 255518 then [⟨0,2,3,4,4,0,3,0⟩] else []
    else
      if k < 255532 then
        if k = 255526 then [⟨0,3,4,0,4,3,2,0⟩] else []
      else
        if k = 255532 then [⟨0,4,3,0,3,4,2,0⟩] else []

def index1675Part89 (k : ℕ) : List Row :=
  if k < 255544 then
    if k < 255538 then
      if k < 255536 then
        if k = 255534 then [⟨0,4,3,0,4,2,3,0⟩] else []
      else
        if k = 255536 then [⟨0,3,4,3,0,2,4,0⟩,⟨2,0,3,4,3,0,4,0⟩] else []
    else
      if k < 255540 then
        if k = 255538 then [⟨0,4,3,2,0,4,3,0⟩] else []
      else
        if k = 255540 then [⟨0,3,4,3,0,4,0,2⟩] else []
  else
    if k < 255548 then
      if k < 255546 then
        if k = 255544 then [⟨0,3,4,2,4,0,0,3⟩,⟨3,0,3,0,4,4,2,0⟩] else []
      else
        if k = 255546 then [⟨0,4,2,3,4,0,0,3⟩] else []
    else
      if k < 255550 then
        if k = 255548 then [⟨0,3,4,4,0,2,0,3⟩,⟨3,0,2,4,0,4,3,0⟩] else []
      else
        if k = 255550 then [⟨2,0,4,3,4,0,0,3⟩] else []

def index1675Part90 (k : ℕ) : List Row :=
  if k < 255560 then
    if k < 255556 then
      if k < 255554 then
        if k = 255552 then [⟨3,0,4,0,2,4,3,0⟩] else []
      else
        if k = 255554 then [⟨0,4,3,4,0,0,3,2⟩,⟨2,3,0,4,0,3,4,0⟩,⟨3,0,4,0,3,2,4,0⟩] else []
    else
      if k < 255558 then
        if k = 255556 then [⟨0,4,4,2,0,3,0,3⟩,⟨2,4,0,0,3,4,3,0⟩] else []
      else
        if k = 255558 then [⟨3,0,4,0,3,4,0,2⟩] else []
  else
    if k < 255572 then
      if k < 255562 then
        if k = 255560 then [⟨4,0,0,3,4,3,0,2⟩,⟨4,0,2,0,3,4,3,0⟩] else []
      else
        if k = 255562 then [⟨0,4,4,3,0,0,2,3⟩] else []
    else
      if k < 255574 then
        if k = 255572 then [⟨3,0,3,4,2,0,0,4⟩] else []
      else
        if k = 255574 then [⟨2,4,0,3,0,4,0,3⟩,⟨3,0,4,2,3,0,0,4⟩] else []

def index1675Part91 (k : ℕ) : List Row :=
  if k < 255594 then
    if k < 255586 then
      if k < 255584 then
        if k = 255578 then [⟨3,2,0,4,3,0,0,4⟩,⟨4,0,2,3,0,4,0,3⟩,⟨4,0,3,0,4,0,3,2⟩] else []
      else
        if k = 255584 then [⟨4,2,0,0,4,3,0,3⟩] else []
    else
      if k < 255590 then
        if k = 255586 then [⟨2,3,4,0,0,3,0,4⟩] else []
      else
        if k = 255590 then [⟨3,4,0,0,3,0,4,2⟩] else []
  else
    if k < 255602 then
      if k < 255596 then
        if k = 255594 then [⟨3,4,0,0,3,2,0,4⟩] else []
      else
        if k = 255596 then [⟨4,2,0,3,0,3,0,4⟩] else []
    else
      if k < 255608 then
        if k = 255602 then [⟨4,3,0,0,2,3,0,4⟩] else []
      else
        if k = 255608 then [⟨4,3,0,2,0,0,4,3⟩] else []

def index1675Part92 (k : ℕ) : List Row :=
  if k < 256559 then
    if k < 256555 then
      if k < 255614 then
        if k = 255612 then [⟨3,4,2,0,0,0,3,4⟩] else []
      else
        if k = 255614 then [⟨4,2,3,0,0,0,3,4⟩] else []
    else
      if k < 256557 then
        if k = 256555 then [⟨0,4,0,4,3,3,2,0⟩] else []
      else
        if k = 256557 then [⟨0,2,4,3,3,0,4,0⟩,⟨0,2,4,4,0,3,3,0⟩] else []
  else
    if k < 256565 then
      if k < 256561 then
        if k = 256559 then [⟨0,3,2,4,3,0,4,0⟩,⟨0,3,4,0,3,4,2,0⟩] else []
      else
        if k = 256561 then [⟨0,3,3,2,4,0,4,0⟩,⟨0,3,4,0,4,2,3,0⟩] else []
    else
      if k < 256567 then
        if k = 256565 then [⟨0,3,3,4,0,2,4,0⟩,⟨0,3,4,2,0,4,3,0⟩] else []
      else
        if k = 256567 then [⟨0,4,2,3,0,4,3,0⟩,⟨2,0,3,3,4,0,4,0⟩,⟨3,0,0,4,4,3,2,0⟩] else []

def index1675Part93 (k : ℕ) : List Row :=
  if k < 256581 then
    if k < 256573 then
      if k < 256571 then
        if k = 256569 then [⟨0,2,4,4,3,0,0,3⟩,⟨0,3,3,4,0,4,0,2⟩] else []
      else
        if k = 256571 then [⟨2,0,4,3,0,4,3,0⟩] else []
    else
      if k < 256579 then
        if k = 256573 then [⟨0,4,3,0,4,3,0,2⟩,⟨0,4,3,2,0,3,4,0⟩] else []
      else
        if k = 256579 then [⟨2,0,3,4,4,0,0,3⟩] else []
  else
    if k < 256585 then
      if k < 256583 then
        if k = 256581 then [⟨0,3,4,4,0,0,3,2⟩] else []
      else
        if k = 256583 then [⟨3,0,2,4,0,3,4,0⟩] else []
    else
      if k < 256587 then
        if k = 256585 then [⟨0,4,4,0,3,2,0,3⟩,⟨4,0,0,2,4,3,3,0⟩] else []
      else
        if k = 256587 then [⟨3,0,4,0,2,3,4,0⟩,⟨4,0,0,3,2,4,3,0⟩] else []

def index1675Part94 (k : ℕ) : List Row :=
  if k < 256597 then
    if k < 256593 then
      if k < 256591 then
        if k = 256589 then [⟨4,0,0,3,3,2,4,0⟩] else []
      else
        if k = 256591 then [⟨0,4,3,3,2,0,0,4⟩,⟨0,4,3,4,0,0,2,3⟩,⟨2,4,0,0,3,3,4,0⟩] else []
    else
      if k < 256595 then
        if k = 256593 then [⟨3,2,0,3,0,4,4,0⟩,⟨4,0,0,3,3,4,0,2⟩] else []
      else
        if k = 256595 then [⟨4,0,2,0,3,3,4,0⟩] else []
  else
    if k < 256601 then
      if k < 256599 then
        if k = 256597 then [⟨3,0,4,0,4,2,0,3⟩] else []
      else
        if k = 256599 then [⟨3,3,0,0,2,4,4,0⟩] else []
    else
      if k < 256603 then
        if k = 256601 then [⟨3,0,4,2,0,4,0,3⟩,⟨4,0,0,4,3,2,0,3⟩] else []
      else
        if k = 256603 then [⟨2,3,0,4,3,0,0,4⟩] else []

def index1675Part95 (k : ℕ) : List Row :=
  if k < 256617 then
    if k < 256611 then
      if k < 256609 then
        if k = 256605 then [⟨3,0,4,3,0,0,4,2⟩,⟨3,2,0,4,0,4,0,3⟩] else []
      else
        if k = 256609 then [⟨3,0,4,3,0,2,0,4⟩,⟨3,2,0,3,4,0,0,4⟩] else []
    else
      if k < 256615 then
        if k = 256611 then [⟨4,0,3,0,2,4,0,3⟩] else []
      else
        if k = 256615 then [⟨2,4,0,4,0,0,3,3⟩,⟨4,0,3,0,4,0,2,3⟩] else []
  else
    if k < 256621 then
      if k < 256619 then
        if k = 256617 then [⟨4,0,4,0,0,3,3,2⟩,⟨4,2,0,0,3,4,0,3⟩] else []
      else
        if k = 256619 then [⟨4,0,2,4,0,0,3,3⟩] else []
    else
      if k < 256623 then
        if k = 256621 then [⟨4,0,3,2,0,3,0,4⟩] else []
      else
        if k = 256623 then [⟨4,0,4,0,2,0,3,3⟩] else []

def index1675Part96 (k : ℕ) : List Row :=
  if k < 256645 then
    if k < 256633 then
      if k < 256629 then
        if k = 256627 then [⟨2,4,3,0,0,0,4,3⟩,⟨3,3,0,4,0,0,2,4⟩,⟨3,3,2,0,0,4,0,4⟩,⟨3,4,0,0,2,3,0,4⟩,⟨4,0,3,3,0,0,2,4⟩] else []
      else
        if k = 256629 then [⟨3,2,4,0,0,0,4,3⟩,⟨4,3,0,0,0,4,3,2⟩] else []
    else
      if k < 256639 then
        if k = 256633 then [⟨3,4,0,2,0,0,4,3⟩] else []
      else
        if k = 256639 then [⟨4,3,0,0,3,0,2,4⟩] else []
  else
    if k < 257590 then
      if k < 257586 then
        if k = 256645 then [⟨4,3,0,2,0,0,3,4⟩] else []
      else
        if k = 257586 then [⟨0,2,3,4,3,0,4,0⟩,⟨0,4,0,3,4,3,2,0⟩] else []
    else
      if k < 257600 then
        if k = 257590 then [⟨0,3,2,3,4,0,4,0⟩,⟨0,4,0,4,3,2,3,0⟩] else []
      else
        if k = 257600 then [⟨0,2,4,3,4,0,0,3⟩,⟨0,3,4,0,4,3,0,2⟩,⟨0,3,4,2,0,3,4,0⟩,⟨0,4,3,0,2,4,3,0⟩,⟨2,0,3,4,0,4,3,0⟩,⟨3,0,0,4,3,4,2,0⟩] else []

def index1675Part97 (k : ℕ) : List Row :=
  if k < 257622 then
    if k < 257614 then
      if k < 257606 then
        if k = 257602 then [⟨0,3,2,4,4,0,0,3⟩,⟨0,4,2,3,0,3,4,0⟩,⟨0,4,3,0,3,2,4,0⟩,⟨3,0,0,4,4,2,3,0⟩] else []
      else
        if k = 257606 then [⟨0,4,3,0,3,4,0,2⟩,⟨2,0,4,3,0,3,4,0⟩] else []
    else
      if k < 257618 then
        if k = 257614 then [⟨0,4,2,4,0,3,0,3⟩,⟨3,0,3,0,4,2,4,0⟩] else []
      else
        if k = 257618 then [⟨0,3,4,3,2,0,0,4⟩,⟨0,3,4,4,0,0,2,3⟩,⟨0,4,4,0,2,3,0,3⟩,⟨0,4,4,0,3,0,3,2⟩,⟨2,0,4,4,0,3,0,3⟩,⟨2,3,0,3,0,4,4,0⟩,⟨3,0,3,0,4,4,0,2⟩,⟨3,0,3,2,0,4,4,0⟩,⟨3,2,0,0,4,4,3,0⟩,⟨4,0,0,2,3,4,3,0⟩] else []
  else
    if k < 257632 then
      if k < 257630 then
        if k = 257622 then [⟨0,4,3,2,3,0,0,4⟩,⟨4,0,0,3,2,3,4,0⟩] else []
      else
        if k = 257630 then [⟨2,3,0,4,0,4,0,3⟩,⟨3,0,4,0,4,0,3,2⟩] else []
    else
      if k < 257634 then
        if k = 257632 then [⟨3,0,2,4,3,0,0,4⟩,⟨4,0,0,3,4,2,0,3⟩] else []
      else
        if k = 257634 then [⟨2,3,0,3,4,0,0,4⟩,⟨2,4,0,0,4,3,0,3⟩,⟨3,0,3,2,4,0,0,4⟩,⟨3,0,3,4,0,0,4,2⟩,⟨4,0,0,4,2,3,0,3⟩,⟨4,0,0,4,3,0,3,2⟩] else []

def index1675Part98 (k : ℕ) : List Row :=
  if k < 257664 then
    if k < 257650 then
      if k < 257646 then
        if k = 257638 then [⟨3,0,3,4,0,2,0,4⟩,⟨4,0,2,0,4,3,0,3⟩] else []
      else
        if k = 257646 then [⟨2,4,0,3,0,3,0,4⟩,⟨4,0,3,0,3,0,4,2⟩] else []
    else
      if k < 257654 then
        if k = 257650 then [⟨4,0,2,3,0,3,0,4⟩,⟨4,0,3,0,3,2,0,4⟩] else []
      else
        if k = 257654 then [⟨2,3,4,0,0,0,4,3⟩,⟨3,2,3,0,0,4,0,4⟩,⟨3,4,0,0,0,4,3,2⟩,⟨4,0,4,0,0,3,2,3⟩] else []
  else
    if k < 257670 then
      if k < 257666 then
        if k = 257664 then [⟨2,4,3,0,0,0,3,4⟩,⟨3,4,0,0,3,0,2,4⟩,⟨4,2,0,3,0,0,4,3⟩,⟨4,3,0,0,0,3,4,2⟩] else []
      else
        if k = 257666 then [⟨3,2,4,0,0,0,3,4⟩,⟨4,3,0,0,0,4,2,3⟩] else []
    else
      if k < 258617 then
        if k = 257670 then [⟨3,4,0,2,0,0,3,4⟩,⟨4,3,0,0,2,0,4,3⟩] else []
      else
        if k = 258617 then [⟨0,2,3,3,4,0,4,0⟩] else []

def index1675Part99 (k : ℕ) : List Row :=
  if k < 258629 then
    if k < 258623 then
      if k < 258621 then
        if k = 258619 then [⟨0,3,3,0,4,4,2,0⟩,⟨0,4,0,3,3,4,2,0⟩] else []
      else
        if k = 258621 then [⟨0,2,4,3,0,4,3,0⟩,⟨0,4,0,3,4,2,3,0⟩] else []
    else
      if k < 258627 then
        if k = 258623 then [⟨0,3,2,4,0,4,3,0⟩,⟨0,4,0,4,2,3,3,0⟩] else []
      else
        if k = 258627 then [⟨0,3,4,0,2,4,3,0⟩,⟨0,4,2,0,4,3,3,0⟩] else []
  else
    if k < 258633 then
      if k < 258631 then
        if k = 258629 then [⟨0,2,3,4,4,0,0,3⟩,⟨0,3,4,0,3,2,4,0⟩,⟨0,4,0,4,3,3,0,2⟩] else []
      else
        if k = 258631 then [⟨2,0,4,0,4,3,3,0⟩,⟨3,0,0,3,4,4,2,0⟩] else []
    else
      if k < 258635 then
        if k = 258633 then [⟨0,3,4,0,3,4,0,2⟩] else []
      else
        if k = 258635 then [⟨0,4,3,0,2,3,4,0⟩,⟨2,0,3,4,0,3,4,0⟩] else []

def index1675Part100 (k : ℕ) : List Row :=
  if k < 258649 then
    if k < 258645 then
      if k < 258643 then
        if k = 258641 then [⟨3,0,0,4,4,3,0,2⟩] else []
      else
        if k = 258643 then [⟨2,3,0,0,4,4,3,0⟩] else []
    else
      if k < 258647 then
        if k = 258645 then [⟨0,4,3,0,4,2,0,3⟩] else []
      else
        if k = 258647 then [⟨0,3,3,4,2,0,0,4⟩,⟨3,0,2,3,0,4,4,0⟩] else []
  else
    if k < 258653 then
      if k < 258651 then
        if k = 258649 then [⟨0,3,4,2,3,0,0,4⟩,⟨0,4,3,2,0,4,0,3⟩] else []
      else
        if k = 258651 then [⟨0,4,2,3,3,0,0,4⟩] else []
    else
      if k < 258655 then
        if k = 258653 then [⟨0,4,3,3,0,0,4,2⟩,⟨3,2,0,0,4,3,4,0⟩,⟨4,0,0,2,3,3,4,0⟩] else []
      else
        if k = 258655 then [⟨0,4,4,0,3,0,2,3⟩,⟨2,0,4,3,3,0,0,4⟩] else []

def index1675Part101 (k : ℕ) : List Row :=
  if k < 258665 then
    if k < 258661 then
      if k < 258659 then
        if k = 258657 then [⟨0,4,3,3,0,2,0,4⟩] else []
      else
        if k = 258659 then [⟨3,0,2,4,0,4,0,3⟩] else []
    else
      if k < 258663 then
        if k = 258661 then [⟨0,4,4,2,0,0,3,3⟩] else []
      else
        if k = 258663 then [⟨3,0,2,3,4,0,0,4⟩,⟨3,0,4,0,2,4,0,3⟩] else []
  else
    if k < 258671 then
      if k < 258667 then
        if k = 258665 then [⟨4,0,0,3,4,0,3,2⟩] else []
      else
        if k = 258667 then [⟨2,4,0,0,3,4,0,3⟩,⟨3,0,4,0,4,0,2,3⟩] else []
    else
      if k < 258673 then
        if k = 258671 then [⟨4,0,0,4,3,0,2,3⟩,⟨4,0,2,0,3,4,0,3⟩] else []
      else
        if k = 258673 then [⟨3,0,4,2,0,3,0,4⟩] else []

def index1675Part102 (k : ℕ) : List Row :=
  if k < 258685 then
    if k < 258681 then
      if k < 258679 then
        if k = 258677 then [⟨3,2,0,4,0,3,0,4⟩,⟨3,3,0,0,4,0,4,2⟩] else []
      else
        if k = 258679 then [⟨2,3,3,0,0,4,0,4⟩,⟨3,0,4,3,0,0,2,4⟩] else []
    else
      if k < 258683 then
        if k = 258681 then [⟨3,3,0,0,4,2,0,4⟩] else []
      else
        if k = 258683 then [⟨4,0,3,0,2,3,0,4⟩] else []
  else
    if k < 258691 then
      if k < 258689 then
        if k = 258685 then [⟨3,3,0,2,0,4,0,4⟩] else []
      else
        if k = 258689 then [⟨3,4,0,0,0,3,4,2⟩,⟨4,0,3,2,0,0,4,3⟩,⟨4,0,4,0,0,2,3,3⟩,⟨4,2,0,0,3,3,0,4⟩,⟨4,2,0,0,4,0,3,3⟩] else []
    else
      if k < 258695 then
        if k = 258691 then [⟨2,3,4,0,0,0,3,4⟩,⟨3,4,0,0,0,4,2,3⟩] else []
      else
        if k = 258695 then [⟨3,4,0,0,2,0,4,3⟩] else []

def index1675Part103 (k : ℕ) : List Row :=
  if k < 259656 then
    if k < 259642 then
      if k < 258707 then
        if k = 258701 then [⟨4,2,0,3,0,0,3,4⟩] else []
      else
        if k = 258707 then [⟨4,3,0,0,2,0,3,4⟩] else []
    else
      if k < 259650 then
        if k = 259642 then [⟨0,3,0,4,4,3,2,0⟩] else []
      else
        if k = 259650 then [⟨0,2,3,4,0,4,3,0⟩] else []
  else
    if k < 259660 then
      if k < 259658 then
        if k = 259656 then [⟨0,2,4,3,0,3,4,0⟩] else []
      else
        if k = 259658 then [⟨0,3,2,4,0,3,4,0⟩] else []
    else
      if k < 259662 then
        if k = 259660 then [⟨0,4,0,3,4,3,0,2⟩,⟨0,4,2,0,3,4,3,0⟩] else []
      else
        if k = 259662 then [⟨0,3,4,0,2,3,4,0⟩] else []

def index1675Part104 (k : ℕ) : List Row :=
  if k < 259674 then
    if k < 259670 then
      if k < 259668 then
        if k = 259664 then [⟨2,0,4,0,3,4,3,0⟩] else []
      else
        if k = 259668 then [⟨0,2,4,4,0,3,0,3⟩,⟨3,0,0,4,2,4,3,0⟩] else []
    else
      if k < 259672 then
        if k = 259670 then [⟨3,0,0,4,3,2,4,0⟩] else []
      else
        if k = 259672 then [⟨0,3,4,0,4,2,0,3⟩,⟨3,0,2,0,4,4,3,0⟩] else []
  else
    if k < 259678 then
      if k < 259676 then
        if k = 259674 then [⟨3,0,0,4,3,4,0,2⟩] else []
      else
        if k = 259676 then [⟨0,3,4,2,0,4,0,3⟩] else []
    else
      if k < 259680 then
        if k = 259678 then [⟨0,4,2,3,0,4,0,3⟩,⟨0,4,3,0,4,0,3,2⟩,⟨2,3,0,0,4,3,4,0⟩] else []
      else
        if k = 259680 then [⟨0,3,4,3,0,0,4,2⟩,⟨3,0,3,0,2,4,4,0⟩] else []

def index1675Part105 (k : ℕ) : List Row :=
  if k < 259698 then
    if k < 259686 then
      if k < 259684 then
        if k = 259682 then [⟨2,0,4,3,0,4,0,3⟩] else []
      else
        if k = 259684 then [⟨0,3,4,3,0,2,0,4⟩,⟨2,0,3,4,3,0,0,4⟩] else []
    else
      if k < 259696 then
        if k = 259686 then [⟨3,2,0,0,3,4,4,0⟩] else []
      else
        if k = 259696 then [⟨4,0,0,2,4,3,0,3⟩] else []
  else
    if k < 259708 then
      if k < 259702 then
        if k = 259698 then [⟨3,0,4,0,3,0,4,2⟩,⟨4,0,0,3,2,4,0,3⟩] else []
      else
        if k = 259702 then [⟨2,3,0,4,0,3,0,4⟩,⟨3,0,4,0,3,2,0,4⟩,⟨4,0,0,3,4,0,2,3⟩] else []
    else
      if k < 259710 then
        if k = 259708 then [⟨3,0,3,4,0,0,2,4⟩] else []
      else
        if k = 259710 then [⟨4,0,3,0,0,4,3,2⟩] else []

def index1675Part106 (k : ℕ) : List Row :=
  if k < 259732 then
    if k < 259720 then
      if k < 259718 then
        if k = 259714 then [⟨2,4,0,3,0,0,4,3⟩] else []
      else
        if k = 259718 then [⟨4,0,2,3,0,0,4,3⟩] else []
    else
      if k < 259726 then
        if k = 259720 then [⟨4,0,3,0,3,0,2,4⟩] else []
      else
        if k = 259726 then [⟨4,0,3,2,0,0,3,4⟩] else []
  else
    if k < 259738 then
      if k < 259736 then
        if k = 259732 then [⟨3,4,0,0,2,0,3,4⟩] else []
      else
        if k = 259736 then [⟨4,3,0,0,0,2,4,3⟩] else []
    else
      if k < 260663 then
        if k = 259738 then [⟨4,3,0,0,0,3,2,4⟩] else []
      else
        if k = 260663 then [⟨0,0,4,4,3,3,2,0⟩] else []

def index1675Part107 (k : ℕ) : List Row :=
  if k < 260687 then
    if k < 260681 then
      if k < 260677 then
        if k = 260675 then [⟨0,3,0,4,3,4,2,0⟩] else []
      else
        if k = 260677 then [⟨0,3,0,4,4,2,3,0⟩] else []
    else
      if k < 260685 then
        if k = 260681 then [⟨0,2,4,0,4,3,3,0⟩] else []
      else
        if k = 260685 then [⟨0,2,3,4,0,3,4,0⟩,⟨0,4,0,2,4,3,3,0⟩] else []
  else
    if k < 260693 then
      if k < 260689 then
        if k = 260687 then [⟨0,4,0,3,2,4,3,0⟩] else []
      else
        if k = 260689 then [⟨0,3,3,0,4,2,4,0⟩,⟨0,4,0,3,3,2,4,0⟩] else []
    else
      if k < 260695 then
        if k = 260693 then [⟨0,3,3,0,4,4,0,2⟩,⟨0,3,3,2,0,4,4,0⟩,⟨0,4,0,3,3,4,0,2⟩] else []
      else
        if k = 260695 then [⟨0,4,2,0,3,3,4,0⟩] else []

def index1675Part108 (k : ℕ) : List Row :=
  if k < 260707 then
    if k < 260703 then
      if k < 260701 then
        if k = 260699 then [⟨2,0,3,3,0,4,4,0⟩,⟨2,0,4,0,3,3,4,0⟩] else []
      else
        if k = 260701 then [⟨0,4,0,4,3,2,0,3⟩,⟨3,0,0,3,4,2,4,0⟩] else []
    else
      if k < 260705 then
        if k = 260703 then [⟨3,0,0,4,2,3,4,0⟩] else []
      else
        if k = 260705 then [⟨0,2,4,3,3,0,0,4⟩,⟨0,3,4,0,4,0,3,2⟩,⟨3,0,0,3,4,4,0,2⟩] else []
  else
    if k < 260711 then
      if k < 260709 then
        if k = 260707 then [⟨0,3,2,4,3,0,0,4⟩,⟨3,0,2,0,4,3,4,0⟩] else []
      else
        if k = 260709 then [⟨0,3,3,2,4,0,0,4⟩,⟨0,3,3,4,0,0,4,2⟩] else []
    else
      if k < 260713 then
        if k = 260711 then [⟨0,4,3,0,2,4,0,3⟩,⟨2,0,3,4,0,4,0,3⟩,⟨2,3,0,0,3,4,4,0⟩] else []
      else
        if k = 260713 then [⟨0,3,3,4,0,2,0,4⟩,⟨3,0,0,4,4,2,0,3⟩] else []

def index1675Part109 (k : ℕ) : List Row :=
  if k < 260723 then
    if k < 260719 then
      if k < 260717 then
        if k = 260715 then [⟨0,4,3,0,4,0,2,3⟩,⟨2,0,3,3,4,0,0,4⟩] else []
      else
        if k = 260717 then [⟨0,4,4,0,0,3,3,2⟩] else []
    else
      if k < 260721 then
        if k = 260719 then [⟨0,4,2,4,0,0,3,3⟩] else []
      else
        if k = 260721 then [⟨0,4,3,2,0,3,0,4⟩] else []
  else
    if k < 260729 then
      if k < 260727 then
        if k = 260723 then [⟨0,4,4,0,2,0,3,3⟩,⟨2,0,4,4,0,0,3,3⟩] else []
      else
        if k = 260727 then [⟨0,4,3,3,0,0,2,4⟩] else []
    else
      if k < 260731 then
        if k = 260729 then [⟨3,2,0,0,4,4,0,3⟩,⟨4,0,0,2,3,4,0,3⟩] else []
      else
        if k = 260731 then [⟨3,0,2,4,0,3,0,4⟩] else []

def index1675Part110 (k : ℕ) : List Row :=
  if k < 260741 then
    if k < 260737 then
      if k < 260735 then
        if k = 260733 then [⟨4,0,0,3,3,0,4,2⟩,⟨4,0,0,4,0,3,3,2⟩] else []
      else
        if k = 260735 then [⟨3,0,4,0,2,3,0,4⟩] else []
    else
      if k < 260739 then
        if k = 260737 then [⟨4,0,0,3,3,2,0,4⟩] else []
      else
        if k = 260739 then [⟨2,4,0,0,3,3,0,4⟩,⟨2,4,0,0,4,0,3,3⟩,⟨4,0,0,4,2,0,3,3⟩] else []
  else
    if k < 260745 then
      if k < 260743 then
        if k = 260741 then [⟨3,0,4,2,0,0,4,3⟩,⟨3,2,0,3,0,4,0,4⟩] else []
      else
        if k = 260743 then [⟨4,0,2,0,3,3,0,4⟩,⟨4,0,2,0,4,0,3,3⟩] else []
    else
      if k < 260747 then
        if k = 260745 then [⟨3,2,0,4,0,0,4,3⟩,⟨4,0,3,0,0,3,4,2⟩] else []
      else
        if k = 260747 then [⟨3,3,0,0,2,4,0,4⟩,⟨4,0,3,0,0,4,2,3⟩] else []

def index1675Part111 (k : ℕ) : List Row :=
  if k < 260763 then
    if k < 260757 then
      if k < 260755 then
        if k = 260751 then [⟨2,4,0,3,0,0,3,4⟩,⟨3,3,0,0,4,0,2,4⟩,⟨4,0,3,0,2,0,4,3⟩] else []
      else
        if k = 260755 then [⟨4,0,2,3,0,0,3,4⟩] else []
    else
      if k < 260761 then
        if k = 260757 then [⟨4,2,0,0,3,0,4,3⟩] else []
      else
        if k = 260761 then [⟨3,4,0,0,0,2,4,3⟩] else []
  else
    if k < 260773 then
      if k < 260767 then
        if k = 260763 then [⟨3,4,0,0,0,3,2,4⟩] else []
      else
        if k = 260767 then [⟨3,3,2,0,0,0,4,4⟩] else []
    else
      if k < 261694 then
        if k = 260773 then [⟨4,3,0,0,0,2,3,4⟩] else []
      else
        if k = 261694 then [⟨0,0,4,3,4,3,2,0⟩] else []

def index1675Part112 (k : ℕ) : List Row :=
  if k < 261718 then
    if k < 261714 then
      if k < 261706 then
        if k = 261698 then [⟨0,0,4,4,3,2,3,0⟩] else []
      else
        if k = 261706 then [⟨0,3,0,3,4,4,2,0⟩] else []
    else
      if k < 261716 then
        if k = 261714 then [⟨0,2,4,0,3,4,3,0⟩] else []
      else
        if k = 261716 then [⟨0,3,0,4,4,3,0,2⟩] else []
  else
    if k < 261724 then
      if k < 261722 then
        if k = 261718 then [⟨0,4,0,2,3,4,3,0⟩] else []
      else
        if k = 261722 then [⟨0,3,2,3,0,4,4,0⟩,⟨0,4,0,3,2,3,4,0⟩] else []
    else
      if k < 261730 then
        if k = 261724 then [⟨2,0,3,0,4,4,3,0⟩] else []
      else
        if k = 261730 then [⟨3,0,0,2,4,4,3,0⟩] else []

def index1675Part113 (k : ℕ) : List Row :=
  if k < 261742 then
    if k < 261738 then
      if k < 261734 then
        if k = 261732 then [⟨0,2,4,3,0,4,0,3⟩,⟨0,4,0,3,4,2,0,3⟩] else []
      else
        if k = 261734 then [⟨0,2,3,4,3,0,0,4⟩,⟨0,3,2,4,0,4,0,3⟩,⟨0,4,0,4,2,3,0,3⟩,⟨0,4,0,4,3,0,3,2⟩] else []
    else
      if k < 261740 then
        if k = 261738 then [⟨0,3,2,3,4,0,0,4⟩,⟨0,3,4,0,2,4,0,3⟩,⟨0,4,2,0,4,3,0,3⟩] else []
      else
        if k = 261740 then [⟨3,0,2,0,3,4,4,0⟩] else []
  else
    if k < 261748 then
      if k < 261746 then
        if k = 261742 then [⟨0,3,4,0,4,0,2,3⟩,⟨2,0,4,0,4,3,0,3⟩] else []
      else
        if k = 261746 then [⟨0,4,3,0,3,0,4,2⟩,⟨3,0,0,4,4,0,3,2⟩] else []
    else
      if k < 261750 then
        if k = 261748 then [⟨0,3,4,2,0,3,0,4⟩] else []
      else
        if k = 261750 then [⟨0,4,2,3,0,3,0,4⟩,⟨0,4,3,0,3,2,0,4⟩] else []

def index1675Part114 (k : ℕ) : List Row :=
  if k < 261770 then
    if k < 261762 then
      if k < 261758 then
        if k = 261754 then [⟨0,3,4,3,0,0,2,4⟩,⟨0,4,4,0,0,3,2,3⟩,⟨2,0,4,3,0,3,0,4⟩,⟨2,3,0,0,4,4,0,3⟩] else []
      else
        if k = 261758 then [⟨3,0,3,0,4,0,4,2⟩] else []
    else
      if k < 261766 then
        if k = 261762 then [⟨3,0,3,0,4,2,0,4⟩,⟨3,0,4,0,0,4,3,2⟩] else []
      else
        if k = 261766 then [⟨2,3,0,3,0,4,0,4⟩,⟨3,0,3,2,0,4,0,4⟩] else []
  else
    if k < 261778 then
      if k < 261772 then
        if k = 261770 then [⟨2,3,0,4,0,0,4,3⟩,⟨4,0,0,3,2,3,0,4⟩,⟨4,0,0,4,0,3,2,3⟩] else []
      else
        if k = 261772 then [⟨3,0,4,0,3,0,2,4⟩] else []
    else
      if k < 261782 then
        if k = 261778 then [⟨3,0,4,2,0,0,3,4⟩] else []
      else
        if k = 261782 then [⟨3,2,0,4,0,0,3,4⟩] else []

def index1675Part115 (k : ℕ) : List Row :=
  if k < 262727 then
    if k < 261798 then
      if k < 261794 then
        if k = 261788 then [⟨4,0,3,0,2,0,3,4⟩] else []
      else
        if k = 261794 then [⟨3,2,3,0,0,0,4,4⟩,⟨4,2,0,0,3,0,3,4⟩] else []
    else
      if k < 262723 then
        if k = 261798 then [⟨3,4,0,0,0,2,3,4⟩] else []
      else
        if k = 262723 then [⟨0,0,3,4,4,3,2,0⟩] else []
  else
    if k < 262731 then
      if k < 262729 then
        if k = 262727 then [⟨0,0,4,3,3,4,2,0⟩] else []
      else
        if k = 262729 then [⟨0,0,4,3,4,2,3,0⟩] else []
    else
      if k < 262737 then
        if k = 262731 then [⟨0,0,4,4,2,3,3,0⟩] else []
      else
        if k = 262737 then [⟨0,0,4,4,3,3,0,2⟩] else []

def index1675Part116 (k : ℕ) : List Row :=
  if k < 262753 then
    if k < 262747 then
      if k < 262745 then
        if k = 262743 then [⟨0,3,0,4,2,4,3,0⟩] else []
      else
        if k = 262745 then [⟨0,3,0,4,3,2,4,0⟩] else []
    else
      if k < 262749 then
        if k = 262747 then [⟨0,3,2,0,4,4,3,0⟩,⟨2,0,0,4,4,3,3,0⟩] else []
      else
        if k = 262749 then [⟨0,2,3,3,0,4,4,0⟩,⟨0,2,4,0,3,3,4,0⟩,⟨0,3,0,4,3,4,0,2⟩] else []
  else
    if k < 262759 then
      if k < 262755 then
        if k = 262753 then [⟨0,4,0,2,3,3,4,0⟩] else []
      else
        if k = 262755 then [⟨0,3,3,0,2,4,4,0⟩] else []
    else
      if k < 262761 then
        if k = 262759 then [⟨2,0,3,0,4,3,4,0⟩] else []
      else
        if k = 262761 then [⟨0,2,3,4,0,4,0,3⟩] else []

def index1675Part117 (k : ℕ) : List Row :=
  if k < 262775 then
    if k < 262771 then
      if k < 262767 then
        if k = 262765 then [⟨0,2,3,3,4,0,0,4⟩,⟨0,4,0,3,4,0,3,2⟩,⟨3,0,0,2,4,3,4,0⟩] else []
      else
        if k = 262767 then [⟨3,0,0,3,2,4,4,0⟩] else []
    else
      if k < 262773 then
        if k = 262771 then [⟨0,4,0,4,3,0,2,3⟩,⟨0,4,2,0,3,4,0,3⟩] else []
      else
        if k = 262773 then [⟨0,2,4,4,0,0,3,3⟩,⟨0,3,4,0,3,0,4,2⟩] else []
  else
    if k < 262779 then
      if k < 262777 then
        if k = 262775 then [⟨2,0,4,0,3,4,0,3⟩] else []
      else
        if k = 262777 then [⟨0,3,4,0,3,2,0,4⟩] else []
    else
      if k < 262783 then
        if k = 262779 then [⟨3,0,0,4,2,4,0,3⟩] else []
      else
        if k = 262783 then [⟨0,3,3,4,0,0,2,4⟩,⟨0,4,3,0,2,3,0,4⟩,⟨2,0,3,4,0,3,0,4⟩,⟨3,0,0,4,4,0,2,3⟩,⟨3,0,2,0,4,4,0,3⟩] else []

def index1675Part118 (k : ℕ) : List Row :=
  if k < 262801 then
    if k < 262797 then
      if k < 262795 then
        if k = 262789 then [⟨0,4,3,2,0,0,4,3⟩,⟨0,4,4,0,0,2,3,3⟩] else []
      else
        if k = 262795 then [⟨3,0,2,3,0,4,0,4⟩] else []
    else
      if k < 262799 then
        if k = 262797 then [⟨3,0,4,0,0,3,4,2⟩,⟨4,0,0,3,0,4,3,2⟩] else []
      else
        if k = 262799 then [⟨3,0,2,4,0,0,4,3⟩,⟨3,0,4,0,0,4,2,3⟩] else []
  else
    if k < 262805 then
      if k < 262803 then
        if k = 262801 then [⟨3,2,0,0,4,3,0,4⟩,⟨4,0,0,2,3,3,0,4⟩,⟨4,0,0,2,4,0,3,3⟩] else []
      else
        if k = 262803 then [⟨3,0,4,0,2,0,4,3⟩] else []
    else
      if k < 262807 then
        if k = 262805 then [⟨4,0,0,4,0,2,3,3⟩] else []
      else
        if k = 262807 then [⟨2,3,0,4,0,0,3,4⟩,⟨2,4,0,0,3,0,4,3⟩,⟨4,0,0,3,3,0,2,4⟩] else []

def index1675Part119 (k : ℕ) : List Row :=
  if k < 262821 then
    if k < 262817 then
      if k < 262811 then
        if k = 262809 then [⟨3,3,0,0,0,4,4,2⟩] else []
      else
        if k = 262811 then [⟨4,0,2,0,3,0,4,3⟩] else []
    else
      if k < 262819 then
        if k = 262817 then [⟨4,0,3,0,0,2,4,3⟩] else []
      else
        if k = 262819 then [⟨2,3,3,0,0,0,4,4⟩,⟨4,0,3,0,0,3,2,4⟩] else []
  else
    if k < 263756 then
      if k < 262825 then
        if k = 262821 then [⟨4,2,0,0,0,4,3,3⟩] else []
      else
        if k = 262825 then [⟨3,3,0,2,0,0,4,4⟩] else []
    else
      if k < 263758 then
        if k = 263756 then [⟨0,0,3,4,3,4,2,0⟩] else []
      else
        if k = 263758 then [⟨0,0,3,4,4,2,3,0⟩] else []

def index1675Part120 (k : ℕ) : List Row :=
  if k < 263780 then
    if k < 263776 then
      if k < 263774 then
        if k = 263768 then [⟨0,0,4,3,4,3,0,2⟩] else []
      else
        if k = 263774 then [⟨0,2,3,0,4,4,3,0⟩] else []
    else
      if k < 263778 then
        if k = 263776 then [⟨0,3,0,3,4,2,4,0⟩] else []
      else
        if k = 263778 then [⟨0,3,0,4,2,3,4,0⟩] else []
  else
    if k < 263788 then
      if k < 263782 then
        if k = 263780 then [⟨0,3,0,3,4,4,0,2⟩,⟨2,0,0,4,3,4,3,0⟩] else []
      else
        if k = 263782 then [⟨0,3,2,0,4,3,4,0⟩] else []
    else
      if k < 263792 then
        if k = 263788 then [⟨0,3,0,4,4,2,0,3⟩] else []
      else
        if k = 263792 then [⟨0,2,4,0,4,3,0,3⟩,⟨2,0,3,0,3,4,4,0⟩] else []

def index1675Part121 (k : ℕ) : List Row :=
  if k < 263806 then
    if k < 263802 then
      if k < 263798 then
        if k = 263796 then [⟨0,4,0,2,4,3,0,3⟩] else []
      else
        if k = 263798 then [⟨0,4,0,3,2,4,0,3⟩,⟨3,0,0,2,3,4,4,0⟩] else []
    else
      if k < 263804 then
        if k = 263802 then [⟨0,4,0,3,4,0,2,3⟩] else []
      else
        if k = 263804 then [⟨0,2,4,3,0,3,0,4⟩] else []
  else
    if k < 263814 then
      if k < 263810 then
        if k = 263806 then [⟨0,3,2,4,0,3,0,4⟩] else []
      else
        if k = 263810 then [⟨0,3,4,0,2,3,0,4⟩,⟨0,4,3,0,0,4,3,2⟩] else []
    else
      if k < 263816 then
        if k = 263814 then [⟨3,0,0,4,3,0,4,2⟩] else []
      else
        if k = 263816 then [⟨0,3,4,2,0,0,4,3⟩] else []

def index1675Part122 (k : ℕ) : List Row :=
  if k < 263828 then
    if k < 263822 then
      if k < 263820 then
        if k = 263818 then [⟨0,4,2,3,0,0,4,3⟩,⟨3,0,0,4,3,2,0,4⟩] else []
      else
        if k = 263820 then [⟨0,4,3,0,3,0,2,4⟩] else []
    else
      if k < 263826 then
        if k = 263822 then [⟨2,0,4,3,0,0,4,3⟩] else []
      else
        if k = 263826 then [⟨0,4,3,2,0,0,3,4⟩,⟨2,3,0,0,4,3,0,4⟩] else []
  else
    if k < 263834 then
      if k < 263832 then
        if k = 263828 then [⟨3,0,3,0,2,4,0,4⟩] else []
      else
        if k = 263832 then [⟨3,0,3,0,4,0,2,4⟩,⟨4,0,0,3,0,3,4,2⟩] else []
    else
      if k < 263836 then
        if k = 263834 then [⟨3,2,0,0,3,4,0,4⟩,⟨4,0,0,3,0,4,2,3⟩] else []
      else
        if k = 263836 then [⟨3,0,2,4,0,0,3,4⟩] else []

def index1675Part123 (k : ℕ) : List Row :=
  if k < 263854 then
    if k < 263844 then
      if k < 263840 then
        if k = 263838 then [⟨4,0,0,3,2,0,4,3⟩] else []
      else
        if k = 263840 then [⟨3,0,4,0,2,0,3,4⟩] else []
    else
      if k < 263848 then
        if k = 263844 then [⟨2,4,0,0,3,0,3,4⟩] else []
      else
        if k = 263848 then [⟨4,0,2,0,3,0,3,4⟩] else []
  else
    if k < 264787 then
      if k < 263856 then
        if k = 263854 then [⟨4,0,3,0,0,2,3,4⟩] else []
      else
        if k = 263856 then [⟨4,2,0,0,0,3,4,3⟩] else []
    else
      if k < 264793 then
        if k = 264787 then [⟨0,0,3,3,4,4,2,0⟩] else []
      else
        if k = 264793 then [⟨0,0,4,2,4,3,3,0⟩] else []

def index1675Part124 (k : ℕ) : List Row :=
  if k < 264809 then
    if k < 264801 then
      if k < 264797 then
        if k = 264795 then [⟨0,0,4,3,2,4,3,0⟩] else []
      else
        if k = 264797 then [⟨0,0,3,4,4,3,0,2⟩,⟨0,0,4,3,3,2,4,0⟩,⟨0,2,0,4,4,3,3,0⟩] else []
    else
      if k < 264805 then
        if k = 264801 then [⟨0,0,4,3,3,4,0,2⟩] else []
      else
        if k = 264805 then [⟨0,3,0,2,4,4,3,0⟩] else []
  else
    if k < 264815 then
      if k < 264811 then
        if k = 264809 then [⟨0,0,4,4,3,2,0,3⟩,⟨0,2,3,0,4,3,4,0⟩] else []
      else
        if k = 264811 then [⟨2,0,0,3,4,4,3,0⟩] else []
    else
      if k < 264821 then
        if k = 264815 then [⟨0,3,2,0,3,4,4,0⟩,⟨2,0,0,4,3,3,4,0⟩] else []
      else
        if k = 264821 then [⟨0,3,0,4,4,0,3,2⟩] else []

def index1675Part125 (k : ℕ) : List Row :=
  if k < 264837 then
    if k < 264833 then
      if k < 264829 then
        if k = 264825 then [⟨0,2,4,0,3,4,0,3⟩] else []
      else
        if k = 264829 then [⟨0,4,0,2,3,4,0,3⟩] else []
    else
      if k < 264835 then
        if k = 264833 then [⟨0,2,3,4,0,3,0,4⟩,⟨0,3,3,0,4,0,4,2⟩,⟨0,4,0,3,3,0,4,2⟩,⟨0,4,0,4,0,3,3,2⟩] else []
      else
        if k = 264835 then [⟨2,0,3,0,4,4,0,3⟩] else []
  else
    if k < 264841 then
      if k < 264839 then
        if k = 264837 then [⟨0,3,3,0,4,2,0,4⟩,⟨0,3,4,0,0,4,3,2⟩,⟨0,4,0,3,3,2,0,4⟩] else []
      else
        if k = 264839 then [⟨0,4,0,4,2,0,3,3⟩] else []
    else
      if k < 264843 then
        if k = 264841 then [⟨0,3,3,2,0,4,0,4⟩,⟨3,0,0,2,4,4,0,3⟩] else []
      else
        if k = 264843 then [⟨0,4,2,0,3,3,0,4⟩,⟨0,4,2,0,4,0,3,3⟩] else []

def index1675Part126 (k : ℕ) : List Row :=
  if k < 264853 then
    if k < 264849 then
      if k < 264847 then
        if k = 264845 then [⟨0,4,3,0,0,3,4,2⟩,⟨3,0,0,3,4,0,4,2⟩] else []
      else
        if k = 264847 then [⟨0,3,4,0,3,0,2,4⟩,⟨0,4,3,0,0,4,2,3⟩,⟨2,0,3,3,0,4,0,4⟩,⟨2,0,4,0,3,3,0,4⟩,⟨2,0,4,0,4,0,3,3⟩] else []
    else
      if k < 264851 then
        if k = 264849 then [⟨3,0,0,3,4,2,0,4⟩] else []
      else
        if k = 264851 then [⟨0,4,3,0,2,0,4,3⟩,⟨2,0,3,4,0,0,4,3⟩,⟨3,0,0,4,2,3,0,4⟩] else []
  else
    if k < 264857 then
      if k < 264855 then
        if k = 264853 then [⟨0,3,4,2,0,0,3,4⟩] else []
      else
        if k = 264855 then [⟨0,4,2,3,0,0,3,4⟩,⟨3,0,2,0,4,3,0,4⟩] else []
    else
      if k < 264859 then
        if k = 264857 then [⟨4,0,0,0,4,3,3,2⟩] else []
      else
        if k = 264859 then [⟨2,0,4,3,0,0,3,4⟩,⟨2,3,0,0,3,4,0,4⟩] else []

def index1675Part127 (k : ℕ) : List Row :=
  if k < 264883 then
    if k < 264875 then
      if k < 264871 then
        if k = 264869 then [⟨3,0,4,0,0,2,4,3⟩,⟨3,2,0,0,4,0,4,3⟩,⟨4,0,0,2,3,0,4,3⟩] else []
      else
        if k = 264871 then [⟨2,4,0,0,0,4,3,3⟩,⟨3,0,4,0,0,3,2,4⟩] else []
    else
      if k < 264881 then
        if k = 264875 then [⟨4,0,0,3,2,0,3,4⟩,⟨4,0,2,0,0,4,3,3⟩] else []
      else
        if k = 264881 then [⟨3,2,0,3,0,0,4,4⟩] else []
  else
    if k < 264893 then
      if k < 264887 then
        if k = 264883 then [⟨3,3,0,0,0,4,2,4⟩] else []
      else
        if k = 264887 then [⟨3,3,0,0,2,0,4,4⟩] else []
    else
      if k < 265824 then
        if k = 264893 then [⟨4,2,0,0,0,3,3,4⟩] else []
      else
        if k = 265824 then [⟨0,0,3,4,2,4,3,0⟩] else []

def index1675Part128 (k : ℕ) : List Row :=
  if k < 265846 then
    if k < 265840 then
      if k < 265830 then
        if k = 265826 then [⟨0,0,3,4,3,2,4,0⟩,⟨0,0,4,2,3,4,3,0⟩] else []
      else
        if k = 265830 then [⟨0,0,3,4,3,4,0,2⟩,⟨0,0,4,3,2,3,4,0⟩,⟨0,2,0,4,3,4,3,0⟩] else []
    else
      if k < 265842 then
        if k = 265840 then [⟨0,0,4,3,4,2,0,3⟩,⟨0,3,0,2,4,3,4,0⟩] else []
      else
        if k = 265842 then [⟨0,0,4,4,2,3,0,3⟩,⟨0,0,4,4,3,0,3,2⟩,⟨0,2,3,0,3,4,4,0⟩,⟨0,3,0,3,2,4,4,0⟩] else []
  else
    if k < 265858 then
      if k < 265854 then
        if k = 265846 then [⟨2,0,0,3,4,3,4,0⟩] else []
      else
        if k = 265854 then [⟨0,3,0,4,2,4,0,3⟩] else []
    else
      if k < 265870 then
        if k = 265858 then [⟨0,3,0,4,4,0,2,3⟩,⟨0,3,2,0,4,4,0,3⟩,⟨2,0,0,4,4,3,0,3⟩] else []
      else
        if k = 265870 then [⟨0,3,2,3,0,4,0,4⟩,⟨0,4,0,3,2,3,0,4⟩,⟨0,4,0,4,0,3,2,3⟩] else []

def index1675Part129 (k : ℕ) : List Row :=
  if k < 265890 then
    if k < 265878 then
      if k < 265874 then
        if k = 265872 then [⟨0,2,4,3,0,0,4,3⟩,⟨0,3,4,0,0,3,4,2⟩] else []
      else
        if k = 265874 then [⟨0,3,2,4,0,0,4,3⟩,⟨0,3,4,0,0,4,2,3⟩] else []
    else
      if k < 265888 then
        if k = 265878 then [⟨0,3,4,0,2,0,4,3⟩,⟨3,0,0,4,0,4,3,2⟩] else []
      else
        if k = 265888 then [⟨0,4,3,0,2,0,3,4⟩,⟨2,0,3,4,0,0,3,4⟩,⟨3,0,0,4,3,0,2,4⟩,⟨3,0,2,0,3,4,0,4⟩] else []
  else
    if k < 265904 then
      if k < 265894 then
        if k = 265890 then [⟨3,0,3,0,0,4,4,2⟩,⟨4,0,0,0,3,4,3,2⟩] else []
      else
        if k = 265894 then [⟨2,3,0,0,4,0,4,3⟩,⟨4,0,0,0,4,3,2,3⟩] else []
    else
      if k < 265906 then
        if k = 265904 then [⟨4,0,0,3,0,2,4,3⟩] else []
      else
        if k = 265906 then [⟨2,3,0,3,0,0,4,4⟩,⟨2,4,0,0,0,3,4,3⟩,⟨3,0,3,2,0,0,4,4⟩,⟨3,0,4,0,0,2,3,4⟩,⟨3,2,0,0,4,0,3,4⟩,⟨4,0,0,2,3,0,3,4⟩,⟨4,0,0,3,0,3,2,4⟩] else []

def index1675Part130 (k : ℕ) : List Row :=
  if k < 266861 then
    if k < 266857 then
      if k < 266851 then
        if k = 265910 then [⟨4,0,2,0,0,3,4,3⟩] else []
      else
        if k = 266851 then [⟨0,0,2,4,4,3,3,0⟩] else []
    else
      if k < 266859 then
        if k = 266857 then [⟨0,0,3,3,4,2,4,0⟩] else []
      else
        if k = 266859 then [⟨0,0,3,4,2,3,4,0⟩] else []
  else
    if k < 266869 then
      if k < 266865 then
        if k = 266861 then [⟨0,0,3,3,4,4,0,2⟩,⟨0,0,4,2,3,3,4,0⟩,⟨0,2,0,3,4,4,3,0⟩] else []
      else
        if k = 266865 then [⟨0,2,0,4,3,3,4,0⟩] else []
    else
      if k < 266873 then
        if k = 266869 then [⟨0,0,3,4,4,2,0,3⟩] else []
      else
        if k = 266873 then [⟨0,0,4,3,4,0,3,2⟩,⟨0,3,0,2,3,4,4,0⟩] else []

def index1675Part131 (k : ℕ) : List Row :=
  if k < 266893 then
    if k < 266889 then
      if k < 266885 then
        if k = 266879 then [⟨0,0,4,4,3,0,2,3⟩,⟨2,0,0,3,3,4,4,0⟩] else []
      else
        if k = 266885 then [⟨0,2,3,0,4,4,0,3⟩] else []
    else
      if k < 266891 then
        if k = 266889 then [⟨0,3,0,4,3,0,4,2⟩] else []
      else
        if k = 266891 then [⟨2,0,0,4,3,4,0,3⟩] else []
  else
    if k < 266901 then
      if k < 266897 then
        if k = 266893 then [⟨0,3,0,4,3,2,0,4⟩] else []
      else
        if k = 266897 then [⟨0,2,3,3,0,4,0,4⟩,⟨0,2,4,0,3,3,0,4⟩,⟨0,2,4,0,4,0,3,3⟩,⟨0,4,0,3,0,4,3,2⟩] else []
    else
      if k < 266903 then
        if k = 266901 then [⟨0,2,3,4,0,0,4,3⟩,⟨0,4,0,2,3,3,0,4⟩,⟨0,4,0,2,4,0,3,3⟩] else []
      else
        if k = 266903 then [⟨0,3,3,0,2,4,0,4⟩] else []

def index1675Part132 (k : ℕ) : List Row :=
  if k < 266913 then
    if k < 266909 then
      if k < 266907 then
        if k = 266905 then [⟨0,4,0,4,0,2,3,3⟩] else []
      else
        if k = 266907 then [⟨0,3,3,0,4,0,2,4⟩,⟨0,4,0,3,3,0,2,4⟩,⟨2,0,3,0,4,3,0,4⟩] else []
    else
      if k < 266911 then
        if k = 266909 then [⟨0,2,4,3,0,0,3,4⟩] else []
      else
        if k = 266911 then [⟨0,3,2,4,0,0,3,4⟩,⟨0,4,2,0,3,0,4,3⟩] else []
  else
    if k < 266917 then
      if k < 266915 then
        if k = 266913 then [⟨3,0,0,2,4,3,0,4⟩,⟨3,0,0,4,0,3,4,2⟩] else []
      else
        if k = 266915 then [⟨0,3,4,0,2,0,3,4⟩,⟨2,0,4,0,3,0,4,3⟩,⟨3,0,0,3,2,4,0,4⟩,⟨3,0,0,4,0,4,2,3⟩] else []
    else
      if k < 266919 then
        if k = 266917 then [⟨0,4,3,0,0,2,4,3⟩] else []
      else
        if k = 266919 then [⟨0,4,3,0,0,3,2,4⟩,⟨3,0,0,3,4,0,2,4⟩,⟨3,0,0,4,2,0,4,3⟩] else []

def index1675Part133 (k : ℕ) : List Row :=
  if k < 266931 then
    if k < 266927 then
      if k < 266925 then
        if k = 266923 then [⟨3,0,2,0,4,0,4,3⟩] else []
      else
        if k = 266925 then [⟨4,0,0,0,3,3,4,2⟩] else []
    else
      if k < 266929 then
        if k = 266927 then [⟨4,0,0,0,3,4,2,3⟩] else []
      else
        if k = 266929 then [⟨4,0,0,0,4,2,3,3⟩] else []
  else
    if k < 266935 then
      if k < 266933 then
        if k = 266931 then [⟨2,3,0,0,4,0,3,4⟩] else []
      else
        if k = 266933 then [⟨4,0,0,2,0,4,3,3⟩] else []
    else
      if k < 266941 then
        if k = 266935 then [⟨3,0,2,3,0,0,4,4⟩] else []
      else
        if k = 266941 then [⟨4,0,0,3,0,2,3,4⟩] else []

def index1675Part134 (k : ℕ) : List Row :=
  if k < 267886 then
    if k < 266953 then
      if k < 266947 then
        if k = 266943 then [⟨2,4,0,0,0,3,3,4⟩] else []
      else
        if k = 266947 then [⟨4,0,2,0,0,3,3,4⟩] else []
    else
      if k < 267884 then
        if k = 266953 then [⟨3,3,0,0,0,2,4,4⟩] else []
      else
        if k = 267884 then [⟨0,0,2,4,3,4,3,0⟩] else []
  else
    if k < 267902 then
      if k < 267896 then
        if k = 267886 then [⟨0,0,3,2,4,4,3,0⟩] else []
      else
        if k = 267896 then [⟨0,2,0,3,4,3,4,0⟩] else []
    else
      if k < 267904 then
        if k = 267902 then [⟨0,0,3,4,4,0,3,2⟩] else []
      else
        if k = 267904 then [⟨0,0,4,2,4,3,0,3⟩] else []

def index1675Part135 (k : ℕ) : List Row :=
  if k < 267920 then
    if k < 267910 then
      if k < 267908 then
        if k = 267906 then [⟨0,0,4,3,2,4,0,3⟩] else []
      else
        if k = 267908 then [⟨0,2,0,4,4,3,0,3⟩] else []
    else
      if k < 267916 then
        if k = 267910 then [⟨0,0,4,3,4,0,2,3⟩] else []
      else
        if k = 267916 then [⟨0,3,0,2,4,4,0,3⟩] else []
  else
    if k < 267924 then
      if k < 267922 then
        if k = 267920 then [⟨0,3,0,3,4,0,4,2⟩] else []
      else
        if k = 267922 then [⟨2,0,0,3,4,4,0,3⟩] else []
    else
      if k < 267926 then
        if k = 267924 then [⟨0,3,0,3,4,2,0,4⟩] else []
      else
        if k = 267926 then [⟨0,3,0,4,2,3,0,4⟩] else []

def index1675Part136 (k : ℕ) : List Row :=
  if k < 267940 then
    if k < 267934 then
      if k < 267932 then
        if k = 267930 then [⟨0,3,2,0,4,3,0,4⟩] else []
      else
        if k = 267932 then [⟨0,4,0,3,0,3,4,2⟩] else []
    else
      if k < 267938 then
        if k = 267934 then [⟨0,4,0,3,0,4,2,3⟩] else []
      else
        if k = 267938 then [⟨0,2,3,4,0,0,3,4⟩,⟨0,4,0,3,2,0,4,3⟩] else []
  else
    if k < 267946 then
      if k < 267944 then
        if k = 267940 then [⟨2,0,3,0,3,4,0,4⟩] else []
      else
        if k = 267944 then [⟨0,3,4,0,0,2,4,3⟩] else []
    else
      if k < 267948 then
        if k = 267946 then [⟨0,3,4,0,0,3,2,4⟩,⟨3,0,0,2,3,4,0,4⟩] else []
      else
        if k = 267948 then [⟨0,4,2,0,3,0,3,4⟩] else []

def index1675Part137 (k : ℕ) : List Row :=
  if k < 267964 then
    if k < 267956 then
      if k < 267954 then
        if k = 267952 then [⟨2,0,4,0,3,0,3,4⟩] else []
      else
        if k = 267954 then [⟨0,4,3,0,0,2,3,4⟩] else []
    else
      if k < 267960 then
        if k = 267956 then [⟨3,0,0,4,2,0,3,4⟩] else []
      else
        if k = 267960 then [⟨3,0,2,0,4,0,3,4⟩] else []
  else
    if k < 267974 then
      if k < 267968 then
        if k = 267964 then [⟨3,0,3,0,0,4,2,4⟩] else []
      else
        if k = 267968 then [⟨3,0,3,0,2,0,4,4⟩,⟨4,0,0,2,0,3,4,3⟩] else []
    else
      if k < 268915 then
        if k = 267974 then [⟨3,2,0,0,3,0,4,4⟩] else []
      else
        if k = 268915 then [⟨0,0,2,3,4,4,3,0⟩] else []

def index1675Part138 (k : ℕ) : List Row :=
  if k < 268935 then
    if k < 268923 then
      if k < 268921 then
        if k = 268919 then [⟨0,0,2,4,3,3,4,0⟩] else []
      else
        if k = 268921 then [⟨0,0,3,2,4,3,4,0⟩] else []
    else
      if k < 268929 then
        if k = 268923 then [⟨0,0,3,3,2,4,4,0⟩] else []
      else
        if k = 268929 then [⟨0,2,0,3,3,4,4,0⟩] else []
  else
    if k < 268939 then
      if k < 268937 then
        if k = 268935 then [⟨0,0,3,4,2,4,0,3⟩] else []
      else
        if k = 268937 then [⟨0,0,4,2,3,4,0,3⟩] else []
    else
      if k < 268941 then
        if k = 268939 then [⟨0,0,3,4,4,0,2,3⟩] else []
      else
        if k = 268941 then [⟨0,0,4,3,3,0,4,2⟩,⟨0,0,4,4,0,3,3,2⟩,⟨0,2,0,4,3,4,0,3⟩] else []

def index1675Part139 (k : ℕ) : List Row :=
  if k < 268963 then
    if k < 268953 then
      if k < 268947 then
        if k = 268945 then [⟨0,0,4,3,3,2,0,4⟩] else []
      else
        if k = 268947 then [⟨0,0,4,4,2,0,3,3⟩] else []
    else
      if k < 268957 then
        if k = 268953 then [⟨0,3,0,4,0,4,3,2⟩] else []
      else
        if k = 268957 then [⟨0,2,3,0,4,3,0,4⟩,⟨0,4,0,0,4,3,3,2⟩] else []
  else
    if k < 268969 then
      if k < 268965 then
        if k = 268963 then [⟨0,3,0,4,3,0,2,4⟩,⟨0,3,2,0,3,4,0,4⟩,⟨2,0,0,4,3,3,0,4⟩,⟨2,0,0,4,4,0,3,3⟩] else []
      else
        if k = 268965 then [⟨0,2,4,0,3,0,4,3⟩,⟨0,3,3,0,0,4,4,2⟩] else []
    else
      if k < 268975 then
        if k = 268969 then [⟨0,4,0,2,3,0,4,3⟩] else []
      else
        if k = 268975 then [⟨0,4,0,3,2,0,3,4⟩,⟨0,4,2,0,0,4,3,3⟩,⟨2,0,3,0,4,0,4,3⟩] else []

def index1675Part140 (k : ℕ) : List Row :=
  if k < 268987 then
    if k < 268981 then
      if k < 268979 then
        if k = 268977 then [⟨3,0,0,3,0,4,4,2⟩] else []
      else
        if k = 268979 then [⟨2,0,4,0,0,4,3,3⟩] else []
    else
      if k < 268985 then
        if k = 268981 then [⟨0,3,3,2,0,0,4,4⟩,⟨0,3,4,0,0,2,3,4⟩,⟨3,0,0,2,4,0,4,3⟩] else []
      else
        if k = 268985 then [⟨3,0,0,4,0,2,4,3⟩] else []
  else
    if k < 268997 then
      if k < 268995 then
        if k = 268987 then [⟨2,0,3,3,0,0,4,4⟩,⟨3,0,0,4,0,3,2,4⟩] else []
      else
        if k = 268995 then [⟨4,0,0,0,2,4,3,3⟩] else []
    else
      if k < 268999 then
        if k = 268997 then [⟨4,0,0,0,3,2,4,3⟩] else []
      else
        if k = 268999 then [⟨2,3,0,0,3,0,4,4⟩,⟨4,0,0,0,3,3,2,4⟩] else []

def index1675Part141 (k : ℕ) : List Row :=
  if k < 269962 then
    if k < 269950 then
      if k < 269005 then
        if k = 269001 then [⟨3,2,0,0,0,4,4,3⟩] else []
      else
        if k = 269005 then [⟨4,0,0,2,0,3,3,4⟩] else []
    else
      if k < 269954 then
        if k = 269950 then [⟨0,0,2,3,4,3,4,0⟩] else []
      else
        if k = 269954 then [⟨0,0,3,2,3,4,4,0⟩] else []
  else
    if k < 269972 then
      if k < 269970 then
        if k = 269962 then [⟨0,0,2,4,4,3,0,3⟩] else []
      else
        if k = 269970 then [⟨0,0,3,4,3,0,4,2⟩] else []
    else
      if k < 269974 then
        if k = 269972 then [⟨0,2,0,3,4,4,0,3⟩] else []
      else
        if k = 269974 then [⟨0,0,3,4,3,2,0,4⟩] else []

def index1675Part142 (k : ℕ) : List Row :=
  if k < 269998 then
    if k < 269990 then
      if k < 269988 then
        if k = 269978 then [⟨0,0,4,3,2,3,0,4⟩,⟨0,0,4,4,0,3,2,3⟩] else []
      else
        if k = 269988 then [⟨0,3,0,2,4,3,0,4⟩,⟨0,3,0,4,0,3,4,2⟩] else []
    else
      if k < 269994 then
        if k = 269990 then [⟨0,2,3,0,3,4,0,4⟩,⟨0,3,0,3,2,4,0,4⟩,⟨0,3,0,4,0,4,2,3⟩,⟨0,4,0,0,3,4,3,2⟩] else []
      else
        if k = 269994 then [⟨0,3,0,3,4,0,2,4⟩,⟨0,3,0,4,2,0,4,3⟩,⟨0,4,0,0,4,3,2,3⟩,⟨2,0,0,3,4,3,0,4⟩] else []
  else
    if k < 270004 then
      if k < 270002 then
        if k = 269998 then [⟨0,3,2,0,4,0,4,3⟩] else []
      else
        if k = 270002 then [⟨0,2,4,0,3,0,3,4⟩,⟨3,0,0,0,4,4,3,2⟩] else []
    else
      if k < 270006 then
        if k = 270004 then [⟨0,4,0,3,0,2,4,3⟩] else []
      else
        if k = 270006 then [⟨0,4,0,2,3,0,3,4⟩,⟨0,4,0,3,0,3,2,4⟩] else []

def index1675Part143 (k : ℕ) : List Row :=
  if k < 270022 then
    if k < 270014 then
      if k < 270012 then
        if k = 270010 then [⟨0,3,2,3,0,0,4,4⟩,⟨0,4,2,0,0,3,4,3⟩] else []
      else
        if k = 270012 then [⟨2,0,3,0,4,0,3,4⟩] else []
    else
      if k < 270018 then
        if k = 270014 then [⟨2,0,4,0,0,3,4,3⟩] else []
      else
        if k = 270018 then [⟨3,0,0,2,4,0,3,4⟩] else []
  else
    if k < 270028 then
      if k < 270026 then
        if k = 270022 then [⟨3,0,0,4,0,2,3,4⟩] else []
      else
        if k = 270026 then [⟨2,3,0,0,0,4,4,3⟩] else []
    else
      if k < 270030 then
        if k = 270028 then [⟨3,0,2,0,3,0,4,4⟩] else []
      else
        if k = 270030 then [⟨4,0,0,0,2,3,4,3⟩] else []

def index1675Part144 (k : ℕ) : List Row :=
  if k < 270997 then
    if k < 270983 then
      if k < 270038 then
        if k = 270034 then [⟨3,0,3,0,0,2,4,4⟩,⟨4,0,0,0,3,2,3,4⟩] else []
      else
        if k = 270038 then [⟨3,2,0,0,0,4,3,4⟩] else []
    else
      if k < 270995 then
        if k = 270983 then [⟨0,0,2,3,3,4,4,0⟩] else []
      else
        if k = 270995 then [⟨0,0,2,4,3,4,0,3⟩] else []
  else
    if k < 271005 then
      if k < 271001 then
        if k = 270997 then [⟨0,0,3,2,4,4,0,3⟩] else []
      else
        if k = 271001 then [⟨0,0,3,3,4,0,4,2⟩] else []
    else
      if k < 271007 then
        if k = 271005 then [⟨0,0,3,3,4,2,0,4⟩,⟨0,0,4,3,0,4,3,2⟩] else []
      else
        if k = 271007 then [⟨0,0,3,4,2,3,0,4⟩] else []

def index1675Part145 (k : ℕ) : List Row :=
  if k < 271025 then
    if k < 271015 then
      if k < 271013 then
        if k = 271009 then [⟨0,0,4,2,3,3,0,4⟩,⟨0,0,4,2,4,0,3,3⟩] else []
      else
        if k = 271013 then [⟨0,0,4,4,0,2,3,3⟩,⟨0,2,0,4,3,3,0,4⟩,⟨0,2,0,4,4,0,3,3⟩] else []
    else
      if k < 271021 then
        if k = 271015 then [⟨0,0,4,3,3,0,2,4⟩] else []
      else
        if k = 271021 then [⟨0,3,0,2,3,4,0,4⟩] else []
  else
    if k < 271029 then
      if k < 271027 then
        if k = 271025 then [⟨0,2,3,0,4,0,4,3⟩,⟨0,4,0,0,3,3,4,2⟩] else []
      else
        if k = 271027 then [⟨0,4,0,0,3,4,2,3⟩,⟨2,0,0,3,3,4,0,4⟩] else []
    else
      if k < 271031 then
        if k = 271029 then [⟨0,2,4,0,0,4,3,3⟩,⟨0,4,0,0,4,2,3,3⟩] else []
      else
        if k = 271031 then [⟨0,3,0,4,2,0,3,4⟩,⟨2,0,0,4,3,0,4,3⟩] else []

def index1675Part146 (k : ℕ) : List Row :=
  if k < 271041 then
    if k < 271037 then
      if k < 271035 then
        if k = 271033 then [⟨0,4,0,2,0,4,3,3⟩] else []
      else
        if k = 271035 then [⟨0,3,2,0,4,0,3,4⟩] else []
    else
      if k < 271039 then
        if k = 271037 then [⟨0,2,3,3,0,0,4,4⟩,⟨3,0,0,0,4,3,4,2⟩] else []
      else
        if k = 271039 then [⟨0,3,3,0,0,4,2,4⟩,⟨3,0,0,0,4,4,2,3⟩] else []
  else
    if k < 271047 then
      if k < 271043 then
        if k = 271041 then [⟨0,4,0,3,0,2,3,4⟩] else []
      else
        if k = 271043 then [⟨0,3,3,0,2,0,4,4⟩] else []
    else
      if k < 271051 then
        if k = 271047 then [⟨0,4,2,0,0,3,3,4⟩] else []
      else
        if k = 271051 then [⟨2,0,4,0,0,3,3,4⟩,⟨3,0,0,3,0,4,2,4⟩] else []

def index1675Part147 (k : ℕ) : List Row :=
  if k < 272026 then
    if k < 271067 then
      if k < 271063 then
        if k = 271055 then [⟨3,0,0,3,2,0,4,4⟩,⟨3,0,2,0,0,4,4,3⟩] else []
      else
        if k = 271063 then [⟨2,3,0,0,0,4,3,4⟩] else []
    else
      if k < 271073 then
        if k = 271067 then [⟨4,0,0,0,2,3,3,4⟩] else []
      else
        if k = 271073 then [⟨3,2,0,0,0,3,4,4⟩] else []
  else
    if k < 272040 then
      if k < 272034 then
        if k = 272026 then [⟨0,0,2,3,4,4,0,3⟩] else []
      else
        if k = 272034 then [⟨0,0,3,4,0,4,3,2⟩] else []
    else
      if k < 272042 then
        if k = 272040 then [⟨0,0,4,3,0,3,4,2⟩] else []
      else
        if k = 272042 then [⟨0,0,4,3,0,4,2,3⟩] else []

def index1675Part148 (k : ℕ) : List Row :=
  if k < 272060 then
    if k < 272052 then
      if k < 272046 then
        if k = 272044 then [⟨0,0,3,4,3,0,2,4⟩,⟨0,2,0,3,4,3,0,4⟩] else []
      else
        if k = 272046 then [⟨0,0,4,3,2,0,4,3⟩] else []
    else
      if k < 272056 then
        if k = 272052 then [⟨0,3,0,3,0,4,4,2⟩] else []
      else
        if k = 272056 then [⟨0,3,0,2,4,0,4,3⟩] else []
  else
    if k < 272064 then
      if k < 272062 then
        if k = 272060 then [⟨0,3,0,4,0,2,4,3⟩] else []
      else
        if k = 272062 then [⟨0,2,3,0,4,0,3,4⟩,⟨0,3,0,4,0,3,2,4⟩,⟨2,0,0,3,4,0,4,3⟩] else []
    else
      if k < 272068 then
        if k = 272064 then [⟨0,2,4,0,0,3,4,3⟩] else []
      else
        if k = 272068 then [⟨0,4,0,2,0,3,4,3⟩,⟨2,0,0,4,3,0,3,4⟩] else []

def index1675Part149 (k : ℕ) : List Row :=
  if k < 272098 then
    if k < 272086 then
      if k < 272080 then
        if k = 272070 then [⟨3,0,0,0,3,4,4,2⟩] else []
      else
        if k = 272080 then [⟨2,0,3,0,3,0,4,4⟩] else []
    else
      if k < 272092 then
        if k = 272086 then [⟨3,0,0,2,3,0,4,4⟩] else []
      else
        if k = 272092 then [⟨3,0,2,0,0,4,3,4⟩] else []
  else
    if k < 273067 then
      if k < 273065 then
        if k = 272098 then [⟨2,3,0,0,0,3,4,4⟩] else []
      else
        if k = 273065 then [⟨0,0,4,0,4,3,3,2⟩] else []
    else
      if k < 273069 then
        if k = 273067 then [⟨0,0,2,4,3,3,0,4⟩,⟨0,0,2,4,4,0,3,3⟩] else []
      else
        if k = 273069 then [⟨0,0,3,2,4,3,0,4⟩,⟨0,0,3,4,0,3,4,2⟩] else []

def index1675Part150 (k : ℕ) : List Row :=
  if k < 273083 then
    if k < 273077 then
      if k < 273075 then
        if k = 273071 then [⟨0,0,3,3,2,4,0,4⟩,⟨0,0,3,4,0,4,2,3⟩] else []
      else
        if k = 273075 then [⟨0,0,3,3,4,0,2,4⟩,⟨0,0,3,4,2,0,4,3⟩] else []
    else
      if k < 273081 then
        if k = 273077 then [⟨0,0,4,2,3,0,4,3⟩,⟨0,2,0,3,3,4,0,4⟩,⟨0,3,0,0,4,4,3,2⟩] else []
      else
        if k = 273081 then [⟨0,2,0,4,3,0,4,3⟩] else []
  else
    if k < 273095 then
      if k < 273093 then
        if k = 273083 then [⟨0,0,4,3,2,0,3,4⟩] else []
      else
        if k = 273093 then [⟨0,3,0,2,4,0,3,4⟩] else []
    else
      if k < 273097 then
        if k = 273095 then [⟨0,4,0,0,2,4,3,3⟩,⟨2,0,0,4,0,4,3,3⟩] else []
      else
        if k = 273097 then [⟨0,3,0,4,0,2,3,4⟩,⟨0,4,0,0,3,2,4,3⟩] else []

def index1675Part151 (k : ℕ) : List Row :=
  if k < 273107 then
    if k < 273103 then
      if k < 273101 then
        if k = 273099 then [⟨0,4,0,0,3,3,2,4⟩,⟨2,0,0,3,4,0,3,4⟩] else []
      else
        if k = 273101 then [⟨0,2,4,0,0,3,3,4⟩] else []
    else
      if k < 273105 then
        if k = 273103 then [⟨0,3,2,0,3,0,4,4⟩] else []
      else
        if k = 273105 then [⟨0,4,0,2,0,3,3,4⟩] else []
  else
    if k < 273111 then
      if k < 273109 then
        if k = 273107 then [⟨2,0,3,0,0,4,4,3⟩] else []
      else
        if k = 273109 then [⟨0,3,3,0,0,2,4,4⟩,⟨3,0,0,0,4,2,4,3⟩] else []
    else
      if k < 273113 then
        if k = 273111 then [⟨3,0,0,0,4,3,2,4⟩] else []
      else
        if k = 273113 then [⟨3,0,0,2,0,4,4,3⟩] else []

def index1675Part152 (k : ℕ) : List Row :=
  if k < 274112 then
    if k < 274098 then
      if k < 273127 then
        if k = 273121 then [⟨3,0,0,3,0,2,4,4⟩] else []
      else
        if k = 273127 then [⟨3,0,2,0,0,3,4,4⟩] else []
    else
      if k < 274102 then
        if k = 274098 then [⟨0,0,2,3,4,3,0,4⟩,⟨0,0,4,0,3,4,3,2⟩] else []
      else
        if k = 274102 then [⟨0,0,3,2,3,4,0,4⟩,⟨0,0,4,0,4,3,2,3⟩] else []
  else
    if k < 274118 then
      if k < 274114 then
        if k = 274112 then [⟨0,0,3,4,2,0,3,4⟩,⟨0,0,4,3,0,2,4,3⟩,⟨0,2,0,3,4,0,4,3⟩,⟨0,3,0,0,4,3,4,2⟩] else []
      else
        if k = 274114 then [⟨0,0,4,2,3,0,3,4⟩,⟨0,0,4,3,0,3,2,4⟩,⟨0,3,0,0,4,4,2,3⟩] else []
    else
      if k < 274126 then
        if k = 274118 then [⟨0,2,0,4,3,0,3,4⟩] else []
      else
        if k = 274126 then [⟨0,3,0,3,0,4,2,4⟩] else []

def index1675Part153 (k : ℕ) : List Row :=
  if k < 274150 then
    if k < 274144 then
      if k < 274134 then
        if k = 274130 then [⟨0,2,3,0,3,0,4,4⟩,⟨0,3,0,3,2,0,4,4⟩,⟨0,3,2,0,0,4,4,3⟩,⟨0,4,0,0,2,3,4,3⟩,⟨2,0,0,4,0,3,4,3⟩] else []
      else
        if k = 274134 then [⟨0,4,0,0,3,2,3,4⟩] else []
    else
      if k < 274146 then
        if k = 274144 then [⟨2,0,3,0,0,4,3,4⟩,⟨3,0,0,0,3,4,2,4⟩] else []
      else
        if k = 274146 then [⟨3,0,0,0,4,2,3,4⟩] else []
  else
    if k < 275133 then
      if k < 275131 then
        if k = 274150 then [⟨3,0,0,2,0,4,3,4⟩] else []
      else
        if k = 275131 then [⟨0,0,2,3,3,4,0,4⟩] else []
    else
      if k < 275135 then
        if k = 275133 then [⟨0,0,3,3,0,4,4,2⟩,⟨0,0,4,0,3,3,4,2⟩] else []
      else
        if k = 275135 then [⟨0,0,2,4,3,0,4,3⟩,⟨0,0,4,0,3,4,2,3⟩] else []

def index1675Part154 (k : ℕ) : List Row :=
  if k < 275149 then
    if k < 275143 then
      if k < 275141 then
        if k = 275137 then [⟨0,0,3,2,4,0,4,3⟩,⟨0,0,4,0,4,2,3,3⟩] else []
      else
        if k = 275141 then [⟨0,0,3,4,0,2,4,3⟩,⟨0,0,4,2,0,4,3,3⟩] else []
    else
      if k < 275145 then
        if k = 275143 then [⟨0,0,3,4,0,3,2,4⟩] else []
      else
        if k = 275145 then [⟨0,2,0,4,0,4,3,3⟩,⟨0,3,0,0,3,4,4,2⟩] else []
  else
    if k < 275161 then
      if k < 275157 then
        if k = 275149 then [⟨0,0,4,3,0,2,3,4⟩,⟨0,2,0,3,4,0,3,4⟩] else []
      else
        if k = 275157 then [⟨0,2,3,0,0,4,4,3⟩] else []
    else
      if k < 275167 then
        if k = 275161 then [⟨0,3,0,2,3,0,4,4⟩] else []
      else
        if k = 275167 then [⟨0,3,2,0,0,4,3,4⟩,⟨0,4,0,0,2,3,3,4⟩,⟨2,0,0,3,3,0,4,4⟩,⟨2,0,0,4,0,3,3,4⟩] else []

def index1675Part155 (k : ℕ) : List Row :=
  if k < 276166 then
    if k < 275185 then
      if k < 275179 then
        if k = 275175 then [⟨3,0,0,0,2,4,4,3⟩] else []
      else
        if k = 275179 then [⟨2,0,3,0,0,3,4,4⟩] else []
    else
      if k < 276158 then
        if k = 275185 then [⟨3,0,0,2,0,3,4,4⟩] else []
      else
        if k = 276158 then [⟨0,0,3,0,4,4,3,2⟩] else []
  else
    if k < 276174 then
      if k < 276172 then
        if k = 276166 then [⟨0,0,2,3,4,0,4,3⟩] else []
      else
        if k = 276172 then [⟨0,0,2,4,3,0,3,4⟩] else []
    else
      if k < 276176 then
        if k = 276174 then [⟨0,0,3,2,4,0,3,4⟩] else []
      else
        if k = 276176 then [⟨0,0,4,2,0,3,4,3⟩] else []

def index1675Part156 (k : ℕ) : List Row :=
  if k < 276188 then
    if k < 276184 then
      if k < 276180 then
        if k = 276178 then [⟨0,0,3,4,0,2,3,4⟩] else []
      else
        if k = 276180 then [⟨0,2,0,4,0,3,4,3⟩] else []
    else
      if k < 276186 then
        if k = 276184 then [⟨0,3,0,0,4,2,4,3⟩] else []
      else
        if k = 276186 then [⟨0,3,0,0,4,3,2,4⟩] else []
  else
    if k < 276196 then
      if k < 276194 then
        if k = 276188 then [⟨0,3,0,2,0,4,4,3⟩] else []
      else
        if k = 276194 then [⟨0,2,3,0,0,4,3,4⟩,⟨2,0,0,3,0,4,4,3⟩] else []
    else
      if k < 276202 then
        if k = 276196 then [⟨0,3,0,3,0,2,4,4⟩] else []
      else
        if k = 276202 then [⟨0,3,2,0,0,3,4,4⟩] else []

def index1675Part157 (k : ℕ) : List Row :=
  if k < 277195 then
    if k < 277181 then
      if k < 276214 then
        if k = 276212 then [⟨3,0,0,0,2,4,3,4⟩] else []
      else
        if k = 276214 then [⟨3,0,0,0,3,2,4,4⟩] else []
    else
      if k < 277193 then
        if k = 277181 then [⟨0,0,0,4,4,3,3,2⟩] else []
      else
        if k = 277193 then [⟨0,0,3,0,4,3,4,2⟩] else []
  else
    if k < 277203 then
      if k < 277199 then
        if k = 277195 then [⟨0,0,3,0,4,4,2,3⟩] else []
      else
        if k = 277199 then [⟨0,0,2,4,0,4,3,3⟩] else []
    else
      if k < 277205 then
        if k = 277203 then [⟨0,0,2,3,4,0,3,4⟩,⟨0,0,4,0,2,4,3,3⟩] else []
      else
        if k = 277205 then [⟨0,0,4,0,3,2,4,3⟩] else []

def index1675Part158 (k : ℕ) : List Row :=
  if k < 277219 then
    if k < 277213 then
      if k < 277211 then
        if k = 277207 then [⟨0,0,3,3,0,4,2,4⟩,⟨0,0,4,0,3,3,2,4⟩] else []
      else
        if k = 277211 then [⟨0,0,3,3,2,0,4,4⟩] else []
    else
      if k < 277217 then
        if k = 277213 then [⟨0,0,4,2,0,3,3,4⟩] else []
      else
        if k = 277217 then [⟨0,2,0,3,3,0,4,4⟩,⟨0,2,0,4,0,3,3,4⟩] else []
  else
    if k < 277225 then
      if k < 277221 then
        if k = 277219 then [⟨0,3,0,0,3,4,2,4⟩,⟨2,0,0,0,4,4,3,3⟩] else []
      else
        if k = 277221 then [⟨0,3,0,0,4,2,3,4⟩] else []
    else
      if k < 277229 then
        if k = 277225 then [⟨0,3,0,2,0,4,3,4⟩] else []
      else
        if k = 277229 then [⟨0,2,3,0,0,3,4,4⟩] else []

def index1675Part159 (k : ℕ) : List Row :=
  if k < 278226 then
    if k < 278214 then
      if k < 277247 then
        if k = 277231 then [⟨2,0,0,3,0,4,3,4⟩] else []
      else
        if k = 277247 then [⟨3,0,0,0,2,3,4,4⟩] else []
    else
      if k < 278218 then
        if k = 278214 then [⟨0,0,0,4,3,4,3,2⟩] else []
      else
        if k = 278218 then [⟨0,0,0,4,4,3,2,3⟩] else []
  else
    if k < 278238 then
      if k < 278234 then
        if k = 278226 then [⟨0,0,3,0,3,4,4,2⟩] else []
      else
        if k = 278234 then [⟨0,0,2,4,0,3,4,3⟩] else []
    else
      if k < 278242 then
        if k = 278238 then [⟨0,0,4,0,2,3,4,3⟩] else []
      else
        if k = 278242 then [⟨0,0,3,2,3,0,4,4⟩,⟨0,0,4,0,3,2,3,4⟩] else []

def index1675Part160 (k : ℕ) : List Row :=
  if k < 278266 then
    if k < 278254 then
      if k < 278250 then
        if k = 278244 then [⟨0,2,0,3,0,4,4,3⟩] else []
      else
        if k = 278250 then [⟨0,3,0,0,2,4,4,3⟩] else []
    else
      if k < 278260 then
        if k = 278254 then [⟨2,0,0,0,4,3,4,3⟩] else []
      else
        if k = 278260 then [⟨0,3,0,2,0,3,4,4⟩] else []
  else
    if k < 279249 then
      if k < 279245 then
        if k = 278266 then [⟨2,0,0,3,0,3,4,4⟩] else []
      else
        if k = 279245 then [⟨0,0,0,3,4,4,3,2⟩] else []
    else
      if k < 279251 then
        if k = 279249 then [⟨0,0,0,4,3,3,4,2⟩] else []
      else
        if k = 279251 then [⟨0,0,0,4,3,4,2,3⟩] else []

def index1675Part161 (k : ℕ) : List Row :=
  if k < 279271 then
    if k < 279267 then
      if k < 279265 then
        if k = 279253 then [⟨0,0,0,4,4,2,3,3⟩] else []
      else
        if k = 279265 then [⟨0,0,3,0,4,2,4,3⟩] else []
    else
      if k < 279269 then
        if k = 279267 then [⟨0,0,3,0,4,3,2,4⟩] else []
      else
        if k = 279269 then [⟨0,0,3,2,0,4,4,3⟩,⟨0,2,0,0,4,4,3,3⟩] else []
  else
    if k < 279277 then
      if k < 279275 then
        if k = 279271 then [⟨0,0,2,3,3,0,4,4⟩,⟨0,0,2,4,0,3,3,4⟩] else []
      else
        if k = 279275 then [⟨0,0,4,0,2,3,3,4⟩] else []
    else
      if k < 279281 then
        if k = 279277 then [⟨0,0,3,3,0,2,4,4⟩] else []
      else
        if k = 279281 then [⟨0,2,0,3,0,4,3,4⟩] else []

def index1675Part162 (k : ℕ) : List Row :=
  if k < 280282 then
    if k < 279291 then
      if k < 279289 then
        if k = 279287 then [⟨0,3,0,0,2,4,3,4⟩,⟨2,0,0,0,3,4,4,3⟩] else []
      else
        if k = 279289 then [⟨0,3,0,0,3,2,4,4⟩] else []
    else
      if k < 280280 then
        if k = 279291 then [⟨2,0,0,0,4,3,3,4⟩] else []
      else
        if k = 280280 then [⟨0,0,0,3,4,3,4,2⟩] else []
  else
    if k < 280300 then
      if k < 280298 then
        if k = 280282 then [⟨0,0,0,3,4,4,2,3⟩] else []
      else
        if k = 280298 then [⟨0,0,2,3,0,4,4,3⟩] else []
    else
      if k < 280302 then
        if k = 280300 then [⟨0,0,3,0,3,4,2,4⟩] else []
      else
        if k = 280302 then [⟨0,0,3,0,4,2,3,4⟩] else []

def index1675Part163 (k : ℕ) : List Row :=
  if k < 280324 then
    if k < 280316 then
      if k < 280306 then
        if k = 280304 then [⟨0,2,0,0,4,3,4,3⟩] else []
      else
        if k = 280306 then [⟨0,0,3,2,0,4,3,4⟩] else []
    else
      if k < 280322 then
        if k = 280316 then [⟨0,2,0,3,0,3,4,4⟩] else []
      else
        if k = 280322 then [⟨0,3,0,0,2,3,4,4⟩] else []
  else
    if k < 281319 then
      if k < 281313 then
        if k = 280324 then [⟨2,0,0,0,3,4,3,4⟩] else []
      else
        if k = 281313 then [⟨0,0,0,3,3,4,4,2⟩] else []
    else
      if k < 281321 then
        if k = 281319 then [⟨0,0,0,4,2,4,3,3⟩] else []
      else
        if k = 281321 then [⟨0,0,0,4,3,2,4,3⟩] else []

def index1675Part164 (k : ℕ) : List Row :=
  if k < 281341 then
    if k < 281335 then
      if k < 281331 then
        if k = 281323 then [⟨0,0,0,4,3,3,2,4⟩,⟨0,0,2,0,4,4,3,3⟩] else []
      else
        if k = 281331 then [⟨0,0,3,0,2,4,4,3⟩] else []
    else
      if k < 281337 then
        if k = 281335 then [⟨0,0,2,3,0,4,3,4⟩] else []
      else
        if k = 281337 then [⟨0,2,0,0,3,4,4,3⟩] else []
  else
    if k < 282352 then
      if k < 281359 then
        if k = 281341 then [⟨0,0,3,2,0,3,4,4⟩,⟨0,2,0,0,4,3,3,4⟩] else []
      else
        if k = 281359 then [⟨2,0,0,0,3,3,4,4⟩] else []
    else
      if k < 282354 then
        if k = 282352 then [⟨0,0,0,3,4,2,4,3⟩] else []
      else
        if k = 282354 then [⟨0,0,0,3,4,3,2,4⟩,⟨0,0,0,4,2,3,4,3⟩] else []

def index1675Part165 (k : ℕ) : List Row :=
  if k < 283381 then
    if k < 282370 then
      if k < 282368 then
        if k = 282358 then [⟨0,0,0,4,3,2,3,4⟩,⟨0,0,2,0,4,3,4,3⟩] else []
      else
        if k = 282368 then [⟨0,0,3,0,2,4,3,4⟩] else []
    else
      if k < 282374 then
        if k = 282370 then [⟨0,0,2,3,0,3,4,4⟩,⟨0,0,3,0,3,2,4,4⟩] else []
      else
        if k = 282374 then [⟨0,2,0,0,3,4,3,4⟩] else []
  else
    if k < 283389 then
      if k < 283387 then
        if k = 283381 then [⟨0,0,0,2,4,4,3,3⟩] else []
      else
        if k = 283387 then [⟨0,0,0,3,3,4,2,4⟩] else []
    else
      if k < 283391 then
        if k = 283389 then [⟨0,0,0,3,4,2,3,4⟩] else []
      else
        if k = 283391 then [⟨0,0,0,4,2,3,3,4⟩,⟨0,0,2,0,3,4,4,3⟩] else []

def index1675Part166 (k : ℕ) : List Row :=
  if k < 284418 then
    if k < 283409 then
      if k < 283403 then
        if k = 283395 then [⟨0,0,2,0,4,3,3,4⟩] else []
      else
        if k = 283403 then [⟨0,0,3,0,2,3,4,4⟩] else []
    else
      if k < 284416 then
        if k = 283409 then [⟨0,2,0,0,3,3,4,4⟩] else []
      else
        if k = 284416 then [⟨0,0,0,2,4,3,4,3⟩] else []
  else
    if k < 285449 then
      if k < 284428 then
        if k = 284418 then [⟨0,0,0,3,2,4,4,3⟩] else []
      else
        if k = 284428 then [⟨0,0,2,0,3,4,3,4⟩] else []
    else
      if k < 285453 then
        if k = 285449 then [⟨0,0,0,2,3,4,4,3⟩] else []
      else
        if k = 285453 then [⟨0,0,0,2,4,3,3,4⟩] else []

def index1675Part167 (k : ℕ) : List Row :=
  if k < 286486 then
    if k < 285457 then
      if k = 285455 then [⟨0,0,0,3,2,4,3,4⟩] else []
    else
      if k < 285463 then
        if k = 285457 then [⟨0,0,0,3,3,2,4,4⟩] else []
      else
        if k = 285463 then [⟨0,0,2,0,3,3,4,4⟩] else []
  else
    if k < 286490 then
      if k = 286486 then [⟨0,0,0,2,3,4,3,4⟩] else []
    else
      if k < 287521 then
        if k = 286490 then [⟨0,0,0,3,2,3,4,4⟩] else []
      else
        if k = 287521 then [⟨0,0,0,2,3,3,4,4⟩] else []

def index1675 (k : ℕ) : List Row :=
  if k < 254495 then
    if k < 241110 then
      if k < 66855 then
        if k < 52509 then
          if k < 46293 then
            if k < 40095 then
              if k < 36990 then
                index1675Part0 k
              else
                index1675Part1 k
            else
              if k < 42177 then
                index1675Part2 k
              else
                if k < 44243 then
                  index1675Part3 k
                else
                  index1675Part4 k
          else
            if k < 49374 then
              if k < 47342 then
                index1675Part5 k
              else
                index1675Part6 k
            else
              if k < 50417 then
                index1675Part7 k
              else
                if k < 51462 then
                  index1675Part8 k
                else
                  index1675Part9 k
        else
          if k < 58689 then
            if k < 55566 then
              if k < 54513 then
                index1675Part10 k
              else
                index1675Part11 k
            else
              if k < 56603 then
                index1675Part12 k
              else
                if k < 57642 then
                  index1675Part13 k
                else
                  index1675Part14 k
          else
            if k < 62783 then
              if k < 59726 then
                index1675Part15 k
              else
                if k < 61722 then
                  index1675Part16 k
                else
                  index1675Part17 k
            else
              if k < 63834 then
                index1675Part18 k
              else
                if k < 64869 then
                  index1675Part19 k
                else
                  index1675Part20 k
      else
        if k < 233895 then
          if k < 76182 then
            if k < 68999 then
              if k < 67938 then
                index1675Part21 k
              else
                index1675Part22 k
            else
              if k < 71049 then
                index1675Part23 k
              else
                if k < 74106 then
                  index1675Part24 k
                else
                  index1675Part25 k
          else
            if k < 228754 then
              if k < 80298 then
                index1675Part26 k
              else
                index1675Part27 k
            else
              if k < 230816 then
                index1675Part28 k
              else
                if k < 232864 then
                  index1675Part29 k
                else
                  index1675Part30 k
        else
          if k < 237020 then
            if k < 234960 then
              if k < 234918 then
                index1675Part31 k
              else
                index1675Part32 k
            else
              if k < 235969 then
                index1675Part33 k
              else
                if k < 236978 then
                  index1675Part34 k
                else
                  index1675Part35 k
          else
            if k < 239064 then
              if k < 238029 then
                index1675Part36 k
              else
                if k < 238053 then
                  index1675Part37 k
                else
                  index1675Part38 k
            else
              if k < 239098 then
                index1675Part39 k
              else
                if k < 240095 then
                  index1675Part40 k
                else
                  index1675Part41 k
    else
      if k < 248347 then
        if k < 245234 then
          if k < 243194 then
            if k < 242151 then
              if k < 241154 then
                index1675Part42 k
              else
                index1675Part43 k
            else
              if k < 242175 then
                index1675Part44 k
              else
                if k < 243166 then
                  index1675Part45 k
                else
                  index1675Part46 k
          else
            if k < 244209 then
              if k < 244177 then
                index1675Part47 k
              else
                index1675Part48 k
            else
              if k < 244231 then
                index1675Part49 k
              else
                if k < 244261 then
                  index1675Part50 k
                else
                  index1675Part51 k
        else
          if k < 246313 then
            if k < 245290 then
              if k < 245266 then
                index1675Part52 k
              else
                index1675Part53 k
            else
              if k < 246255 then
                index1675Part54 k
              else
                if k < 246283 then
                  index1675Part55 k
                else
                  index1675Part56 k
          else
            if k < 247326 then
              if k < 247282 then
                index1675Part57 k
              else
                if k < 247304 then
                  index1675Part58 k
                else
                  index1675Part59 k
            else
              if k < 247354 then
                index1675Part60 k
              else
                if k < 248321 then
                  index1675Part61 k
                else
                  index1675Part62 k
      else
        if k < 251424 then
          if k < 250363 then
            if k < 248385 then
              if k < 248365 then
                index1675Part63 k
              else
                index1675Part64 k
            else
              if k < 249350 then
                index1675Part65 k
              else
                if k < 249394 then
                  index1675Part66 k
                else
                  index1675Part67 k
          else
            if k < 250413 then
              if k < 250395 then
                index1675Part68 k
              else
                index1675Part69 k
            else
              if k < 250437 then
                index1675Part70 k
              else
                if k < 251396 then
                  index1675Part71 k
                else
                  index1675Part72 k
        else
          if k < 252467 then
            if k < 251466 then
              if k < 251446 then
                index1675Part73 k
              else
                index1675Part74 k
            else
              if k < 252419 then
                index1675Part75 k
              else
                if k < 252445 then
                  index1675Part76 k
                else
                  index1675Part77 k
          else
            if k < 253476 then
              if k < 252493 then
                index1675Part78 k
              else
                if k < 252515 then
                  index1675Part79 k
                else
                  index1675Part80 k
            else
              if k < 253500 then
                index1675Part81 k
              else
                if k < 253530 then
                  index1675Part82 k
                else
                  index1675Part83 k
  else
    if k < 264845 then
      if k < 259682 then
        if k < 256589 then
          if k < 255534 then
            if k < 254533 then
              if k < 254517 then
                index1675Part84 k
              else
                index1675Part85 k
            else
              if k < 254551 then
                index1675Part86 k
              else
                if k < 254571 then
                  index1675Part87 k
                else
                  index1675Part88 k
          else
            if k < 255578 then
              if k < 255552 then
                index1675Part89 k
              else
                index1675Part90 k
            else
              if k < 255612 then
                index1675Part91 k
              else
                if k < 256569 then
                  index1675Part92 k
                else
                  index1675Part93 k
        else
          if k < 258619 then
            if k < 256627 then
              if k < 256605 then
                index1675Part94 k
              else
                index1675Part95 k
            else
              if k < 257602 then
                index1675Part96 k
              else
                if k < 257638 then
                  index1675Part97 k
                else
                  index1675Part98 k
          else
            if k < 258677 then
              if k < 258641 then
                index1675Part99 k
              else
                if k < 258657 then
                  index1675Part100 k
                else
                  index1675Part101 k
            else
              if k < 258701 then
                index1675Part102 k
              else
                if k < 259664 then
                  index1675Part103 k
                else
                  index1675Part104 k
      else
        if k < 261788 then
          if k < 260733 then
            if k < 260675 then
              if k < 259714 then
                index1675Part105 k
              else
                index1675Part106 k
            else
              if k < 260699 then
                index1675Part107 k
              else
                if k < 260715 then
                  index1675Part108 k
                else
                  index1675Part109 k
          else
            if k < 261698 then
              if k < 260751 then
                index1675Part110 k
              else
                index1675Part111 k
            else
              if k < 261732 then
                index1675Part112 k
              else
                if k < 261754 then
                  index1675Part113 k
                else
                  index1675Part114 k
        else
          if k < 263768 then
            if k < 262765 then
              if k < 262743 then
                index1675Part115 k
              else
                index1675Part116 k
            else
              if k < 262789 then
                index1675Part117 k
              else
                if k < 262809 then
                  index1675Part118 k
                else
                  index1675Part119 k
          else
            if k < 263838 then
              if k < 263796 then
                index1675Part120 k
              else
                if k < 263818 then
                  index1675Part121 k
                else
                  index1675Part122 k
            else
              if k < 264795 then
                index1675Part123 k
              else
                if k < 264825 then
                  index1675Part124 k
                else
                  index1675Part125 k
    else
      if k < 271055 then
        if k < 267930 then
          if k < 266879 then
            if k < 265826 then
              if k < 264869 then
                index1675Part126 k
              else
                index1675Part127 k
            else
              if k < 265872 then
                index1675Part128 k
              else
                if k < 265910 then
                  index1675Part129 k
                else
                  index1675Part130 k
          else
            if k < 266923 then
              if k < 266905 then
                index1675Part131 k
              else
                index1675Part132 k
            else
              if k < 266943 then
                index1675Part133 k
              else
                if k < 267906 then
                  index1675Part134 k
                else
                  index1675Part135 k
        else
          if k < 269001 then
            if k < 268919 then
              if k < 267952 then
                index1675Part136 k
              else
                index1675Part137 k
            else
              if k < 268945 then
                index1675Part138 k
              else
                if k < 268977 then
                  index1675Part139 k
                else
                  index1675Part140 k
          else
            if k < 270034 then
              if k < 269978 then
                index1675Part141 k
              else
                if k < 270010 then
                  index1675Part142 k
                else
                  index1675Part143 k
            else
              if k < 271009 then
                index1675Part144 k
              else
                if k < 271033 then
                  index1675Part145 k
                else
                  index1675Part146 k
      else
        if k < 276212 then
          if k < 273121 then
            if k < 272070 then
              if k < 272044 then
                index1675Part147 k
              else
                index1675Part148 k
            else
              if k < 273071 then
                index1675Part149 k
              else
                if k < 273099 then
                  index1675Part150 k
                else
                  index1675Part151 k
          else
            if k < 275137 then
              if k < 274130 then
                index1675Part152 k
              else
                index1675Part153 k
            else
              if k < 275175 then
                index1675Part154 k
              else
                if k < 276178 then
                  index1675Part155 k
                else
                  index1675Part156 k
        else
          if k < 279287 then
            if k < 277231 then
              if k < 277207 then
                index1675Part157 k
              else
                index1675Part158 k
            else
              if k < 278244 then
                index1675Part159 k
              else
                if k < 279253 then
                  index1675Part160 k
                else
                  index1675Part161 k
          else
            if k < 282358 then
              if k < 280304 then
                index1675Part162 k
              else
                if k < 281323 then
                  index1675Part163 k
                else
                  index1675Part164 k
            else
              if k < 283395 then
                index1675Part165 k
              else
                if k < 285455 then
                  index1675Part166 k
                else
                  index1675Part167 k

private theorem coverage :
    (rowList 16 7 5 1).all (fun r => (index1675 (200000 * weight 16 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1675 {r : Row} (h : OnRow 16 7 5 1 r) :
    r ∈ index1675 (200000 * weight 16 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
