module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 18, row 7 with 5 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1875Part0 (k : ℕ) : List Row :=
  if k < 36968 then
    if k < 35943 then
      if k < 34916 then
        if k = 33887 then [⟨4,4,4,3,3,0,0,0⟩] else []
      else
        if k = 34916 then [⟨4,4,3,4,3,0,0,0⟩] else []
    else
      if k < 35947 then
        if k = 35943 then [⟨4,3,4,4,3,0,0,0⟩] else []
      else
        if k = 35947 then [⟨4,4,3,3,4,0,0,0⟩] else []
  else
    if k < 36986 then
      if k < 36974 then
        if k = 36968 then [⟨3,4,4,4,3,0,0,0⟩] else []
      else
        if k = 36974 then [⟨4,3,4,3,4,0,0,0⟩] else []
    else
      if k < 37999 then
        if k = 36986 then [⟨4,4,4,3,0,3,0,0⟩] else []
      else
        if k = 37999 then [⟨3,4,4,3,4,0,0,0⟩] else []

def index1875Part1 (k : ℕ) : List Row :=
  if k < 40055 then
    if k < 39028 then
      if k < 38015 then
        if k = 38003 then [⟨4,3,3,4,4,0,0,0⟩] else []
      else
        if k = 38015 then [⟨4,4,3,4,0,3,0,0⟩] else []
    else
      if k < 39042 then
        if k = 39028 then [⟨3,4,3,4,4,0,0,0⟩] else []
      else
        if k = 39042 then [⟨4,3,4,4,0,3,0,0⟩] else []
  else
    if k < 40079 then
      if k < 40067 then
        if k = 40055 then [⟨3,3,4,4,4,0,0,0⟩] else []
      else
        if k = 40067 then [⟨3,4,4,4,0,3,0,0⟩] else []
    else
      if k < 40091 then
        if k = 40079 then [⟨4,4,3,3,0,4,0,0⟩,⟨4,4,4,0,3,3,0,0⟩] else []
      else
        if k = 40091 then [⟨4,4,4,3,0,0,3,0⟩] else []

def index1875Part2 (k : ℕ) : List Row :=
  if k < 42139 then
    if k < 42131 then
      if k < 41120 then
        if k = 41106 then [⟨4,3,4,3,0,4,0,0⟩] else []
      else
        if k = 41120 then [⟨4,4,3,4,0,0,3,0⟩] else []
    else
      if k < 42135 then
        if k = 42131 then [⟨3,4,4,3,0,4,0,0⟩] else []
      else
        if k = 42135 then [⟨4,3,3,4,0,4,0,0⟩] else []
  else
    if k < 43160 then
      if k < 42147 then
        if k = 42139 then [⟨4,4,3,0,4,3,0,0⟩] else []
      else
        if k = 42147 then [⟨4,3,4,4,0,0,3,0⟩] else []
    else
      if k < 43166 then
        if k = 43160 then [⟨3,4,3,4,0,4,0,0⟩] else []
      else
        if k = 43166 then [⟨4,3,4,0,4,3,0,0⟩] else []

def index1875Part3 (k : ℕ) : List Row :=
  if k < 44191 then
    if k < 43202 then
      if k < 43184 then
        if k = 43172 then [⟨3,4,4,4,0,0,3,0⟩,⟨4,4,3,0,3,4,0,0⟩] else []
      else
        if k = 43184 then [⟨4,4,4,0,3,0,3,0⟩] else []
    else
      if k < 44187 then
        if k = 43202 then [⟨4,4,4,3,0,0,0,3⟩] else []
      else
        if k = 44187 then [⟨3,3,4,4,0,4,0,0⟩] else []
  else
    if k < 44199 then
      if k < 44195 then
        if k = 44191 then [⟨3,4,4,0,4,3,0,0⟩] else []
      else
        if k = 44195 then [⟨4,4,0,4,3,3,0,0⟩] else []
    else
      if k < 44219 then
        if k = 44199 then [⟨4,3,4,0,3,4,0,0⟩] else []
      else
        if k = 44219 then [⟨4,4,3,3,0,0,4,0⟩] else []

def index1875Part4 (k : ℕ) : List Row :=
  if k < 45246 then
    if k < 45226 then
      if k < 45224 then
        if k = 44231 then [⟨4,4,3,4,0,0,0,3⟩] else []
      else
        if k = 45224 then [⟨3,4,4,0,3,4,0,0⟩] else []
    else
      if k < 45244 then
        if k = 45226 then [⟨4,4,0,3,4,3,0,0⟩] else []
      else
        if k = 45244 then [⟨4,4,3,0,4,0,3,0⟩] else []
  else
    if k < 46259 then
      if k < 45258 then
        if k = 45246 then [⟨4,3,4,3,0,0,4,0⟩] else []
      else
        if k = 45258 then [⟨4,3,4,4,0,0,0,3⟩] else []
    else
      if k < 46271 then
        if k = 46259 then [⟨4,3,3,0,4,4,0,0⟩,⟨4,4,0,3,3,4,0,0⟩] else []
      else
        if k = 46271 then [⟨3,4,4,3,0,0,4,0⟩,⟨4,3,4,0,4,0,3,0⟩] else []

def index1875Part5 (k : ℕ) : List Row :=
  if k < 47284 then
    if k < 46295 then
      if k < 46283 then
        if k = 46275 then [⟨4,3,3,4,0,0,4,0⟩] else []
      else
        if k = 46283 then [⟨3,4,4,4,0,0,0,3⟩,⟨4,4,4,0,0,3,3,0⟩] else []
    else
      if k < 47282 then
        if k = 46295 then [⟨4,4,4,0,3,0,0,3⟩] else []
      else
        if k = 47282 then [⟨4,3,0,4,4,3,0,0⟩] else []
  else
    if k < 47300 then
      if k < 47296 then
        if k = 47284 then [⟨3,4,3,0,4,4,0,0⟩] else []
      else
        if k = 47296 then [⟨3,4,4,0,4,0,3,0⟩] else []
    else
      if k < 47312 then
        if k = 47300 then [⟨3,4,3,4,0,0,4,0⟩,⟨4,4,0,4,3,0,3,0⟩] else []
      else
        if k = 47312 then [⟨4,4,3,0,3,0,4,0⟩] else []

def index1875Part6 (k : ℕ) : List Row :=
  if k < 48327 then
    if k < 48311 then
      if k < 48307 then
        if k = 48303 then [⟨4,0,4,4,3,3,0,0⟩] else []
      else
        if k = 48307 then [⟨3,4,0,4,4,3,0,0⟩] else []
    else
      if k < 48315 then
        if k = 48311 then [⟨3,3,4,0,4,4,0,0⟩] else []
      else
        if k = 48315 then [⟨4,3,0,4,3,4,0,0⟩] else []
  else
    if k < 48339 then
      if k < 48331 then
        if k = 48327 then [⟨3,3,4,4,0,0,4,0⟩] else []
      else
        if k = 48331 then [⟨4,4,0,3,4,0,3,0⟩] else []
    else
      if k < 48355 then
        if k = 48339 then [⟨4,3,4,0,3,0,4,0⟩] else []
      else
        if k = 48355 then [⟨4,4,3,0,4,0,0,3⟩] else []

def index1875Part7 (k : ℕ) : List Row :=
  if k < 49364 then
    if k < 49340 then
      if k < 49334 then
        if k = 48367 then [⟨4,4,3,3,0,0,0,4⟩] else []
      else
        if k = 49334 then [⟨4,0,4,3,4,3,0,0⟩] else []
    else
      if k < 49346 then
        if k = 49340 then [⟨3,4,0,4,3,4,0,0⟩] else []
      else
        if k = 49346 then [⟨4,3,0,3,4,4,0,0⟩] else []
  else
    if k < 49382 then
      if k < 49376 then
        if k = 49364 then [⟨3,4,4,0,3,0,4,0⟩] else []
      else
        if k = 49376 then [⟨4,4,3,0,0,4,3,0⟩] else []
    else
      if k < 49394 then
        if k = 49382 then [⟨4,3,4,0,4,0,0,3⟩] else []
      else
        if k = 49394 then [⟨4,3,4,3,0,0,0,4⟩,⟨4,4,4,0,0,3,0,3⟩] else []

def index1875Part8 (k : ℕ) : List Row :=
  if k < 50399 then
    if k < 50371 then
      if k < 50367 then
        if k = 50363 then [⟨4,0,3,4,4,3,0,0⟩] else []
      else
        if k = 50367 then [⟨4,0,4,3,3,4,0,0⟩] else []
    else
      if k < 50387 then
        if k = 50371 then [⟨3,4,0,3,4,4,0,0⟩] else []
      else
        if k = 50387 then [⟨4,3,0,4,4,0,3,0⟩] else []
  else
    if k < 50407 then
      if k < 50403 then
        if k = 50399 then [⟨4,3,3,0,4,0,4,0⟩,⟨4,4,0,3,3,0,4,0⟩,⟨4,4,0,4,0,3,3,0⟩] else []
      else
        if k = 50403 then [⟨4,3,4,0,0,4,3,0⟩] else []
    else
      if k < 50411 then
        if k = 50407 then [⟨3,4,4,0,4,0,0,3⟩] else []
      else
        if k = 50411 then [⟨4,4,0,4,3,0,0,3⟩,⟨4,4,3,0,0,3,4,0⟩] else []

def index1875Part9 (k : ℕ) : List Row :=
  if k < 51412 then
    if k < 51396 then
      if k < 50423 then
        if k = 50419 then [⟨3,4,4,3,0,0,0,4⟩] else []
      else
        if k = 50423 then [⟨4,3,3,4,0,0,0,4⟩] else []
    else
      if k < 51408 then
        if k = 51396 then [⟨4,0,3,4,3,4,0,0⟩] else []
      else
        if k = 51408 then [⟨4,0,4,4,3,0,3,0⟩] else []
  else
    if k < 51428 then
      if k < 51424 then
        if k = 51412 then [⟨3,4,0,4,4,0,3,0⟩] else []
      else
        if k = 51424 then [⟨3,4,3,0,4,0,4,0⟩] else []
    else
      if k < 51438 then
        if k = 51428 then [⟨3,4,4,0,0,4,3,0⟩] else []
      else
        if k = 51438 then [⟨4,3,4,0,0,3,4,0⟩] else []

def index1875Part10 (k : ℕ) : List Row :=
  if k < 52415 then
    if k < 51460 then
      if k < 51448 then
        if k = 51442 then [⟨4,4,0,3,4,0,0,3⟩] else []
      else
        if k = 51448 then [⟨3,4,3,4,0,0,0,4⟩] else []
    else
      if k < 52403 then
        if k = 51460 then [⟨4,4,3,0,3,0,0,4⟩] else []
      else
        if k = 52403 then [⟨0,4,4,4,3,3,0,0⟩] else []
  else
    if k < 52439 then
      if k < 52427 then
        if k = 52415 then [⟨3,0,4,4,4,3,0,0⟩] else []
      else
        if k = 52427 then [⟨3,3,0,4,4,4,0,0⟩,⟨4,0,3,3,4,4,0,0⟩] else []
    else
      if k < 52451 then
        if k = 52439 then [⟨4,0,4,3,4,0,3,0⟩] else []
      else
        if k = 52451 then [⟨3,3,4,0,4,0,4,0⟩] else []

def index1875Part11 (k : ℕ) : List Row :=
  if k < 52499 then
    if k < 52475 then
      if k < 52463 then
        if k = 52455 then [⟨4,3,0,4,3,0,4,0⟩] else []
      else
        if k = 52463 then [⟨3,4,4,0,0,3,4,0⟩,⟨4,4,0,3,0,4,3,0⟩] else []
    else
      if k < 52487 then
        if k = 52475 then [⟨3,3,4,4,0,0,0,4⟩] else []
      else
        if k = 52487 then [⟨4,3,4,0,3,0,0,4⟩,⟨4,4,3,0,0,4,0,3⟩] else []
  else
    if k < 53448 then
      if k < 53434 then
        if k = 52499 then [⟨4,4,4,0,0,0,3,3⟩] else []
      else
        if k = 53434 then [⟨0,4,4,3,4,3,0,0⟩] else []
    else
      if k < 53468 then
        if k = 53448 then [⟨3,0,4,4,3,4,0,0⟩] else []
      else
        if k = 53468 then [⟨4,0,3,4,4,0,3,0⟩] else []

def index1875Part12 (k : ℕ) : List Row :=
  if k < 53512 then
    if k < 53498 then
      if k < 53486 then
        if k = 53480 then [⟨3,4,0,4,3,0,4,0⟩] else []
      else
        if k = 53486 then [⟨4,3,0,3,4,0,4,0⟩] else []
    else
      if k < 53510 then
        if k = 53498 then [⟨4,3,0,4,4,0,0,3⟩,⟨4,4,0,3,0,3,4,0⟩] else []
      else
        if k = 53510 then [⟨4,4,0,4,0,3,0,3⟩] else []
  else
    if k < 54463 then
      if k < 53514 then
        if k = 53512 then [⟨3,4,4,0,3,0,0,4⟩] else []
      else
        if k = 53514 then [⟨4,3,4,0,0,4,0,3⟩] else []
    else
      if k < 54467 then
        if k = 54463 then [⟨0,4,3,4,4,3,0,0⟩] else []
      else
        if k = 54467 then [⟨0,4,4,3,3,4,0,0⟩] else []

def index1875Part13 (k : ℕ) : List Row :=
  if k < 54523 then
    if k < 54511 then
      if k < 54507 then
        if k = 54479 then [⟨3,0,4,3,4,4,0,0⟩] else []
      else
        if k = 54507 then [⟨4,0,4,3,3,0,4,0⟩,⟨4,0,4,4,0,3,3,0⟩] else []
    else
      if k < 54519 then
        if k = 54511 then [⟨3,4,0,3,4,0,4,0⟩] else []
      else
        if k = 54519 then [⟨4,0,4,4,3,0,0,3⟩,⟨4,3,0,4,0,4,3,0⟩] else []
  else
    if k < 54539 then
      if k < 54531 then
        if k = 54523 then [⟨3,4,0,4,4,0,0,3⟩,⟨4,4,0,0,4,3,3,0⟩] else []
      else
        if k = 54531 then [⟨4,3,3,0,0,4,4,0⟩] else []
    else
      if k < 54547 then
        if k = 54539 then [⟨3,4,4,0,0,4,0,3⟩] else []
      else
        if k = 54547 then [⟨4,3,3,0,4,0,0,4⟩,⟨4,4,0,3,3,0,0,4⟩] else []

def index1875Part14 (k : ℕ) : List Row :=
  if k < 55520 then
    if k < 55496 then
      if k < 55490 then
        if k = 54559 then [⟨4,4,3,0,0,3,0,4⟩] else []
      else
        if k = 55490 then [⟨0,3,4,4,4,3,0,0⟩] else []
    else
      if k < 55508 then
        if k = 55496 then [⟨0,4,3,4,3,4,0,0⟩] else []
      else
        if k = 55508 then [⟨0,4,4,4,3,0,3,0⟩,⟨3,0,3,4,4,4,0,0⟩] else []
  else
    if k < 55544 then
      if k < 55536 then
        if k = 55520 then [⟨3,0,4,4,4,0,3,0⟩] else []
      else
        if k = 55536 then [⟨4,0,3,4,3,0,4,0⟩] else []
    else
      if k < 55550 then
        if k = 55544 then [⟨3,4,0,4,0,4,3,0⟩] else []
      else
        if k = 55550 then [⟨4,0,4,3,4,0,0,3⟩] else []

def index1875Part15 (k : ℕ) : List Row :=
  if k < 55586 then
    if k < 55572 then
      if k < 55556 then
        if k = 55554 then [⟨4,3,0,4,0,3,4,0⟩] else []
      else
        if k = 55556 then [⟨3,4,3,0,0,4,4,0⟩,⟨4,4,0,0,3,4,3,0⟩] else []
    else
      if k < 55574 then
        if k = 55572 then [⟨3,4,3,0,4,0,0,4⟩] else []
      else
        if k = 55574 then [⟨4,4,0,3,0,4,0,3⟩] else []
  else
    if k < 56527 then
      if k < 56523 then
        if k = 55586 then [⟨4,3,4,0,0,3,0,4⟩] else []
      else
        if k = 56523 then [⟨0,3,4,4,3,4,0,0⟩] else []
    else
      if k < 56539 then
        if k = 56527 then [⟨0,4,3,3,4,4,0,0⟩] else []
      else
        if k = 56539 then [⟨0,4,4,3,4,0,3,0⟩] else []

def index1875Part16 (k : ℕ) : List Row :=
  if k < 56591 then
    if k < 56579 then
      if k < 56571 then
        if k = 56567 then [⟨3,3,0,4,4,0,4,0⟩,⟨4,0,3,3,4,0,4,0⟩] else []
      else
        if k = 56571 then [⟨4,0,4,3,0,4,3,0⟩] else []
    else
      if k < 56583 then
        if k = 56579 then [⟨3,4,0,4,0,3,4,0⟩,⟨4,0,3,4,4,0,0,3⟩] else []
      else
        if k = 56583 then [⟨3,3,4,0,0,4,4,0⟩] else []
  else
    if k < 56603 then
      if k < 56599 then
        if k = 56591 then [⟨4,4,0,0,3,3,4,0⟩] else []
      else
        if k = 56599 then [⟨3,3,4,0,4,0,0,4⟩] else []
    else
      if k < 56611 then
        if k = 56603 then [⟨4,3,0,4,3,0,0,4⟩] else []
      else
        if k = 56611 then [⟨3,4,4,0,0,3,0,4⟩] else []

def index1875Part17 (k : ℕ) : List Row :=
  if k < 57588 then
    if k < 57554 then
      if k < 56627 then
        if k = 56615 then [⟨4,4,0,4,0,0,3,3⟩] else []
      else
        if k = 56627 then [⟨4,4,3,0,0,0,4,3⟩] else []
    else
      if k < 57568 then
        if k = 57554 then [⟨0,3,4,3,4,4,0,0⟩] else []
      else
        if k = 57568 then [⟨0,4,3,4,4,0,3,0⟩] else []
  else
    if k < 57606 then
      if k < 57600 then
        if k = 57588 then [⟨3,0,4,4,3,0,4,0⟩] else []
      else
        if k = 57600 then [⟨4,0,3,4,0,4,3,0⟩] else []
    else
      if k < 57618 then
        if k = 57606 then [⟨4,0,4,3,0,3,4,0⟩] else []
      else
        if k = 57618 then [⟨4,0,4,4,0,3,0,3⟩,⟨4,3,0,3,0,4,4,0⟩] else []

def index1875Part18 (k : ℕ) : List Row :=
  if k < 57654 then
    if k < 57634 then
      if k < 57630 then
        if k = 57628 then [⟨3,4,0,4,3,0,0,4⟩] else []
      else
        if k = 57630 then [⟨4,3,0,4,0,4,0,3⟩] else []
    else
      if k < 57646 then
        if k = 57634 then [⟨4,3,0,3,4,0,0,4⟩,⟨4,4,0,0,4,3,0,3⟩] else []
      else
        if k = 57646 then [⟨4,4,0,3,0,3,0,4⟩] else []
  else
    if k < 58583 then
      if k < 57664 then
        if k = 57654 then [⟨4,3,4,0,0,0,4,3⟩] else []
      else
        if k = 57664 then [⟨4,4,3,0,0,0,3,4⟩] else []
    else
      if k < 58595 then
        if k = 58583 then [⟨0,3,3,4,4,4,0,0⟩] else []
      else
        if k = 58595 then [⟨0,3,4,4,4,0,3,0⟩] else []

def index1875Part19 (k : ℕ) : List Row :=
  if k < 58643 then
    if k < 58631 then
      if k < 58619 then
        if k = 58607 then [⟨0,4,4,3,3,0,4,0⟩,⟨0,4,4,4,0,3,3,0⟩] else []
      else
        if k = 58619 then [⟨0,4,4,4,3,0,0,3⟩,⟨3,0,4,3,4,0,4,0⟩] else []
    else
      if k < 58635 then
        if k = 58631 then [⟨3,0,4,4,4,0,0,3⟩,⟨4,0,4,0,4,3,3,0⟩] else []
      else
        if k = 58635 then [⟨4,0,3,4,0,3,4,0⟩] else []
  else
    if k < 58659 then
      if k < 58655 then
        if k = 58643 then [⟨3,4,0,3,0,4,4,0⟩,⟨4,3,0,0,4,4,3,0⟩] else []
      else
        if k = 58655 then [⟨3,4,0,4,0,4,0,3⟩,⟨4,0,4,3,3,0,0,4⟩] else []
    else
      if k < 58667 then
        if k = 58659 then [⟨3,4,0,3,4,0,0,4⟩] else []
      else
        if k = 58667 then [⟨4,4,0,0,3,4,0,3⟩] else []

def index1875Part20 (k : ℕ) : List Row :=
  if k < 59650 then
    if k < 59636 then
      if k < 58691 then
        if k = 58679 then [⟨3,4,4,0,0,0,4,3⟩,⟨4,3,3,0,0,4,0,4⟩] else []
      else
        if k = 58691 then [⟨4,3,4,0,0,0,3,4⟩] else []
    else
      if k < 59648 then
        if k = 59636 then [⟨0,4,3,4,3,0,4,0⟩] else []
      else
        if k = 59648 then [⟨3,0,3,4,4,0,4,0⟩] else []
  else
    if k < 59664 then
      if k < 59652 then
        if k = 59650 then [⟨0,4,4,3,4,0,0,3⟩] else []
      else
        if k = 59652 then [⟨3,0,4,4,0,4,3,0⟩] else []
    else
      if k < 59668 then
        if k = 59664 then [⟨4,0,4,0,3,4,3,0⟩] else []
      else
        if k = 59668 then [⟨3,4,0,0,4,4,3,0⟩] else []

def index1875Part21 (k : ℕ) : List Row :=
  if k < 59704 then
    if k < 59684 then
      if k < 59682 then
        if k = 59678 then [⟨4,3,0,0,4,3,4,0⟩] else []
      else
        if k = 59682 then [⟨4,0,4,3,0,4,0,3⟩] else []
    else
      if k < 59702 then
        if k = 59684 then [⟨4,0,3,4,3,0,0,4⟩] else []
      else
        if k = 59702 then [⟨4,3,0,4,0,3,0,4⟩] else []
  else
    if k < 59716 then
      if k < 59714 then
        if k = 59704 then [⟨3,4,3,0,0,4,0,4⟩] else []
      else
        if k = 59714 then [⟨4,4,0,3,0,0,4,3⟩] else []
    else
      if k < 60663 then
        if k = 59716 then [⟨3,4,4,0,0,0,3,4⟩] else []
      else
        if k = 60663 then [⟨0,3,4,4,3,0,4,0⟩] else []

def index1875Part22 (k : ℕ) : List Row :=
  if k < 60699 then
    if k < 60679 then
      if k < 60671 then
        if k = 60667 then [⟨0,4,3,3,4,0,4,0⟩] else []
      else
        if k = 60671 then [⟨0,4,4,3,0,4,3,0⟩] else []
    else
      if k < 60687 then
        if k = 60679 then [⟨0,4,3,4,4,0,0,3⟩] else []
      else
        if k = 60687 then [⟨3,0,4,4,0,3,4,0⟩] else []
  else
    if k < 60711 then
      if k < 60703 then
        if k = 60699 then [⟨3,3,0,4,0,4,4,0⟩,⟨4,0,3,3,0,4,4,0⟩,⟨4,0,4,0,3,3,4,0⟩] else []
      else
        if k = 60703 then [⟨3,4,0,0,4,3,4,0⟩] else []
    else
      if k < 60715 then
        if k = 60711 then [⟨4,0,3,4,0,4,0,3⟩,⟨4,3,0,0,3,4,4,0⟩] else []
      else
        if k = 60715 then [⟨3,3,0,4,4,0,0,4⟩,⟨4,0,3,3,4,0,0,4⟩] else []

def index1875Part23 (k : ℕ) : List Row :=
  if k < 60751 then
    if k < 60731 then
      if k < 60727 then
        if k = 60723 then [⟨4,0,4,4,0,0,3,3⟩] else []
      else
        if k = 60727 then [⟨3,4,0,4,0,3,0,4⟩] else []
    else
      if k < 60739 then
        if k = 60731 then [⟨3,3,4,0,0,4,0,4⟩] else []
      else
        if k = 60739 then [⟨4,4,0,0,3,3,0,4⟩,⟨4,4,0,0,4,0,3,3⟩] else []
  else
    if k < 61700 then
      if k < 61694 then
        if k = 60751 then [⟨4,4,0,3,0,0,3,4⟩] else []
      else
        if k = 61694 then [⟨0,3,4,3,4,0,4,0⟩] else []
    else
      if k < 61706 then
        if k = 61700 then [⟨0,4,3,4,0,4,3,0⟩] else []
      else
        if k = 61706 then [⟨0,3,4,4,4,0,0,3⟩,⟨0,4,4,3,0,3,4,0⟩] else []

def index1875Part24 (k : ℕ) : List Row :=
  if k < 61754 then
    if k < 61736 then
      if k < 61724 then
        if k = 61718 then [⟨0,4,4,4,0,3,0,3⟩] else []
      else
        if k = 61724 then [⟨4,0,3,0,4,4,3,0⟩] else []
    else
      if k < 61742 then
        if k = 61736 then [⟨3,0,4,4,3,0,0,4⟩,⟨3,4,0,0,3,4,4,0⟩] else []
      else
        if k = 61742 then [⟨4,0,4,0,4,3,0,3⟩] else []
  else
    if k < 61770 then
      if k < 61766 then
        if k = 61754 then [⟨4,0,4,3,0,3,0,4⟩,⟨4,3,0,0,4,4,0,3⟩] else []
      else
        if k = 61766 then [⟨4,3,0,3,0,4,0,4⟩] else []
    else
      if k < 62723 then
        if k = 61770 then [⟨4,3,0,4,0,0,4,3⟩] else []
      else
        if k = 62723 then [⟨0,3,3,4,4,0,4,0⟩] else []

def index1875Part25 (k : ℕ) : List Row :=
  if k < 62751 then
    if k < 62735 then
      if k < 62731 then
        if k = 62727 then [⟨0,3,4,4,0,4,3,0⟩] else []
      else
        if k = 62731 then [⟨0,4,4,0,4,3,3,0⟩] else []
    else
      if k < 62747 then
        if k = 62735 then [⟨0,4,3,4,0,3,4,0⟩] else []
      else
        if k = 62747 then [⟨4,0,0,4,4,3,3,0⟩] else []
  else
    if k < 62759 then
      if k < 62755 then
        if k = 62751 then [⟨3,0,4,3,0,4,4,0⟩] else []
      else
        if k = 62755 then [⟨0,4,4,3,3,0,0,4⟩] else []
    else
      if k < 62763 then
        if k = 62759 then [⟨4,0,3,0,4,3,4,0⟩] else []
      else
        if k = 62763 then [⟨3,0,4,4,0,4,0,3⟩] else []

def index1875Part26 (k : ℕ) : List Row :=
  if k < 62791 then
    if k < 62779 then
      if k < 62775 then
        if k = 62767 then [⟨3,0,4,3,4,0,0,4⟩] else []
      else
        if k = 62775 then [⟨4,0,4,0,3,4,0,3⟩] else []
    else
      if k < 62783 then
        if k = 62779 then [⟨3,4,0,0,4,4,0,3⟩] else []
      else
        if k = 62783 then [⟨4,0,3,4,0,3,0,4⟩] else []
  else
    if k < 62807 then
      if k < 62795 then
        if k = 62791 then [⟨3,4,0,3,0,4,0,4⟩] else []
      else
        if k = 62795 then [⟨3,4,0,4,0,0,4,3⟩] else []
    else
      if k < 62819 then
        if k = 62807 then [⟨4,3,0,4,0,0,3,4⟩,⟨4,4,0,0,3,0,4,3⟩] else []
      else
        if k = 62819 then [⟨4,3,3,0,0,0,4,4⟩] else []

def index1875Part27 (k : ℕ) : List Row :=
  if k < 63782 then
    if k < 63776 then
      if k < 63764 then
        if k = 63762 then [⟨0,3,4,4,0,3,4,0⟩] else []
      else
        if k = 63764 then [⟨0,4,4,0,3,4,3,0⟩] else []
    else
      if k < 63780 then
        if k = 63776 then [⟨3,0,4,0,4,4,3,0⟩] else []
      else
        if k = 63780 then [⟨3,0,3,4,0,4,4,0⟩,⟨4,0,0,4,3,4,3,0⟩] else []
  else
    if k < 63792 then
      if k < 63784 then
        if k = 63782 then [⟨0,4,4,3,0,4,0,3⟩] else []
      else
        if k = 63784 then [⟨0,4,3,4,3,0,0,4⟩] else []
    else
      if k < 63796 then
        if k = 63792 then [⟨4,0,3,0,3,4,4,0⟩] else []
      else
        if k = 63796 then [⟨3,0,3,4,4,0,0,4⟩] else []

def index1875Part28 (k : ℕ) : List Row :=
  if k < 64799 then
    if k < 63832 then
      if k < 63826 then
        if k = 63822 then [⟨4,0,4,3,0,0,4,3⟩] else []
      else
        if k = 63826 then [⟨4,3,0,0,4,3,0,4⟩] else []
    else
      if k < 63844 then
        if k = 63832 then [⟨3,4,0,4,0,0,3,4⟩] else []
      else
        if k = 63844 then [⟨3,4,3,0,0,0,4,4⟩,⟨4,4,0,0,3,0,3,4⟩] else []
  else
    if k < 64815 then
      if k < 64811 then
        if k = 64799 then [⟨0,4,3,3,0,4,4,0⟩,⟨0,4,4,0,3,3,4,0⟩] else []
      else
        if k = 64811 then [⟨0,3,4,4,3,0,0,4⟩,⟨0,4,3,4,0,4,0,3⟩,⟨3,0,4,0,4,3,4,0⟩,⟨4,0,0,3,4,4,3,0⟩] else []
    else
      if k < 64823 then
        if k = 64815 then [⟨0,4,3,3,4,0,0,4⟩,⟨4,0,0,4,3,3,4,0⟩] else []
      else
        if k = 64823 then [⟨0,4,4,4,0,0,3,3⟩,⟨3,3,0,0,4,4,4,0⟩] else []

def index1875Part29 (k : ℕ) : List Row :=
  if k < 64871 then
    if k < 64851 then
      if k < 64847 then
        if k = 64835 then [⟨3,0,4,4,0,3,0,4⟩,⟨4,0,3,0,4,4,0,3⟩] else []
      else
        if k = 64847 then [⟨3,3,0,4,0,4,0,4⟩,⟨4,0,3,3,0,4,0,4⟩,⟨4,0,4,0,3,3,0,4⟩,⟨4,0,4,0,4,0,3,3⟩] else []
    else
      if k < 64859 then
        if k = 64851 then [⟨3,4,0,0,4,3,0,4⟩,⟨4,0,3,4,0,0,4,3⟩] else []
      else
        if k = 64859 then [⟨4,0,4,3,0,0,3,4⟩,⟨4,3,0,0,3,4,0,4⟩] else []
  else
    if k < 65826 then
      if k < 65824 then
        if k = 64871 then [⟨3,3,4,0,0,0,4,4⟩,⟨4,4,0,0,0,4,3,3⟩] else []
      else
        if k = 65824 then [⟨0,4,3,0,4,4,3,0⟩] else []
    else
      if k < 65838 then
        if k = 65826 then [⟨0,3,4,3,0,4,4,0⟩] else []
      else
        if k = 65838 then [⟨0,3,4,4,0,4,0,3⟩] else []

def index1875Part30 (k : ℕ) : List Row :=
  if k < 65858 then
    if k < 65846 then
      if k < 65844 then
        if k = 65842 then [⟨0,3,4,3,4,0,0,4⟩,⟨0,4,4,0,4,3,0,3⟩] else []
      else
        if k = 65844 then [⟨3,0,4,0,3,4,4,0⟩] else []
    else
      if k < 65854 then
        if k = 65846 then [⟨4,0,0,3,4,3,4,0⟩] else []
      else
        if k = 65854 then [⟨0,4,4,3,0,3,0,4⟩] else []
  else
    if k < 65888 then
      if k < 65884 then
        if k = 65858 then [⟨4,0,0,4,4,3,0,3⟩] else []
      else
        if k = 65884 then [⟨3,4,0,0,3,4,0,4⟩] else []
    else
      if k < 65894 then
        if k = 65888 then [⟨4,0,3,4,0,0,3,4⟩] else []
      else
        if k = 65894 then [⟨4,3,0,0,4,0,4,3⟩] else []

def index1875Part31 (k : ℕ) : List Row :=
  if k < 66859 then
    if k < 66851 then
      if k < 66847 then
        if k = 65906 then [⟨4,3,0,3,0,0,4,4⟩,⟨4,4,0,0,0,3,4,3⟩] else []
      else
        if k = 66847 then [⟨0,4,0,4,4,3,3,0⟩] else []
    else
      if k < 66855 then
        if k = 66851 then [⟨0,3,4,0,4,4,3,0⟩] else []
      else
        if k = 66855 then [⟨0,3,3,4,0,4,4,0⟩] else []
  else
    if k < 66875 then
      if k < 66871 then
        if k = 66859 then [⟨0,4,3,0,4,3,4,0⟩] else []
      else
        if k = 66871 then [⟨0,3,3,4,4,0,0,4⟩] else []
    else
      if k < 66879 then
        if k = 66875 then [⟨0,4,4,0,3,4,0,3⟩] else []
      else
        if k = 66879 then [⟨4,0,0,3,3,4,4,0⟩] else []

def index1875Part32 (k : ℕ) : List Row :=
  if k < 66903 then
    if k < 66891 then
      if k < 66887 then
        if k = 66883 then [⟨0,4,3,4,0,3,0,4⟩] else []
      else
        if k = 66887 then [⟨3,0,4,0,4,4,0,3⟩] else []
    else
      if k < 66899 then
        if k = 66891 then [⟨4,0,0,4,3,4,0,3⟩] else []
      else
        if k = 66899 then [⟨3,0,4,3,0,4,0,4⟩] else []
  else
    if k < 66915 then
      if k < 66907 then
        if k = 66903 then [⟨3,0,4,4,0,0,4,3⟩] else []
      else
        if k = 66907 then [⟨4,0,3,0,4,3,0,4⟩] else []
    else
      if k < 66919 then
        if k = 66915 then [⟨4,0,4,0,3,0,4,3⟩] else []
      else
        if k = 66919 then [⟨3,4,0,0,4,0,4,3⟩] else []

def index1875Part33 (k : ℕ) : List Row :=
  if k < 67892 then
    if k < 67880 then
      if k < 66943 then
        if k = 66931 then [⟨3,4,0,3,0,0,4,4⟩,⟨4,3,0,0,4,0,3,4⟩] else []
      else
        if k = 66943 then [⟨4,4,0,0,0,3,3,4⟩] else []
    else
      if k < 67886 then
        if k = 67880 then [⟨0,4,0,4,3,4,3,0⟩] else []
      else
        if k = 67886 then [⟨0,3,4,0,4,3,4,0⟩] else []
  else
    if k < 67910 then
      if k < 67904 then
        if k = 67892 then [⟨0,4,3,0,3,4,4,0⟩,⟨3,0,0,4,4,4,3,0⟩] else []
      else
        if k = 67904 then [⟨3,0,3,0,4,4,4,0⟩] else []
    else
      if k < 67922 then
        if k = 67910 then [⟨0,3,4,4,0,3,0,4⟩] else []
      else
        if k = 67922 then [⟨0,4,4,3,0,0,4,3⟩,⟨4,0,0,3,4,4,0,3⟩] else []

def index1875Part34 (k : ℕ) : List Row :=
  if k < 68911 then
    if k < 67952 then
      if k < 67940 then
        if k = 67928 then [⟨3,0,3,4,0,4,0,4⟩] else []
      else
        if k = 67940 then [⟨3,0,4,4,0,0,3,4⟩,⟨4,0,3,0,3,4,0,4⟩] else []
    else
      if k < 67956 then
        if k = 67952 then [⟨4,0,4,0,3,0,3,4⟩] else []
      else
        if k = 67956 then [⟨3,4,0,0,4,0,3,4⟩] else []
  else
    if k < 68919 then
      if k < 68915 then
        if k = 68911 then [⟨0,4,0,3,4,4,3,0⟩] else []
      else
        if k = 68915 then [⟨0,4,0,4,3,3,4,0⟩] else []
    else
      if k < 68927 then
        if k = 68919 then [⟨0,3,4,0,3,4,4,0⟩] else []
      else
        if k = 68927 then [⟨3,0,0,4,4,3,4,0⟩] else []

def index1875Part35 (k : ℕ) : List Row :=
  if k < 68963 then
    if k < 68951 then
      if k < 68947 then
        if k = 68935 then [⟨0,4,3,0,4,4,0,3⟩] else []
      else
        if k = 68947 then [⟨0,4,3,3,0,4,0,4⟩,⟨0,4,4,0,3,3,0,4⟩,⟨0,4,4,0,4,0,3,3⟩] else []
    else
      if k < 68959 then
        if k = 68951 then [⟨0,4,3,4,0,0,4,3⟩] else []
      else
        if k = 68959 then [⟨0,4,4,3,0,0,3,4⟩,⟨3,0,4,0,4,3,0,4⟩] else []
  else
    if k < 68975 then
      if k < 68971 then
        if k = 68963 then [⟨4,0,0,4,3,3,0,4⟩,⟨4,0,0,4,4,0,3,3⟩] else []
      else
        if k = 68971 then [⟨3,3,0,0,4,4,0,4⟩] else []
    else
      if k < 68979 then
        if k = 68975 then [⟨4,0,3,0,4,0,4,3⟩] else []
      else
        if k = 68979 then [⟨4,0,4,0,0,4,3,3⟩] else []

def index1875Part36 (k : ℕ) : List Row :=
  if k < 69960 then
    if k < 69946 then
      if k < 68999 then
        if k = 68987 then [⟨3,3,0,4,0,0,4,4⟩,⟨4,0,3,3,0,0,4,4⟩] else []
      else
        if k = 68999 then [⟨4,3,0,0,3,0,4,4⟩] else []
    else
      if k < 69958 then
        if k = 69946 then [⟨0,4,0,3,4,3,4,0⟩] else []
      else
        if k = 69958 then [⟨0,4,0,4,4,3,0,3⟩] else []
  else
    if k < 69974 then
      if k < 69962 then
        if k = 69960 then [⟨3,0,0,4,3,4,4,0⟩] else []
      else
        if k = 69962 then [⟨0,3,4,0,4,4,0,3⟩] else []
    else
      if k < 69978 then
        if k = 69974 then [⟨0,3,4,3,0,4,0,4⟩] else []
      else
        if k = 69978 then [⟨0,3,4,4,0,0,4,3⟩] else []

def index1875Part37 (k : ℕ) : List Row :=
  if k < 70014 then
    if k < 69994 then
      if k < 69992 then
        if k = 69988 then [⟨0,4,3,4,0,0,3,4⟩] else []
      else
        if k = 69992 then [⟨3,0,4,0,3,4,0,4⟩] else []
    else
      if k < 70012 then
        if k = 69994 then [⟨4,0,0,3,4,3,0,4⟩] else []
      else
        if k = 70012 then [⟨4,0,3,0,4,0,3,4⟩] else []
  else
    if k < 70026 then
      if k < 70024 then
        if k = 70014 then [⟨4,0,4,0,0,3,4,3⟩] else []
      else
        if k = 70024 then [⟨3,4,0,0,3,0,4,4⟩] else []
    else
      if k < 70955 then
        if k = 70026 then [⟨4,3,0,0,0,4,4,3⟩] else []
      else
        if k = 70955 then [⟨0,0,4,4,4,3,3,0⟩] else []

def index1875Part38 (k : ℕ) : List Row :=
  if k < 71007 then
    if k < 70991 then
      if k < 70979 then
        if k = 70967 then [⟨0,3,0,4,4,4,3,0⟩] else []
      else
        if k = 70979 then [⟨0,3,3,0,4,4,4,0⟩,⟨0,4,0,3,3,4,4,0⟩] else []
    else
      if k < 71003 then
        if k = 70991 then [⟨0,4,0,4,3,4,0,3⟩,⟨3,0,0,3,4,4,4,0⟩] else []
      else
        if k = 71003 then [⟨0,3,3,4,0,4,0,4⟩,⟨3,0,0,4,4,4,0,3⟩] else []
  else
    if k < 71027 then
      if k < 71015 then
        if k = 71007 then [⟨0,4,3,0,4,3,0,4⟩] else []
      else
        if k = 71015 then [⟨0,3,4,4,0,0,3,4⟩,⟨0,4,4,0,3,0,4,3⟩] else []
    else
      if k < 71031 then
        if k = 71027 then [⟨3,0,4,0,4,0,4,3⟩,⟨4,0,0,3,3,4,0,4⟩] else []
      else
        if k = 71031 then [⟨4,0,0,4,3,0,4,3⟩] else []

def index1875Part39 (k : ℕ) : List Row :=
  if k < 72002 then
    if k < 71063 then
      if k < 71051 then
        if k = 71039 then [⟨3,0,4,3,0,0,4,4⟩] else []
      else
        if k = 71051 then [⟨3,4,0,0,0,4,4,3⟩,⟨4,0,4,0,0,3,3,4⟩] else []
    else
      if k < 71988 then
        if k = 71063 then [⟨4,3,0,0,0,4,3,4⟩] else []
      else
        if k = 71988 then [⟨0,0,4,4,3,4,3,0⟩] else []
  else
    if k < 72034 then
      if k < 72022 then
        if k = 72002 then [⟨0,3,0,4,4,3,4,0⟩] else []
      else
        if k = 72022 then [⟨0,4,0,3,4,4,0,3⟩] else []
    else
      if k < 72040 then
        if k = 72034 then [⟨0,3,4,0,4,3,0,4⟩] else []
      else
        if k = 72040 then [⟨0,4,3,0,3,4,0,4⟩] else []

def index1875Part40 (k : ℕ) : List Row :=
  if k < 72080 then
    if k < 72064 then
      if k < 72062 then
        if k = 72052 then [⟨0,4,4,0,3,0,3,4⟩,⟨3,0,3,0,4,4,0,4⟩] else []
      else
        if k = 72062 then [⟨4,0,0,3,4,0,4,3⟩] else []
    else
      if k < 72068 then
        if k = 72064 then [⟨3,0,4,0,4,0,3,4⟩] else []
      else
        if k = 72068 then [⟨3,0,3,4,0,0,4,4⟩,⟨4,0,0,4,3,0,3,4⟩] else []
  else
    if k < 72098 then
      if k < 72088 then
        if k = 72080 then [⟨4,0,3,0,3,0,4,4⟩] else []
      else
        if k = 72088 then [⟨3,4,0,0,0,4,3,4⟩] else []
    else
      if k < 73019 then
        if k = 72098 then [⟨4,3,0,0,0,3,4,4⟩] else []
      else
        if k = 73019 then [⟨0,0,4,3,4,4,3,0⟩] else []

def index1875Part41 (k : ℕ) : List Row :=
  if k < 73075 then
    if k < 73063 then
      if k < 73035 then
        if k = 73023 then [⟨0,0,4,4,3,3,4,0⟩] else []
      else
        if k = 73035 then [⟨0,3,0,4,3,4,4,0⟩] else []
    else
      if k < 73067 then
        if k = 73063 then [⟨0,4,0,4,3,3,0,4⟩,⟨0,4,0,4,4,0,3,3⟩] else []
      else
        if k = 73067 then [⟨0,3,4,0,3,4,0,4⟩] else []
  else
    if k < 73087 then
      if k < 73079 then
        if k = 73075 then [⟨0,4,3,0,4,0,4,3⟩,⟨3,0,0,4,4,3,0,4⟩] else []
      else
        if k = 73079 then [⟨0,4,4,0,0,4,3,3⟩] else []
    else
      if k < 73095 then
        if k = 73087 then [⟨0,4,3,3,0,0,4,4⟩] else []
      else
        if k = 73095 then [⟨4,0,0,4,0,4,3,3⟩] else []

def index1875Part42 (k : ℕ) : List Row :=
  if k < 74048 then
    if k < 73111 then
      if k < 73107 then
        if k = 73099 then [⟨4,0,0,3,4,0,3,4⟩] else []
      else
        if k = 73107 then [⟨4,0,3,0,0,4,4,3⟩] else []
    else
      if k < 73123 then
        if k = 73111 then [⟨3,3,0,0,4,0,4,4⟩] else []
      else
        if k = 73123 then [⟨3,4,0,0,0,3,4,4⟩] else []
  else
    if k < 74066 then
      if k < 74054 then
        if k = 74048 then [⟨0,0,3,4,4,4,3,0⟩] else []
      else
        if k = 74054 then [⟨0,0,4,3,4,3,4,0⟩] else []
    else
      if k < 74078 then
        if k = 74066 then [⟨0,0,4,4,4,3,0,3⟩,⟨0,3,0,3,4,4,4,0⟩] else []
      else
        if k = 74078 then [⟨0,3,0,4,4,4,0,3⟩] else []

def index1875Part43 (k : ℕ) : List Row :=
  if k < 74114 then
    if k < 74108 then
      if k < 74102 then
        if k = 74094 then [⟨0,4,0,3,4,3,0,4⟩] else []
      else
        if k = 74102 then [⟨0,3,4,0,4,0,4,3⟩] else []
    else
      if k < 74112 then
        if k = 74108 then [⟨3,0,0,4,3,4,0,4⟩] else []
      else
        if k = 74112 then [⟨0,4,3,0,4,0,3,4⟩] else []
  else
    if k < 74132 then
      if k < 74130 then
        if k = 74114 then [⟨0,3,4,3,0,0,4,4⟩,⟨0,4,4,0,0,3,4,3⟩] else []
      else
        if k = 74130 then [⟨4,0,0,4,0,3,4,3⟩] else []
    else
      if k < 74144 then
        if k = 74132 then [⟨3,0,4,0,3,0,4,4⟩] else []
      else
        if k = 74144 then [⟨4,0,3,0,0,4,3,4⟩] else []

def index1875Part44 (k : ℕ) : List Row :=
  if k < 75131 then
    if k < 75099 then
      if k < 75087 then
        if k = 75083 then [⟨0,0,3,4,4,3,4,0⟩] else []
      else
        if k = 75087 then [⟨0,0,4,3,3,4,4,0⟩] else []
    else
      if k < 75127 then
        if k = 75099 then [⟨0,0,4,4,3,4,0,3⟩] else []
      else
        if k = 75127 then [⟨0,3,3,0,4,4,0,4⟩,⟨0,4,0,3,3,4,0,4⟩] else []
  else
    if k < 75143 then
      if k < 75139 then
        if k = 75131 then [⟨0,4,0,4,3,0,4,3⟩] else []
      else
        if k = 75139 then [⟨0,3,4,0,4,0,3,4⟩,⟨3,0,0,3,4,4,0,4⟩] else []
    else
      if k < 75151 then
        if k = 75143 then [⟨0,3,3,4,0,0,4,4⟩,⟨3,0,0,4,4,0,4,3⟩] else []
      else
        if k = 75151 then [⟨0,4,4,0,0,3,3,4⟩] else []

def index1875Part45 (k : ℕ) : List Row :=
  if k < 76130 then
    if k < 75179 then
      if k < 75167 then
        if k = 75159 then [⟨3,0,4,0,0,4,4,3⟩] else []
      else
        if k = 75167 then [⟨4,0,0,3,3,0,4,4⟩,⟨4,0,0,4,0,3,3,4⟩] else []
    else
      if k < 76116 then
        if k = 75179 then [⟨4,0,3,0,0,3,4,4⟩] else []
      else
        if k = 76116 then [⟨0,0,3,4,3,4,4,0⟩] else []
  else
    if k < 76162 then
      if k < 76150 then
        if k = 76130 then [⟨0,0,4,3,4,4,0,3⟩] else []
      else
        if k = 76150 then [⟨0,3,0,4,4,3,0,4⟩] else []
    else
      if k < 76168 then
        if k = 76162 then [⟨0,4,0,3,4,0,4,3⟩] else []
      else
        if k = 76168 then [⟨0,4,0,4,3,0,3,4⟩] else []

def index1875Part46 (k : ℕ) : List Row :=
  if k < 77147 then
    if k < 76194 then
      if k < 76192 then
        if k = 76180 then [⟨0,4,3,0,3,0,4,4⟩,⟨3,0,0,4,4,0,3,4⟩] else []
      else
        if k = 76192 then [⟨3,0,3,0,4,0,4,4⟩] else []
    else
      if k < 76196 then
        if k = 76194 then [⟨4,0,0,3,0,4,4,3⟩] else []
      else
        if k = 76196 then [⟨3,0,4,0,0,4,3,4⟩] else []
  else
    if k < 77171 then
      if k < 77159 then
        if k = 77147 then [⟨0,0,3,3,4,4,4,0⟩] else []
      else
        if k = 77159 then [⟨0,0,3,4,4,4,0,3⟩] else []
    else
      if k < 77183 then
        if k = 77171 then [⟨0,0,4,4,3,3,0,4⟩,⟨0,0,4,4,4,0,3,3⟩] else []
      else
        if k = 77183 then [⟨0,3,0,4,3,4,0,4⟩] else []

def index1875Part47 (k : ℕ) : List Row :=
  if k < 77231 then
    if k < 77207 then
      if k < 77199 then
        if k = 77195 then [⟨0,4,0,4,0,4,3,3⟩] else []
      else
        if k = 77199 then [⟨0,4,0,3,4,0,3,4⟩] else []
    else
      if k < 77219 then
        if k = 77207 then [⟨0,3,4,0,3,0,4,4⟩,⟨0,4,3,0,0,4,4,3⟩] else []
      else
        if k = 77219 then [⟨4,0,0,0,4,4,3,3⟩] else []
  else
    if k < 78202 then
      if k < 77243 then
        if k = 77231 then [⟨3,0,4,0,0,3,4,4⟩,⟨4,0,0,3,0,4,3,4⟩] else []
      else
        if k = 77243 then [⟨3,3,0,0,0,4,4,4⟩] else []
    else
      if k < 78214 then
        if k = 78202 then [⟨0,0,4,3,4,3,0,4⟩] else []
      else
        if k = 78214 then [⟨0,3,0,3,4,4,0,4⟩] else []

def index1875Part48 (k : ℕ) : List Row :=
  if k < 78248 then
    if k < 78234 then
      if k < 78230 then
        if k = 78218 then [⟨0,3,0,4,4,0,4,3⟩] else []
      else
        if k = 78230 then [⟨0,4,0,4,0,3,4,3⟩] else []
    else
      if k < 78244 then
        if k = 78234 then [⟨0,3,4,0,0,4,4,3⟩] else []
      else
        if k = 78244 then [⟨0,4,3,0,0,4,3,4⟩] else []
  else
    if k < 78266 then
      if k < 78254 then
        if k = 78248 then [⟨3,0,0,4,3,0,4,4⟩] else []
      else
        if k = 78254 then [⟨4,0,0,0,4,3,4,3⟩] else []
    else
      if k < 79231 then
        if k = 78266 then [⟨4,0,0,3,0,3,4,4⟩] else []
      else
        if k = 79231 then [⟨0,0,3,4,4,3,0,4⟩] else []

def index1875Part49 (k : ℕ) : List Row :=
  if k < 79271 then
    if k < 79255 then
      if k < 79239 then
        if k = 79235 then [⟨0,0,4,3,3,4,0,4⟩] else []
      else
        if k = 79239 then [⟨0,0,4,4,3,0,4,3⟩] else []
    else
      if k < 79267 then
        if k = 79255 then [⟨0,3,0,4,4,0,3,4⟩] else []
      else
        if k = 79267 then [⟨0,3,3,0,4,0,4,4⟩,⟨0,4,0,3,3,0,4,4⟩,⟨0,4,0,4,0,3,3,4⟩] else []
  else
    if k < 79279 then
      if k < 79275 then
        if k = 79271 then [⟨0,3,4,0,0,4,3,4⟩] else []
      else
        if k = 79275 then [⟨3,0,0,4,0,4,4,3⟩] else []
    else
      if k < 79287 then
        if k = 79279 then [⟨0,4,3,0,0,3,4,4⟩,⟨3,0,0,3,4,0,4,4⟩] else []
      else
        if k = 79287 then [⟨4,0,0,0,3,4,4,3⟩] else []

def index1875Part50 (k : ℕ) : List Row :=
  if k < 80294 then
    if k < 80270 then
      if k < 80264 then
        if k = 79291 then [⟨4,0,0,0,4,3,3,4⟩] else []
      else
        if k = 80264 then [⟨0,0,3,4,3,4,0,4⟩] else []
    else
      if k < 80276 then
        if k = 80270 then [⟨0,0,4,3,4,0,4,3⟩] else []
      else
        if k = 80276 then [⟨0,0,4,4,3,0,3,4⟩] else []
  else
    if k < 80312 then
      if k < 80306 then
        if k = 80294 then [⟨0,4,0,3,0,4,4,3⟩] else []
      else
        if k = 80306 then [⟨0,3,4,0,0,3,4,4⟩] else []
    else
      if k < 80324 then
        if k = 80312 then [⟨3,0,0,4,0,4,3,4⟩] else []
      else
        if k = 80324 then [⟨3,0,3,0,0,4,4,4⟩,⟨4,0,0,0,3,4,3,4⟩] else []

def index1875Part51 (k : ℕ) : List Row :=
  if k < 81319 then
    if k < 81303 then
      if k < 81299 then
        if k = 81295 then [⟨0,0,3,3,4,4,0,4⟩] else []
      else
        if k = 81299 then [⟨0,0,3,4,4,0,4,3⟩] else []
    else
      if k < 81307 then
        if k = 81303 then [⟨0,0,4,4,0,4,3,3⟩] else []
      else
        if k = 81307 then [⟨0,0,4,3,4,0,3,4⟩] else []
  else
    if k < 81331 then
      if k < 81323 then
        if k = 81319 then [⟨0,4,0,0,4,4,3,3⟩] else []
      else
        if k = 81323 then [⟨0,3,0,4,3,0,4,4⟩] else []
    else
      if k < 81347 then
        if k = 81331 then [⟨0,4,0,3,0,4,3,4⟩] else []
      else
        if k = 81347 then [⟨3,0,0,4,0,3,4,4⟩] else []

def index1875Part52 (k : ℕ) : List Row :=
  if k < 82354 then
    if k < 82338 then
      if k < 82336 then
        if k = 81359 then [⟨4,0,0,0,3,3,4,4⟩] else []
      else
        if k = 82336 then [⟨0,0,3,4,4,0,3,4⟩] else []
    else
      if k < 82350 then
        if k = 82338 then [⟨0,0,4,4,0,3,4,3⟩] else []
      else
        if k = 82350 then [⟨0,3,0,4,0,4,4,3⟩] else []
  else
    if k < 83375 then
      if k < 82366 then
        if k = 82354 then [⟨0,3,0,3,4,0,4,4⟩,⟨0,4,0,0,4,3,4,3⟩] else []
      else
        if k = 82366 then [⟨0,4,0,3,0,3,4,4⟩] else []
    else
      if k < 83387 then
        if k = 83375 then [⟨0,0,4,3,3,0,4,4⟩,⟨0,0,4,4,0,3,3,4⟩] else []
      else
        if k = 83387 then [⟨0,3,0,4,0,4,3,4⟩,⟨0,4,0,0,3,4,4,3⟩] else []

def index1875Part53 (k : ℕ) : List Row :=
  if k < 84404 then
    if k < 83411 then
      if k < 83399 then
        if k = 83391 then [⟨0,4,0,0,4,3,3,4⟩] else []
      else
        if k = 83399 then [⟨0,3,3,0,0,4,4,4⟩,⟨3,0,0,0,4,4,4,3⟩] else []
    else
      if k < 84402 then
        if k = 83411 then [⟨3,0,0,3,0,4,4,4⟩] else []
      else
        if k = 84402 then [⟨0,0,4,3,0,4,4,3⟩] else []
  else
    if k < 84424 then
      if k < 84422 then
        if k = 84404 then [⟨0,0,3,4,3,0,4,4⟩] else []
      else
        if k = 84422 then [⟨0,3,0,4,0,3,4,4⟩] else []
    else
      if k < 84436 then
        if k = 84424 then [⟨0,4,0,0,3,4,3,4⟩] else []
      else
        if k = 84436 then [⟨3,0,0,0,4,4,3,4⟩] else []

def index1875Part54 (k : ℕ) : List Row :=
  if k < 85459 then
    if k < 85435 then
      if k < 85431 then
        if k = 85427 then [⟨0,0,4,0,4,4,3,3⟩] else []
      else
        if k = 85431 then [⟨0,0,3,4,0,4,4,3⟩] else []
    else
      if k < 85439 then
        if k = 85435 then [⟨0,0,3,3,4,0,4,4⟩] else []
      else
        if k = 85439 then [⟨0,0,4,3,0,4,3,4⟩] else []
  else
    if k < 86462 then
      if k < 85471 then
        if k = 85459 then [⟨0,4,0,0,3,3,4,4⟩] else []
      else
        if k = 85471 then [⟨3,0,0,0,4,3,4,4⟩] else []
    else
      if k < 86468 then
        if k = 86462 then [⟨0,0,4,0,4,3,4,3⟩] else []
      else
        if k = 86468 then [⟨0,0,3,4,0,4,3,4⟩] else []

def index1875Part55 (k : ℕ) : List Row :=
  if k < 87499 then
    if k < 86504 then
      if k < 86486 then
        if k = 86474 then [⟨0,0,4,3,0,3,4,4⟩,⟨0,3,0,0,4,4,4,3⟩] else []
      else
        if k = 86486 then [⟨0,3,0,3,0,4,4,4⟩] else []
    else
      if k < 87495 then
        if k = 86504 then [⟨3,0,0,0,3,4,4,4⟩] else []
      else
        if k = 87495 then [⟨0,0,4,0,3,4,4,3⟩] else []
  else
    if k < 87511 then
      if k < 87503 then
        if k = 87499 then [⟨0,0,4,0,4,3,3,4⟩] else []
      else
        if k = 87503 then [⟨0,0,3,4,0,3,4,4⟩] else []
    else
      if k < 88532 then
        if k = 87511 then [⟨0,3,0,0,4,4,3,4⟩] else []
      else
        if k = 88532 then [⟨0,0,4,0,3,4,3,4⟩] else []

def index1875Part56 (k : ℕ) : List Row :=
  if k < 89579 then
    if k < 89555 then
      if k < 89543 then
        if k = 88546 then [⟨0,3,0,0,4,3,4,4⟩] else []
      else
        if k = 89543 then [⟨0,0,0,4,4,4,3,3⟩] else []
    else
      if k < 89567 then
        if k = 89555 then [⟨0,0,3,0,4,4,4,3⟩] else []
      else
        if k = 89567 then [⟨0,0,3,3,0,4,4,4⟩,⟨0,0,4,0,3,3,4,4⟩] else []
  else
    if k < 90592 then
      if k < 90578 then
        if k = 89579 then [⟨0,3,0,0,3,4,4,4⟩] else []
      else
        if k = 90578 then [⟨0,0,0,4,4,3,4,3⟩] else []
    else
      if k < 91611 then
        if k = 90592 then [⟨0,0,3,0,4,4,3,4⟩] else []
      else
        if k = 91611 then [⟨0,0,0,4,3,4,4,3⟩] else []

def index1875Part57 (k : ℕ) : List Row :=
  if k < 92660 then
    if k < 92642 then
      if k < 91627 then
        if k = 91615 then [⟨0,0,0,4,4,3,3,4⟩] else []
      else
        if k = 91627 then [⟨0,0,3,0,4,3,4,4⟩] else []
    else
      if k < 92648 then
        if k = 92642 then [⟨0,0,0,3,4,4,4,3⟩] else []
      else
        if k = 92648 then [⟨0,0,0,4,3,4,3,4⟩] else []
  else
    if k < 93683 then
      if k < 93679 then
        if k = 92660 then [⟨0,0,3,0,3,4,4,4⟩] else []
      else
        if k = 93679 then [⟨0,0,0,3,4,4,3,4⟩] else []
    else
      if k < 94714 then
        if k = 93683 then [⟨0,0,0,4,3,3,4,4⟩] else []
      else
        if k = 94714 then [⟨0,0,0,3,4,3,4,4⟩] else []

def index1875Part58 (k : ℕ) : List Row :=
  if k = 95747 then [⟨0,0,0,3,3,4,4,4⟩] else []

def index1875 (k : ℕ) : List Row :=
  if k < 64835 then
    if k < 54559 then
      if k < 48367 then
        if k < 43172 then
          if k < 38003 then
            index1875Part0 k
          else
            if k < 41106 then
              index1875Part1 k
            else
              index1875Part2 k
        else
          if k < 46275 then
            if k < 44231 then
              index1875Part3 k
            else
              index1875Part4 k
          else
            if k < 48303 then
              index1875Part5 k
            else
              index1875Part6 k
      else
        if k < 51442 then
          if k < 50363 then
            index1875Part7 k
          else
            if k < 50419 then
              index1875Part8 k
            else
              index1875Part9 k
        else
          if k < 53480 then
            if k < 52455 then
              index1875Part10 k
            else
              index1875Part11 k
          else
            if k < 54479 then
              index1875Part12 k
            else
              index1875Part13 k
    else
      if k < 59678 then
        if k < 56615 then
          if k < 55554 then
            index1875Part14 k
          else
            if k < 56567 then
              index1875Part15 k
            else
              index1875Part16 k
        else
          if k < 58607 then
            if k < 57628 then
              index1875Part17 k
            else
              index1875Part18 k
          else
            if k < 58679 then
              index1875Part19 k
            else
              index1875Part20 k
      else
        if k < 62727 then
          if k < 60723 then
            if k < 60667 then
              index1875Part21 k
            else
              index1875Part22 k
          else
            if k < 61718 then
              index1875Part23 k
            else
              index1875Part24 k
        else
          if k < 63762 then
            if k < 62767 then
              index1875Part25 k
            else
              index1875Part26 k
          else
            if k < 63822 then
              index1875Part27 k
            else
              index1875Part28 k
  else
    if k < 75083 then
      if k < 68987 then
        if k < 66883 then
          if k < 65842 then
            index1875Part29 k
          else
            if k < 65906 then
              index1875Part30 k
            else
              index1875Part31 k
        else
          if k < 67928 then
            if k < 66931 then
              index1875Part32 k
            else
              index1875Part33 k
          else
            if k < 68935 then
              index1875Part34 k
            else
              index1875Part35 k
      else
        if k < 72052 then
          if k < 70967 then
            if k < 69988 then
              index1875Part36 k
            else
              index1875Part37 k
          else
            if k < 71039 then
              index1875Part38 k
            else
              index1875Part39 k
        else
          if k < 73099 then
            if k < 73023 then
              index1875Part40 k
            else
              index1875Part41 k
          else
            if k < 74094 then
              index1875Part42 k
            else
              index1875Part43 k
    else
      if k < 81295 then
        if k < 77195 then
          if k < 75159 then
            index1875Part44 k
          else
            if k < 76180 then
              index1875Part45 k
            else
              index1875Part46 k
        else
          if k < 79235 then
            if k < 78218 then
              index1875Part47 k
            else
              index1875Part48 k
          else
            if k < 79291 then
              index1875Part49 k
            else
              index1875Part50 k
      else
        if k < 86474 then
          if k < 83391 then
            if k < 81359 then
              index1875Part51 k
            else
              index1875Part52 k
          else
            if k < 85427 then
              index1875Part53 k
            else
              index1875Part54 k
        else
          if k < 91615 then
            if k < 88546 then
              index1875Part55 k
            else
              index1875Part56 k
          else
            if k < 95747 then
              index1875Part57 k
            else
              index1875Part58 k

private theorem coverage :
    (rowList 18 7 5 0).all (fun r => (index1875 (200000 * weight 18 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1875 {r : Row} (h : OnRow 18 7 5 0 r) :
    r ∈ index1875 (200000 * weight 18 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
