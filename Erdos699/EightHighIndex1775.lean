module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 17, row 7 with 5 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1775Part0 (k : ℕ) : List Row :=
  if k < 34916 then
    if k < 33887 then
      if k < 32862 then
        if k = 31835 then [⟨4,4,3,3,3,0,0,0⟩] else []
      else
        if k = 32862 then [⟨4,3,4,3,3,0,0,0⟩] else []
    else
      if k < 33891 then
        if k = 33887 then [⟨3,4,4,3,3,0,0,0⟩] else []
      else
        if k = 33891 then [⟨4,3,3,4,3,0,0,0⟩] else []
  else
    if k < 34934 then
      if k < 34922 then
        if k = 34916 then [⟨3,4,3,4,3,0,0,0⟩] else []
      else
        if k = 34922 then [⟨4,3,3,3,4,0,0,0⟩] else []
    else
      if k < 35943 then
        if k = 34934 then [⟨4,4,3,3,0,3,0,0⟩] else []
      else
        if k = 35943 then [⟨3,3,4,4,3,0,0,0⟩] else []

def index1775Part1 (k : ℕ) : List Row :=
  if k < 36990 then
    if k < 36974 then
      if k < 35961 then
        if k = 35947 then [⟨3,4,3,3,4,0,0,0⟩] else []
      else
        if k = 35961 then [⟨4,3,4,3,0,3,0,0⟩] else []
    else
      if k < 36986 then
        if k = 36974 then [⟨3,3,4,3,4,0,0,0⟩] else []
      else
        if k = 36986 then [⟨3,4,4,3,0,3,0,0⟩] else []
  else
    if k < 38015 then
      if k < 38003 then
        if k = 36990 then [⟨4,3,3,4,0,3,0,0⟩] else []
      else
        if k = 38003 then [⟨3,3,3,4,4,0,0,0⟩] else []
    else
      if k < 38027 then
        if k = 38015 then [⟨3,4,3,4,0,3,0,0⟩] else []
      else
        if k = 38027 then [⟨4,4,3,0,3,3,0,0⟩] else []

def index1775Part2 (k : ℕ) : List Row :=
  if k < 40079 then
    if k < 39054 then
      if k < 39042 then
        if k = 38039 then [⟨4,4,3,3,0,0,3,0⟩] else []
      else
        if k = 39042 then [⟨3,3,4,4,0,3,0,0⟩] else []
    else
      if k < 39066 then
        if k = 39054 then [⟨4,3,3,3,0,4,0,0⟩,⟨4,3,4,0,3,3,0,0⟩] else []
      else
        if k = 39066 then [⟨4,3,4,3,0,0,3,0⟩] else []
  else
    if k < 40095 then
      if k < 40091 then
        if k = 40079 then [⟨3,4,3,3,0,4,0,0⟩,⟨3,4,4,0,3,3,0,0⟩] else []
      else
        if k = 40091 then [⟨3,4,4,3,0,0,3,0⟩] else []
    else
      if k < 41106 then
        if k = 40095 then [⟨4,3,3,4,0,0,3,0⟩] else []
      else
        if k = 41106 then [⟨3,3,4,3,0,4,0,0⟩] else []

def index1775Part3 (k : ℕ) : List Row :=
  if k < 42135 then
    if k < 41132 then
      if k < 41120 then
        if k = 41114 then [⟨4,3,3,0,4,3,0,0⟩,⟨4,4,0,3,3,3,0,0⟩] else []
      else
        if k = 41120 then [⟨3,4,3,4,0,0,3,0⟩] else []
    else
      if k < 41150 then
        if k = 41132 then [⟨4,4,3,0,3,0,3,0⟩] else []
      else
        if k = 41150 then [⟨4,4,3,3,0,0,0,3⟩] else []
  else
    if k < 42147 then
      if k < 42139 then
        if k = 42135 then [⟨3,3,3,4,0,4,0,0⟩] else []
      else
        if k = 42139 then [⟨3,4,3,0,4,3,0,0⟩] else []
    else
      if k < 42159 then
        if k = 42147 then [⟨3,3,4,4,0,0,3,0⟩,⟨4,3,3,0,3,4,0,0⟩] else []
      else
        if k = 42159 then [⟨4,3,4,0,3,0,3,0⟩] else []

def index1775Part4 (k : ℕ) : List Row :=
  if k < 43184 then
    if k < 43170 then
      if k < 43166 then
        if k = 42177 then [⟨4,3,4,3,0,0,0,3⟩] else []
      else
        if k = 43166 then [⟨3,3,4,0,4,3,0,0⟩] else []
    else
      if k < 43172 then
        if k = 43170 then [⟨4,3,0,4,3,3,0,0⟩] else []
      else
        if k = 43172 then [⟨3,4,3,0,3,4,0,0⟩] else []
  else
    if k < 43202 then
      if k < 43194 then
        if k = 43184 then [⟨3,4,4,0,3,0,3,0⟩] else []
      else
        if k = 43194 then [⟨4,3,3,3,0,0,4,0⟩] else []
    else
      if k < 43206 then
        if k = 43202 then [⟨3,4,4,3,0,0,0,3⟩] else []
      else
        if k = 43206 then [⟨4,3,3,4,0,0,0,3⟩] else []

def index1775Part5 (k : ℕ) : List Row :=
  if k < 44231 then
    if k < 44201 then
      if k < 44199 then
        if k = 44195 then [⟨3,4,0,4,3,3,0,0⟩] else []
      else
        if k = 44199 then [⟨3,3,4,0,3,4,0,0⟩] else []
    else
      if k < 44219 then
        if k = 44201 then [⟨4,3,0,3,4,3,0,0⟩] else []
      else
        if k = 44219 then [⟨3,4,3,3,0,0,4,0⟩,⟨4,3,3,0,4,0,3,0⟩,⟨4,4,0,3,3,0,3,0⟩] else []
  else
    if k < 45222 then
      if k < 44243 then
        if k = 44231 then [⟨3,4,3,4,0,0,0,3⟩,⟨4,4,3,0,0,3,3,0⟩] else []
      else
        if k = 44243 then [⟨4,4,3,0,3,0,0,3⟩] else []
    else
      if k < 45226 then
        if k = 45222 then [⟨4,0,4,3,3,3,0,0⟩] else []
      else
        if k = 45226 then [⟨3,4,0,3,4,3,0,0⟩] else []

def index1775Part6 (k : ℕ) : List Row :=
  if k < 45270 then
    if k < 45246 then
      if k < 45244 then
        if k = 45234 then [⟨4,3,0,3,3,4,0,0⟩] else []
      else
        if k = 45244 then [⟨3,4,3,0,4,0,3,0⟩] else []
    else
      if k < 45258 then
        if k = 45246 then [⟨3,3,4,3,0,0,4,0⟩] else []
      else
        if k = 45258 then [⟨3,3,4,4,0,0,0,3⟩,⟨4,3,4,0,0,3,3,0⟩] else []
  else
    if k < 46259 then
      if k < 46251 then
        if k = 45270 then [⟨4,3,4,0,3,0,0,3⟩] else []
      else
        if k = 46251 then [⟨4,0,3,4,3,3,0,0⟩] else []
    else
      if k < 46271 then
        if k = 46259 then [⟨3,3,3,0,4,4,0,0⟩,⟨3,4,0,3,3,4,0,0⟩] else []
      else
        if k = 46271 then [⟨3,3,4,0,4,0,3,0⟩] else []

def index1775Part7 (k : ℕ) : List Row :=
  if k < 47282 then
    if k < 46287 then
      if k < 46283 then
        if k = 46275 then [⟨3,3,3,4,0,0,4,0⟩,⟨4,3,0,4,3,0,3,0⟩] else []
      else
        if k = 46283 then [⟨3,4,4,0,0,3,3,0⟩] else []
    else
      if k < 46295 then
        if k = 46287 then [⟨4,3,3,0,3,0,4,0⟩] else []
      else
        if k = 46295 then [⟨3,4,4,0,3,0,0,3⟩] else []
  else
    if k < 47306 then
      if k < 47300 then
        if k = 47282 then [⟨3,3,0,4,4,3,0,0⟩,⟨4,0,3,3,4,3,0,0⟩] else []
      else
        if k = 47300 then [⟨3,4,0,4,3,0,3,0⟩] else []
    else
      if k < 47312 then
        if k = 47306 then [⟨4,3,0,3,4,0,3,0⟩] else []
      else
        if k = 47312 then [⟨3,4,3,0,3,0,4,0⟩] else []

def index1775Part8 (k : ℕ) : List Row :=
  if k < 48315 then
    if k < 47342 then
      if k < 47330 then
        if k = 47318 then [⟨4,4,0,3,0,3,3,0⟩] else []
      else
        if k = 47330 then [⟨4,3,3,0,4,0,0,3⟩,⟨4,4,0,3,3,0,0,3⟩] else []
    else
      if k < 48303 then
        if k = 47342 then [⟨4,3,3,3,0,0,0,4⟩,⟨4,4,3,0,0,3,0,3⟩] else []
      else
        if k = 48303 then [⟨3,0,4,4,3,3,0,0⟩] else []
  else
    if k < 48331 then
      if k < 48327 then
        if k = 48315 then [⟨3,3,0,4,3,4,0,0⟩,⟨4,0,3,3,3,4,0,0⟩] else []
      else
        if k = 48327 then [⟨4,0,4,3,3,0,3,0⟩] else []
    else
      if k < 48339 then
        if k = 48331 then [⟨3,4,0,3,4,0,3,0⟩] else []
      else
        if k = 48339 then [⟨3,3,4,0,3,0,4,0⟩] else []

def index1775Part9 (k : ℕ) : List Row :=
  if k < 49322 then
    if k < 48367 then
      if k < 48355 then
        if k = 48351 then [⟨4,3,3,0,0,4,3,0⟩] else []
      else
        if k = 48355 then [⟨3,4,3,0,4,0,0,3⟩] else []
    else
      if k < 48369 then
        if k = 48367 then [⟨3,4,3,3,0,0,0,4⟩] else []
      else
        if k = 48369 then [⟨4,3,4,0,0,3,0,3⟩] else []
  else
    if k < 49346 then
      if k < 49334 then
        if k = 49322 then [⟨0,4,4,3,3,3,0,0⟩] else []
      else
        if k = 49334 then [⟨3,0,4,3,4,3,0,0⟩] else []
    else
      if k < 49356 then
        if k = 49346 then [⟨3,3,0,3,4,4,0,0⟩] else []
      else
        if k = 49356 then [⟨4,0,3,4,3,0,3,0⟩] else []

def index1775Part10 (k : ℕ) : List Row :=
  if k < 49394 then
    if k < 49382 then
      if k < 49376 then
        if k = 49374 then [⟨4,3,0,3,3,0,4,0⟩,⟨4,3,0,4,0,3,3,0⟩] else []
      else
        if k = 49376 then [⟨3,4,3,0,0,4,3,0⟩] else []
    else
      if k < 49386 then
        if k = 49382 then [⟨3,3,4,0,4,0,0,3⟩] else []
      else
        if k = 49386 then [⟨4,3,0,4,3,0,0,3⟩,⟨4,3,3,0,0,3,4,0⟩] else []
  else
    if k < 50363 then
      if k < 50351 then
        if k = 49394 then [⟨3,3,4,3,0,0,0,4⟩,⟨3,4,4,0,0,3,0,3⟩] else []
      else
        if k = 50351 then [⟨0,4,3,4,3,3,0,0⟩] else []
    else
      if k < 50367 then
        if k = 50363 then [⟨3,0,3,4,4,3,0,0⟩] else []
      else
        if k = 50367 then [⟨3,0,4,3,3,4,0,0⟩] else []

def index1775Part11 (k : ℕ) : List Row :=
  if k < 50417 then
    if k < 50403 then
      if k < 50399 then
        if k = 50387 then [⟨3,3,0,4,4,0,3,0⟩,⟨4,0,3,3,4,0,3,0⟩] else []
      else
        if k = 50399 then [⟨3,3,3,0,4,0,4,0⟩,⟨3,4,0,3,3,0,4,0⟩,⟨3,4,0,4,0,3,3,0⟩] else []
    else
      if k < 50411 then
        if k = 50403 then [⟨3,3,4,0,0,4,3,0⟩] else []
      else
        if k = 50411 then [⟨3,4,0,4,3,0,0,3⟩,⟨3,4,3,0,0,3,4,0⟩,⟨4,4,0,0,3,3,3,0⟩] else []
  else
    if k < 50429 then
      if k < 50423 then
        if k = 50417 then [⟨4,3,0,3,4,0,0,3⟩] else []
      else
        if k = 50423 then [⟨3,3,3,4,0,0,0,4⟩] else []
    else
      if k < 50435 then
        if k = 50429 then [⟨4,4,0,3,0,3,0,3⟩] else []
      else
        if k = 50435 then [⟨4,3,3,0,3,0,0,4⟩] else []

def index1775Part12 (k : ℕ) : List Row :=
  if k < 51408 then
    if k < 51382 then
      if k < 51378 then
        if k = 50447 then [⟨4,4,3,0,0,0,3,3⟩] else []
      else
        if k = 51378 then [⟨0,3,4,4,3,3,0,0⟩] else []
    else
      if k < 51396 then
        if k = 51382 then [⟨0,4,3,3,4,3,0,0⟩] else []
      else
        if k = 51396 then [⟨3,0,3,4,3,4,0,0⟩] else []
  else
    if k < 51438 then
      if k < 51426 then
        if k = 51408 then [⟨3,0,4,4,3,0,3,0⟩] else []
      else
        if k = 51426 then [⟨4,0,4,3,0,3,3,0⟩] else []
    else
      if k < 51442 then
        if k = 51438 then [⟨3,3,4,0,0,3,4,0⟩,⟨4,0,4,3,3,0,0,3⟩,⟨4,3,0,3,0,4,3,0⟩] else []
      else
        if k = 51442 then [⟨3,4,0,3,4,0,0,3⟩] else []

def index1775Part13 (k : ℕ) : List Row :=
  if k < 52415 then
    if k < 51474 then
      if k < 51462 then
        if k = 51460 then [⟨3,4,3,0,3,0,0,4⟩] else []
      else
        if k = 51462 then [⟨4,3,3,0,0,4,0,3⟩] else []
    else
      if k < 52409 then
        if k = 51474 then [⟨4,3,4,0,0,0,3,3⟩] else []
      else
        if k = 52409 then [⟨0,3,4,3,4,3,0,0⟩] else []
  else
    if k < 52439 then
      if k < 52427 then
        if k = 52415 then [⟨0,4,3,3,3,4,0,0⟩] else []
      else
        if k = 52427 then [⟨0,4,4,3,3,0,3,0⟩,⟨3,0,3,3,4,4,0,0⟩] else []
    else
      if k < 52455 then
        if k = 52439 then [⟨3,0,4,3,4,0,3,0⟩] else []
      else
        if k = 52455 then [⟨3,3,0,4,3,0,4,0⟩,⟨4,0,3,3,3,0,4,0⟩,⟨4,0,3,4,0,3,3,0⟩] else []

def index1775Part14 (k : ℕ) : List Row :=
  if k < 52487 then
    if k < 52473 then
      if k < 52467 then
        if k = 52463 then [⟨3,4,0,3,0,4,3,0⟩] else []
      else
        if k = 52467 then [⟨4,0,3,4,3,0,0,3⟩] else []
    else
      if k < 52485 then
        if k = 52473 then [⟨4,3,0,3,0,3,4,0⟩] else []
      else
        if k = 52485 then [⟨4,3,0,4,0,3,0,3⟩] else []
  else
    if k < 53438 then
      if k < 52499 then
        if k = 52487 then [⟨3,3,4,0,3,0,0,4⟩,⟨3,4,3,0,0,4,0,3⟩] else []
      else
        if k = 52499 then [⟨3,4,4,0,0,0,3,3⟩] else []
    else
      if k < 53442 then
        if k = 53438 then [⟨0,3,3,4,4,3,0,0⟩] else []
      else
        if k = 53442 then [⟨0,3,4,3,3,4,0,0⟩] else []

def index1775Part15 (k : ℕ) : List Row :=
  if k < 53510 then
    if k < 53486 then
      if k < 53468 then
        if k = 53456 then [⟨0,4,3,4,3,0,3,0⟩] else []
      else
        if k = 53468 then [⟨3,0,3,4,4,0,3,0⟩] else []
    else
      if k < 53498 then
        if k = 53486 then [⟨3,3,0,3,4,0,4,0⟩] else []
      else
        if k = 53498 then [⟨3,3,0,4,4,0,0,3⟩,⟨3,4,0,3,0,3,4,0⟩,⟨4,0,3,3,4,0,0,3⟩,⟨4,3,0,0,4,3,3,0⟩] else []
  else
    if k < 53522 then
      if k < 53514 then
        if k = 53510 then [⟨3,4,0,4,0,3,0,3⟩] else []
      else
        if k = 53514 then [⟨3,3,4,0,0,4,0,3⟩] else []
    else
      if k < 53534 then
        if k = 53522 then [⟨4,3,0,3,3,0,0,4⟩,⟨4,4,0,0,3,3,0,3⟩] else []
      else
        if k = 53534 then [⟨4,3,3,0,0,3,0,4⟩,⟨4,4,0,3,0,0,3,3⟩] else []

def index1775Part16 (k : ℕ) : List Row :=
  if k < 54519 then
    if k < 54487 then
      if k < 54483 then
        if k = 54471 then [⟨0,3,3,4,3,4,0,0⟩] else []
      else
        if k = 54483 then [⟨0,3,4,4,3,0,3,0⟩] else []
    else
      if k < 54507 then
        if k = 54487 then [⟨0,4,3,3,4,0,3,0⟩] else []
      else
        if k = 54507 then [⟨3,0,4,3,3,0,4,0⟩,⟨3,0,4,4,0,3,3,0⟩] else []
  else
    if k < 54531 then
      if k < 54523 then
        if k = 54519 then [⟨3,0,4,4,3,0,0,3⟩,⟨3,3,0,4,0,4,3,0⟩,⟨4,0,3,3,0,4,3,0⟩,⟨4,0,4,0,3,3,3,0⟩] else []
      else
        if k = 54523 then [⟨3,4,0,0,4,3,3,0⟩] else []
    else
      if k < 54537 then
        if k = 54531 then [⟨3,3,3,0,0,4,4,0⟩,⟨4,3,0,0,3,4,3,0⟩] else []
      else
        if k = 54537 then [⟨4,0,4,3,0,3,0,3⟩] else []

def index1775Part17 (k : ℕ) : List Row :=
  if k < 55514 then
    if k < 54559 then
      if k < 54549 then
        if k = 54547 then [⟨3,3,3,0,4,0,0,4⟩,⟨3,4,0,3,3,0,0,4⟩] else []
      else
        if k = 54549 then [⟨4,3,0,3,0,4,0,3⟩] else []
    else
      if k < 55502 then
        if k = 54559 then [⟨3,4,3,0,0,3,0,4⟩] else []
      else
        if k = 55502 then [⟨0,3,3,3,4,4,0,0⟩] else []
  else
    if k < 55536 then
      if k < 55526 then
        if k = 55514 then [⟨0,3,4,3,4,0,3,0⟩] else []
      else
        if k = 55526 then [⟨0,4,4,3,0,3,3,0⟩] else []
    else
      if k < 55538 then
        if k = 55536 then [⟨3,0,3,4,3,0,4,0⟩] else []
      else
        if k = 55538 then [⟨0,4,4,3,3,0,0,3⟩] else []

def index1775Part18 (k : ℕ) : List Row :=
  if k < 55574 then
    if k < 55556 then
      if k < 55554 then
        if k = 55550 then [⟨3,0,4,3,4,0,0,3⟩] else []
      else
        if k = 55554 then [⟨3,3,0,4,0,3,4,0⟩,⟨4,0,3,3,0,3,4,0⟩] else []
    else
      if k < 55566 then
        if k = 55556 then [⟨3,4,0,0,3,4,3,0⟩] else []
      else
        if k = 55566 then [⟨4,0,3,4,0,3,0,3⟩,⟨4,3,0,0,3,3,4,0⟩] else []
  else
    if k < 55590 then
      if k < 55586 then
        if k = 55574 then [⟨3,4,0,3,0,4,0,3⟩] else []
      else
        if k = 55586 then [⟨3,3,4,0,0,3,0,4⟩] else []
    else
      if k < 55602 then
        if k = 55590 then [⟨4,3,0,4,0,0,3,3⟩] else []
      else
        if k = 55602 then [⟨4,3,3,0,0,0,4,3⟩] else []

def index1775Part19 (k : ℕ) : List Row :=
  if k < 56579 then
    if k < 56567 then
      if k < 56555 then
        if k = 56543 then [⟨0,3,3,4,4,0,3,0⟩] else []
      else
        if k = 56555 then [⟨0,4,3,3,3,0,4,0⟩,⟨0,4,3,4,0,3,3,0⟩] else []
    else
      if k < 56571 then
        if k = 56567 then [⟨0,4,3,4,3,0,0,3⟩,⟨3,0,3,3,4,0,4,0⟩] else []
      else
        if k = 56571 then [⟨3,0,4,3,0,4,3,0⟩] else []
  else
    if k < 56603 then
      if k < 56591 then
        if k = 56579 then [⟨3,0,3,4,4,0,0,3⟩,⟨4,0,3,0,4,3,3,0⟩] else []
      else
        if k = 56591 then [⟨3,4,0,0,3,3,4,0⟩] else []
    else
      if k < 56609 then
        if k = 56603 then [⟨3,3,0,4,3,0,0,4⟩,⟨4,0,3,3,3,0,0,4⟩] else []
      else
        if k = 56609 then [⟨4,3,0,0,4,3,0,3⟩] else []

def index1775Part20 (k : ℕ) : List Row :=
  if k < 57582 then
    if k < 56627 then
      if k < 56621 then
        if k = 56615 then [⟨3,4,0,4,0,0,3,3⟩] else []
      else
        if k = 56621 then [⟨4,3,0,3,0,3,0,4⟩] else []
    else
      if k < 56639 then
        if k = 56627 then [⟨3,4,3,0,0,0,4,3⟩,⟨4,4,0,0,3,0,3,3⟩] else []
      else
        if k = 56639 then [⟨4,3,3,0,0,0,3,4⟩] else []
  else
    if k < 57598 then
      if k < 57594 then
        if k = 57582 then [⟨0,3,4,3,3,0,4,0⟩,⟨0,3,4,4,0,3,3,0⟩] else []
      else
        if k = 57594 then [⟨0,3,4,4,3,0,0,3⟩] else []
    else
      if k < 57600 then
        if k = 57598 then [⟨0,4,3,3,4,0,0,3⟩] else []
      else
        if k = 57600 then [⟨3,0,3,4,0,4,3,0⟩] else []

def index1775Part21 (k : ℕ) : List Row :=
  if k < 57634 then
    if k < 57618 then
      if k < 57612 then
        if k = 57606 then [⟨3,0,4,3,0,3,4,0⟩] else []
      else
        if k = 57612 then [⟨4,0,3,0,3,4,3,0⟩] else []
    else
      if k < 57630 then
        if k = 57618 then [⟨3,0,4,4,0,3,0,3⟩,⟨3,3,0,3,0,4,4,0⟩] else []
      else
        if k = 57630 then [⟨3,3,0,4,0,4,0,3⟩,⟨4,0,3,3,0,4,0,3⟩,⟨4,0,4,0,3,3,0,3⟩] else []
  else
    if k < 57646 then
      if k < 57642 then
        if k = 57634 then [⟨3,3,0,3,4,0,0,4⟩,⟨3,4,0,0,4,3,0,3⟩] else []
      else
        if k = 57642 then [⟨4,0,4,3,0,0,3,3⟩,⟨4,3,0,0,3,4,0,3⟩] else []
    else
      if k < 57654 then
        if k = 57646 then [⟨3,4,0,3,0,3,0,4⟩] else []
      else
        if k = 57654 then [⟨3,3,4,0,0,0,4,3⟩] else []

def index1775Part22 (k : ℕ) : List Row :=
  if k < 58631 then
    if k < 58619 then
      if k < 58611 then
        if k = 57664 then [⟨3,4,3,0,0,0,3,4⟩] else []
      else
        if k = 58611 then [⟨0,3,3,4,3,0,4,0⟩] else []
    else
      if k < 58625 then
        if k = 58619 then [⟨0,4,3,3,0,4,3,0⟩,⟨0,4,4,0,3,3,3,0⟩] else []
      else
        if k = 58625 then [⟨0,3,4,3,4,0,0,3⟩] else []
  else
    if k < 58637 then
      if k < 58635 then
        if k = 58631 then [⟨3,0,4,0,4,3,3,0⟩] else []
      else
        if k = 58635 then [⟨3,0,3,4,0,3,4,0⟩,⟨4,0,0,4,3,3,3,0⟩] else []
    else
      if k < 58643 then
        if k = 58637 then [⟨0,4,4,3,0,3,0,3⟩] else []
      else
        if k = 58643 then [⟨3,3,0,0,4,4,3,0⟩] else []

def index1775Part23 (k : ℕ) : List Row :=
  if k < 58679 then
    if k < 58667 then
      if k < 58655 then
        if k = 58647 then [⟨4,0,3,0,3,3,4,0⟩] else []
      else
        if k = 58655 then [⟨3,0,4,3,3,0,0,4⟩] else []
    else
      if k < 58671 then
        if k = 58667 then [⟨3,4,0,0,3,4,0,3⟩] else []
      else
        if k = 58671 then [⟨4,0,3,4,0,0,3,3⟩] else []
  else
    if k < 58691 then
      if k < 58689 then
        if k = 58679 then [⟨3,3,3,0,0,4,0,4⟩] else []
      else
        if k = 58689 then [⟨4,3,0,3,0,0,4,3⟩] else []
    else
      if k < 59642 then
        if k = 58691 then [⟨3,3,4,0,0,0,3,4⟩] else []
      else
        if k = 59642 then [⟨0,3,3,3,4,0,4,0⟩] else []

def index1775Part24 (k : ℕ) : List Row :=
  if k < 59678 then
    if k < 59664 then
      if k < 59654 then
        if k = 59646 then [⟨0,3,4,3,0,4,3,0⟩] else []
      else
        if k = 59654 then [⟨0,3,3,4,4,0,0,3⟩,⟨0,4,3,3,0,3,4,0⟩] else []
    else
      if k < 59666 then
        if k = 59664 then [⟨3,0,4,0,3,4,3,0⟩] else []
      else
        if k = 59666 then [⟨0,4,3,4,0,3,0,3⟩,⟨4,0,0,3,4,3,3,0⟩] else []
  else
    if k < 59684 then
      if k < 59682 then
        if k = 59678 then [⟨3,3,0,0,4,3,4,0⟩] else []
      else
        if k = 59682 then [⟨3,0,4,3,0,4,0,3⟩] else []
    else
      if k < 59690 then
        if k = 59684 then [⟨3,0,3,4,3,0,0,4⟩] else []
      else
        if k = 59690 then [⟨4,0,3,0,4,3,0,3⟩] else []

def index1775Part25 (k : ℕ) : List Row :=
  if k < 60679 then
    if k < 59726 then
      if k < 59714 then
        if k = 59702 then [⟨3,3,0,4,0,3,0,4⟩,⟨4,0,3,3,0,3,0,4⟩] else []
      else
        if k = 59714 then [⟨3,4,0,3,0,0,4,3⟩,⟨4,3,0,0,3,3,0,4⟩,⟨4,3,0,0,4,0,3,3⟩] else []
    else
      if k < 60675 then
        if k = 59726 then [⟨4,3,0,3,0,0,3,4⟩,⟨4,4,0,0,0,3,3,3⟩] else []
      else
        if k = 60675 then [⟨0,3,3,4,0,4,3,0⟩] else []
  else
    if k < 60693 then
      if k < 60681 then
        if k = 60679 then [⟨0,4,3,0,4,3,3,0⟩] else []
      else
        if k = 60681 then [⟨0,3,4,3,0,3,4,0⟩] else []
    else
      if k < 60699 then
        if k = 60693 then [⟨0,3,4,4,0,3,0,3⟩] else []
      else
        if k = 60699 then [⟨3,0,3,3,0,4,4,0⟩,⟨3,0,4,0,3,3,4,0⟩,⟨4,0,0,3,3,4,3,0⟩] else []

def index1775Part26 (k : ℕ) : List Row :=
  if k < 60735 then
    if k < 60715 then
      if k < 60711 then
        if k = 60703 then [⟨0,4,3,3,3,0,0,4⟩] else []
      else
        if k = 60711 then [⟨3,0,3,4,0,4,0,3⟩,⟨3,3,0,0,3,4,4,0⟩] else []
    else
      if k < 60723 then
        if k = 60715 then [⟨3,0,3,3,4,0,0,4⟩] else []
      else
        if k = 60723 then [⟨3,0,4,4,0,0,3,3⟩,⟨4,0,3,0,3,4,0,3⟩] else []
  else
    if k < 60751 then
      if k < 60739 then
        if k = 60735 then [⟨4,0,4,0,3,0,3,3⟩] else []
      else
        if k = 60739 then [⟨3,4,0,0,3,3,0,4⟩,⟨3,4,0,0,4,0,3,3⟩] else []
    else
      if k < 61706 then
        if k = 60751 then [⟨3,4,0,3,0,0,3,4⟩] else []
      else
        if k = 61706 then [⟨0,3,4,0,4,3,3,0⟩] else []

def index1775Part27 (k : ℕ) : List Row :=
  if k < 61734 then
    if k < 61724 then
      if k < 61712 then
        if k = 61710 then [⟨0,3,3,4,0,3,4,0⟩] else []
      else
        if k = 61712 then [⟨0,4,3,0,3,4,3,0⟩] else []
    else
      if k < 61730 then
        if k = 61724 then [⟨3,0,3,0,4,4,3,0⟩] else []
      else
        if k = 61730 then [⟨0,3,4,3,3,0,0,4⟩,⟨0,4,3,3,0,4,0,3⟩,⟨0,4,4,0,3,3,0,3⟩] else []
  else
    if k < 61746 then
      if k < 61742 then
        if k = 61734 then [⟨4,0,0,3,3,3,4,0⟩] else []
      else
        if k = 61742 then [⟨0,4,4,3,0,0,3,3⟩,⟨3,0,4,0,4,3,0,3⟩] else []
    else
      if k < 61754 then
        if k = 61746 then [⟨4,0,0,4,3,3,0,3⟩] else []
      else
        if k = 61754 then [⟨3,0,4,3,0,3,0,4⟩,⟨3,3,0,0,4,4,0,3⟩] else []

def index1775Part28 (k : ℕ) : List Row :=
  if k < 62739 then
    if k < 61782 then
      if k < 61770 then
        if k = 61766 then [⟨3,3,0,3,0,4,0,4⟩] else []
      else
        if k = 61770 then [⟨3,3,0,4,0,0,4,3⟩,⟨4,0,3,3,0,0,4,3⟩] else []
    else
      if k < 62735 then
        if k = 61782 then [⟨4,3,0,0,3,0,4,3⟩] else []
      else
        if k = 62735 then [⟨0,4,0,4,3,3,3,0⟩] else []
  else
    if k < 62757 then
      if k < 62747 then
        if k = 62739 then [⟨0,3,4,0,3,4,3,0⟩] else []
      else
        if k = 62747 then [⟨0,4,3,0,3,3,4,0⟩,⟨3,0,0,4,4,3,3,0⟩] else []
    else
      if k < 62759 then
        if k = 62757 then [⟨0,3,4,3,0,4,0,3⟩] else []
      else
        if k = 62759 then [⟨0,3,3,4,3,0,0,4⟩,⟨3,0,3,0,4,3,4,0⟩] else []

def index1775Part29 (k : ℕ) : List Row :=
  if k < 62795 then
    if k < 62777 then
      if k < 62775 then
        if k = 62771 then [⟨0,4,3,4,0,0,3,3⟩] else []
      else
        if k = 62775 then [⟨3,0,4,0,3,4,0,3⟩] else []
    else
      if k < 62783 then
        if k = 62777 then [⟨4,0,0,3,4,3,0,3⟩] else []
      else
        if k = 62783 then [⟨3,0,3,4,0,3,0,4⟩] else []
  else
    if k < 62819 then
      if k < 62807 then
        if k = 62795 then [⟨4,0,3,0,3,3,0,4⟩,⟨4,0,3,0,4,0,3,3⟩] else []
      else
        if k = 62807 then [⟨3,3,0,4,0,0,3,4⟩,⟨3,4,0,0,3,0,4,3⟩,⟨4,0,3,3,0,0,3,4⟩] else []
    else
      if k < 63766 then
        if k = 62819 then [⟨3,3,3,0,0,0,4,4⟩,⟨4,3,0,0,3,0,3,4⟩] else []
      else
        if k = 63766 then [⟨0,4,0,3,4,3,3,0⟩] else []

def index1775Part30 (k : ℕ) : List Row :=
  if k < 63792 then
    if k < 63786 then
      if k < 63780 then
        if k = 63774 then [⟨0,3,3,3,0,4,4,0⟩,⟨0,3,4,0,3,3,4,0⟩] else []
      else
        if k = 63780 then [⟨3,0,0,4,3,4,3,0⟩] else []
    else
      if k < 63790 then
        if k = 63786 then [⟨0,3,3,4,0,4,0,3⟩] else []
      else
        if k = 63790 then [⟨0,3,3,3,4,0,0,4⟩,⟨0,4,3,0,4,3,0,3⟩] else []
  else
    if k < 63802 then
      if k < 63798 then
        if k = 63792 then [⟨3,0,3,0,3,4,4,0⟩] else []
      else
        if k = 63798 then [⟨0,3,4,4,0,0,3,3⟩] else []
    else
      if k < 63810 then
        if k = 63802 then [⟨0,4,3,3,0,3,0,4⟩] else []
      else
        if k = 63810 then [⟨4,0,0,3,3,4,0,3⟩] else []

def index1775Part31 (k : ℕ) : List Row :=
  if k < 63846 then
    if k < 63834 then
      if k < 63826 then
        if k = 63822 then [⟨3,0,4,3,0,0,4,3⟩] else []
      else
        if k = 63826 then [⟨3,3,0,0,4,3,0,4⟩] else []
    else
      if k < 63844 then
        if k = 63834 then [⟨4,0,4,0,0,3,3,3⟩] else []
      else
        if k = 63844 then [⟨3,4,0,0,3,0,3,4⟩] else []
  else
    if k < 64811 then
      if k < 64799 then
        if k = 63846 then [⟨4,3,0,0,0,4,3,3⟩] else []
      else
        if k = 64799 then [⟨0,3,3,0,4,4,3,0⟩,⟨0,4,0,3,3,4,3,0⟩] else []
    else
      if k < 64815 then
        if k = 64811 then [⟨3,0,0,3,4,4,3,0⟩] else []
      else
        if k = 64815 then [⟨3,0,0,4,3,3,4,0⟩] else []

def index1775Part32 (k : ℕ) : List Row :=
  if k < 64847 then
    if k < 64829 then
      if k < 64823 then
        if k = 64817 then [⟨0,3,4,0,4,3,0,3⟩] else []
      else
        if k = 64823 then [⟨0,4,3,0,3,4,0,3⟩] else []
    else
      if k < 64835 then
        if k = 64829 then [⟨0,3,4,3,0,3,0,4⟩] else []
      else
        if k = 64835 then [⟨0,4,4,0,3,0,3,3⟩,⟨3,0,3,0,4,4,0,3⟩] else []
  else
    if k < 64859 then
      if k < 64851 then
        if k = 64847 then [⟨3,0,3,3,0,4,0,4⟩,⟨3,0,4,0,3,3,0,4⟩,⟨3,0,4,0,4,0,3,3⟩] else []
      else
        if k = 64851 then [⟨3,0,3,4,0,0,4,3⟩,⟨4,0,0,4,3,0,3,3⟩] else []
    else
      if k < 64863 then
        if k = 64859 then [⟨3,0,4,3,0,0,3,4⟩,⟨3,3,0,0,3,4,0,4⟩] else []
      else
        if k = 64863 then [⟨4,0,3,0,3,0,4,3⟩] else []

def index1775Part33 (k : ℕ) : List Row :=
  if k < 65846 then
    if k < 65822 then
      if k < 64881 then
        if k = 64871 then [⟨3,4,0,0,0,4,3,3⟩] else []
      else
        if k = 64881 then [⟨4,3,0,0,0,3,4,3⟩] else []
    else
      if k < 65834 then
        if k = 65822 then [⟨0,3,0,4,4,3,3,0⟩] else []
      else
        if k = 65834 then [⟨0,3,3,0,4,3,4,0⟩,⟨0,4,0,3,3,3,4,0⟩] else []
  else
    if k < 65858 then
      if k < 65850 then
        if k = 65846 then [⟨0,4,0,4,3,3,0,3⟩,⟨3,0,0,3,4,3,4,0⟩] else []
      else
        if k = 65850 then [⟨0,3,4,0,3,4,0,3⟩] else []
    else
      if k < 65870 then
        if k = 65858 then [⟨0,3,3,4,0,3,0,4⟩,⟨3,0,0,4,4,3,0,3⟩] else []
      else
        if k = 65870 then [⟨0,4,3,3,0,0,4,3⟩] else []

def index1775Part34 (k : ℕ) : List Row :=
  if k < 65906 then
    if k < 65894 then
      if k < 65888 then
        if k = 65882 then [⟨4,0,0,3,3,3,0,4⟩,⟨4,0,0,3,4,0,3,3⟩] else []
      else
        if k = 65888 then [⟨3,0,3,4,0,0,3,4⟩] else []
    else
      if k < 65900 then
        if k = 65894 then [⟨3,3,0,0,4,0,4,3⟩] else []
      else
        if k = 65900 then [⟨4,0,3,0,3,0,3,4⟩] else []
  else
    if k < 66843 then
      if k < 65918 then
        if k = 65906 then [⟨3,3,0,3,0,0,4,4⟩,⟨3,4,0,0,0,3,4,3⟩] else []
      else
        if k = 65918 then [⟨4,3,0,0,0,3,3,4⟩] else []
    else
      if k < 66855 then
        if k = 66843 then [⟨0,0,4,4,3,3,3,0⟩] else []
      else
        if k = 66855 then [⟨0,3,0,4,3,4,3,0⟩] else []

def index1775Part35 (k : ℕ) : List Row :=
  if k < 66895 then
    if k < 66879 then
      if k < 66877 then
        if k = 66867 then [⟨0,3,3,0,3,4,4,0⟩] else []
      else
        if k = 66877 then [⟨0,4,0,3,4,3,0,3⟩] else []
    else
      if k < 66891 then
        if k = 66879 then [⟨3,0,0,3,3,4,4,0⟩] else []
      else
        if k = 66891 then [⟨3,0,0,4,3,4,0,3⟩] else []
  else
    if k < 66907 then
      if k < 66897 then
        if k = 66895 then [⟨0,4,3,0,3,3,0,4⟩,⟨0,4,3,0,4,0,3,3⟩] else []
      else
        if k = 66897 then [⟨0,3,4,3,0,0,4,3⟩] else []
    else
      if k < 66915 then
        if k = 66907 then [⟨0,4,3,3,0,0,3,4⟩,⟨3,0,3,0,4,3,0,4⟩] else []
      else
        if k = 66915 then [⟨3,0,4,0,3,0,4,3⟩] else []

def index1775Part36 (k : ℕ) : List Row :=
  if k < 67886 then
    if k < 66943 then
      if k < 66931 then
        if k = 66927 then [⟨4,0,3,0,0,4,3,3⟩] else []
      else
        if k = 66931 then [⟨3,3,0,0,4,0,3,4⟩] else []
    else
      if k < 67874 then
        if k = 66943 then [⟨3,4,0,0,0,3,3,4⟩] else []
      else
        if k = 67874 then [⟨0,0,4,3,4,3,3,0⟩] else []
  else
    if k < 67910 then
      if k < 67890 then
        if k = 67886 then [⟨0,3,0,3,4,4,3,0⟩] else []
      else
        if k = 67890 then [⟨0,3,0,4,3,3,4,0⟩] else []
    else
      if k < 67922 then
        if k = 67910 then [⟨0,3,3,0,4,4,0,3⟩,⟨0,4,0,3,3,4,0,3⟩] else []
      else
        if k = 67922 then [⟨0,3,3,3,0,4,0,4⟩,⟨0,3,4,0,3,3,0,4⟩,⟨0,3,4,0,4,0,3,3⟩,⟨3,0,0,3,4,4,0,3⟩] else []

def index1775Part37 (k : ℕ) : List Row :=
  if k < 67952 then
    if k < 67940 then
      if k < 67934 then
        if k = 67926 then [⟨0,3,3,4,0,0,4,3⟩] else []
      else
        if k = 67934 then [⟨0,3,4,3,0,0,3,4⟩,⟨0,4,4,0,0,3,3,3⟩] else []
    else
      if k < 67950 then
        if k = 67940 then [⟨3,0,3,0,3,4,0,4⟩] else []
      else
        if k = 67950 then [⟨4,0,0,3,3,0,4,3⟩,⟨4,0,0,4,0,3,3,3⟩] else []
  else
    if k < 68903 then
      if k < 67962 then
        if k = 67952 then [⟨3,0,4,0,3,0,3,4⟩] else []
      else
        if k = 67962 then [⟨4,0,3,0,0,3,4,3⟩] else []
    else
      if k < 68907 then
        if k = 68903 then [⟨0,0,3,4,4,3,3,0⟩] else []
      else
        if k = 68907 then [⟨0,0,4,3,3,4,3,0⟩] else []

def index1775Part38 (k : ℕ) : List Row :=
  if k < 68975 then
    if k < 68951 then
      if k < 68933 then
        if k = 68921 then [⟨0,3,0,3,4,3,4,0⟩] else []
      else
        if k = 68933 then [⟨0,3,0,4,4,3,0,3⟩] else []
    else
      if k < 68963 then
        if k = 68951 then [⟨0,4,0,4,3,0,3,3⟩] else []
      else
        if k = 68963 then [⟨0,3,3,4,0,0,3,4⟩,⟨0,4,3,0,3,0,4,3⟩,⟨3,0,0,4,3,3,0,4⟩,⟨3,0,0,4,4,0,3,3⟩] else []
  else
    if k < 68987 then
      if k < 68979 then
        if k = 68975 then [⟨3,0,3,0,4,0,4,3⟩] else []
      else
        if k = 68979 then [⟨3,0,4,0,0,4,3,3⟩] else []
    else
      if k < 68999 then
        if k = 68987 then [⟨3,0,3,3,0,0,4,4⟩,⟨4,0,0,3,3,0,3,4⟩] else []
      else
        if k = 68999 then [⟨3,3,0,0,3,0,4,4⟩,⟨4,0,3,0,0,3,3,4⟩] else []

def index1775Part39 (k : ℕ) : List Row :=
  if k < 69982 then
    if k < 69954 then
      if k < 69942 then
        if k = 69936 then [⟨0,0,3,4,3,4,3,0⟩] else []
      else
        if k = 69942 then [⟨0,0,4,3,3,3,4,0⟩] else []
    else
      if k < 69966 then
        if k = 69954 then [⟨0,0,4,4,3,3,0,3⟩,⟨0,3,0,3,3,4,4,0⟩] else []
      else
        if k = 69966 then [⟨0,3,0,4,3,4,0,3⟩] else []
  else
    if k < 69994 then
      if k < 69990 then
        if k = 69982 then [⟨0,3,3,0,4,3,0,4⟩,⟨0,4,0,3,3,3,0,4⟩,⟨0,4,0,3,4,0,3,3⟩] else []
      else
        if k = 69990 then [⟨0,3,4,0,3,0,4,3⟩] else []
    else
      if k < 70000 then
        if k = 69994 then [⟨3,0,0,3,4,3,0,4⟩] else []
      else
        if k = 70000 then [⟨0,4,3,0,3,0,3,4⟩] else []

def index1775Part40 (k : ℕ) : List Row :=
  if k < 70971 then
    if k < 70026 then
      if k < 70014 then
        if k = 70012 then [⟨3,0,3,0,4,0,3,4⟩] else []
      else
        if k = 70014 then [⟨3,0,4,0,0,3,4,3⟩,⟨4,0,0,3,0,4,3,3⟩] else []
    else
      if k < 70967 then
        if k = 70026 then [⟨3,3,0,0,0,4,4,3⟩] else []
      else
        if k = 70967 then [⟨0,0,3,3,4,4,3,0⟩] else []
  else
    if k < 70997 then
      if k < 70985 then
        if k = 70971 then [⟨0,0,3,4,3,3,4,0⟩] else []
      else
        if k = 70985 then [⟨0,0,4,3,4,3,0,3⟩] else []
    else
      if k < 71015 then
        if k = 70997 then [⟨0,3,0,3,4,4,0,3⟩] else []
      else
        if k = 71015 then [⟨0,3,3,0,3,4,0,4⟩] else []

def index1775Part41 (k : ℕ) : List Row :=
  if k < 71063 then
    if k < 71049 then
      if k < 71031 then
        if k = 71027 then [⟨0,3,4,0,3,0,3,4⟩,⟨0,4,3,0,0,4,3,3⟩,⟨3,0,0,3,3,4,0,4⟩] else []
      else
        if k = 71031 then [⟨3,0,0,4,3,0,4,3⟩] else []
    else
      if k < 71051 then
        if k = 71049 then [⟨4,0,0,3,0,3,4,3⟩] else []
      else
        if k = 71051 then [⟨3,0,4,0,0,3,3,4⟩] else []
  else
    if k < 72014 then
      if k < 72002 then
        if k = 71063 then [⟨3,3,0,0,0,4,3,4⟩] else []
      else
        if k = 72002 then [⟨0,0,3,3,4,3,4,0⟩] else []
    else
      if k < 72018 then
        if k = 72014 then [⟨0,0,3,4,4,3,0,3⟩] else []
      else
        if k = 72018 then [⟨0,0,4,3,3,4,0,3⟩] else []

def index1775Part42 (k : ℕ) : List Row :=
  if k < 72068 then
    if k < 72054 then
      if k < 72050 then
        if k = 72038 then [⟨0,3,0,4,3,3,0,4⟩,⟨0,3,0,4,4,0,3,3⟩] else []
      else
        if k = 72050 then [⟨0,3,3,0,4,0,4,3⟩,⟨0,4,0,3,3,0,4,3⟩,⟨0,4,0,4,0,3,3,3⟩] else []
    else
      if k < 72062 then
        if k = 72054 then [⟨0,3,4,0,0,4,3,3⟩] else []
      else
        if k = 72062 then [⟨0,3,3,3,0,0,4,4⟩,⟨0,4,3,0,0,3,4,3⟩,⟨3,0,0,3,4,0,4,3⟩] else []
  else
    if k < 72080 then
      if k < 72074 then
        if k = 72068 then [⟨3,0,0,4,3,0,3,4⟩] else []
      else
        if k = 72074 then [⟨4,0,0,0,4,3,3,3⟩] else []
    else
      if k < 72086 then
        if k = 72080 then [⟨3,0,3,0,3,0,4,4⟩] else []
      else
        if k = 72086 then [⟨4,0,0,3,0,3,3,4⟩] else []

def index1775Part43 (k : ℕ) : List Row :=
  if k < 73069 then
    if k < 73047 then
      if k < 73035 then
        if k = 72098 then [⟨3,3,0,0,0,3,4,4⟩] else []
      else
        if k = 73035 then [⟨0,0,3,3,3,4,4,0⟩] else []
    else
      if k < 73059 then
        if k = 73047 then [⟨0,0,3,4,3,4,0,3⟩] else []
      else
        if k = 73059 then [⟨0,0,4,4,3,0,3,3⟩] else []
  else
    if k < 73089 then
      if k < 73087 then
        if k = 73069 then [⟨0,3,0,3,4,3,0,4⟩] else []
      else
        if k = 73087 then [⟨0,3,3,0,4,0,3,4⟩,⟨0,4,0,3,3,0,3,4⟩] else []
    else
      if k < 73095 then
        if k = 73089 then [⟨0,3,4,0,0,3,4,3⟩] else []
      else
        if k = 73095 then [⟨3,0,0,4,0,4,3,3⟩] else []

def index1775Part44 (k : ℕ) : List Row :=
  if k < 74102 then
    if k < 74078 then
      if k < 73107 then
        if k = 73099 then [⟨0,4,3,0,0,3,3,4⟩,⟨3,0,0,3,4,0,3,4⟩] else []
      else
        if k = 73107 then [⟨3,0,3,0,0,4,4,3⟩,⟨4,0,0,0,3,4,3,3⟩] else []
    else
      if k < 74090 then
        if k = 74078 then [⟨0,0,3,3,4,4,0,3⟩] else []
      else
        if k = 74090 then [⟨0,0,4,3,3,3,0,4⟩,⟨0,0,4,3,4,0,3,3⟩] else []
  else
    if k < 74114 then
      if k < 74106 then
        if k = 74102 then [⟨0,3,0,3,3,4,0,4⟩] else []
      else
        if k = 74106 then [⟨0,3,0,4,3,0,4,3⟩] else []
    else
      if k < 74126 then
        if k = 74114 then [⟨0,4,0,3,0,4,3,3⟩] else []
      else
        if k = 74126 then [⟨0,3,4,0,0,3,3,4⟩] else []

def index1775Part45 (k : ℕ) : List Row :=
  if k < 75137 then
    if k < 74144 then
      if k < 74142 then
        if k = 74130 then [⟨3,0,0,4,0,3,4,3⟩] else []
      else
        if k = 74142 then [⟨4,0,0,0,3,3,4,3⟩] else []
    else
      if k < 75119 then
        if k = 74144 then [⟨3,0,3,0,0,4,3,4⟩] else []
      else
        if k = 75119 then [⟨0,0,3,4,3,3,0,4⟩,⟨0,0,3,4,4,0,3,3⟩] else []
  else
    if k < 75149 then
      if k < 75143 then
        if k = 75137 then [⟨0,3,0,3,4,0,4,3⟩] else []
      else
        if k = 75143 then [⟨0,3,0,4,3,0,3,4⟩] else []
    else
      if k < 75155 then
        if k = 75149 then [⟨0,4,0,3,0,3,4,3⟩] else []
      else
        if k = 75155 then [⟨0,3,3,0,3,0,4,4⟩] else []

def index1775Part46 (k : ℕ) : List Row :=
  if k < 76170 then
    if k < 76150 then
      if k < 75179 then
        if k = 75167 then [⟨3,0,0,3,3,0,4,4⟩,⟨3,0,0,4,0,3,3,4⟩] else []
      else
        if k = 75179 then [⟨3,0,3,0,0,3,4,4⟩,⟨4,0,0,0,3,3,3,4⟩] else []
    else
      if k < 76158 then
        if k = 76150 then [⟨0,0,3,3,4,3,0,4⟩] else []
      else
        if k = 76158 then [⟨0,0,4,3,3,0,4,3⟩,⟨0,0,4,4,0,3,3,3⟩] else []
  else
    if k < 76182 then
      if k < 76174 then
        if k = 76170 then [⟨0,3,0,4,0,4,3,3⟩] else []
      else
        if k = 76174 then [⟨0,3,0,3,4,0,3,4⟩,⟨0,4,0,0,4,3,3,3⟩] else []
    else
      if k < 76186 then
        if k = 76182 then [⟨0,3,3,0,0,4,4,3⟩] else []
      else
        if k = 76186 then [⟨0,4,0,3,0,3,3,4⟩] else []

def index1775Part47 (k : ℕ) : List Row :=
  if k < 77205 then
    if k < 77187 then
      if k < 77183 then
        if k = 76194 then [⟨3,0,0,3,0,4,4,3⟩] else []
      else
        if k = 77183 then [⟨0,0,3,3,3,4,0,4⟩] else []
    else
      if k < 77195 then
        if k = 77187 then [⟨0,0,3,4,3,0,4,3⟩] else []
      else
        if k = 77195 then [⟨0,0,4,3,3,0,3,4⟩] else []
  else
    if k < 77219 then
      if k < 77207 then
        if k = 77205 then [⟨0,3,0,4,0,3,4,3⟩] else []
      else
        if k = 77207 then [⟨0,4,0,0,3,4,3,3⟩] else []
    else
      if k < 77231 then
        if k = 77219 then [⟨0,3,3,0,0,4,3,4⟩,⟨3,0,0,0,4,4,3,3⟩] else []
      else
        if k = 77231 then [⟨3,0,0,3,0,4,3,4⟩] else []

def index1775Part48 (k : ℕ) : List Row :=
  if k < 78254 then
    if k < 78224 then
      if k < 78222 then
        if k = 78218 then [⟨0,0,3,3,4,0,4,3⟩] else []
      else
        if k = 78222 then [⟨0,0,4,3,0,4,3,3⟩] else []
    else
      if k < 78242 then
        if k = 78224 then [⟨0,0,3,4,3,0,3,4⟩] else []
      else
        if k = 78242 then [⟨0,3,0,3,3,0,4,4⟩,⟨0,3,0,4,0,3,3,4⟩,⟨0,4,0,0,3,3,4,3⟩] else []
  else
    if k < 79251 then
      if k < 78266 then
        if k = 78254 then [⟨0,3,3,0,0,3,4,4⟩,⟨3,0,0,0,4,3,4,3⟩] else []
      else
        if k = 78266 then [⟨3,0,0,3,0,3,4,4⟩] else []
    else
      if k < 79255 then
        if k = 79251 then [⟨0,0,3,4,0,4,3,3⟩] else []
      else
        if k = 79255 then [⟨0,0,3,3,4,0,3,4⟩] else []

def index1775Part49 (k : ℕ) : List Row :=
  if k < 79291 then
    if k < 79279 then
      if k < 79269 then
        if k = 79257 then [⟨0,0,4,3,0,3,4,3⟩] else []
      else
        if k = 79269 then [⟨0,3,0,3,0,4,4,3⟩] else []
    else
      if k < 79287 then
        if k = 79279 then [⟨0,4,0,0,3,3,3,4⟩] else []
      else
        if k = 79287 then [⟨3,0,0,0,3,4,4,3⟩] else []
  else
    if k < 80286 then
      if k < 80282 then
        if k = 79291 then [⟨3,0,0,0,4,3,3,4⟩] else []
      else
        if k = 80282 then [⟨0,0,4,0,4,3,3,3⟩] else []
    else
      if k < 80294 then
        if k = 80286 then [⟨0,0,3,4,0,3,4,3⟩] else []
      else
        if k = 80294 then [⟨0,0,4,3,0,3,3,4⟩,⟨0,3,0,0,4,4,3,3⟩] else []

def index1775Part50 (k : ℕ) : List Row :=
  if k < 81329 then
    if k < 81315 then
      if k < 80324 then
        if k = 80306 then [⟨0,3,0,3,0,4,3,4⟩] else []
      else
        if k = 80324 then [⟨3,0,0,0,3,4,3,4⟩] else []
    else
      if k < 81323 then
        if k = 81315 then [⟨0,0,4,0,3,4,3,3⟩] else []
      else
        if k = 81323 then [⟨0,0,3,3,3,0,4,4⟩,⟨0,0,3,4,0,3,3,4⟩] else []
  else
    if k < 81359 then
      if k < 81341 then
        if k = 81329 then [⟨0,3,0,0,4,3,4,3⟩] else []
      else
        if k = 81341 then [⟨0,3,0,3,0,3,4,4⟩] else []
    else
      if k < 82350 then
        if k = 81359 then [⟨3,0,0,0,3,3,4,4⟩] else []
      else
        if k = 82350 then [⟨0,0,3,3,0,4,4,3⟩,⟨0,0,4,0,3,3,4,3⟩] else []

def index1775Part51 (k : ℕ) : List Row :=
  if k < 83399 then
    if k < 83375 then
      if k < 82366 then
        if k = 82362 then [⟨0,3,0,0,3,4,4,3⟩] else []
      else
        if k = 82366 then [⟨0,3,0,0,4,3,3,4⟩] else []
    else
      if k < 83387 then
        if k = 83375 then [⟨0,0,3,0,4,4,3,3⟩] else []
      else
        if k = 83387 then [⟨0,0,3,3,0,4,3,4⟩,⟨0,0,4,0,3,3,3,4⟩] else []
  else
    if k < 84410 then
      if k < 84398 then
        if k = 83399 then [⟨0,3,0,0,3,4,3,4⟩] else []
      else
        if k = 84398 then [⟨0,0,0,4,4,3,3,3⟩] else []
    else
      if k < 84422 then
        if k = 84410 then [⟨0,0,3,0,4,3,4,3⟩] else []
      else
        if k = 84422 then [⟨0,0,3,3,0,3,4,4⟩] else []

def index1775Part52 (k : ℕ) : List Row :=
  if k < 86462 then
    if k < 85443 then
      if k < 85431 then
        if k = 84434 then [⟨0,3,0,0,3,3,4,4⟩] else []
      else
        if k = 85431 then [⟨0,0,0,4,3,4,3,3⟩] else []
    else
      if k < 85447 then
        if k = 85443 then [⟨0,0,3,0,3,4,4,3⟩] else []
      else
        if k = 85447 then [⟨0,0,3,0,4,3,3,4⟩] else []
  else
    if k < 86480 then
      if k < 86466 then
        if k = 86462 then [⟨0,0,0,3,4,4,3,3⟩] else []
      else
        if k = 86466 then [⟨0,0,0,4,3,3,4,3⟩] else []
    else
      if k < 87497 then
        if k = 86480 then [⟨0,0,3,0,3,4,3,4⟩] else []
      else
        if k = 87497 then [⟨0,0,0,3,4,3,4,3⟩] else []

def index1775Part53 (k : ℕ) : List Row :=
  if k < 89567 then
    if k < 88530 then
      if k < 87515 then
        if k = 87503 then [⟨0,0,0,4,3,3,3,4⟩] else []
      else
        if k = 87515 then [⟨0,0,3,0,3,3,4,4⟩] else []
    else
      if k < 88534 then
        if k = 88530 then [⟨0,0,0,3,3,4,4,3⟩] else []
      else
        if k = 88534 then [⟨0,0,0,3,4,3,3,4⟩] else []
  else
    if k < 229775 then
      if k < 90602 then
        if k = 89567 then [⟨0,0,0,3,3,4,3,4⟩] else []
      else
        if k = 90602 then [⟨0,0,0,3,3,3,4,4⟩] else []
    else
      if k < 230804 then
        if k = 229775 then [⟨4,4,4,3,2,0,0,0⟩] else []
      else
        if k = 230804 then [⟨4,4,3,4,2,0,0,0⟩] else []

def index1775Part54 (k : ℕ) : List Row :=
  if k < 232856 then
    if k < 231831 then
      if k < 230810 then
        if k = 230806 then [⟨4,4,4,2,3,0,0,0⟩] else []
      else
        if k = 230810 then [⟨5,3,3,3,3,0,0,0⟩] else []
    else
      if k < 231841 then
        if k = 231831 then [⟨4,3,4,4,2,0,0,0⟩] else []
      else
        if k = 231841 then [⟨4,4,4,3,0,2,0,0⟩] else []
  else
    if k < 232864 then
      if k < 232860 then
        if k = 232856 then [⟨3,4,4,4,2,0,0,0⟩] else []
      else
        if k = 232860 then [⟨3,5,3,3,3,0,0,0⟩] else []
    else
      if k < 232866 then
        if k = 232864 then [⟨4,4,2,4,3,0,0,0⟩] else []
      else
        if k = 232866 then [⟨4,4,3,2,4,0,0,0⟩] else []

def index1775Part55 (k : ℕ) : List Row :=
  if k < 233905 then
    if k < 233895 then
      if k < 233893 then
        if k = 232870 then [⟨4,4,3,4,0,2,0,0⟩] else []
      else
        if k = 233893 then [⟨4,3,4,2,4,0,0,0⟩] else []
    else
      if k < 233897 then
        if k = 233895 then [⟨4,4,2,3,4,0,0,0⟩] else []
      else
        if k = 233897 then [⟨4,3,4,4,0,2,0,0⟩] else []
  else
    if k < 233911 then
      if k < 233909 then
        if k = 233905 then [⟨4,4,4,2,0,3,0,0⟩] else []
      else
        if k = 233909 then [⟨5,3,3,3,0,3,0,0⟩] else []
    else
      if k < 234914 then
        if k = 233911 then [⟨4,4,4,3,0,0,2,0⟩] else []
      else
        if k = 234914 then [⟨3,3,5,3,3,0,0,0⟩] else []

def index1775Part56 (k : ℕ) : List Row :=
  if k < 235949 then
    if k < 234934 then
      if k < 234922 then
        if k = 234918 then [⟨3,4,4,2,4,0,0,0⟩,⟨4,2,4,4,3,0,0,0⟩] else []
      else
        if k = 234922 then [⟨3,4,4,4,0,2,0,0⟩] else []
    else
      if k < 234940 then
        if k = 234934 then [⟨4,4,4,0,3,2,0,0⟩] else []
      else
        if k = 234940 then [⟨4,4,3,4,0,0,2,0⟩] else []
  else
    if k < 235959 then
      if k < 235951 then
        if k = 235949 then [⟨4,2,4,3,4,0,0,0⟩] else []
      else
        if k = 235951 then [⟨4,3,2,4,4,0,0,0⟩] else []
    else
      if k < 235963 then
        if k = 235959 then [⟨3,5,3,3,0,3,0,0⟩] else []
      else
        if k = 235963 then [⟨4,4,2,4,0,3,0,0⟩] else []

def index1775Part57 (k : ℕ) : List Row :=
  if k < 236976 then
    if k < 236968 then
      if k < 235985 then
        if k = 235967 then [⟨4,3,4,4,0,0,2,0⟩,⟨4,4,4,0,2,3,0,0⟩] else []
      else
        if k = 235985 then [⟨4,4,4,3,0,0,0,2⟩] else []
    else
      if k < 236972 then
        if k = 236968 then [⟨2,4,4,4,3,0,0,0⟩] else []
      else
        if k = 236972 then [⟨3,3,3,5,3,0,0,0⟩] else []
  else
    if k < 236992 then
      if k < 236978 then
        if k = 236976 then [⟨3,4,2,4,4,0,0,0⟩] else []
      else
        if k = 236978 then [⟨4,2,3,4,4,0,0,0⟩] else []
    else
      if k < 236994 then
        if k = 236992 then [⟨3,4,4,4,0,0,2,0⟩] else []
      else
        if k = 236994 then [⟨4,4,3,0,4,2,0,0⟩] else []

def index1775Part58 (k : ℕ) : List Row :=
  if k < 237014 then
    if k < 237004 then
      if k < 237002 then
        if k = 236998 then [⟨4,4,3,2,0,4,0,0⟩] else []
      else
        if k = 237002 then [⟨5,3,3,0,3,3,0,0⟩] else []
    else
      if k < 237010 then
        if k = 237004 then [⟨4,4,4,0,3,0,2,0⟩] else []
      else
        if k = 237010 then [⟨4,4,4,2,0,0,3,0⟩] else []
  else
    if k < 238013 then
      if k < 237999 then
        if k = 237014 then [⟨4,4,3,4,0,0,0,2⟩,⟨5,3,3,3,0,0,3,0⟩] else []
      else
        if k = 237999 then [⟨2,4,4,3,4,0,0,0⟩] else []
    else
      if k < 238017 then
        if k = 238013 then [⟨3,3,5,3,0,3,0,0⟩] else []
      else
        if k = 238017 then [⟨4,2,4,4,0,3,0,0⟩] else []

def index1775Part59 (k : ℕ) : List Row :=
  if k < 239028 then
    if k < 238027 then
      if k < 238025 then
        if k = 238021 then [⟨4,3,4,0,4,2,0,0⟩] else []
      else
        if k = 238025 then [⟨4,3,4,2,0,4,0,0⟩] else []
    else
      if k < 238041 then
        if k = 238027 then [⟨4,4,2,3,0,4,0,0⟩] else []
      else
        if k = 238041 then [⟨4,3,4,4,0,0,0,2⟩] else []
  else
    if k < 239034 then
      if k < 239030 then
        if k = 239028 then [⟨2,4,3,4,4,0,0,0⟩] else []
      else
        if k = 239030 then [⟨3,2,4,4,4,0,0,0⟩] else []
    else
      if k < 239046 then
        if k = 239034 then [⟨3,3,3,3,5,0,0,0⟩] else []
      else
        if k = 239046 then [⟨3,4,4,0,4,2,0,0⟩] else []

def index1775Part60 (k : ℕ) : List Row :=
  if k < 239066 then
    if k < 239060 then
      if k < 239052 then
        if k = 239050 then [⟨3,4,4,2,0,4,0,0⟩,⟨4,4,0,4,3,2,0,0⟩] else []
      else
        if k = 239052 then [⟨3,5,3,0,3,3,0,0⟩] else []
    else
      if k < 239064 then
        if k = 239060 then [⟨4,4,3,0,2,4,0,0⟩] else []
      else
        if k = 239064 then [⟨3,5,3,3,0,0,3,0⟩,⟨4,4,3,0,4,0,2,0⟩] else []
  else
    if k < 239072 then
      if k < 239068 then
        if k = 239066 then [⟨3,4,4,4,0,0,0,2⟩] else []
      else
        if k = 239068 then [⟨4,4,2,4,0,0,3,0⟩] else []
    else
      if k < 239078 then
        if k = 239072 then [⟨4,4,4,0,2,0,3,0⟩] else []
      else
        if k = 239078 then [⟨4,4,4,0,3,0,0,2⟩] else []

def index1775Part61 (k : ℕ) : List Row :=
  if k < 240083 then
    if k < 240071 then
      if k < 240067 then
        if k = 240055 then [⟨2,3,4,4,4,0,0,0⟩] else []
      else
        if k = 240067 then [⟨2,4,4,4,0,3,0,0⟩] else []
    else
      if k < 240081 then
        if k = 240071 then [⟨3,3,3,5,0,3,0,0⟩] else []
      else
        if k = 240081 then [⟨4,2,4,3,0,4,0,0⟩,⟨4,4,0,3,4,2,0,0⟩] else []
  else
    if k < 240089 then
      if k < 240087 then
        if k = 240083 then [⟨4,3,2,4,0,4,0,0⟩,⟨4,4,0,4,2,3,0,0⟩] else []
      else
        if k = 240087 then [⟨4,3,4,0,2,4,0,0⟩,⟨4,4,2,0,4,3,0,0⟩] else []
    else
      if k < 240091 then
        if k = 240089 then [⟨5,3,0,3,3,3,0,0⟩] else []
      else
        if k = 240091 then [⟨4,3,4,0,4,0,2,0⟩] else []

def index1775Part62 (k : ℕ) : List Row :=
  if k < 241106 then
    if k < 240121 then
      if k < 240107 then
        if k = 240103 then [⟨4,4,4,0,0,3,2,0⟩] else []
      else
        if k = 240107 then [⟨5,3,3,0,3,0,3,0⟩] else []
    else
      if k < 240125 then
        if k = 240121 then [⟨4,4,4,2,0,0,0,3⟩] else []
      else
        if k = 240125 then [⟨5,3,3,3,0,0,0,3⟩] else []
  else
    if k < 241110 then
      if k < 241108 then
        if k = 241106 then [⟨3,3,5,0,3,3,0,0⟩] else []
      else
        if k = 241108 then [⟨3,4,2,4,0,4,0,0⟩] else []
    else
      if k < 241112 then
        if k = 241110 then [⟨4,2,3,4,0,4,0,0⟩] else []
      else
        if k = 241112 then [⟨3,4,4,0,2,4,0,0⟩] else []

def index1775Part63 (k : ℕ) : List Row :=
  if k < 241138 then
    if k < 241120 then
      if k < 241118 then
        if k = 241116 then [⟨3,4,4,0,4,0,2,0⟩] else []
      else
        if k = 241118 then [⟨3,3,5,3,0,0,3,0⟩] else []
    else
      if k < 241122 then
        if k = 241120 then [⟨4,4,0,4,3,0,2,0⟩,⟨4,4,2,0,3,4,0,0⟩] else []
      else
        if k = 241122 then [⟨4,2,4,4,0,0,3,0⟩] else []
  else
    if k < 242137 then
      if k < 242131 then
        if k = 241138 then [⟨4,4,3,0,4,0,0,2⟩,⟨4,4,3,2,0,0,4,0⟩,⟨4,4,4,0,0,2,3,0⟩] else []
      else
        if k = 242131 then [⟨2,4,4,3,0,4,0,0⟩] else []
    else
      if k < 242139 then
        if k = 242137 then [⟨4,3,0,4,4,2,0,0⟩] else []
      else
        if k = 242139 then [⟨3,5,0,3,3,3,0,0⟩] else []

def index1775Part64 (k : ℕ) : List Row :=
  if k < 242157 then
    if k < 242147 then
      if k < 242145 then
        if k = 242141 then [⟨4,2,4,0,4,3,0,0⟩] else []
      else
        if k = 242145 then [⟨4,4,0,2,4,3,0,0⟩] else []
    else
      if k < 242151 then
        if k = 242147 then [⟨4,4,0,3,2,4,0,0⟩] else []
      else
        if k = 242151 then [⟨4,4,0,3,4,0,2,0⟩] else []
  else
    if k < 242167 then
      if k < 242165 then
        if k = 242157 then [⟨3,5,3,0,3,0,3,0⟩] else []
      else
        if k = 242165 then [⟨4,3,4,0,4,0,0,2⟩,⟨4,3,4,2,0,0,4,0⟩] else []
    else
      if k < 242175 then
        if k = 242167 then [⟨4,4,2,3,0,0,4,0⟩] else []
      else
        if k = 242175 then [⟨3,5,3,3,0,0,0,3⟩] else []

def index1775Part65 (k : ℕ) : List Row :=
  if k < 243160 then
    if k < 242183 then
      if k < 242179 then
        if k = 242177 then [⟨4,4,4,0,0,3,0,2⟩] else []
      else
        if k = 242179 then [⟨4,4,2,4,0,0,0,3⟩] else []
    else
      if k < 243158 then
        if k = 242183 then [⟨4,4,4,0,2,0,0,3⟩] else []
      else
        if k = 243158 then [⟨4,0,4,4,3,2,0,0⟩] else []
  else
    if k < 243170 then
      if k < 243162 then
        if k = 243160 then [⟨2,4,3,4,0,4,0,0⟩] else []
      else
        if k = 243162 then [⟨3,2,4,4,0,4,0,0⟩,⟨3,4,0,4,4,2,0,0⟩] else []
    else
      if k < 243172 then
        if k = 243170 then [⟨5,0,3,3,3,3,0,0⟩] else []
      else
        if k = 243172 then [⟨2,4,4,4,0,0,3,0⟩] else []

def index1775Part66 (k : ℕ) : List Row :=
  if k < 243190 then
    if k < 243178 then
      if k < 243176 then
        if k = 243174 then [⟨4,2,4,0,3,4,0,0⟩] else []
      else
        if k = 243176 then [⟨3,3,3,5,0,0,3,0⟩] else []
    else
      if k < 243188 then
        if k = 243178 then [⟨4,4,0,2,3,4,0,0⟩] else []
      else
        if k = 243188 then [⟨4,4,0,4,2,0,3,0⟩] else []
  else
    if k < 243194 then
      if k < 243192 then
        if k = 243190 then [⟨3,4,4,0,4,0,0,2⟩,⟨3,4,4,2,0,0,4,0⟩] else []
      else
        if k = 243192 then [⟨4,4,2,0,4,0,3,0⟩] else []
    else
      if k < 243196 then
        if k = 243194 then [⟨4,4,0,4,3,0,0,2⟩,⟨5,3,0,3,3,0,3,0⟩] else []
      else
        if k = 243196 then [⟨4,4,3,0,0,4,2,0⟩] else []

def index1775Part67 (k : ℕ) : List Row :=
  if k < 244189 then
    if k < 243218 then
      if k < 243206 then
        if k = 243200 then [⟨4,4,3,0,2,0,4,0⟩] else []
      else
        if k = 243206 then [⟨5,3,3,0,0,3,3,0⟩] else []
    else
      if k < 244187 then
        if k = 243218 then [⟨5,3,3,0,3,0,0,3⟩] else []
      else
        if k = 244187 then [⟨2,3,4,4,0,4,0,0⟩] else []
  else
    if k < 244199 then
      if k < 244191 then
        if k = 244189 then [⟨4,0,4,3,4,2,0,0⟩] else []
      else
        if k = 244191 then [⟨2,4,4,0,4,3,0,0⟩,⟨4,0,4,4,2,3,0,0⟩] else []
    else
      if k < 244203 then
        if k = 244199 then [⟨3,3,3,3,0,5,0,0⟩] else []
      else
        if k = 244203 then [⟨4,3,0,4,2,4,0,0⟩] else []

def index1775Part68 (k : ℕ) : List Row :=
  if k < 244223 then
    if k < 244219 then
      if k < 244211 then
        if k = 244207 then [⟨4,3,0,4,4,0,2,0⟩,⟨4,3,2,0,4,4,0,0⟩] else []
      else
        if k = 244211 then [⟨3,3,5,0,3,0,3,0⟩] else []
    else
      if k < 244221 then
        if k = 244219 then [⟨4,4,0,4,0,3,2,0⟩] else []
      else
        if k = 244221 then [⟨4,2,4,3,0,0,4,0⟩] else []
  else
    if k < 244227 then
      if k < 244225 then
        if k = 244223 then [⟨4,3,2,4,0,0,4,0⟩,⟨4,3,4,0,0,4,2,0⟩] else []
      else
        if k = 244225 then [⟨4,4,0,3,4,0,0,2⟩] else []
    else
      if k < 244229 then
        if k = 244227 then [⟨4,3,4,0,2,0,4,0⟩] else []
      else
        if k = 244229 then [⟨3,3,5,3,0,0,0,3⟩] else []

def index1775Part69 (k : ℕ) : List Row :=
  if k < 245226 then
    if k < 245218 then
      if k < 244249 then
        if k = 244233 then [⟨4,2,4,4,0,0,0,3⟩] else []
      else
        if k = 244249 then [⟨4,4,4,0,0,2,0,3⟩] else []
    else
      if k < 245224 then
        if k = 245218 then [⟨4,0,3,4,4,2,0,0⟩] else []
      else
        if k = 245224 then [⟨2,4,4,0,3,4,0,0⟩] else []
  else
    if k < 245232 then
      if k < 245228 then
        if k = 245226 then [⟨3,3,3,0,5,3,0,0⟩] else []
      else
        if k = 245228 then [⟨3,4,0,4,2,4,0,0⟩,⟨4,0,4,4,3,0,2,0⟩] else []
    else
      if k < 245234 then
        if k = 245232 then [⟨3,4,0,4,4,0,2,0⟩,⟨3,4,2,0,4,4,0,0⟩] else []
      else
        if k = 245234 then [⟨4,2,3,0,4,4,0,0⟩] else []

def index1775Part70 (k : ℕ) : List Row :=
  if k < 245252 then
    if k < 245248 then
      if k < 245246 then
        if k = 245244 then [⟨3,5,0,3,3,0,3,0⟩] else []
      else
        if k = 245246 then [⟨4,2,4,0,4,0,3,0⟩] else []
    else
      if k < 245250 then
        if k = 245248 then [⟨3,4,2,4,0,0,4,0⟩,⟨3,4,4,0,0,4,2,0⟩] else []
      else
        if k = 245250 then [⟨4,2,3,4,0,0,4,0⟩,⟨4,4,0,2,4,0,3,0⟩] else []
  else
    if k < 245256 then
      if k < 245254 then
        if k = 245252 then [⟨3,4,4,0,2,0,4,0⟩] else []
      else
        if k = 245254 then [⟨4,4,0,4,0,2,3,0⟩] else []
    else
      if k < 245260 then
        if k = 245256 then [⟨3,5,3,0,0,3,3,0⟩] else []
      else
        if k = 245260 then [⟨4,4,2,0,3,0,4,0⟩] else []

def index1775Part71 (k : ℕ) : List Row :=
  if k < 245286 then
    if k < 245270 then
      if k < 245268 then
        if k = 245266 then [⟨4,4,3,0,0,2,4,0⟩] else []
      else
        if k = 245268 then [⟨3,5,3,0,3,0,0,3⟩] else []
    else
      if k < 245282 then
        if k = 245270 then [⟨4,4,3,0,0,4,0,2⟩] else []
      else
        if k = 245282 then [⟨4,4,4,0,0,0,3,2⟩] else []
  else
    if k < 246253 then
      if k < 246251 then
        if k = 245286 then [⟨4,4,3,2,0,0,0,4⟩] else []
      else
        if k = 246251 then [⟨3,3,0,5,3,3,0,0⟩] else []
    else
      if k < 246255 then
        if k = 246253 then [⟨4,0,4,2,4,3,0,0⟩] else []
      else
        if k = 246255 then [⟨4,0,4,3,2,4,0,0⟩] else []

def index1775Part72 (k : ℕ) : List Row :=
  if k < 246275 then
    if k < 246265 then
      if k < 246259 then
        if k = 246257 then [⟨4,2,0,4,4,3,0,0⟩] else []
      else
        if k = 246259 then [⟨4,0,4,3,4,0,2,0⟩] else []
    else
      if k < 246271 then
        if k = 246265 then [⟨4,3,0,2,4,4,0,0⟩] else []
      else
        if k = 246271 then [⟨2,4,4,3,0,0,4,0⟩] else []
  else
    if k < 246283 then
      if k < 246281 then
        if k = 246275 then [⟨5,0,3,3,3,0,3,0⟩] else []
      else
        if k = 246281 then [⟨4,3,0,4,4,0,0,2⟩] else []
    else
      if k < 246287 then
        if k = 246283 then [⟨2,4,4,4,0,0,0,3⟩,⟨4,4,0,3,0,4,2,0⟩] else []
      else
        if k = 246287 then [⟨3,3,3,5,0,0,0,3⟩,⟨4,4,0,3,2,0,4,0⟩] else []

def index1775Part73 (k : ℕ) : List Row :=
  if k < 246305 then
    if k < 246299 then
      if k < 246297 then
        if k = 246293 then [⟨4,3,4,0,0,2,4,0⟩,⟨4,4,0,4,0,3,0,2⟩,⟨5,3,0,3,0,3,3,0⟩] else []
      else
        if k = 246297 then [⟨4,3,4,0,0,4,0,2⟩] else []
    else
      if k < 246303 then
        if k = 246299 then [⟨4,4,0,4,2,0,0,3⟩] else []
      else
        if k = 246303 then [⟨4,4,2,0,4,0,0,3⟩] else []
  else
    if k < 246315 then
      if k < 246313 then
        if k = 246305 then [⟨5,3,0,3,3,0,0,3⟩] else []
      else
        if k = 246313 then [⟨4,3,4,2,0,0,0,4⟩] else []
    else
      if k < 246317 then
        if k = 246315 then [⟨4,4,2,3,0,0,0,4⟩] else []
      else
        if k = 246317 then [⟨5,3,3,0,0,3,0,3⟩] else []

def index1775Part74 (k : ℕ) : List Row :=
  if k < 247284 then
    if k < 247270 then
      if k < 247258 then
        if k = 246319 then [⟨4,4,4,0,0,0,2,3⟩] else []
      else
        if k = 247258 then [⟨0,4,4,4,3,2,0,0⟩] else []
    else
      if k < 247274 then
        if k = 247270 then [⟨3,0,4,4,4,2,0,0⟩] else []
      else
        if k = 247274 then [⟨3,0,5,3,3,3,0,0⟩] else []
  else
    if k < 247288 then
      if k < 247286 then
        if k = 247284 then [⟨2,4,3,0,4,4,0,0⟩,⟨4,0,3,4,2,4,0,0⟩] else []
      else
        if k = 247286 then [⟨3,2,4,0,4,4,0,0⟩,⟨4,0,4,2,3,4,0,0⟩] else []
    else
      if k < 247290 then
        if k = 247288 then [⟨4,0,3,4,4,0,2,0⟩] else []
      else
        if k = 247290 then [⟨3,4,0,2,4,4,0,0⟩,⟨4,2,0,4,3,4,0,0⟩] else []

def index1775Part75 (k : ℕ) : List Row :=
  if k < 247306 then
    if k < 247300 then
      if k < 247296 then
        if k = 247292 then [⟨3,3,3,0,3,5,0,0⟩] else []
      else
        if k = 247296 then [⟨2,4,4,0,4,0,3,0⟩,⟨4,0,4,4,2,0,3,0⟩] else []
    else
      if k < 247302 then
        if k = 247300 then [⟨2,4,3,4,0,0,4,0⟩] else []
      else
        if k = 247302 then [⟨3,2,4,4,0,0,4,0⟩,⟨4,0,4,4,3,0,0,2⟩] else []
  else
    if k < 247314 then
      if k < 247310 then
        if k = 247306 then [⟨3,4,0,4,4,0,0,2⟩] else []
      else
        if k = 247310 then [⟨3,3,5,0,0,3,3,0⟩] else []
    else
      if k < 247318 then
        if k = 247314 then [⟨4,2,4,0,3,0,4,0⟩] else []
      else
        if k = 247318 then [⟨3,4,4,0,0,2,4,0⟩,⟨4,4,0,2,3,0,4,0⟩] else []

def index1775Part76 (k : ℕ) : List Row :=
  if k < 248289 then
    if k < 247338 then
      if k < 247324 then
        if k = 247322 then [⟨3,3,5,0,3,0,0,3⟩,⟨3,4,4,0,0,4,0,2⟩] else []
      else
        if k = 247324 then [⟨4,4,2,0,0,4,3,0⟩] else []
    else
      if k < 247348 then
        if k = 247338 then [⟨3,4,4,2,0,0,0,4⟩] else []
      else
        if k = 247348 then [⟨4,4,3,0,2,0,0,4⟩] else []
  else
    if k < 248295 then
      if k < 248291 then
        if k = 248289 then [⟨0,4,4,3,4,2,0,0⟩] else []
      else
        if k = 248291 then [⟨0,4,4,4,2,3,0,0⟩] else []
    else
      if k < 248307 then
        if k = 248295 then [⟨0,5,3,3,3,3,0,0⟩] else []
      else
        if k = 248307 then [⟨2,4,0,4,4,3,0,0⟩] else []

def index1775Part77 (k : ℕ) : List Row :=
  if k < 248331 then
    if k < 248321 then
      if k < 248313 then
        if k = 248311 then [⟨2,3,4,0,4,4,0,0⟩,⟨4,0,2,4,4,3,0,0⟩] else []
      else
        if k = 248313 then [⟨3,3,0,3,5,3,0,0⟩] else []
    else
      if k < 248327 then
        if k = 248321 then [⟨4,2,0,3,4,4,0,0⟩] else []
      else
        if k = 248327 then [⟨2,3,4,4,0,0,4,0⟩,⟨4,0,4,4,0,3,2,0⟩] else []
  else
    if k < 248339 then
      if k < 248333 then
        if k = 248331 then [⟨3,3,3,0,5,0,3,0⟩] else []
      else
        if k = 248333 then [⟨4,0,4,3,4,0,0,2⟩] else []
    else
      if k < 248343 then
        if k = 248339 then [⟨4,3,0,4,0,4,2,0⟩] else []
      else
        if k = 248343 then [⟨3,5,0,3,0,3,3,0⟩,⟨4,3,0,4,2,0,4,0⟩,⟨4,4,0,0,4,3,2,0⟩] else []

def index1775Part78 (k : ℕ) : List Row :=
  if k < 248359 then
    if k < 248355 then
      if k < 248353 then
        if k = 248347 then [⟨4,3,2,0,4,0,4,0⟩] else []
      else
        if k = 248353 then [⟨4,4,0,3,0,2,4,0⟩] else []
    else
      if k < 248357 then
        if k = 248355 then [⟨3,5,0,3,3,0,0,3⟩] else []
      else
        if k = 248357 then [⟨4,2,4,0,4,0,0,3⟩,⟨4,4,0,3,0,4,0,2⟩] else []
  else
    if k < 248365 then
      if k < 248361 then
        if k = 248359 then [⟨4,4,2,0,0,3,4,0⟩] else []
      else
        if k = 248361 then [⟨4,4,0,2,4,0,0,3⟩] else []
    else
      if k < 248367 then
        if k = 248365 then [⟨4,4,0,4,0,2,0,3⟩] else []
      else
        if k = 248367 then [⟨3,5,3,0,0,3,0,3⟩] else []

def index1775Part79 (k : ℕ) : List Row :=
  if k < 249328 then
    if k < 248375 then
      if k < 248371 then
        if k = 248369 then [⟨4,2,4,3,0,0,0,4⟩] else []
      else
        if k = 248371 then [⟨4,3,2,4,0,0,0,4⟩] else []
    else
      if k < 249318 then
        if k = 248375 then [⟨4,3,4,0,2,0,0,4⟩] else []
      else
        if k = 249318 then [⟨0,4,3,4,4,2,0,0⟩] else []
  else
    if k < 249336 then
      if k < 249332 then
        if k = 249328 then [⟨0,4,4,4,3,0,2,0⟩] else []
      else
        if k = 249332 then [⟨3,0,3,5,3,3,0,0⟩] else []
    else
      if k < 249340 then
        if k = 249336 then [⟨3,0,4,4,2,4,0,0⟩] else []
      else
        if k = 249340 then [⟨2,4,0,4,3,4,0,0⟩,⟨3,0,4,4,4,0,2,0⟩] else []

def index1775Part80 (k : ℕ) : List Row :=
  if k < 249362 then
    if k < 249356 then
      if k < 249346 then
        if k = 249344 then [⟨4,0,2,4,3,4,0,0⟩] else []
      else
        if k = 249346 then [⟨4,0,3,2,4,4,0,0⟩] else []
    else
      if k < 249358 then
        if k = 249356 then [⟨3,3,0,5,3,0,3,0⟩] else []
      else
        if k = 249358 then [⟨4,0,4,2,4,0,3,0⟩] else []
  else
    if k < 249368 then
      if k < 249364 then
        if k = 249362 then [⟨4,0,3,4,4,0,0,2⟩,⟨4,0,4,4,0,2,3,0⟩,⟨4,2,0,4,4,0,3,0⟩] else []
      else
        if k = 249364 then [⟨2,4,4,0,3,0,4,0⟩,⟨3,4,0,4,0,4,2,0⟩] else []
    else
      if k < 249372 then
        if k = 249368 then [⟨3,4,0,4,2,0,4,0⟩] else []
      else
        if k = 249372 then [⟨3,4,2,0,4,0,4,0⟩] else []

def index1775Part81 (k : ℕ) : List Row :=
  if k < 249386 then
    if k < 249378 then
      if k < 249376 then
        if k = 249374 then [⟨3,3,3,3,0,0,5,0⟩,⟨4,2,3,0,4,0,4,0⟩,⟨5,0,3,3,0,3,3,0⟩] else []
      else
        if k = 249376 then [⟨4,4,0,0,3,4,2,0⟩] else []
    else
      if k < 249382 then
        if k = 249378 then [⟨4,2,4,0,0,4,3,0⟩,⟨4,4,0,0,4,2,3,0⟩] else []
      else
        if k = 249382 then [⟨4,4,0,2,0,4,3,0⟩] else []
  else
    if k < 249398 then
      if k < 249396 then
        if k = 249386 then [⟨5,0,3,3,3,0,0,3⟩,⟨5,3,0,0,3,3,3,0⟩] else []
      else
        if k = 249396 then [⟨3,4,2,4,0,0,0,4⟩] else []
    else
      if k < 249400 then
        if k = 249398 then [⟨4,2,3,4,0,0,0,4⟩,⟨4,4,0,4,0,0,3,2⟩] else []
      else
        if k = 249400 then [⟨3,4,4,0,2,0,0,4⟩] else []

def index1775Part82 (k : ℕ) : List Row :=
  if k < 249422 then
    if k < 249410 then
      if k < 249408 then
        if k = 249404 then [⟨5,3,0,3,0,3,0,3⟩] else []
      else
        if k = 249408 then [⟨4,4,2,0,3,0,0,4⟩] else []
    else
      if k < 249414 then
        if k = 249410 then [⟨4,4,3,0,0,0,4,2⟩] else []
      else
        if k = 249414 then [⟨4,4,3,0,0,2,0,4⟩] else []
  else
    if k < 250349 then
      if k < 250345 then
        if k = 249422 then [⟨5,3,3,0,0,0,3,3⟩] else []
      else
        if k = 250345 then [⟨0,3,4,4,4,2,0,0⟩] else []
    else
      if k < 250353 then
        if k = 250349 then [⟨0,3,5,3,3,3,0,0⟩] else []
      else
        if k = 250353 then [⟨0,4,4,2,4,3,0,0⟩] else []

def index1775Part83 (k : ℕ) : List Row :=
  if k < 250379 then
    if k < 250371 then
      if k < 250359 then
        if k = 250355 then [⟨0,4,4,3,2,4,0,0⟩] else []
      else
        if k = 250359 then [⟨0,4,4,3,4,0,2,0⟩] else []
    else
      if k < 250375 then
        if k = 250371 then [⟨2,4,0,3,4,4,0,0⟩] else []
      else
        if k = 250375 then [⟨4,0,2,3,4,4,0,0⟩] else []
  else
    if k < 250395 then
      if k < 250391 then
        if k = 250379 then [⟨3,0,5,3,3,0,3,0⟩,⟨3,3,0,3,3,5,0,0⟩] else []
      else
        if k = 250391 then [⟨4,0,4,3,0,4,2,0⟩] else []
    else
      if k < 250401 then
        if k = 250395 then [⟨4,0,4,3,2,0,4,0⟩] else []
      else
        if k = 250401 then [⟨4,0,4,4,0,3,0,2⟩] else []

def index1775Part84 (k : ℕ) : List Row :=
  if k < 250417 then
    if k < 250409 then
      if k < 250407 then
        if k = 250405 then [⟨4,3,0,2,4,0,4,0⟩] else []
      else
        if k = 250407 then [⟨2,4,4,0,4,0,0,3⟩,⟨4,0,4,4,2,0,0,3⟩] else []
    else
      if k < 250413 then
        if k = 250409 then [⟨4,3,0,4,0,2,4,0⟩] else []
      else
        if k = 250413 then [⟨4,2,4,0,0,3,4,0⟩,⟨4,3,0,4,0,4,0,2⟩] else []
  else
    if k < 250421 then
      if k < 250419 then
        if k = 250417 then [⟨4,4,0,0,4,3,0,2⟩,⟨4,4,0,2,0,3,4,0⟩] else []
      else
        if k = 250419 then [⟨2,4,4,3,0,0,0,4⟩] else []
    else
      if k < 250435 then
        if k = 250421 then [⟨3,3,5,0,0,3,0,3⟩] else []
      else
        if k = 250435 then [⟨4,4,0,3,2,0,0,4⟩,⟨4,4,0,4,0,0,2,3⟩,⟨4,4,2,0,0,4,0,3⟩] else []

def index1775Part85 (k : ℕ) : List Row :=
  if k < 251388 then
    if k < 251384 then
      if k < 250441 then
        if k = 250437 then [⟨4,3,4,0,0,0,4,2⟩] else []
      else
        if k = 250441 then [⟨4,3,4,0,0,2,0,4⟩] else []
    else
      if k < 251386 then
        if k = 251384 then [⟨0,4,3,4,2,4,0,0⟩] else []
      else
        if k = 251386 then [⟨0,4,4,2,3,4,0,0⟩] else []
  else
    if k < 251396 then
      if k < 251394 then
        if k = 251388 then [⟨0,4,3,4,4,0,2,0⟩] else []
      else
        if k = 251394 then [⟨3,0,3,3,5,3,0,0⟩] else []
    else
      if k < 251398 then
        if k = 251396 then [⟨0,4,4,4,2,0,3,0⟩] else []
      else
        if k = 251398 then [⟨3,0,4,2,4,4,0,0⟩] else []

def index1775Part86 (k : ℕ) : List Row :=
  if k < 251416 then
    if k < 251412 then
      if k < 251402 then
        if k = 251400 then [⟨0,5,3,3,3,0,3,0⟩] else []
      else
        if k = 251402 then [⟨0,4,4,4,3,0,0,2⟩,⟨3,2,0,4,4,4,0,0⟩] else []
    else
      if k < 251414 then
        if k = 251412 then [⟨2,4,0,4,4,0,3,0⟩] else []
      else
        if k = 251414 then [⟨3,0,4,4,4,0,0,2⟩] else []
  else
    if k < 251420 then
      if k < 251418 then
        if k = 251416 then [⟨4,0,2,4,4,0,3,0⟩] else []
      else
        if k = 251418 then [⟨3,3,0,3,5,0,3,0⟩] else []
    else
      if k < 251424 then
        if k = 251420 then [⟨4,0,3,4,0,4,2,0⟩] else []
      else
        if k = 251424 then [⟨2,4,3,0,4,0,4,0⟩,⟨4,0,3,4,2,0,4,0⟩] else []

def index1775Part87 (k : ℕ) : List Row :=
  if k < 251436 then
    if k < 251430 then
      if k < 251428 then
        if k = 251426 then [⟨3,2,4,0,4,0,4,0⟩,⟨4,0,4,2,3,0,4,0⟩] else []
      else
        if k = 251428 then [⟨2,4,4,0,0,4,3,0⟩] else []
    else
      if k < 251434 then
        if k = 251430 then [⟨3,4,0,2,4,0,4,0⟩,⟨4,2,0,4,3,0,4,0⟩] else []
      else
        if k = 251434 then [⟨3,4,0,4,0,2,4,0⟩] else []
  else
    if k < 251442 then
      if k < 251438 then
        if k = 251436 then [⟨3,5,0,0,3,3,3,0⟩] else []
      else
        if k = 251438 then [⟨3,4,0,4,0,4,0,2⟩] else []
    else
      if k < 251444 then
        if k = 251442 then [⟨3,3,3,0,5,0,0,3⟩] else []
      else
        if k = 251444 then [⟨4,4,0,0,2,4,3,0⟩] else []

def index1775Part88 (k : ℕ) : List Row :=
  if k < 251462 then
    if k < 251450 then
      if k < 251448 then
        if k = 251446 then [⟨4,4,0,0,3,2,4,0⟩] else []
      else
        if k = 251448 then [⟨2,4,3,4,0,0,0,4⟩] else []
    else
      if k < 251454 then
        if k = 251450 then [⟨3,2,4,4,0,0,0,4⟩,⟨4,4,0,0,3,4,0,2⟩] else []
      else
        if k = 251454 then [⟨3,5,0,3,0,3,0,3⟩] else []
  else
    if k < 251472 then
      if k < 251466 then
        if k = 251462 then [⟨3,4,4,0,0,0,4,2⟩,⟨4,2,4,0,3,0,0,4⟩] else []
      else
        if k = 251466 then [⟨3,4,4,0,0,2,0,4⟩,⟨4,4,0,2,3,0,0,4⟩] else []
    else
      if k < 251484 then
        if k = 251472 then [⟨3,5,3,0,0,0,3,3⟩] else []
      else
        if k = 251484 then [⟨4,4,3,0,0,0,2,4⟩] else []

def index1775Part89 (k : ℕ) : List Row :=
  if k < 252433 then
    if k < 252415 then
      if k < 252411 then
        if k = 252407 then [⟨0,3,3,5,3,3,0,0⟩] else []
      else
        if k = 252411 then [⟨0,3,4,4,2,4,0,0⟩,⟨0,4,2,4,4,3,0,0⟩] else []
    else
      if k < 252427 then
        if k = 252415 then [⟨0,3,4,4,4,0,2,0⟩,⟨2,0,4,4,4,3,0,0⟩] else []
      else
        if k = 252427 then [⟨0,4,4,4,0,3,2,0⟩,⟨2,3,0,4,4,4,0,0⟩] else []
  else
    if k < 252451 then
      if k < 252437 then
        if k = 252433 then [⟨0,4,4,3,4,0,0,2⟩] else []
      else
        if k = 252437 then [⟨3,0,3,5,3,0,3,0⟩] else []
    else
      if k < 252455 then
        if k = 252451 then [⟨2,3,4,0,4,0,4,0⟩,⟨4,0,4,0,4,3,2,0⟩] else []
      else
        if k = 252455 then [⟨3,3,0,5,0,3,3,0⟩] else []

def index1775Part90 (k : ℕ) : List Row :=
  if k < 252469 then
    if k < 252465 then
      if k < 252463 then
        if k = 252461 then [⟨4,0,4,3,0,2,4,0⟩,⟨4,2,0,3,4,0,4,0⟩] else []
      else
        if k = 252463 then [⟨2,4,4,0,0,3,4,0⟩,⟨4,3,0,0,4,4,2,0⟩] else []
    else
      if k < 252467 then
        if k = 252465 then [⟨4,0,4,3,0,4,0,2⟩] else []
      else
        if k = 252467 then [⟨3,3,0,5,3,0,0,3⟩,⟨3,3,3,0,3,0,5,0⟩,⟨5,0,3,0,3,3,3,0⟩] else []
  else
    if k < 252475 then
      if k < 252473 then
        if k = 252469 then [⟨4,0,4,2,4,0,0,3⟩] else []
      else
        if k = 252473 then [⟨4,0,4,4,0,2,0,3⟩,⟨4,2,0,4,4,0,0,3⟩] else []
    else
      if k < 252479 then
        if k = 252475 then [⟨2,3,4,4,0,0,0,4⟩] else []
      else
        if k = 252479 then [⟨4,3,2,0,0,4,4,0⟩,⟨4,4,0,0,2,3,4,0⟩] else []

def index1775Part91 (k : ℕ) : List Row :=
  if k < 252495 then
    if k < 252491 then
      if k < 252489 then
        if k = 252485 then [⟨5,0,3,3,0,3,0,3⟩] else []
      else
        if k = 252489 then [⟨4,2,4,0,0,4,0,3⟩,⟨4,4,0,0,4,2,0,3⟩] else []
    else
      if k < 252493 then
        if k = 252491 then [⟨4,3,0,4,2,0,0,4⟩] else []
      else
        if k = 252493 then [⟨4,4,0,2,0,4,0,3⟩] else []
  else
    if k < 252501 then
      if k < 252497 then
        if k = 252495 then [⟨4,3,2,0,4,0,0,4⟩] else []
      else
        if k = 252497 then [⟨4,4,0,3,0,0,4,2⟩,⟨5,3,0,0,3,3,0,3⟩] else []
    else
      if k < 252507 then
        if k = 252501 then [⟨4,4,0,3,0,2,0,4⟩] else []
      else
        if k = 252507 then [⟨4,4,2,0,0,3,0,4⟩] else []

def index1775Part92 (k : ℕ) : List Row :=
  if k < 253448 then
    if k < 253444 then
      if k < 252511 then
        if k = 252509 then [⟨5,3,0,3,0,0,3,3⟩] else []
      else
        if k = 252511 then [⟨4,3,4,0,0,0,2,4⟩] else []
    else
      if k < 253446 then
        if k = 253444 then [⟨0,4,2,4,3,4,0,0⟩] else []
      else
        if k = 253446 then [⟨0,4,3,2,4,4,0,0⟩] else []
  else
    if k < 253456 then
      if k < 253454 then
        if k = 253448 then [⟨2,0,4,4,3,4,0,0⟩] else []
      else
        if k = 253454 then [⟨0,3,5,3,3,0,3,0⟩] else []
    else
      if k < 253458 then
        if k = 253456 then [⟨3,0,2,4,4,4,0,0⟩] else []
      else
        if k = 253458 then [⟨0,4,4,2,4,0,3,0⟩] else []

def index1775Part93 (k : ℕ) : List Row :=
  if k < 253478 then
    if k < 253472 then
      if k < 253462 then
        if k = 253460 then [⟨3,0,3,3,3,5,0,0⟩] else []
      else
        if k = 253462 then [⟨0,4,3,4,4,0,0,2⟩,⟨0,4,4,4,0,2,3,0⟩] else []
    else
      if k < 253476 then
        if k = 253472 then [⟨3,0,4,4,0,4,2,0⟩] else []
      else
        if k = 253476 then [⟨3,0,4,4,2,0,4,0⟩] else []
  else
    if k < 253484 then
      if k < 253480 then
        if k = 253478 then [⟨3,0,5,3,0,3,3,0⟩] else []
      else
        if k = 253480 then [⟨2,4,0,4,3,0,4,0⟩] else []
    else
      if k < 253486 then
        if k = 253484 then [⟨4,0,2,4,3,0,4,0⟩,⟨4,0,4,0,3,4,2,0⟩] else []
      else
        if k = 253486 then [⟨4,0,3,2,4,0,4,0⟩,⟨4,0,4,0,4,2,3,0⟩] else []

def index1775Part94 (k : ℕ) : List Row :=
  if k < 253504 then
    if k < 253494 then
      if k < 253490 then
        if k = 253488 then [⟨3,4,0,0,4,4,2,0⟩] else []
      else
        if k = 253490 then [⟨3,0,5,3,3,0,0,3⟩,⟨4,0,3,4,0,2,4,0⟩,⟨4,0,4,2,0,4,3,0⟩] else []
    else
      if k < 253496 then
        if k = 253494 then [⟨4,0,3,4,0,4,0,2⟩,⟨4,2,0,4,0,4,3,0⟩] else []
      else
        if k = 253496 then [⟨3,3,3,0,0,5,3,0⟩] else []
  else
    if k < 253512 then
      if k < 253506 then
        if k = 253504 then [⟨3,4,2,0,0,4,4,0⟩] else []
      else
        if k = 253506 then [⟨4,0,4,4,0,0,3,2⟩,⟨4,2,3,0,0,4,4,0⟩] else []
    else
      if k < 253516 then
        if k = 253512 then [⟨2,4,4,0,3,0,0,4⟩] else []
      else
        if k = 253516 then [⟨3,4,0,4,2,0,0,4⟩] else []

def index1775Part95 (k : ℕ) : List Row :=
  if k < 254465 then
    if k < 253526 then
      if k < 253522 then
        if k = 253520 then [⟨3,4,2,0,4,0,0,4⟩] else []
      else
        if k = 253522 then [⟨4,2,3,0,4,0,0,4⟩,⟨4,4,0,0,4,0,3,2⟩] else []
    else
      if k < 253536 then
        if k = 253526 then [⟨3,3,5,0,0,0,3,3⟩] else []
      else
        if k = 253536 then [⟨3,4,4,0,0,0,2,4⟩] else []
  else
    if k < 254473 then
      if k < 254469 then
        if k = 254465 then [⟨0,2,4,4,4,3,0,0⟩] else []
      else
        if k = 254469 then [⟨0,3,3,3,5,3,0,0⟩] else []
    else
      if k < 254475 then
        if k = 254473 then [⟨0,3,4,2,4,4,0,0⟩] else []
      else
        if k = 254475 then [⟨0,4,2,3,4,4,0,0⟩] else []

def index1775Part96 (k : ℕ) : List Row :=
  if k < 254499 then
    if k < 254491 then
      if k < 254489 then
        if k = 254479 then [⟨2,0,4,3,4,4,0,0⟩] else []
      else
        if k = 254489 then [⟨0,3,4,4,4,0,0,2⟩] else []
    else
      if k < 254495 then
        if k = 254491 then [⟨0,4,4,3,0,4,2,0⟩] else []
      else
        if k = 254495 then [⟨0,4,4,3,2,0,4,0⟩] else []
  else
    if k < 254507 then
      if k < 254501 then
        if k = 254499 then [⟨0,5,3,3,0,3,3,0⟩,⟨3,0,3,3,5,0,3,0⟩] else []
      else
        if k = 254501 then [⟨0,4,4,4,0,3,0,2⟩] else []
    else
      if k < 254511 then
        if k = 254507 then [⟨0,4,4,4,2,0,0,3⟩] else []
      else
        if k = 254511 then [⟨0,5,3,3,3,0,0,3⟩,⟨2,4,0,3,4,0,4,0⟩] else []

def index1775Part97 (k : ℕ) : List Row :=
  if k < 254529 then
    if k < 254525 then
      if k < 254523 then
        if k = 254515 then [⟨4,0,2,3,4,0,4,0⟩] else []
      else
        if k = 254523 then [⟨2,4,0,4,4,0,0,3⟩] else []
    else
      if k < 254527 then
        if k = 254525 then [⟨4,0,4,0,4,3,0,2⟩,⟨4,0,4,2,0,3,4,0⟩] else []
      else
        if k = 254527 then [⟨4,0,2,4,4,0,0,3⟩] else []
  else
    if k < 254537 then
      if k < 254533 then
        if k = 254529 then [⟨3,3,0,3,5,0,0,3⟩,⟨4,2,0,4,0,3,4,0⟩] else []
      else
        if k = 254533 then [⟨4,3,0,0,4,2,4,0⟩] else []
    else
      if k < 254539 then
        if k = 254537 then [⟨4,3,0,0,4,4,0,2⟩,⟨4,3,0,2,0,4,4,0⟩] else []
      else
        if k = 254539 then [⟨2,4,4,0,0,4,0,3⟩] else []

def index1775Part98 (k : ℕ) : List Row :=
  if k < 254557 then
    if k < 254553 then
      if k < 254547 then
        if k = 254543 then [⟨4,0,4,3,2,0,0,4⟩,⟨4,0,4,4,0,0,2,3⟩] else []
      else
        if k = 254547 then [⟨3,5,0,0,3,3,0,3⟩] else []
    else
      if k < 254555 then
        if k = 254553 then [⟨4,3,0,2,4,0,0,4⟩,⟨4,3,0,4,0,0,4,2⟩] else []
      else
        if k = 254555 then [⟨4,4,0,0,2,4,0,3⟩] else []
  else
    if k < 254561 then
      if k < 254559 then
        if k = 254557 then [⟨4,3,0,4,0,2,0,4⟩] else []
      else
        if k = 254559 then [⟨3,3,3,3,0,0,0,5⟩,⟨3,5,0,3,0,0,3,3⟩,⟨4,4,0,0,4,0,2,3⟩] else []
    else
      if k < 254565 then
        if k = 254561 then [⟨4,2,4,0,0,3,0,4⟩] else []
      else
        if k = 254565 then [⟨4,4,0,2,0,3,0,4⟩] else []

def index1775Part99 (k : ℕ) : List Row :=
  if k < 255512 then
    if k < 255498 then
      if k < 254575 then
        if k = 254571 then [⟨4,4,0,3,0,0,2,4⟩] else []
      else
        if k = 254575 then [⟨4,4,2,0,0,0,4,3⟩] else []
    else
      if k < 255508 then
        if k = 255498 then [⟨0,2,4,4,3,4,0,0⟩] else []
      else
        if k = 255508 then [⟨2,0,3,4,4,4,0,0⟩] else []
  else
    if k < 255520 then
      if k < 255516 then
        if k = 255512 then [⟨0,3,3,5,3,0,3,0⟩] else []
      else
        if k = 255516 then [⟨0,4,2,4,4,0,3,0⟩] else []
    else
      if k < 255524 then
        if k = 255520 then [⟨0,4,3,4,0,4,2,0⟩,⟨2,0,4,4,4,0,3,0⟩] else []
      else
        if k = 255524 then [⟨0,4,3,4,2,0,4,0⟩] else []

def index1775Part100 (k : ℕ) : List Row :=
  if k < 255544 then
    if k < 255538 then
      if k < 255536 then
        if k = 255526 then [⟨0,4,4,2,3,0,4,0⟩] else []
      else
        if k = 255536 then [⟨3,0,3,5,0,3,3,0⟩] else []
    else
      if k < 255542 then
        if k = 255538 then [⟨3,0,4,2,4,0,4,0⟩] else []
      else
        if k = 255542 then [⟨3,0,4,4,0,2,4,0⟩,⟨3,2,0,4,4,0,4,0⟩] else []
  else
    if k < 255548 then
      if k < 255546 then
        if k = 255544 then [⟨2,4,0,4,0,4,3,0⟩,⟨4,0,3,0,4,4,2,0⟩] else []
      else
        if k = 255546 then [⟨3,0,4,4,0,4,0,2⟩] else []
    else
      if k < 255552 then
        if k = 255548 then [⟨3,0,3,5,3,0,0,3⟩,⟨4,0,2,4,0,4,3,0⟩] else []
      else
        if k = 255552 then [⟨4,0,4,0,2,4,3,0⟩] else []

def index1775Part101 (k : ℕ) : List Row :=
  if k < 255566 then
    if k < 255558 then
      if k < 255556 then
        if k = 255554 then [⟨3,3,0,3,3,0,5,0⟩,⟨4,0,4,0,3,2,4,0⟩,⟨5,0,0,3,3,3,3,0⟩] else []
      else
        if k = 255556 then [⟨2,4,3,0,0,4,4,0⟩] else []
    else
      if k < 255562 then
        if k = 255558 then [⟨3,2,4,0,0,4,4,0⟩,⟨3,4,0,0,4,2,4,0⟩,⟨4,0,4,0,3,4,0,2⟩] else []
      else
        if k = 255562 then [⟨3,4,0,0,4,4,0,2⟩,⟨3,4,0,2,0,4,4,0⟩] else []
  else
    if k < 255574 then
      if k < 255572 then
        if k = 255566 then [⟨3,3,0,5,0,3,0,3⟩,⟨3,3,3,0,0,3,5,0⟩] else []
      else
        if k = 255572 then [⟨2,4,3,0,4,0,0,4⟩,⟨4,0,3,4,2,0,0,4⟩] else []
    else
      if k < 255578 then
        if k = 255574 then [⟨3,2,4,0,4,0,0,4⟩,⟨4,0,4,2,3,0,0,4⟩] else []
      else
        if k = 255578 then [⟨3,4,0,2,4,0,0,4⟩,⟨3,4,0,4,0,0,4,2⟩,⟨4,2,0,4,3,0,0,4⟩,⟨5,0,3,0,3,3,0,3⟩] else []

def index1775Part102 (k : ℕ) : List Row :=
  if k < 255612 then
    if k < 255594 then
      if k < 255590 then
        if k = 255582 then [⟨3,4,0,4,0,2,0,4⟩] else []
      else
        if k = 255590 then [⟨4,4,0,0,3,0,4,2⟩,⟨5,0,3,3,0,0,3,3⟩] else []
    else
      if k < 255602 then
        if k = 255594 then [⟨4,4,0,0,3,2,0,4⟩] else []
      else
        if k = 255602 then [⟨5,3,0,0,3,0,3,3⟩] else []
  else
    if k < 256531 then
      if k < 256529 then
        if k = 255612 then [⟨4,4,2,0,0,0,3,4⟩] else []
      else
        if k = 256529 then [⟨0,2,4,3,4,4,0,0⟩] else []
    else
      if k < 256535 then
        if k = 256531 then [⟨0,3,2,4,4,4,0,0⟩] else []
      else
        if k = 256535 then [⟨0,3,3,3,3,5,0,0⟩] else []

def index1775Part103 (k : ℕ) : List Row :=
  if k < 256565 then
    if k < 256553 then
      if k < 256551 then
        if k = 256547 then [⟨0,3,4,4,0,4,2,0⟩] else []
      else
        if k = 256551 then [⟨0,3,4,4,2,0,4,0⟩,⟨0,4,4,0,4,3,2,0⟩] else []
    else
      if k < 256561 then
        if k = 256553 then [⟨0,3,5,3,0,3,3,0⟩] else []
      else
        if k = 256561 then [⟨0,4,4,3,0,2,4,0⟩] else []
  else
    if k < 256569 then
      if k < 256567 then
        if k = 256565 then [⟨0,3,5,3,3,0,0,3⟩,⟨0,4,4,3,0,4,0,2⟩] else []
      else
        if k = 256567 then [⟨2,3,0,4,4,0,4,0⟩,⟨4,0,0,4,4,3,2,0⟩] else []
    else
      if k < 256571 then
        if k = 256569 then [⟨0,4,4,2,4,0,0,3⟩] else []
      else
        if k = 256571 then [⟨3,0,5,0,3,3,3,0⟩] else []

def index1775Part104 (k : ℕ) : List Row :=
  if k < 256589 then
    if k < 256583 then
      if k < 256579 then
        if k = 256573 then [⟨0,4,4,4,0,2,0,3⟩] else []
      else
        if k = 256579 then [⟨2,4,0,4,0,3,4,0⟩] else []
    else
      if k < 256587 then
        if k = 256583 then [⟨2,3,4,0,0,4,4,0⟩,⟨3,3,0,3,0,5,3,0⟩,⟨4,0,2,4,0,3,4,0⟩] else []
      else
        if k = 256587 then [⟨4,0,4,0,2,3,4,0⟩] else []
  else
    if k < 256597 then
      if k < 256593 then
        if k = 256589 then [⟨3,0,5,3,0,3,0,3⟩] else []
      else
        if k = 256593 then [⟨4,2,0,3,0,4,4,0⟩] else []
    else
      if k < 256599 then
        if k = 256597 then [⟨4,0,4,0,4,2,0,3⟩] else []
      else
        if k = 256599 then [⟨2,3,4,0,4,0,0,4⟩,⟨4,3,0,0,2,4,4,0⟩] else []

def index1775Part105 (k : ℕ) : List Row :=
  if k < 256611 then
    if k < 256607 then
      if k < 256605 then
        if k = 256601 then [⟨4,0,4,2,0,4,0,3⟩] else []
      else
        if k = 256605 then [⟨4,0,4,3,0,0,4,2⟩,⟨4,2,0,4,0,4,0,3⟩] else []
    else
      if k < 256609 then
        if k = 256607 then [⟨3,3,3,0,0,5,0,3⟩] else []
      else
        if k = 256609 then [⟨4,0,4,3,0,2,0,4⟩,⟨4,2,0,3,4,0,0,4⟩] else []
  else
    if k < 256629 then
      if k < 256627 then
        if k = 256611 then [⟨2,4,4,0,0,3,0,4⟩] else []
      else
        if k = 256627 then [⟨4,3,0,4,0,0,2,4⟩,⟨4,3,2,0,0,4,0,4⟩,⟨4,4,0,0,2,3,0,4⟩] else []
    else
      if k < 256633 then
        if k = 256629 then [⟨4,2,4,0,0,0,4,3⟩] else []
      else
        if k = 256633 then [⟨4,4,0,2,0,0,4,3⟩] else []

def index1775Part106 (k : ℕ) : List Row :=
  if k < 257586 then
    if k < 257574 then
      if k < 257570 then
        if k = 257558 then [⟨0,2,3,4,4,4,0,0⟩] else []
      else
        if k = 257570 then [⟨0,2,4,4,4,0,3,0⟩] else []
    else
      if k < 257584 then
        if k = 257574 then [⟨0,3,3,3,5,0,3,0⟩] else []
      else
        if k = 257584 then [⟨0,4,2,4,3,0,4,0⟩,⟨0,4,4,0,3,4,2,0⟩] else []
  else
    if k < 257590 then
      if k < 257588 then
        if k = 257586 then [⟨0,4,3,2,4,0,4,0⟩,⟨0,4,4,0,4,2,3,0⟩] else []
      else
        if k = 257588 then [⟨2,0,4,4,3,0,4,0⟩] else []
    else
      if k < 257592 then
        if k = 257590 then [⟨0,4,3,4,0,2,4,0⟩,⟨0,4,4,2,0,4,3,0⟩] else []
      else
        if k = 257592 then [⟨0,5,3,0,3,3,3,0⟩] else []

def index1775Part107 (k : ℕ) : List Row :=
  if k < 257606 then
    if k < 257600 then
      if k < 257596 then
        if k = 257594 then [⟨0,4,3,4,0,4,0,2⟩] else []
      else
        if k = 257596 then [⟨3,0,2,4,4,0,4,0⟩,⟨3,0,4,0,4,4,2,0⟩] else []
    else
      if k < 257602 then
        if k = 257600 then [⟨4,0,0,4,3,4,2,0⟩] else []
      else
        if k = 257602 then [⟨4,0,0,4,4,2,3,0⟩] else []
  else
    if k < 257614 then
      if k < 257610 then
        if k = 257606 then [⟨0,4,4,4,0,0,3,2⟩] else []
      else
        if k = 257610 then [⟨0,5,3,3,0,3,0,3⟩,⟨3,0,3,3,5,0,0,3⟩,⟨3,3,0,0,5,3,3,0⟩] else []
    else
      if k < 257618 then
        if k = 257614 then [⟨4,0,3,0,4,2,4,0⟩] else []
      else
        if k = 257618 then [⟨4,0,3,0,4,4,0,2⟩,⟨4,0,3,2,0,4,4,0⟩,⟨4,2,0,0,4,4,3,0⟩] else []

def index1775Part108 (k : ℕ) : List Row :=
  if k < 257634 then
    if k < 257630 then
      if k < 257628 then
        if k = 257624 then [⟨3,0,4,4,2,0,0,4⟩,⟨3,4,0,0,2,4,4,0⟩] else []
      else
        if k = 257628 then [⟨2,4,0,4,3,0,0,4⟩] else []
    else
      if k < 257632 then
        if k = 257630 then [⟨4,0,4,0,4,0,3,2⟩] else []
      else
        if k = 257632 then [⟨4,0,2,4,3,0,0,4⟩] else []
  else
    if k < 257652 then
      if k < 257638 then
        if k = 257634 then [⟨4,0,3,2,4,0,0,4⟩,⟨4,0,3,4,0,0,4,2⟩] else []
      else
        if k = 257638 then [⟨4,0,3,4,0,2,0,4⟩] else []
    else
      if k < 257654 then
        if k = 257652 then [⟨3,3,3,0,3,0,0,5⟩,⟨3,4,0,4,0,0,2,4⟩,⟨3,4,2,0,0,4,0,4⟩,⟨3,5,0,0,3,0,3,3⟩] else []
      else
        if k = 257654 then [⟨4,2,3,0,0,4,0,4⟩,⟨4,4,0,0,0,4,3,2⟩] else []

def index1775Part109 (k : ℕ) : List Row :=
  if k < 258613 then
    if k < 257670 then
      if k < 257666 then
        if k = 257664 then [⟨4,4,0,0,3,0,2,4⟩] else []
      else
        if k = 257666 then [⟨4,2,4,0,0,0,3,4⟩] else []
    else
      if k < 258611 then
        if k = 257670 then [⟨4,4,0,2,0,0,3,4⟩] else []
      else
        if k = 258611 then [⟨0,3,3,5,0,3,3,0⟩] else []
  else
    if k < 258617 then
      if k < 258615 then
        if k = 258613 then [⟨0,3,4,2,4,0,4,0⟩] else []
      else
        if k = 258615 then [⟨0,4,2,3,4,0,4,0⟩] else []
    else
      if k < 258619 then
        if k = 258617 then [⟨0,3,4,4,0,2,4,0⟩] else []
      else
        if k = 258619 then [⟨2,0,4,3,4,0,4,0⟩] else []

def index1775Part110 (k : ℕ) : List Row :=
  if k < 258631 then
    if k < 258625 then
      if k < 258623 then
        if k = 258621 then [⟨0,3,4,4,0,4,0,2⟩] else []
      else
        if k = 258623 then [⟨0,3,3,5,3,0,0,3⟩] else []
    else
      if k < 258627 then
        if k = 258625 then [⟨0,4,4,0,4,3,0,2⟩,⟨0,4,4,2,0,3,4,0⟩] else []
      else
        if k = 258627 then [⟨0,4,2,4,4,0,0,3⟩] else []
  else
    if k < 258641 then
      if k < 258635 then
        if k = 258631 then [⟨2,0,4,4,4,0,0,3⟩,⟨4,0,0,3,4,4,2,0⟩] else []
      else
        if k = 258635 then [⟨3,0,3,3,3,0,5,0⟩] else []
    else
      if k < 258643 then
        if k = 258641 then [⟨4,0,0,4,4,3,0,2⟩] else []
      else
        if k = 258643 then [⟨0,4,4,3,2,0,0,4⟩,⟨0,4,4,4,0,0,2,3⟩,⟨2,4,0,3,0,4,4,0⟩] else []

def index1775Part111 (k : ℕ) : List Row :=
  if k < 258663 then
    if k < 258655 then
      if k < 258653 then
        if k = 258647 then [⟨3,0,3,5,0,3,0,3⟩,⟨4,0,2,3,0,4,4,0⟩] else []
      else
        if k = 258653 then [⟨3,3,0,3,0,3,5,0⟩,⟨4,2,0,0,4,3,4,0⟩] else []
    else
      if k < 258659 then
        if k = 258655 then [⟨2,4,0,4,0,4,0,3⟩] else []
      else
        if k = 258659 then [⟨2,4,0,3,4,0,0,4⟩,⟨4,0,2,4,0,4,0,3⟩] else []
  else
    if k < 258667 then
      if k < 258665 then
        if k = 258663 then [⟨4,0,2,3,4,0,0,4⟩,⟨4,0,4,0,2,4,0,3⟩] else []
      else
        if k = 258665 then [⟨5,0,0,3,3,3,0,3⟩] else []
    else
      if k < 258671 then
        if k = 258667 then [⟨4,0,4,0,4,0,2,3⟩] else []
      else
        if k = 258671 then [⟨3,3,0,5,0,0,3,3⟩] else []

def index1775Part112 (k : ℕ) : List Row :=
  if k < 258683 then
    if k < 258679 then
      if k < 258677 then
        if k = 258673 then [⟨4,0,4,2,0,3,0,4⟩] else []
      else
        if k = 258677 then [⟨4,2,0,4,0,3,0,4⟩,⟨4,3,0,0,4,0,4,2⟩] else []
    else
      if k < 258681 then
        if k = 258679 then [⟨2,4,4,0,0,0,4,3⟩,⟨4,0,4,3,0,0,2,4⟩] else []
      else
        if k = 258681 then [⟨4,3,0,0,4,2,0,4⟩] else []
  else
    if k < 258689 then
      if k < 258685 then
        if k = 258683 then [⟨5,0,3,0,3,0,3,3⟩] else []
      else
        if k = 258685 then [⟨4,3,0,2,0,4,0,4⟩] else []
    else
      if k < 258691 then
        if k = 258689 then [⟨4,4,0,0,0,3,4,2⟩] else []
      else
        if k = 258691 then [⟨4,4,0,0,0,4,2,3⟩] else []

def index1775Part113 (k : ℕ) : List Row :=
  if k < 259646 then
    if k < 259638 then
      if k < 258701 then
        if k = 258695 then [⟨4,4,0,0,2,0,4,3⟩] else []
      else
        if k = 258701 then [⟨5,3,0,0,0,3,3,3⟩] else []
    else
      if k < 259644 then
        if k = 259638 then [⟨0,2,4,4,3,0,4,0⟩] else []
      else
        if k = 259644 then [⟨0,4,3,0,4,4,2,0⟩] else []
  else
    if k < 259652 then
      if k < 259648 then
        if k = 259646 then [⟨0,3,5,0,3,3,3,0⟩] else []
      else
        if k = 259648 then [⟨0,4,2,4,0,4,3,0⟩,⟨2,0,3,4,4,0,4,0⟩] else []
    else
      if k < 259654 then
        if k = 259652 then [⟨0,4,4,0,2,4,3,0⟩,⟨2,0,4,4,0,4,3,0⟩] else []
      else
        if k = 259654 then [⟨0,4,4,0,3,2,4,0⟩] else []

def index1775Part114 (k : ℕ) : List Row :=
  if k < 259670 then
    if k < 259666 then
      if k < 259664 then
        if k = 259658 then [⟨0,4,4,0,3,4,0,2⟩] else []
      else
        if k = 259664 then [⟨0,3,5,3,0,3,0,3⟩,⟨3,0,3,3,0,5,3,0⟩] else []
    else
      if k < 259668 then
        if k = 259666 then [⟨3,0,4,0,4,2,4,0⟩] else []
      else
        if k = 259668 then [⟨2,4,0,0,4,4,3,0⟩,⟨4,0,0,4,2,4,3,0⟩] else []
  else
    if k < 259674 then
      if k < 259672 then
        if k = 259670 then [⟨3,0,4,0,4,4,0,2⟩,⟨3,0,4,2,0,4,4,0⟩,⟨4,0,0,4,3,2,4,0⟩] else []
      else
        if k = 259672 then [⟨0,4,3,4,2,0,0,4⟩,⟨4,0,2,0,4,4,3,0⟩] else []
    else
      if k < 259676 then
        if k = 259674 then [⟨0,4,4,2,3,0,0,4⟩,⟨3,2,0,4,0,4,4,0⟩,⟨4,0,0,4,3,4,0,2⟩] else []
      else
        if k = 259676 then [⟨3,3,0,0,3,5,3,0⟩] else []

def index1775Part115 (k : ℕ) : List Row :=
  if k < 259694 then
    if k < 259686 then
      if k < 259682 then
        if k = 259680 then [⟨4,0,3,0,2,4,4,0⟩] else []
      else
        if k = 259682 then [⟨3,0,5,0,3,3,0,3⟩] else []
    else
      if k < 259690 then
        if k = 259686 then [⟨3,0,4,2,4,0,0,4⟩,⟨3,0,4,4,0,0,4,2⟩,⟨4,2,0,0,3,4,4,0⟩] else []
      else
        if k = 259690 then [⟨3,0,4,4,0,2,0,4⟩,⟨3,2,0,4,4,0,0,4⟩] else []
  else
    if k < 259702 then
      if k < 259698 then
        if k = 259694 then [⟨3,0,5,3,0,0,3,3⟩,⟨3,3,0,3,0,5,0,3⟩] else []
      else
        if k = 259698 then [⟨4,0,4,0,3,0,4,2⟩] else []
    else
      if k < 259704 then
        if k = 259702 then [⟨3,4,0,0,4,0,4,2⟩,⟨4,0,4,0,3,2,0,4⟩] else []
      else
        if k = 259704 then [⟨2,4,3,0,0,4,0,4⟩] else []

def index1775Part116 (k : ℕ) : List Row :=
  if k < 259732 then
    if k < 259710 then
      if k < 259708 then
        if k = 259706 then [⟨3,2,4,0,0,4,0,4⟩,⟨3,4,0,0,4,2,0,4⟩] else []
      else
        if k = 259708 then [⟨4,0,3,4,0,0,2,4⟩] else []
    else
      if k < 259716 then
        if k = 259710 then [⟨3,4,0,2,0,4,0,4⟩] else []
      else
        if k = 259716 then [⟨2,4,4,0,0,0,3,4⟩] else []
  else
    if k < 260669 then
      if k < 260667 then
        if k = 259732 then [⟨4,4,0,0,2,0,3,4⟩] else []
      else
        if k = 260667 then [⟨0,4,0,4,4,3,2,0⟩] else []
    else
      if k < 260671 then
        if k = 260669 then [⟨0,2,4,3,4,0,4,0⟩] else []
      else
        if k = 260671 then [⟨0,3,2,4,4,0,4,0⟩,⟨0,3,4,0,4,4,2,0⟩] else []

def index1775Part117 (k : ℕ) : List Row :=
  if k < 260687 then
    if k < 260683 then
      if k < 260681 then
        if k = 260679 then [⟨0,5,0,3,3,3,3,0⟩] else []
      else
        if k = 260681 then [⟨0,2,4,4,4,0,0,3⟩] else []
    else
      if k < 260685 then
        if k = 260683 then [⟨0,4,2,4,0,3,4,0⟩] else []
      else
        if k = 260685 then [⟨0,3,3,3,5,0,0,3⟩] else []
  else
    if k < 260697 then
      if k < 260691 then
        if k = 260687 then [⟨0,4,4,0,2,3,4,0⟩,⟨2,0,4,4,0,3,4,0⟩] else []
      else
        if k = 260691 then [⟨3,0,3,0,5,3,3,0⟩] else []
    else
      if k < 260699 then
        if k = 260697 then [⟨0,4,4,0,4,2,0,3⟩] else []
      else
        if k = 260699 then [⟨0,3,4,4,2,0,0,4⟩,⟨2,3,0,4,0,4,4,0⟩] else []

def index1775Part118 (k : ℕ) : List Row :=
  if k < 260709 then
    if k < 260705 then
      if k < 260703 then
        if k = 260701 then [⟨0,4,4,2,0,4,0,3⟩,⟨4,0,0,3,4,2,4,0⟩] else []
      else
        if k = 260703 then [⟨0,5,3,0,3,3,0,3⟩,⟨2,4,0,0,4,3,4,0⟩,⟨4,0,0,4,2,3,4,0⟩] else []
    else
      if k < 260707 then
        if k = 260705 then [⟨0,4,4,3,0,0,4,2⟩,⟨4,0,0,3,4,4,0,2⟩] else []
      else
        if k = 260707 then [⟨4,0,2,0,4,3,4,0⟩] else []
  else
    if k < 260715 then
      if k < 260713 then
        if k = 260709 then [⟨0,4,4,3,0,2,0,4⟩] else []
      else
        if k = 260713 then [⟨4,0,0,4,4,2,0,3⟩] else []
    else
      if k < 260721 then
        if k = 260715 then [⟨0,5,3,3,0,0,3,3⟩,⟨2,3,0,4,4,0,0,4⟩] else []
      else
        if k = 260721 then [⟨3,3,0,0,5,3,0,3⟩] else []

def index1775Part119 (k : ℕ) : List Row :=
  if k < 260739 then
    if k < 260731 then
      if k < 260729 then
        if k = 260727 then [⟨2,4,0,4,0,3,0,4⟩] else []
      else
        if k = 260729 then [⟨4,2,0,0,4,4,0,3⟩] else []
    else
      if k < 260735 then
        if k = 260731 then [⟨2,3,4,0,0,4,0,4⟩,⟨4,0,2,4,0,3,0,4⟩] else []
      else
        if k = 260735 then [⟨4,0,4,0,2,3,0,4⟩] else []
  else
    if k < 260745 then
      if k < 260741 then
        if k = 260739 then [⟨3,3,0,3,3,0,0,5⟩] else []
      else
        if k = 260741 then [⟨4,0,4,2,0,0,4,3⟩,⟨4,2,0,3,0,4,0,4⟩] else []
    else
      if k < 260747 then
        if k = 260745 then [⟨4,2,0,4,0,0,4,3⟩] else []
      else
        if k = 260747 then [⟨4,3,0,0,2,4,0,4⟩] else []

def index1775Part120 (k : ℕ) : List Row :=
  if k < 261698 then
    if k < 260763 then
      if k < 260761 then
        if k = 260751 then [⟨3,3,3,0,0,3,0,5⟩,⟨3,5,0,0,0,3,3,3⟩,⟨4,3,0,0,4,0,2,4⟩] else []
      else
        if k = 260761 then [⟨4,4,0,0,0,2,4,3⟩] else []
    else
      if k < 260767 then
        if k = 260763 then [⟨4,4,0,0,0,3,2,4⟩] else []
      else
        if k = 260767 then [⟨4,3,2,0,0,0,4,4⟩] else []
  else
    if k < 261702 then
      if k < 261700 then
        if k = 261698 then [⟨0,2,3,4,4,0,4,0⟩] else []
      else
        if k = 261700 then [⟨0,4,0,4,3,4,2,0⟩] else []
    else
      if k < 261710 then
        if k = 261702 then [⟨0,2,4,4,0,4,3,0⟩,⟨0,4,0,4,4,2,3,0⟩] else []
      else
        if k = 261710 then [⟨0,3,3,3,3,0,5,0⟩] else []

def index1775Part121 (k : ℕ) : List Row :=
  if k < 261722 then
    if k < 261716 then
      if k < 261714 then
        if k = 261712 then [⟨3,0,0,4,4,4,2,0⟩] else []
      else
        if k = 261714 then [⟨0,4,3,0,4,2,4,0⟩] else []
    else
      if k < 261718 then
        if k = 261716 then [⟨3,0,0,5,3,3,3,0⟩] else []
      else
        if k = 261718 then [⟨0,4,3,0,4,4,0,2⟩,⟨0,4,3,2,0,4,4,0⟩] else []
  else
    if k < 261730 then
      if k < 261728 then
        if k = 261722 then [⟨0,3,3,5,0,3,0,3⟩] else []
      else
        if k = 261728 then [⟨3,0,2,4,0,4,4,0⟩] else []
    else
      if k < 261732 then
        if k = 261730 then [⟨0,4,4,0,4,0,3,2⟩,⟨4,0,0,2,4,4,3,0⟩] else []
      else
        if k = 261732 then [⟨0,4,2,4,3,0,0,4⟩,⟨3,0,4,0,2,4,4,0⟩] else []

def index1775Part122 (k : ℕ) : List Row :=
  if k < 261744 then
    if k < 261738 then
      if k < 261736 then
        if k = 261734 then [⟨0,4,3,2,4,0,0,4⟩,⟨0,4,3,4,0,0,4,2⟩,⟨3,0,3,3,0,3,5,0⟩] else []
      else
        if k = 261736 then [⟨2,0,4,4,3,0,0,4⟩,⟨2,4,0,0,3,4,4,0⟩] else []
    else
      if k < 261740 then
        if k = 261738 then [⟨0,4,3,4,0,2,0,4⟩] else []
      else
        if k = 261740 then [⟨4,0,2,0,3,4,4,0⟩] else []
  else
    if k < 261752 then
      if k < 261746 then
        if k = 261744 then [⟨3,0,2,4,4,0,0,4⟩] else []
      else
        if k = 261746 then [⟨3,3,0,0,3,3,5,0⟩,⟨4,0,0,4,4,0,3,2⟩] else []
    else
      if k < 261758 then
        if k = 261752 then [⟨3,0,3,5,0,0,3,3⟩] else []
      else
        if k = 261758 then [⟨4,0,3,0,4,0,4,2⟩] else []

def index1775Part123 (k : ℕ) : List Row :=
  if k < 261772 then
    if k < 261766 then
      if k < 261762 then
        if k = 261760 then [⟨3,0,4,4,0,0,2,4⟩] else []
      else
        if k = 261762 then [⟨4,0,3,0,4,2,0,4⟩,⟨4,0,4,0,0,4,3,2⟩] else []
    else
      if k < 261770 then
        if k = 261766 then [⟨4,0,3,2,0,4,0,4⟩] else []
      else
        if k = 261770 then [⟨5,0,0,3,3,0,3,3⟩] else []
  else
    if k < 261778 then
      if k < 261776 then
        if k = 261772 then [⟨3,4,0,0,2,4,0,4⟩,⟨4,0,4,0,3,0,2,4⟩] else []
      else
        if k = 261776 then [⟨3,4,0,0,4,0,2,4⟩] else []
    else
      if k < 261782 then
        if k = 261778 then [⟨4,0,4,2,0,0,3,4⟩] else []
      else
        if k = 261782 then [⟨3,3,3,0,0,0,5,3⟩,⟨4,2,0,4,0,0,3,4⟩,⟨5,0,3,0,0,3,3,3⟩] else []

def index1775Part124 (k : ℕ) : List Row :=
  if k < 262737 then
    if k < 261798 then
      if k < 261794 then
        if k = 261792 then [⟨3,4,2,0,0,0,4,4⟩] else []
      else
        if k = 261794 then [⟨4,2,3,0,0,0,4,4⟩] else []
    else
      if k < 262731 then
        if k = 261798 then [⟨4,4,0,0,0,2,3,4⟩] else []
      else
        if k = 262731 then [⟨0,4,0,3,4,4,2,0⟩] else []
  else
    if k < 262741 then
      if k < 262739 then
        if k = 262737 then [⟨0,2,4,4,0,3,4,0⟩] else []
      else
        if k = 262739 then [⟨0,3,3,3,0,5,3,0⟩] else []
    else
      if k < 262745 then
        if k = 262741 then [⟨0,3,4,0,4,2,4,0⟩,⟨0,4,0,4,4,3,0,2⟩] else []
      else
        if k = 262745 then [⟨0,3,4,0,4,4,0,2⟩,⟨0,3,4,2,0,4,4,0⟩] else []

def index1775Part125 (k : ℕ) : List Row :=
  if k < 262761 then
    if k < 262757 then
      if k < 262751 then
        if k = 262747 then [⟨0,4,2,3,0,4,4,0⟩] else []
      else
        if k = 262751 then [⟨2,0,4,3,0,4,4,0⟩] else []
    else
      if k < 262759 then
        if k = 262757 then [⟨0,3,5,0,3,3,0,3⟩,⟨3,0,3,0,3,5,3,0⟩] else []
      else
        if k = 262759 then [⟨0,4,2,4,0,4,0,3⟩] else []
  else
    if k < 262765 then
      if k < 262763 then
        if k = 262761 then [⟨0,3,4,2,4,0,0,4⟩,⟨0,3,4,4,0,0,4,2⟩] else []
      else
        if k = 262763 then [⟨0,4,2,3,4,0,0,4⟩,⟨0,4,4,0,2,4,0,3⟩,⟨2,0,4,4,0,4,0,3⟩] else []
    else
      if k < 262767 then
        if k = 262765 then [⟨0,3,4,4,0,2,0,4⟩,⟨4,0,0,2,4,3,4,0⟩] else []
      else
        if k = 262767 then [⟨0,4,4,0,4,0,2,3⟩,⟨2,0,4,3,4,0,0,4⟩,⟨4,0,0,3,2,4,4,0⟩] else []

def index1775Part126 (k : ℕ) : List Row :=
  if k < 262783 then
    if k < 262775 then
      if k < 262773 then
        if k = 262769 then [⟨0,3,5,3,0,0,3,3⟩] else []
      else
        if k = 262773 then [⟨0,4,4,2,0,3,0,4⟩] else []
    else
      if k < 262779 then
        if k = 262775 then [⟨3,0,3,3,0,5,0,3⟩] else []
      else
        if k = 262779 then [⟨0,4,4,3,0,0,2,4⟩,⟨2,4,0,0,4,4,0,3⟩,⟨4,0,0,4,2,4,0,3⟩] else []
  else
    if k < 262791 then
      if k < 262787 then
        if k = 262783 then [⟨4,0,0,4,4,0,2,3⟩,⟨4,0,2,0,4,4,0,3⟩] else []
      else
        if k = 262787 then [⟨3,0,5,0,3,0,3,3⟩,⟨3,3,0,0,3,5,0,3⟩] else []
    else
      if k < 262795 then
        if k = 262791 then [⟨2,4,0,3,0,4,0,4⟩] else []
      else
        if k = 262795 then [⟨2,4,0,4,0,0,4,3⟩,⟨4,0,2,3,0,4,0,4⟩] else []

def index1775Part127 (k : ℕ) : List Row :=
  if k < 262809 then
    if k < 262801 then
      if k < 262799 then
        if k = 262797 then [⟨4,0,4,0,0,3,4,2⟩] else []
      else
        if k = 262799 then [⟨4,0,2,4,0,0,4,3⟩,⟨4,0,4,0,0,4,2,3⟩] else []
    else
      if k < 262803 then
        if k = 262801 then [⟨4,2,0,0,4,3,0,4⟩] else []
      else
        if k = 262803 then [⟨4,0,4,0,2,0,4,3⟩] else []
  else
    if k < 263766 then
      if k < 262825 then
        if k = 262809 then [⟨4,3,0,0,0,4,4,2⟩] else []
      else
        if k = 262825 then [⟨4,3,0,2,0,0,4,4⟩] else []
    else
      if k < 263768 then
        if k = 263766 then [⟨0,3,3,0,5,3,3,0⟩] else []
      else
        if k = 263768 then [⟨0,4,0,4,2,4,3,0⟩] else []

def index1775Part128 (k : ℕ) : List Row :=
  if k < 263778 then
    if k < 263774 then
      if k < 263772 then
        if k = 263770 then [⟨0,4,0,4,3,2,4,0⟩] else []
      else
        if k = 263772 then [⟨0,4,2,0,4,4,3,0⟩] else []
    else
      if k < 263776 then
        if k = 263774 then [⟨0,4,0,4,3,4,0,2⟩] else []
      else
        if k = 263776 then [⟨2,0,4,0,4,4,3,0⟩] else []
  else
    if k < 263782 then
      if k < 263780 then
        if k = 263778 then [⟨3,0,0,3,5,3,3,0⟩] else []
      else
        if k = 263780 then [⟨0,4,3,0,2,4,4,0⟩,⟨2,0,3,4,0,4,4,0⟩] else []
    else
      if k < 263786 then
        if k = 263782 then [⟨3,0,0,4,4,2,4,0⟩] else []
      else
        if k = 263786 then [⟨0,2,4,4,3,0,0,4⟩,⟨3,0,0,4,4,4,0,2⟩] else []

def index1775Part129 (k : ℕ) : List Row :=
  if k < 263808 then
    if k < 263798 then
      if k < 263796 then
        if k = 263790 then [⟨0,5,0,3,3,3,0,3⟩] else []
      else
        if k = 263796 then [⟨2,0,3,4,4,0,0,4⟩] else []
    else
      if k < 263802 then
        if k = 263798 then [⟨0,4,4,0,3,0,4,2⟩,⟨3,2,0,0,4,4,4,0⟩,⟨4,0,0,2,3,4,4,0⟩] else []
      else
        if k = 263802 then [⟨0,4,4,0,3,2,0,4⟩,⟨3,0,3,0,5,3,0,3⟩] else []
  else
    if k < 263814 then
      if k < 263810 then
        if k = 263808 then [⟨0,4,3,4,0,0,2,4⟩,⟨0,5,3,0,3,0,3,3⟩] else []
      else
        if k = 263810 then [⟨3,0,4,0,4,0,4,2⟩] else []
    else
      if k < 263818 then
        if k = 263814 then [⟨3,0,4,0,4,2,0,4⟩,⟨4,0,0,4,3,0,4,2⟩] else []
      else
        if k = 263818 then [⟨3,0,4,2,0,4,0,4⟩,⟨4,0,0,4,3,2,0,4⟩] else []

def index1775Part130 (k : ℕ) : List Row :=
  if k < 263832 then
    if k < 263826 then
      if k < 263822 then
        if k = 263820 then [⟨3,0,3,3,3,0,0,5⟩] else []
      else
        if k = 263822 then [⟨3,2,0,4,0,4,0,4⟩] else []
    else
      if k < 263828 then
        if k = 263826 then [⟨3,3,0,0,5,0,3,3⟩] else []
      else
        if k = 263828 then [⟨4,0,3,0,2,4,0,4⟩] else []
  else
    if k < 263836 then
      if k < 263834 then
        if k = 263832 then [⟨2,4,0,4,0,0,3,4⟩,⟨4,0,3,0,4,0,2,4⟩] else []
      else
        if k = 263834 then [⟨3,4,0,0,0,4,4,2⟩,⟨4,2,0,0,3,4,0,4⟩] else []
    else
      if k < 263838 then
        if k = 263836 then [⟨4,0,2,4,0,0,3,4⟩] else []
      else
        if k = 263838 then [⟨3,3,0,3,0,3,0,5⟩] else []

def index1775Part131 (k : ℕ) : List Row :=
  if k < 263856 then
    if k < 263846 then
      if k < 263844 then
        if k = 263840 then [⟨4,0,4,0,2,0,3,4⟩] else []
      else
        if k = 263844 then [⟨2,4,3,0,0,0,4,4⟩] else []
    else
      if k < 263850 then
        if k = 263846 then [⟨3,2,4,0,0,0,4,4⟩] else []
      else
        if k = 263850 then [⟨3,4,0,2,0,0,4,4⟩] else []
  else
    if k < 264787 then
      if k < 264775 then
        if k = 263856 then [⟨3,3,3,0,0,0,3,5⟩] else []
      else
        if k = 264775 then [⟨0,0,4,4,4,3,2,0⟩] else []
    else
      if k < 264791 then
        if k = 264787 then [⟨0,3,0,4,4,4,2,0⟩] else []
      else
        if k = 264791 then [⟨0,3,0,5,3,3,3,0⟩] else []

def index1775Part132 (k : ℕ) : List Row :=
  if k < 264809 then
    if k < 264805 then
      if k < 264803 then
        if k = 264801 then [⟨0,2,4,3,0,4,4,0⟩,⟨0,4,0,3,4,2,4,0⟩] else []
      else
        if k = 264803 then [⟨0,3,2,4,0,4,4,0⟩,⟨0,4,0,4,2,3,4,0⟩] else []
    else
      if k < 264807 then
        if k = 264805 then [⟨0,4,0,3,4,4,0,2⟩] else []
      else
        if k = 264807 then [⟨0,3,4,0,2,4,4,0⟩,⟨0,4,2,0,4,3,4,0⟩] else []
  else
    if k < 264813 then
      if k < 264811 then
        if k = 264809 then [⟨0,3,3,3,0,3,5,0⟩] else []
      else
        if k = 264811 then [⟨2,0,4,0,4,3,4,0⟩] else []
    else
      if k < 264817 then
        if k = 264813 then [⟨0,2,4,4,0,4,0,3⟩,⟨0,4,0,4,4,2,0,3⟩] else []
      else
        if k = 264817 then [⟨0,2,4,3,4,0,0,4⟩] else []

def index1775Part133 (k : ℕ) : List Row :=
  if k < 264835 then
    if k < 264827 then
      if k < 264823 then
        if k = 264819 then [⟨0,3,2,4,4,0,0,4⟩] else []
      else
        if k = 264823 then [⟨2,3,0,0,4,4,4,0⟩] else []
    else
      if k < 264831 then
        if k = 264827 then [⟨0,3,3,5,0,0,3,3⟩,⟨3,0,0,5,3,3,0,3⟩,⟨3,0,3,0,3,3,5,0⟩] else []
      else
        if k = 264831 then [⟨0,4,2,4,0,3,0,4⟩] else []
  else
    if k < 264845 then
      if k < 264841 then
        if k = 264835 then [⟨0,3,4,4,0,0,2,4⟩,⟨0,4,4,0,2,3,0,4⟩,⟨2,0,4,4,0,3,0,4⟩] else []
      else
        if k = 264841 then [⟨0,4,4,2,0,0,4,3⟩,⟨4,0,0,2,4,4,0,3⟩] else []
    else
      if k < 264847 then
        if k = 264845 then [⟨4,0,0,3,4,0,4,2⟩] else []
      else
        if k = 264847 then [⟨2,3,0,4,0,4,0,4⟩] else []

def index1775Part134 (k : ℕ) : List Row :=
  if k < 264871 then
    if k < 264855 then
      if k < 264851 then
        if k = 264849 then [⟨4,0,0,3,4,2,0,4⟩] else []
      else
        if k = 264851 then [⟨2,4,0,0,4,3,0,4⟩,⟨4,0,0,4,2,3,0,4⟩] else []
    else
      if k < 264869 then
        if k = 264855 then [⟨4,0,2,0,4,3,0,4⟩] else []
      else
        if k = 264869 then [⟨3,3,0,3,0,0,5,3⟩,⟨4,0,4,0,0,2,4,3⟩,⟨4,2,0,0,4,0,4,3⟩,⟨5,0,0,3,0,3,3,3⟩] else []
  else
    if k < 264883 then
      if k < 264881 then
        if k = 264871 then [⟨2,3,4,0,0,0,4,4⟩,⟨4,0,4,0,0,3,2,4⟩] else []
      else
        if k = 264881 then [⟨4,2,0,3,0,0,4,4⟩] else []
    else
      if k < 264887 then
        if k = 264883 then [⟨4,3,0,0,0,4,2,4⟩] else []
      else
        if k = 264887 then [⟨4,3,0,0,2,0,4,4⟩] else []

def index1775Part135 (k : ℕ) : List Row :=
  if k < 265830 then
    if k < 265814 then
      if k < 265810 then
        if k = 265808 then [⟨0,0,4,4,3,4,2,0⟩] else []
      else
        if k = 265810 then [⟨0,0,4,4,4,2,3,0⟩] else []
    else
      if k < 265826 then
        if k = 265814 then [⟨0,0,5,3,3,3,3,0⟩] else []
      else
        if k = 265826 then [⟨0,2,4,0,4,4,3,0⟩] else []
  else
    if k < 265840 then
      if k < 265832 then
        if k = 265830 then [⟨0,2,3,4,0,4,4,0⟩,⟨0,4,0,2,4,4,3,0⟩] else []
      else
        if k = 265832 then [⟨0,3,3,0,3,5,3,0⟩] else []
    else
      if k < 265844 then
        if k = 265840 then [⟨0,4,2,0,3,4,4,0⟩] else []
      else
        if k = 265844 then [⟨2,0,4,0,3,4,4,0⟩,⟨3,0,0,3,3,5,3,0⟩] else []

def index1775Part136 (k : ℕ) : List Row :=
  if k < 265858 then
    if k < 265850 then
      if k < 265848 then
        if k = 265846 then [⟨0,2,3,4,4,0,0,4⟩,⟨0,4,0,4,4,0,3,2⟩] else []
      else
        if k = 265848 then [⟨3,0,0,4,2,4,4,0⟩] else []
    else
      if k < 265852 then
        if k = 265850 then [⟨0,3,3,3,0,5,0,3⟩] else []
      else
        if k = 265852 then [⟨3,0,2,0,4,4,4,0⟩] else []
  else
    if k < 265866 then
      if k < 265862 then
        if k = 265858 then [⟨0,4,3,0,4,0,4,2⟩] else []
      else
        if k = 265862 then [⟨0,3,5,0,3,0,3,3⟩,⟨0,4,3,0,4,2,0,4⟩,⟨0,4,4,0,0,4,3,2⟩] else []
    else
      if k < 265868 then
        if k = 265866 then [⟨0,4,3,2,0,4,0,4⟩] else []
      else
        if k = 265868 then [⟨3,0,3,0,3,5,0,3⟩] else []

def index1775Part137 (k : ℕ) : List Row :=
  if k < 265884 then
    if k < 265878 then
      if k < 265876 then
        if k = 265872 then [⟨0,4,4,0,3,0,2,4⟩] else []
      else
        if k = 265876 then [⟨3,0,2,4,0,4,0,4⟩] else []
    else
      if k < 265880 then
        if k = 265878 then [⟨0,4,4,2,0,0,3,4⟩,⟨4,0,0,4,0,4,3,2⟩] else []
      else
        if k = 265880 then [⟨3,0,4,0,2,4,0,4⟩] else []
  else
    if k < 265888 then
      if k < 265886 then
        if k = 265884 then [⟨2,4,0,0,3,4,0,4⟩,⟨3,0,4,0,4,0,2,4⟩] else []
      else
        if k = 265886 then [⟨3,0,5,0,0,3,3,3⟩] else []
    else
      if k < 265890 then
        if k = 265888 then [⟨4,0,0,4,3,0,2,4⟩,⟨4,0,2,0,3,4,0,4⟩] else []
      else
        if k = 265890 then [⟨4,0,3,0,0,4,4,2⟩] else []

def index1775Part138 (k : ℕ) : List Row :=
  if k < 266849 then
    if k < 265912 then
      if k < 265908 then
        if k = 265906 then [⟨4,0,3,2,0,0,4,4⟩,⟨4,0,4,0,0,2,3,4⟩,⟨4,2,0,0,4,0,3,4⟩] else []
      else
        if k = 265908 then [⟨3,4,0,0,0,4,2,4⟩] else []
    else
      if k < 266839 then
        if k = 265912 then [⟨3,4,0,0,2,0,4,4⟩] else []
      else
        if k = 266839 then [⟨0,0,4,3,4,4,2,0⟩] else []
  else
    if k < 266857 then
      if k < 266853 then
        if k = 266849 then [⟨0,0,4,4,4,3,0,2⟩] else []
      else
        if k = 266853 then [⟨0,3,0,3,5,3,3,0⟩] else []
    else
      if k < 266861 then
        if k = 266857 then [⟨0,3,0,4,4,2,4,0⟩] else []
      else
        if k = 266861 then [⟨0,2,4,0,4,3,4,0⟩,⟨0,3,0,4,4,4,0,2⟩] else []

def index1775Part139 (k : ℕ) : List Row :=
  if k < 266883 then
    if k < 266877 then
      if k < 266867 then
        if k = 266865 then [⟨0,4,0,2,4,3,4,0⟩] else []
      else
        if k = 266867 then [⟨0,4,0,3,2,4,4,0⟩] else []
    else
      if k < 266879 then
        if k = 266877 then [⟨0,3,3,0,5,3,0,3⟩] else []
      else
        if k = 266879 then [⟨0,4,0,4,2,4,0,3⟩] else []
  else
    if k < 266887 then
      if k < 266885 then
        if k = 266883 then [⟨0,4,0,4,4,0,2,3⟩,⟨0,4,2,0,4,4,0,3⟩] else []
      else
        if k = 266885 then [⟨0,2,4,4,0,3,0,4⟩,⟨0,3,4,0,4,0,4,2⟩] else []
    else
      if k < 266889 then
        if k = 266887 then [⟨2,0,4,0,4,4,0,3⟩] else []
      else
        if k = 266889 then [⟨0,3,4,0,4,2,0,4⟩,⟨3,0,0,3,5,3,0,3⟩] else []

def index1775Part140 (k : ℕ) : List Row :=
  if k < 266903 then
    if k < 266897 then
      if k < 266895 then
        if k = 266893 then [⟨0,3,4,2,0,4,0,4⟩] else []
      else
        if k = 266895 then [⟨0,3,3,3,3,0,0,5⟩,⟨0,4,2,3,0,4,0,4⟩,⟨0,5,0,3,3,0,3,3⟩] else []
    else
      if k < 266899 then
        if k = 266897 then [⟨0,4,4,0,0,3,4,2⟩] else []
      else
        if k = 266899 then [⟨0,4,2,4,0,0,4,3⟩,⟨0,4,4,0,0,4,2,3⟩,⟨2,0,4,3,0,4,0,4⟩] else []
  else
    if k < 266913 then
      if k < 266907 then
        if k = 266903 then [⟨0,4,4,0,2,0,4,3⟩,⟨2,0,4,4,0,0,4,3⟩] else []
      else
        if k = 266907 then [⟨0,5,3,0,0,3,3,3⟩,⟨3,0,3,0,5,0,3,3⟩] else []
    else
      if k < 266915 then
        if k = 266913 then [⟨4,0,0,2,4,3,0,4⟩,⟨4,0,0,4,0,3,4,2⟩] else []
      else
        if k = 266915 then [⟨4,0,0,3,2,4,0,4⟩,⟨4,0,0,4,0,4,2,3⟩] else []

def index1775Part141 (k : ℕ) : List Row :=
  if k < 266943 then
    if k < 266931 then
      if k < 266923 then
        if k = 266919 then [⟨2,4,0,0,4,0,4,3⟩,⟨3,0,3,3,0,3,0,5⟩,⟨4,0,0,3,4,0,2,4⟩,⟨4,0,0,4,2,0,4,3⟩] else []
      else
        if k = 266923 then [⟨4,0,2,0,4,0,4,3⟩] else []
    else
      if k < 266935 then
        if k = 266931 then [⟨2,4,0,3,0,0,4,4⟩,⟨3,3,0,0,3,3,0,5⟩] else []
      else
        if k = 266935 then [⟨4,0,2,3,0,0,4,4⟩] else []
  else
    if k < 267868 then
      if k < 266953 then
        if k = 266943 then [⟨3,3,0,3,0,0,3,5⟩] else []
      else
        if k = 266953 then [⟨4,3,0,0,0,2,4,4⟩] else []
    else
      if k < 267872 then
        if k = 267868 then [⟨0,0,3,4,4,4,2,0⟩] else []
      else
        if k = 267872 then [⟨0,0,3,5,3,3,3,0⟩] else []

def index1775Part142 (k : ℕ) : List Row :=
  if k < 267894 then
    if k < 267882 then
      if k < 267878 then
        if k = 267876 then [⟨0,0,4,4,2,4,3,0⟩] else []
      else
        if k = 267878 then [⟨0,0,4,4,3,2,4,0⟩] else []
    else
      if k < 267892 then
        if k = 267882 then [⟨0,0,4,4,3,4,0,2⟩] else []
      else
        if k = 267892 then [⟨2,0,0,4,4,4,3,0⟩] else []
  else
    if k < 267902 then
      if k < 267898 then
        if k = 267894 then [⟨0,2,4,0,3,4,4,0⟩] else []
      else
        if k = 267898 then [⟨0,4,0,2,3,4,4,0⟩] else []
    else
      if k < 267904 then
        if k = 267902 then [⟨0,3,0,5,3,3,0,3⟩,⟨0,3,3,0,3,3,5,0⟩] else []
      else
        if k = 267904 then [⟨2,0,3,0,4,4,4,0⟩] else []

def index1775Part143 (k : ℕ) : List Row :=
  if k < 267928 then
    if k < 267918 then
      if k < 267914 then
        if k = 267910 then [⟨3,0,0,2,4,4,4,0⟩] else []
      else
        if k = 267914 then [⟨0,4,0,4,3,0,4,2⟩,⟨3,0,0,3,3,3,5,0⟩] else []
    else
      if k < 267926 then
        if k = 267918 then [⟨0,4,0,4,3,2,0,4⟩] else []
      else
        if k = 267926 then [⟨3,0,0,4,4,0,4,2⟩] else []
  else
    if k < 267932 then
      if k < 267930 then
        if k = 267928 then [⟨0,4,3,0,2,4,0,4⟩,⟨2,0,3,4,0,4,0,4⟩] else []
      else
        if k = 267930 then [⟨3,0,0,4,4,2,0,4⟩] else []
    else
      if k < 267936 then
        if k = 267932 then [⟨0,4,3,0,4,0,2,4⟩,⟨3,0,0,5,3,0,3,3⟩] else []
      else
        if k = 267936 then [⟨0,4,2,4,0,0,3,4⟩] else []

def index1775Part144 (k : ℕ) : List Row :=
  if k < 267956 then
    if k < 267946 then
      if k < 267942 then
        if k = 267940 then [⟨0,4,4,0,2,0,3,4⟩,⟨2,0,4,4,0,0,3,4⟩] else []
      else
        if k = 267942 then [⟨3,0,4,0,0,4,4,2⟩] else []
    else
      if k < 267950 then
        if k = 267946 then [⟨3,2,0,0,4,4,0,4⟩,⟨4,0,0,2,3,4,0,4⟩] else []
      else
        if k = 267950 then [⟨3,0,3,3,0,0,5,3⟩] else []
  else
    if k < 267960 then
      if k < 267958 then
        if k = 267956 then [⟨2,4,0,0,4,0,3,4⟩,⟨4,0,0,4,2,0,3,4⟩] else []
      else
        if k = 267958 then [⟨3,0,4,2,0,0,4,4⟩] else []
    else
      if k < 267962 then
        if k = 267960 then [⟨4,0,2,0,4,0,3,4⟩] else []
      else
        if k = 267962 then [⟨3,2,0,4,0,0,4,4⟩,⟨3,3,0,0,3,0,5,3⟩,⟨5,0,0,0,3,3,3,3⟩] else []

def index1775Part145 (k : ℕ) : List Row :=
  if k < 268909 then
    if k < 267974 then
      if k < 267968 then
        if k = 267964 then [⟨4,0,3,0,0,4,2,4⟩] else []
      else
        if k = 267968 then [⟨4,0,3,0,2,0,4,4⟩] else []
    else
      if k < 267978 then
        if k = 267974 then [⟨4,2,0,0,3,0,4,4⟩] else []
      else
        if k = 267978 then [⟨3,4,0,0,0,2,4,4⟩] else []
  else
    if k < 268913 then
      if k < 268911 then
        if k = 268909 then [⟨0,0,4,3,4,2,4,0⟩] else []
      else
        if k = 268911 then [⟨0,0,4,4,2,3,4,0⟩] else []
    else
      if k < 268919 then
        if k = 268913 then [⟨0,0,4,3,4,4,0,2⟩] else []
      else
        if k = 268919 then [⟨0,3,0,3,3,5,3,0⟩] else []

def index1775Part146 (k : ℕ) : List Row :=
  if k < 268937 then
    if k < 268925 then
      if k < 268923 then
        if k = 268921 then [⟨0,0,4,4,4,2,0,3⟩] else []
      else
        if k = 268923 then [⟨0,3,0,4,2,4,4,0⟩] else []
    else
      if k < 268927 then
        if k = 268925 then [⟨0,0,5,3,3,3,0,3⟩] else []
      else
        if k = 268927 then [⟨0,3,2,0,4,4,4,0⟩,⟨2,0,0,4,4,3,4,0⟩] else []
  else
    if k < 268943 then
      if k < 268941 then
        if k = 268937 then [⟨0,2,4,0,4,4,0,3⟩] else []
      else
        if k = 268941 then [⟨0,4,0,2,4,4,0,3⟩] else []
    else
      if k < 268945 then
        if k = 268943 then [⟨0,3,3,0,3,5,0,3⟩] else []
      else
        if k = 268945 then [⟨0,4,0,3,4,0,4,2⟩] else []

def index1775Part147 (k : ℕ) : List Row :=
  if k < 268959 then
    if k < 268953 then
      if k < 268951 then
        if k = 268949 then [⟨0,2,4,3,0,4,0,4⟩,⟨0,4,0,3,4,2,0,4⟩] else []
      else
        if k = 268951 then [⟨0,3,2,4,0,4,0,4⟩,⟨0,4,0,4,2,3,0,4⟩] else []
    else
      if k < 268955 then
        if k = 268953 then [⟨0,2,4,4,0,0,4,3⟩] else []
      else
        if k = 268955 then [⟨0,3,4,0,2,4,0,4⟩,⟨0,4,2,0,4,3,0,4⟩,⟨3,0,0,3,3,5,0,3⟩] else []
  else
    if k < 268969 then
      if k < 268961 then
        if k = 268959 then [⟨0,3,4,0,4,0,2,4⟩,⟨2,0,4,0,4,3,0,4⟩] else []
      else
        if k = 268961 then [⟨0,3,5,0,0,3,3,3⟩] else []
    else
      if k < 268971 then
        if k = 268969 then [⟨0,4,4,0,0,2,4,3⟩] else []
      else
        if k = 268971 then [⟨0,4,4,0,0,3,2,4⟩,⟨2,3,0,0,4,4,0,4⟩] else []

def index1775Part148 (k : ℕ) : List Row :=
  if k < 268991 then
    if k < 268985 then
      if k < 268981 then
        if k = 268977 then [⟨4,0,0,3,0,4,4,2⟩] else []
      else
        if k = 268981 then [⟨4,0,0,2,4,0,4,3⟩] else []
    else
      if k < 268987 then
        if k = 268985 then [⟨4,0,0,4,0,2,4,3⟩] else []
      else
        if k = 268987 then [⟨2,3,0,4,0,0,4,4⟩,⟨4,0,0,4,0,3,2,4⟩] else []
  else
    if k < 269934 then
      if k < 269001 then
        if k = 268991 then [⟨3,3,0,0,0,5,3,3⟩] else []
      else
        if k = 269001 then [⟨4,2,0,0,0,4,4,3⟩] else []
    else
      if k < 269938 then
        if k = 269934 then [⟨0,0,3,3,5,3,3,0⟩] else []
      else
        if k = 269938 then [⟨0,0,3,4,4,2,4,0⟩,⟨0,0,4,2,4,4,3,0⟩] else []

def index1775Part149 (k : ℕ) : List Row :=
  if k < 269978 then
    if k < 269960 then
      if k < 269954 then
        if k = 269942 then [⟨0,0,3,4,4,4,0,2⟩,⟨0,2,0,4,4,4,3,0⟩] else []
      else
        if k = 269954 then [⟨0,0,4,4,4,0,3,2⟩,⟨0,2,3,0,4,4,4,0⟩] else []
    else
      if k < 269964 then
        if k = 269960 then [⟨2,0,0,4,3,4,4,0⟩] else []
      else
        if k = 269964 then [⟨0,3,0,3,5,3,0,3⟩] else []
  else
    if k < 269988 then
      if k < 269982 then
        if k = 269978 then [⟨0,2,3,4,0,4,0,4⟩,⟨0,4,0,4,0,4,3,2⟩] else []
      else
        if k = 269982 then [⟨0,3,3,0,5,0,3,3⟩] else []
    else
      if k < 269990 then
        if k = 269988 then [⟨0,4,0,4,3,0,2,4⟩,⟨0,4,2,0,3,4,0,4⟩] else []
      else
        if k = 269990 then [⟨0,2,4,4,0,0,3,4⟩,⟨0,4,3,0,0,4,4,2⟩] else []

def index1775Part150 (k : ℕ) : List Row :=
  if k < 270002 then
    if k < 269996 then
      if k < 269994 then
        if k = 269992 then [⟨2,0,4,0,3,4,0,4⟩] else []
      else
        if k = 269994 then [⟨0,3,3,3,0,3,0,5⟩,⟨0,5,0,3,0,3,3,3⟩,⟨3,0,0,3,5,0,3,3⟩] else []
    else
      if k < 270000 then
        if k = 269996 then [⟨3,0,0,4,2,4,0,4⟩] else []
      else
        if k = 270000 then [⟨3,0,0,4,4,0,2,4⟩,⟨3,0,2,0,4,4,0,4⟩] else []
  else
    if k < 270012 then
      if k < 270006 then
        if k = 270002 then [⟨4,0,0,0,4,4,3,2⟩] else []
      else
        if k = 270006 then [⟨0,4,3,2,0,0,4,4⟩,⟨0,4,4,0,0,2,3,4⟩] else []
    else
      if k < 270016 then
        if k = 270012 then [⟨3,0,3,0,3,3,0,5⟩] else []
      else
        if k = 270016 then [⟨3,0,2,4,0,0,4,4⟩,⟨3,0,4,0,0,4,2,4⟩] else []

def index1775Part151 (k : ℕ) : List Row :=
  if k < 270028 then
    if k < 270022 then
      if k < 270020 then
        if k = 270018 then [⟨4,0,0,2,4,0,3,4⟩] else []
      else
        if k = 270020 then [⟨3,0,4,0,2,0,4,4⟩] else []
    else
      if k < 270024 then
        if k = 270022 then [⟨4,0,0,4,0,2,3,4⟩] else []
      else
        if k = 270024 then [⟨2,4,0,0,3,0,4,4⟩,⟨3,0,3,3,0,0,3,5⟩] else []
  else
    if k < 270036 then
      if k < 270034 then
        if k = 270028 then [⟨4,0,2,0,3,0,4,4⟩] else []
      else
        if k = 270034 then [⟨4,0,3,0,0,2,4,4⟩] else []
    else
      if k < 270038 then
        if k = 270036 then [⟨3,3,0,0,3,0,3,5⟩] else []
      else
        if k = 270038 then [⟨4,2,0,0,0,4,3,4⟩] else []

def index1775Part152 (k : ℕ) : List Row :=
  if k < 270985 then
    if k < 270977 then
      if k < 270975 then
        if k = 270973 then [⟨0,0,4,2,4,3,4,0⟩] else []
      else
        if k = 270975 then [⟨0,0,4,3,2,4,4,0⟩] else []
    else
      if k < 270983 then
        if k = 270977 then [⟨0,2,0,4,4,3,4,0⟩] else []
      else
        if k = 270983 then [⟨0,0,3,5,3,3,0,3⟩] else []
  else
    if k < 270989 then
      if k < 270987 then
        if k = 270985 then [⟨0,3,0,2,4,4,4,0⟩] else []
      else
        if k = 270987 then [⟨0,0,4,4,2,4,0,3⟩] else []
    else
      if k < 270991 then
        if k = 270989 then [⟨0,3,0,3,3,3,5,0⟩] else []
      else
        if k = 270991 then [⟨0,0,4,4,4,0,2,3⟩,⟨2,0,0,3,4,4,4,0⟩] else []

def index1775Part153 (k : ℕ) : List Row :=
  if k < 271009 then
    if k < 271005 then
      if k < 271003 then
        if k = 271001 then [⟨0,3,0,4,4,0,4,2⟩] else []
      else
        if k = 271003 then [⟨2,0,0,4,4,4,0,3⟩] else []
    else
      if k < 271007 then
        if k = 271005 then [⟨0,3,0,4,4,2,0,4⟩] else []
      else
        if k = 271007 then [⟨0,3,0,5,3,0,3,3⟩] else []
  else
    if k < 271015 then
      if k < 271013 then
        if k = 271009 then [⟨0,2,4,0,4,3,0,4⟩] else []
      else
        if k = 271013 then [⟨0,4,0,2,4,3,0,4⟩,⟨0,4,0,4,0,3,4,2⟩] else []
    else
      if k < 271017 then
        if k = 271015 then [⟨0,4,0,3,2,4,0,4⟩,⟨0,4,0,4,0,4,2,3⟩] else []
      else
        if k = 271017 then [⟨0,3,4,0,0,4,4,2⟩] else []

def index1775Part154 (k : ℕ) : List Row :=
  if k < 271031 then
    if k < 271025 then
      if k < 271023 then
        if k = 271019 then [⟨0,4,0,3,4,0,2,4⟩,⟨0,4,0,4,2,0,4,3⟩] else []
      else
        if k = 271023 then [⟨0,4,2,0,4,0,4,3⟩] else []
    else
      if k < 271027 then
        if k = 271025 then [⟨0,3,3,3,0,0,5,3⟩] else []
      else
        if k = 271027 then [⟨2,0,4,0,4,0,4,3⟩] else []
  else
    if k < 271035 then
      if k < 271033 then
        if k = 271031 then [⟨3,0,0,5,0,3,3,3⟩] else []
      else
        if k = 271033 then [⟨0,3,4,2,0,0,4,4⟩] else []
    else
      if k < 271037 then
        if k = 271035 then [⟨0,4,2,3,0,0,4,4⟩] else []
      else
        if k = 271037 then [⟨4,0,0,0,4,3,4,2⟩] else []

def index1775Part155 (k : ℕ) : List Row :=
  if k < 271061 then
    if k < 271051 then
      if k < 271043 then
        if k = 271039 then [⟨2,0,4,3,0,0,4,4⟩,⟨4,0,0,0,4,4,2,3⟩] else []
      else
        if k = 271043 then [⟨3,0,3,0,3,0,5,3⟩] else []
    else
      if k < 271055 then
        if k = 271051 then [⟨2,4,0,0,0,4,4,3⟩,⟨4,0,0,3,0,4,2,4⟩] else []
      else
        if k = 271055 then [⟨4,0,0,3,2,0,4,4⟩,⟨4,0,2,0,0,4,4,3⟩] else []
  else
    if k < 271996 then
      if k < 271073 then
        if k = 271061 then [⟨3,3,0,0,0,3,5,3⟩] else []
      else
        if k = 271073 then [⟨4,2,0,0,0,3,4,4⟩] else []
    else
      if k < 272000 then
        if k = 271996 then [⟨0,0,2,4,4,4,3,0⟩] else []
      else
        if k = 272000 then [⟨0,0,3,3,3,5,3,0⟩] else []

def index1775Part156 (k : ℕ) : List Row :=
  if k < 272026 then
    if k < 272010 then
      if k < 272006 then
        if k = 272004 then [⟨0,0,3,4,2,4,4,0⟩] else []
      else
        if k = 272006 then [⟨0,0,4,2,3,4,4,0⟩] else []
    else
      if k < 272022 then
        if k = 272010 then [⟨0,2,0,4,3,4,4,0⟩] else []
      else
        if k = 272022 then [⟨0,0,4,4,3,0,4,2⟩] else []
  else
    if k < 272042 then
      if k < 272030 then
        if k = 272026 then [⟨0,0,4,4,3,2,0,4⟩] else []
      else
        if k = 272030 then [⟨0,0,5,3,3,0,3,3⟩,⟨0,3,0,3,3,5,0,3⟩] else []
    else
      if k < 272046 then
        if k = 272042 then [⟨0,2,4,0,3,4,0,4⟩] else []
      else
        if k = 272046 then [⟨0,4,0,2,3,4,0,4⟩] else []

def index1775Part157 (k : ℕ) : List Row :=
  if k < 272064 then
    if k < 272058 then
      if k < 272056 then
        if k = 272052 then [⟨2,0,3,0,4,4,0,4⟩] else []
      else
        if k = 272056 then [⟨0,4,0,4,2,0,3,4⟩] else []
    else
      if k < 272060 then
        if k = 272058 then [⟨3,0,0,2,4,4,0,4⟩,⟨3,0,0,4,0,4,4,2⟩] else []
      else
        if k = 272060 then [⟨0,4,2,0,4,0,3,4⟩] else []
  else
    if k < 272070 then
      if k < 272068 then
        if k = 272064 then [⟨0,4,3,0,0,4,2,4⟩,⟨2,0,4,0,4,0,3,4⟩] else []
      else
        if k = 272068 then [⟨0,4,3,0,2,0,4,4⟩,⟨2,0,3,4,0,0,4,4⟩] else []
    else
      if k < 272072 then
        if k = 272070 then [⟨4,0,0,0,3,4,4,2⟩] else []
      else
        if k = 272072 then [⟨3,0,3,0,0,5,3,3⟩] else []

def index1775Part158 (k : ℕ) : List Row :=
  if k < 273041 then
    if k < 272092 then
      if k < 272088 then
        if k = 272086 then [⟨3,0,4,0,0,2,4,4⟩,⟨3,2,0,0,4,0,4,4⟩,⟨4,0,0,2,3,0,4,4⟩] else []
      else
        if k = 272088 then [⟨2,4,0,0,0,4,3,4⟩] else []
    else
      if k < 273031 then
        if k = 272092 then [⟨4,0,2,0,0,4,3,4⟩] else []
      else
        if k = 273031 then [⟨0,0,2,4,4,3,4,0⟩] else []
  else
    if k < 273049 then
      if k < 273045 then
        if k = 273041 then [⟨0,2,0,3,4,4,4,0⟩] else []
      else
        if k = 273045 then [⟨0,0,3,3,5,3,0,3⟩] else []
    else
      if k < 273053 then
        if k = 273049 then [⟨0,0,4,2,4,4,0,3⟩] else []
      else
        if k = 273053 then [⟨0,0,4,3,4,0,4,2⟩,⟨0,2,0,4,4,4,0,3⟩] else []

def index1775Part159 (k : ℕ) : List Row :=
  if k < 273075 then
    if k < 273069 then
      if k < 273059 then
        if k = 273057 then [⟨0,0,4,3,4,2,0,4⟩] else []
      else
        if k = 273059 then [⟨0,0,4,4,2,3,0,4⟩] else []
    else
      if k < 273071 then
        if k = 273069 then [⟨0,3,0,3,5,0,3,3⟩] else []
      else
        if k = 273071 then [⟨0,3,0,4,2,4,0,4⟩] else []
  else
    if k < 273081 then
      if k < 273077 then
        if k = 273075 then [⟨0,3,0,4,4,0,2,4⟩,⟨0,3,2,0,4,4,0,4⟩,⟨2,0,0,4,4,3,0,4⟩] else []
      else
        if k = 273077 then [⟨0,2,4,0,4,0,4,3⟩,⟨0,4,0,3,0,4,4,2⟩] else []
    else
      if k < 273085 then
        if k = 273081 then [⟨0,4,0,2,4,0,4,3⟩] else []
      else
        if k = 273085 then [⟨0,4,0,4,0,2,4,3⟩] else []

def index1775Part160 (k : ℕ) : List Row :=
  if k < 273099 then
    if k < 273091 then
      if k < 273089 then
        if k = 273087 then [⟨0,3,3,0,3,3,0,5⟩,⟨0,4,0,4,0,3,2,4⟩,⟨0,5,0,0,3,3,3,3⟩] else []
      else
        if k = 273089 then [⟨0,2,4,3,0,0,4,4⟩] else []
    else
      if k < 273095 then
        if k = 273091 then [⟨0,3,2,4,0,0,4,4⟩,⟨0,3,4,0,0,4,2,4⟩] else []
      else
        if k = 273095 then [⟨0,3,4,0,2,0,4,4⟩] else []
  else
    if k < 273111 then
      if k < 273109 then
        if k = 273099 then [⟨0,3,3,3,0,0,3,5⟩,⟨3,0,0,3,3,3,0,5⟩] else []
      else
        if k = 273109 then [⟨4,0,0,0,4,2,4,3⟩] else []
    else
      if k < 273113 then
        if k = 273111 then [⟨2,3,0,0,4,0,4,4⟩,⟨4,0,0,0,4,3,2,4⟩] else []
      else
        if k = 273113 then [⟨4,0,0,2,0,4,4,3⟩] else []

def index1775Part161 (k : ℕ) : List Row :=
  if k < 273135 then
    if k < 273123 then
      if k < 273121 then
        if k = 273117 then [⟨3,0,3,0,3,0,3,5⟩] else []
      else
        if k = 273121 then [⟨4,0,0,3,0,2,4,4⟩] else []
    else
      if k < 273127 then
        if k = 273123 then [⟨2,4,0,0,0,3,4,4⟩] else []
      else
        if k = 273127 then [⟨4,0,2,0,0,3,4,4⟩] else []
  else
    if k < 274066 then
      if k < 274064 then
        if k = 273135 then [⟨3,3,0,0,0,3,3,5⟩] else []
      else
        if k = 274064 then [⟨0,0,2,4,3,4,4,0⟩] else []
    else
      if k < 274070 then
        if k = 274066 then [⟨0,0,3,2,4,4,4,0⟩] else []
      else
        if k = 274070 then [⟨0,0,3,3,3,3,5,0⟩] else []

def index1775Part162 (k : ℕ) : List Row :=
  if k < 274102 then
    if k < 274088 then
      if k < 274086 then
        if k = 274082 then [⟨0,0,3,4,4,0,4,2⟩] else []
      else
        if k = 274086 then [⟨0,0,3,4,4,2,0,4⟩,⟨0,0,4,4,0,4,3,2⟩] else []
    else
      if k < 274096 then
        if k = 274088 then [⟨0,0,3,5,3,0,3,3⟩] else []
      else
        if k = 274096 then [⟨0,0,4,4,3,0,2,4⟩] else []
  else
    if k < 274108 then
      if k < 274106 then
        if k = 274102 then [⟨0,2,3,0,4,4,0,4⟩,⟨0,4,0,0,4,4,3,2⟩] else []
      else
        if k = 274106 then [⟨0,3,0,5,0,3,3,3⟩] else []
    else
      if k < 274114 then
        if k = 274108 then [⟨2,0,0,4,3,4,0,4⟩] else []
      else
        if k = 274114 then [⟨0,2,4,0,4,0,3,4⟩] else []

def index1775Part163 (k : ℕ) : List Row :=
  if k < 274132 then
    if k < 274128 then
      if k < 274122 then
        if k = 274118 then [⟨0,2,3,4,0,0,4,4⟩,⟨0,3,3,0,3,0,5,3⟩,⟨0,4,0,2,4,0,3,4⟩] else []
      else
        if k = 274122 then [⟨0,4,0,4,0,2,3,4⟩] else []
    else
      if k < 274130 then
        if k = 274128 then [⟨0,4,2,0,3,0,4,4⟩] else []
      else
        if k = 274130 then [⟨3,0,0,3,3,0,5,3⟩] else []
  else
    if k < 274136 then
      if k < 274134 then
        if k = 274132 then [⟨2,0,4,0,3,0,4,4⟩,⟨3,0,0,4,0,4,2,4⟩] else []
      else
        if k = 274134 then [⟨0,4,3,0,0,2,4,4⟩] else []
    else
      if k < 274140 then
        if k = 274136 then [⟨3,0,0,4,2,0,4,4⟩] else []
      else
        if k = 274140 then [⟨3,0,2,0,4,0,4,4⟩] else []

def index1775Part164 (k : ℕ) : List Row :=
  if k < 275095 then
    if k < 274146 then
      if k < 274144 then
        if k = 274142 then [⟨3,0,3,0,0,3,5,3⟩] else []
      else
        if k = 274144 then [⟨4,0,0,0,3,4,2,4⟩] else []
    else
      if k < 274150 then
        if k = 274146 then [⟨4,0,0,0,4,2,3,4⟩] else []
      else
        if k = 274150 then [⟨4,0,0,2,0,4,3,4⟩] else []
  else
    if k < 275111 then
      if k < 275107 then
        if k = 275095 then [⟨0,0,2,3,4,4,4,0⟩] else []
      else
        if k = 275107 then [⟨0,0,2,4,4,4,0,3⟩] else []
    else
      if k < 275121 then
        if k = 275111 then [⟨0,0,3,3,3,5,0,3⟩] else []
      else
        if k = 275121 then [⟨0,0,4,2,4,3,0,4⟩,⟨0,0,4,4,0,3,4,2⟩] else []

def index1775Part165 (k : ℕ) : List Row :=
  if k < 275133 then
    if k < 275127 then
      if k < 275125 then
        if k = 275123 then [⟨0,0,4,3,2,4,0,4⟩,⟨0,0,4,4,0,4,2,3⟩] else []
      else
        if k = 275125 then [⟨0,2,0,4,4,3,0,4⟩] else []
    else
      if k < 275129 then
        if k = 275127 then [⟨0,0,4,3,4,0,2,4⟩,⟨0,0,4,4,2,0,4,3⟩] else []
      else
        if k = 275129 then [⟨0,0,5,3,0,3,3,3⟩] else []
  else
    if k < 275139 then
      if k < 275137 then
        if k = 275133 then [⟨0,3,0,2,4,4,0,4⟩,⟨0,3,0,4,0,4,4,2⟩] else []
      else
        if k = 275137 then [⟨0,4,0,0,4,3,4,2⟩] else []
    else
      if k < 275143 then
        if k = 275139 then [⟨0,4,0,0,4,4,2,3⟩,⟨2,0,0,3,4,4,0,4⟩] else []
      else
        if k = 275143 then [⟨2,0,0,4,4,0,4,3⟩] else []

def index1775Part166 (k : ℕ) : List Row :=
  if k < 275161 then
    if k < 275155 then
      if k < 275151 then
        if k = 275147 then [⟨0,3,3,0,0,5,3,3⟩] else []
      else
        if k = 275151 then [⟨0,4,0,3,0,4,2,4⟩] else []
    else
      if k < 275159 then
        if k = 275155 then [⟨0,4,0,3,2,0,4,4⟩,⟨0,4,2,0,0,4,4,3⟩] else []
      else
        if k = 275159 then [⟨2,0,4,0,0,4,4,3⟩,⟨3,0,0,3,0,5,3,3⟩] else []
  else
    if k < 275185 then
      if k < 275175 then
        if k = 275161 then [⟨0,3,4,0,0,2,4,4⟩] else []
      else
        if k = 275175 then [⟨4,0,0,0,2,4,4,3⟩] else []
    else
      if k < 276150 then
        if k = 275185 then [⟨4,0,0,2,0,3,4,4⟩] else []
      else
        if k = 276150 then [⟨0,0,3,3,5,0,3,3⟩] else []

def index1775Part167 (k : ℕ) : List Row :=
  if k < 276164 then
    if k < 276156 then
      if k < 276154 then
        if k = 276152 then [⟨0,0,3,4,2,4,0,4⟩] else []
      else
        if k = 276154 then [⟨0,0,4,2,3,4,0,4⟩] else []
    else
      if k < 276158 then
        if k = 276156 then [⟨0,0,3,4,4,0,2,4⟩] else []
      else
        if k = 276158 then [⟨0,2,0,4,3,4,0,4⟩] else []
  else
    if k < 276174 then
      if k < 276170 then
        if k = 276164 then [⟨0,0,4,4,2,0,3,4⟩] else []
      else
        if k = 276170 then [⟨0,4,0,0,3,4,4,2⟩] else []
    else
      if k < 276180 then
        if k = 276174 then [⟨0,3,0,3,3,3,0,5⟩] else []
      else
        if k = 276180 then [⟨2,0,0,4,4,0,3,4⟩] else []

def index1775Part168 (k : ℕ) : List Row :=
  if k < 276198 then
    if k < 276192 then
      if k < 276186 then
        if k = 276182 then [⟨0,2,4,0,3,0,4,4⟩,⟨3,0,0,0,4,4,4,2⟩] else []
      else
        if k = 276186 then [⟨0,4,0,2,3,0,4,4⟩,⟨3,0,0,0,5,3,3,3⟩] else []
    else
      if k < 276196 then
        if k = 276192 then [⟨0,3,3,0,3,0,3,5⟩,⟨0,4,2,0,0,4,3,4⟩,⟨2,0,3,0,4,0,4,4⟩] else []
      else
        if k = 276196 then [⟨2,0,4,0,0,4,3,4⟩] else []
  else
    if k < 276204 then
      if k < 276202 then
        if k = 276198 then [⟨3,0,0,2,4,0,4,4⟩] else []
      else
        if k = 276202 then [⟨3,0,0,4,0,2,4,4⟩] else []
    else
      if k < 276212 then
        if k = 276204 then [⟨3,0,0,3,3,0,3,5⟩] else []
      else
        if k = 276212 then [⟨4,0,0,0,2,4,3,4⟩] else []

def index1775Part169 (k : ℕ) : List Row :=
  if k < 277185 then
    if k < 276218 then
      if k < 276216 then
        if k = 276214 then [⟨4,0,0,0,3,2,4,4⟩] else []
      else
        if k = 276216 then [⟨3,0,3,0,0,3,3,5⟩] else []
    else
      if k < 277179 then
        if k = 276218 then [⟨3,2,0,0,0,4,4,4⟩] else []
      else
        if k = 277179 then [⟨0,0,2,4,4,3,0,4⟩] else []
  else
    if k < 277189 then
      if k < 277187 then
        if k = 277185 then [⟨0,0,4,3,0,4,4,2⟩] else []
      else
        if k = 277187 then [⟨0,0,3,5,0,3,3,3⟩] else []
    else
      if k < 277193 then
        if k = 277189 then [⟨0,0,4,2,4,0,4,3⟩,⟨0,2,0,3,4,4,0,4⟩] else []
      else
        if k = 277193 then [⟨0,0,4,4,0,2,4,3⟩,⟨0,2,0,4,4,0,4,3⟩] else []

def index1775Part170 (k : ℕ) : List Row :=
  if k < 277211 then
    if k < 277207 then
      if k < 277205 then
        if k = 277195 then [⟨0,0,4,4,0,3,2,4⟩] else []
      else
        if k = 277205 then [⟨0,3,0,3,3,0,5,3⟩] else []
    else
      if k < 277209 then
        if k = 277207 then [⟨0,3,0,4,0,4,2,4⟩] else []
      else
        if k = 277209 then [⟨0,2,4,0,0,4,4,3⟩,⟨0,4,0,0,4,2,4,3⟩] else []
  else
    if k < 277215 then
      if k < 277213 then
        if k = 277211 then [⟨0,3,0,4,2,0,4,4⟩,⟨0,4,0,0,4,3,2,4⟩] else []
      else
        if k = 277213 then [⟨0,4,0,2,0,4,4,3⟩] else []
    else
      if k < 277217 then
        if k = 277215 then [⟨0,3,2,0,4,0,4,4⟩] else []
      else
        if k = 277217 then [⟨0,3,3,0,0,3,5,3⟩] else []

def index1775Part171 (k : ℕ) : List Row :=
  if k < 277243 then
    if k < 277229 then
      if k < 277227 then
        if k = 277221 then [⟨0,4,0,3,0,2,4,4⟩] else []
      else
        if k = 277227 then [⟨0,4,2,0,0,3,4,4⟩] else []
    else
      if k < 277231 then
        if k = 277229 then [⟨3,0,0,3,0,3,5,3⟩] else []
      else
        if k = 277231 then [⟨2,0,4,0,0,3,4,4⟩] else []
  else
    if k < 278210 then
      if k < 277247 then
        if k = 277243 then [⟨2,3,0,0,0,4,4,4⟩] else []
      else
        if k = 277247 then [⟨4,0,0,0,2,3,4,4⟩] else []
    else
      if k < 278212 then
        if k = 278210 then [⟨0,0,4,0,4,4,3,2⟩] else []
      else
        if k = 278212 then [⟨0,0,2,4,3,4,0,4⟩] else []

def index1775Part172 (k : ℕ) : List Row :=
  if k < 278234 then
    if k < 278226 then
      if k < 278222 then
        if k = 278214 then [⟨0,0,3,2,4,4,0,4⟩,⟨0,0,3,4,0,4,4,2⟩] else []
      else
        if k = 278222 then [⟨0,0,5,0,3,3,3,3⟩] else []
    else
      if k < 278230 then
        if k = 278226 then [⟨0,0,4,2,4,0,3,4⟩] else []
      else
        if k = 278230 then [⟨0,0,4,4,0,2,3,4⟩,⟨0,2,0,4,4,0,3,4⟩] else []
  else
    if k < 278244 then
      if k < 278242 then
        if k = 278234 then [⟨0,3,0,3,0,5,3,3⟩] else []
      else
        if k = 278242 then [⟨0,2,3,0,4,0,4,4⟩] else []
    else
      if k < 278246 then
        if k = 278244 then [⟨0,4,0,0,3,4,2,4⟩] else []
      else
        if k = 278246 then [⟨0,2,4,0,0,4,3,4⟩,⟨0,4,0,0,4,2,3,4⟩] else []

def index1775Part173 (k : ℕ) : List Row :=
  if k < 278272 then
    if k < 278252 then
      if k < 278250 then
        if k = 278248 then [⟨2,0,0,4,3,0,4,4⟩] else []
      else
        if k = 278250 then [⟨0,4,0,2,0,4,3,4⟩] else []
    else
      if k < 278256 then
        if k = 278252 then [⟨3,0,0,0,3,5,3,3⟩] else []
      else
        if k = 278256 then [⟨3,0,0,0,4,4,2,4⟩] else []
  else
    if k < 279245 then
      if k < 279243 then
        if k = 278272 then [⟨3,0,2,0,0,4,4,4⟩] else []
      else
        if k = 279243 then [⟨0,0,2,3,4,4,0,4⟩] else []
    else
      if k < 279247 then
        if k = 279245 then [⟨0,0,4,0,4,3,4,2⟩] else []
      else
        if k = 279247 then [⟨0,0,2,4,4,0,4,3⟩,⟨0,0,4,0,4,4,2,3⟩] else []

def index1775Part174 (k : ℕ) : List Row :=
  if k < 279263 then
    if k < 279259 then
      if k < 279257 then
        if k = 279255 then [⟨0,0,3,3,3,3,0,5⟩] else []
      else
        if k = 279257 then [⟨0,3,0,0,4,4,4,2⟩] else []
    else
      if k < 279261 then
        if k = 279259 then [⟨0,0,4,3,0,4,2,4⟩] else []
      else
        if k = 279261 then [⟨0,3,0,0,5,3,3,3⟩] else []
  else
    if k < 279275 then
      if k < 279273 then
        if k = 279263 then [⟨0,0,4,3,2,0,4,4⟩] else []
      else
        if k = 279273 then [⟨0,3,0,2,4,0,4,4⟩] else []
    else
      if k < 279277 then
        if k = 279275 then [⟨0,4,0,0,2,4,4,3⟩,⟨2,0,0,4,0,4,4,3⟩] else []
      else
        if k = 279277 then [⟨0,3,0,4,0,2,4,4⟩] else []

def index1775Part175 (k : ℕ) : List Row :=
  if k < 279303 then
    if k < 279285 then
      if k < 279281 then
        if k = 279279 then [⟨0,3,0,3,3,0,3,5⟩,⟨2,0,0,3,4,0,4,4⟩] else []
      else
        if k = 279281 then [⟨0,2,4,0,0,3,4,4⟩] else []
    else
      if k < 279291 then
        if k = 279285 then [⟨0,4,0,2,0,3,4,4⟩] else []
      else
        if k = 279291 then [⟨0,3,3,0,0,3,3,5⟩] else []
  else
    if k < 280284 then
      if k < 280278 then
        if k = 279303 then [⟨3,0,0,3,0,3,3,5⟩] else []
      else
        if k = 280278 then [⟨0,0,4,0,3,4,4,2⟩] else []
    else
      if k < 280286 then
        if k = 280284 then [⟨0,0,2,4,4,0,3,4⟩] else []
      else
        if k = 280286 then [⟨0,0,3,3,3,0,5,3⟩] else []

def index1775Part176 (k : ℕ) : List Row :=
  if k < 280304 then
    if k < 280294 then
      if k < 280292 then
        if k = 280288 then [⟨0,0,3,4,0,4,2,4⟩] else []
      else
        if k = 280292 then [⟨0,0,3,4,2,0,4,4⟩] else []
    else
      if k < 280298 then
        if k = 280294 then [⟨0,0,4,2,3,0,4,4⟩] else []
      else
        if k = 280298 then [⟨0,2,0,4,3,0,4,4⟩] else []
  else
    if k < 280314 then
      if k < 280312 then
        if k = 280304 then [⟨0,3,0,3,0,3,5,3⟩] else []
      else
        if k = 280312 then [⟨0,4,0,0,2,4,3,4⟩,⟨2,0,0,4,0,4,3,4⟩] else []
    else
      if k < 280322 then
        if k = 280314 then [⟨0,4,0,0,3,2,4,4⟩] else []
      else
        if k = 280322 then [⟨3,0,0,0,3,3,5,3⟩] else []

def index1775Part177 (k : ℕ) : List Row :=
  if k < 281317 then
    if k < 280330 then
      if k < 280326 then
        if k = 280324 then [⟨2,0,3,0,0,4,4,4⟩] else []
      else
        if k = 280326 then [⟨3,0,0,0,4,2,4,4⟩] else []
    else
      if k < 281315 then
        if k = 280330 then [⟨3,0,0,2,0,4,4,4⟩] else []
      else
        if k = 281315 then [⟨0,0,3,3,0,5,3,3⟩] else []
  else
    if k < 281321 then
      if k < 281319 then
        if k = 281317 then [⟨0,0,4,0,4,2,4,3⟩] else []
      else
        if k = 281319 then [⟨0,0,4,0,4,3,2,4⟩] else []
    else
      if k < 281325 then
        if k = 281321 then [⟨0,0,4,2,0,4,4,3⟩] else []
      else
        if k = 281325 then [⟨0,2,0,4,0,4,4,3⟩] else []

def index1775Part178 (k : ℕ) : List Row :=
  if k < 282326 then
    if k < 281331 then
      if k < 281329 then
        if k = 281327 then [⟨0,3,0,0,3,5,3,3⟩] else []
      else
        if k = 281329 then [⟨0,0,4,3,0,2,4,4⟩,⟨0,2,0,3,4,0,4,4⟩] else []
    else
      if k < 281347 then
        if k = 281331 then [⟨0,3,0,0,4,4,2,4⟩] else []
      else
        if k = 281347 then [⟨0,3,2,0,0,4,4,4⟩,⟨0,4,0,0,2,3,4,4⟩,⟨2,0,0,4,0,3,4,4⟩] else []
  else
    if k < 282342 then
      if k < 282338 then
        if k = 282326 then [⟨0,0,0,4,4,4,3,2⟩] else []
      else
        if k = 282338 then [⟨0,0,3,0,4,4,4,2⟩] else []
    else
      if k < 282352 then
        if k = 282342 then [⟨0,0,3,0,5,3,3,3⟩] else []
      else
        if k = 282352 then [⟨0,0,2,4,3,0,4,4⟩,⟨0,0,4,0,3,4,2,4⟩] else []

def index1775Part179 (k : ℕ) : List Row :=
  if k < 282374 then
    if k < 282360 then
      if k < 282358 then
        if k = 282354 then [⟨0,0,3,2,4,0,4,4⟩,⟨0,0,4,0,4,2,3,4⟩] else []
      else
        if k = 282358 then [⟨0,0,3,4,0,2,4,4⟩,⟨0,0,4,2,0,4,3,4⟩] else []
    else
      if k < 282362 then
        if k = 282360 then [⟨0,0,3,3,3,0,3,5⟩] else []
      else
        if k = 282362 then [⟨0,2,0,4,0,4,3,4⟩] else []
  else
    if k < 282392 then
      if k < 282378 then
        if k = 282374 then [⟨0,2,3,0,0,4,4,4⟩] else []
      else
        if k = 282378 then [⟨0,3,0,3,0,3,3,5⟩] else []
    else
      if k < 282396 then
        if k = 282392 then [⟨3,0,0,0,2,4,4,4⟩] else []
      else
        if k = 282396 then [⟨3,0,0,0,3,3,3,5⟩] else []

def index1775Part180 (k : ℕ) : List Row :=
  if k < 283383 then
    if k < 283367 then
      if k < 283363 then
        if k = 283361 then [⟨0,0,0,4,4,3,4,2⟩] else []
      else
        if k = 283363 then [⟨0,0,0,4,4,4,2,3⟩] else []
    else
      if k < 283379 then
        if k = 283367 then [⟨0,0,0,5,3,3,3,3⟩] else []
      else
        if k = 283379 then [⟨0,0,2,4,0,4,4,3⟩] else []
  else
    if k < 283393 then
      if k < 283385 then
        if k = 283383 then [⟨0,0,2,3,4,0,4,4⟩,⟨0,0,4,0,2,4,4,3⟩] else []
      else
        if k = 283385 then [⟨0,0,3,3,0,3,5,3⟩] else []
    else
      if k < 283397 then
        if k = 283393 then [⟨0,0,4,2,0,3,4,4⟩] else []
      else
        if k = 283397 then [⟨0,2,0,4,0,3,4,4⟩,⟨0,3,0,0,3,3,5,3⟩] else []

def index1775Part181 (k : ℕ) : List Row :=
  if k < 284394 then
    if k < 283405 then
      if k < 283401 then
        if k = 283399 then [⟨2,0,0,0,4,4,4,3⟩] else []
      else
        if k = 283401 then [⟨0,3,0,0,4,2,4,4⟩] else []
    else
      if k < 283411 then
        if k = 283405 then [⟨0,3,0,2,0,4,4,4⟩] else []
      else
        if k = 283411 then [⟨2,0,0,3,0,4,4,4⟩] else []
  else
    if k < 284412 then
      if k < 284408 then
        if k = 284394 then [⟨0,0,0,4,3,4,4,2⟩] else []
      else
        if k = 284408 then [⟨0,0,3,0,3,5,3,3⟩] else []
    else
      if k < 284416 then
        if k = 284412 then [⟨0,0,3,0,4,4,2,4⟩] else []
      else
        if k = 284416 then [⟨0,0,2,4,0,4,3,4⟩] else []

def index1775Part182 (k : ℕ) : List Row :=
  if k < 285429 then
    if k < 284436 then
      if k < 284422 then
        if k = 284420 then [⟨0,0,4,0,2,4,3,4⟩] else []
      else
        if k = 284422 then [⟨0,0,4,0,3,2,4,4⟩] else []
    else
      if k < 285425 then
        if k = 284436 then [⟨2,0,0,0,4,4,3,4⟩] else []
      else
        if k = 285425 then [⟨0,0,0,3,4,4,4,2⟩] else []
  else
    if k < 285435 then
      if k < 285433 then
        if k = 285429 then [⟨0,0,0,3,5,3,3,3⟩] else []
      else
        if k = 285433 then [⟨0,0,0,4,4,2,4,3⟩] else []
    else
      if k < 285449 then
        if k = 285435 then [⟨0,0,0,4,4,3,2,4⟩] else []
      else
        if k = 285449 then [⟨0,2,0,0,4,4,4,3⟩] else []

def index1775Part183 (k : ℕ) : List Row :=
  if k < 285467 then
    if k < 285459 then
      if k < 285455 then
        if k = 285451 then [⟨0,0,2,4,0,3,4,4⟩] else []
      else
        if k = 285455 then [⟨0,0,4,0,2,3,4,4⟩] else []
    else
      if k < 285461 then
        if k = 285459 then [⟨0,0,3,3,0,3,3,5⟩] else []
      else
        if k = 285461 then [⟨0,2,0,3,0,4,4,4⟩] else []
  else
    if k < 286468 then
      if k < 285471 then
        if k = 285467 then [⟨0,3,0,0,2,4,4,4⟩] else []
      else
        if k = 285471 then [⟨0,3,0,0,3,3,3,5⟩,⟨2,0,0,0,4,3,4,4⟩] else []
    else
      if k < 286470 then
        if k = 286468 then [⟨0,0,0,4,3,4,2,4⟩] else []
      else
        if k = 286470 then [⟨0,0,0,4,4,2,3,4⟩] else []

def index1775Part184 (k : ℕ) : List Row :=
  if k < 287495 then
    if k < 286486 then
      if k < 286482 then
        if k = 286478 then [⟨0,0,3,0,3,3,5,3⟩] else []
      else
        if k = 286482 then [⟨0,0,3,0,4,2,4,4⟩] else []
    else
      if k < 286504 then
        if k = 286486 then [⟨0,0,3,2,0,4,4,4⟩,⟨0,2,0,0,4,4,3,4⟩] else []
      else
        if k = 286504 then [⟨2,0,0,0,3,4,4,4⟩] else []
  else
    if k < 287503 then
      if k < 287499 then
        if k = 287495 then [⟨0,0,0,3,3,5,3,3⟩] else []
      else
        if k = 287499 then [⟨0,0,0,3,4,4,2,4⟩,⟨0,0,0,4,2,4,4,3⟩] else []
    else
      if k < 287515 then
        if k = 287503 then [⟨0,0,2,0,4,4,4,3⟩] else []
      else
        if k = 287515 then [⟨0,0,2,3,0,4,4,4⟩] else []

def index1775Part185 (k : ℕ) : List Row :=
  if k < 288548 then
    if k < 288538 then
      if k < 288536 then
        if k = 287521 then [⟨0,2,0,0,4,3,4,4⟩] else []
      else
        if k = 288536 then [⟨0,0,0,4,2,4,3,4⟩] else []
    else
      if k < 288540 then
        if k = 288538 then [⟨0,0,0,4,3,2,4,4⟩] else []
      else
        if k = 288540 then [⟨0,0,2,0,4,4,3,4⟩] else []
  else
    if k < 288554 then
      if k < 288552 then
        if k = 288548 then [⟨0,0,3,0,2,4,4,4⟩] else []
      else
        if k = 288552 then [⟨0,0,3,0,3,3,3,5⟩] else []
    else
      if k < 289561 then
        if k = 288554 then [⟨0,2,0,0,3,4,4,4⟩] else []
      else
        if k = 289561 then [⟨0,0,0,2,4,4,4,3⟩] else []

def index1775Part186 (k : ℕ) : List Row :=
  if k < 290598 then
    if k < 289571 then
      if k < 289569 then
        if k = 289565 then [⟨0,0,0,3,3,3,5,3⟩] else []
      else
        if k = 289569 then [⟨0,0,0,3,4,2,4,4⟩] else []
    else
      if k < 289575 then
        if k = 289571 then [⟨0,0,0,4,2,3,4,4⟩] else []
      else
        if k = 289575 then [⟨0,0,2,0,4,3,4,4⟩] else []
  else
    if k < 291633 then
      if k < 290608 then
        if k = 290598 then [⟨0,0,0,2,4,4,3,4⟩] else []
      else
        if k = 290608 then [⟨0,0,2,0,3,4,4,4⟩] else []
    else
      if k < 291635 then
        if k = 291633 then [⟨0,0,0,2,4,3,4,4⟩] else []
      else
        if k = 291635 then [⟨0,0,0,3,2,4,4,4⟩] else []

def index1775Part187 (k : ℕ) : List Row :=
  if k < 292666 then
    if k = 291639 then [⟨0,0,0,3,3,3,3,5⟩] else []
  else
    if k = 292666 then [⟨0,0,0,2,3,4,4,4⟩] else []

def index1775 (k : ℕ) : List Row :=
  if k < 253488 then
    if k < 76194 then
      if k < 58647 then
        if k < 50387 then
          if k < 44195 then
            if k < 38039 then
              if k < 35947 then
                index1775Part0 k
              else
                index1775Part1 k
            else
              if k < 41114 then
                index1775Part2 k
              else
                if k < 42177 then
                  index1775Part3 k
                else
                  index1775Part4 k
          else
            if k < 47318 then
              if k < 45234 then
                index1775Part5 k
              else
                if k < 46275 then
                  index1775Part6 k
                else
                  index1775Part7 k
            else
              if k < 48351 then
                index1775Part8 k
              else
                if k < 49374 then
                  index1775Part9 k
                else
                  index1775Part10 k
        else
          if k < 54547 then
            if k < 52463 then
              if k < 50447 then
                index1775Part11 k
              else
                if k < 51460 then
                  index1775Part12 k
                else
                  index1775Part13 k
            else
              if k < 53456 then
                index1775Part14 k
              else
                if k < 54471 then
                  index1775Part15 k
                else
                  index1775Part16 k
          else
            if k < 56615 then
              if k < 55550 then
                index1775Part17 k
              else
                if k < 56543 then
                  index1775Part18 k
                else
                  index1775Part19 k
            else
              if k < 57606 then
                index1775Part20 k
              else
                if k < 57664 then
                  index1775Part21 k
                else
                  index1775Part22 k
      else
        if k < 66867 then
          if k < 62771 then
            if k < 60703 then
              if k < 59646 then
                index1775Part23 k
              else
                if k < 59702 then
                  index1775Part24 k
                else
                  index1775Part25 k
            else
              if k < 61710 then
                index1775Part26 k
              else
                if k < 61766 then
                  index1775Part27 k
                else
                  index1775Part28 k
          else
            if k < 64817 then
              if k < 63774 then
                index1775Part29 k
              else
                if k < 63822 then
                  index1775Part30 k
                else
                  index1775Part31 k
            else
              if k < 64871 then
                index1775Part32 k
              else
                if k < 65882 then
                  index1775Part33 k
                else
                  index1775Part34 k
        else
          if k < 71027 then
            if k < 68921 then
              if k < 66927 then
                index1775Part35 k
              else
                if k < 67926 then
                  index1775Part36 k
                else
                  index1775Part37 k
            else
              if k < 69936 then
                index1775Part38 k
              else
                if k < 70012 then
                  index1775Part39 k
                else
                  index1775Part40 k
          else
            if k < 73099 then
              if k < 72038 then
                index1775Part41 k
              else
                if k < 72098 then
                  index1775Part42 k
                else
                  index1775Part43 k
            else
              if k < 74130 then
                index1775Part44 k
              else
                if k < 75167 then
                  index1775Part45 k
                else
                  index1775Part46 k
    else
      if k < 245244 then
        if k < 236998 then
          if k < 84434 then
            if k < 79257 then
              if k < 78218 then
                index1775Part47 k
              else
                index1775Part48 k
            else
              if k < 80306 then
                index1775Part49 k
              else
                if k < 82362 then
                  index1775Part50 k
                else
                  index1775Part51 k
          else
            if k < 232870 then
              if k < 87503 then
                index1775Part52 k
              else
                if k < 230806 then
                  index1775Part53 k
                else
                  index1775Part54 k
            else
              if k < 234918 then
                index1775Part55 k
              else
                if k < 235967 then
                  index1775Part56 k
                else
                  index1775Part57 k
        else
          if k < 242141 then
            if k < 240055 then
              if k < 238021 then
                index1775Part58 k
              else
                if k < 239050 then
                  index1775Part59 k
                else
                  index1775Part60 k
            else
              if k < 240103 then
                index1775Part61 k
              else
                if k < 241116 then
                  index1775Part62 k
                else
                  index1775Part63 k
          else
            if k < 243200 then
              if k < 242177 then
                index1775Part64 k
              else
                if k < 243174 then
                  index1775Part65 k
                else
                  index1775Part66 k
            else
              if k < 244207 then
                index1775Part67 k
              else
                if k < 244233 then
                  index1775Part68 k
                else
                  index1775Part69 k
      else
        if k < 249404 then
          if k < 247322 then
            if k < 246293 then
              if k < 245266 then
                index1775Part70 k
              else
                if k < 246257 then
                  index1775Part71 k
                else
                  index1775Part72 k
            else
              if k < 246319 then
                index1775Part73 k
              else
                if k < 247292 then
                  index1775Part74 k
                else
                  index1775Part75 k
          else
            if k < 248369 then
              if k < 248311 then
                index1775Part76 k
              else
                if k < 248347 then
                  index1775Part77 k
                else
                  index1775Part78 k
            else
              if k < 249344 then
                index1775Part79 k
              else
                if k < 249374 then
                  index1775Part80 k
                else
                  index1775Part81 k
        else
          if k < 251446 then
            if k < 250437 then
              if k < 250355 then
                index1775Part82 k
              else
                if k < 250405 then
                  index1775Part83 k
                else
                  index1775Part84 k
            else
              if k < 251400 then
                index1775Part85 k
              else
                if k < 251426 then
                  index1775Part86 k
                else
                  index1775Part87 k
          else
            if k < 252485 then
              if k < 252407 then
                index1775Part88 k
              else
                if k < 252461 then
                  index1775Part89 k
                else
                  index1775Part90 k
            else
              if k < 252509 then
                index1775Part91 k
              else
                if k < 253460 then
                  index1775Part92 k
                else
                  index1775Part93 k
  else
    if k < 266919 then
      if k < 260679 then
        if k < 256601 then
          if k < 254571 then
            if k < 254479 then
              if k < 253520 then
                index1775Part94 k
              else
                index1775Part95 k
            else
              if k < 254515 then
                index1775Part96 k
              else
                if k < 254543 then
                  index1775Part97 k
                else
                  index1775Part98 k
          else
            if k < 255582 then
              if k < 255526 then
                index1775Part99 k
              else
                if k < 255554 then
                  index1775Part100 k
                else
                  index1775Part101 k
            else
              if k < 256547 then
                index1775Part102 k
              else
                if k < 256573 then
                  index1775Part103 k
                else
                  index1775Part104 k
        else
          if k < 258647 then
            if k < 257624 then
              if k < 257558 then
                index1775Part105 k
              else
                if k < 257594 then
                  index1775Part106 k
                else
                  index1775Part107 k
            else
              if k < 257664 then
                index1775Part108 k
              else
                if k < 258621 then
                  index1775Part109 k
                else
                  index1775Part110 k
          else
            if k < 259658 then
              if k < 258673 then
                index1775Part111 k
              else
                if k < 258695 then
                  index1775Part112 k
                else
                  index1775Part113 k
            else
              if k < 259680 then
                index1775Part114 k
              else
                if k < 259706 then
                  index1775Part115 k
                else
                  index1775Part116 k
      else
        if k < 263790 then
          if k < 261760 then
            if k < 260751 then
              if k < 260701 then
                index1775Part117 k
              else
                if k < 260727 then
                  index1775Part118 k
                else
                  index1775Part119 k
            else
              if k < 261712 then
                index1775Part120 k
              else
                if k < 261734 then
                  index1775Part121 k
                else
                  index1775Part122 k
          else
            if k < 262769 then
              if k < 261792 then
                index1775Part123 k
              else
                if k < 262747 then
                  index1775Part124 k
                else
                  index1775Part125 k
            else
              if k < 262797 then
                index1775Part126 k
              else
                if k < 263770 then
                  index1775Part127 k
                else
                  index1775Part128 k
        else
          if k < 265808 then
            if k < 264801 then
              if k < 263820 then
                index1775Part129 k
              else
                if k < 263840 then
                  index1775Part130 k
                else
                  index1775Part131 k
            else
              if k < 264819 then
                index1775Part132 k
              else
                if k < 264849 then
                  index1775Part133 k
                else
                  index1775Part134 k
          else
            if k < 265906 then
              if k < 265846 then
                index1775Part135 k
              else
                if k < 265872 then
                  index1775Part136 k
                else
                  index1775Part137 k
            else
              if k < 266865 then
                index1775Part138 k
              else
                if k < 266893 then
                  index1775Part139 k
                else
                  index1775Part140 k
    else
      if k < 274142 then
        if k < 270973 then
          if k < 268921 then
            if k < 267910 then
              if k < 267876 then
                index1775Part141 k
              else
                index1775Part142 k
            else
              if k < 267940 then
                index1775Part143 k
              else
                if k < 267964 then
                  index1775Part144 k
                else
                  index1775Part145 k
          else
            if k < 269942 then
              if k < 268949 then
                index1775Part146 k
              else
                if k < 268977 then
                  index1775Part147 k
                else
                  index1775Part148 k
            else
              if k < 269992 then
                index1775Part149 k
              else
                if k < 270018 then
                  index1775Part150 k
                else
                  index1775Part151 k
        else
          if k < 272086 then
            if k < 271039 then
              if k < 271001 then
                index1775Part152 k
              else
                if k < 271019 then
                  index1775Part153 k
                else
                  index1775Part154 k
            else
              if k < 272004 then
                index1775Part155 k
              else
                if k < 272052 then
                  index1775Part156 k
                else
                  index1775Part157 k
          else
            if k < 273117 then
              if k < 273057 then
                index1775Part158 k
              else
                if k < 273087 then
                  index1775Part159 k
                else
                  index1775Part160 k
            else
              if k < 274082 then
                index1775Part161 k
              else
                if k < 274118 then
                  index1775Part162 k
                else
                  index1775Part163 k
      else
        if k < 280288 then
          if k < 277195 then
            if k < 276152 then
              if k < 275123 then
                index1775Part164 k
              else
                if k < 275147 then
                  index1775Part165 k
                else
                  index1775Part166 k
            else
              if k < 276182 then
                index1775Part167 k
              else
                if k < 276214 then
                  index1775Part168 k
                else
                  index1775Part169 k
          else
            if k < 278248 then
              if k < 277221 then
                index1775Part170 k
              else
                if k < 278214 then
                  index1775Part171 k
                else
                  index1775Part172 k
            else
              if k < 279255 then
                index1775Part173 k
              else
                if k < 279279 then
                  index1775Part174 k
                else
                  index1775Part175 k
        else
          if k < 284420 then
            if k < 282354 then
              if k < 280324 then
                index1775Part176 k
              else
                if k < 281327 then
                  index1775Part177 k
                else
                  index1775Part178 k
            else
              if k < 283361 then
                index1775Part179 k
              else
                if k < 283399 then
                  index1775Part180 k
                else
                  index1775Part181 k
          else
            if k < 287521 then
              if k < 285451 then
                index1775Part182 k
              else
                if k < 286478 then
                  index1775Part183 k
                else
                  index1775Part184 k
            else
              if k < 289565 then
                index1775Part185 k
              else
                if k < 291639 then
                  index1775Part186 k
                else
                  index1775Part187 k

private theorem coverage :
    (rowList 17 7 5 1).all (fun r => (index1775 (200000 * weight 17 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1775 {r : Row} (h : OnRow 17 7 5 1 r) :
    r ∈ index1775 (200000 * weight 17 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
