module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 19, row 7 with 5 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1975Part0 (k : ℕ) : List Row :=
  if k < 40067 then
    if k < 39028 then
      if k < 37999 then
        if k = 36968 then [⟨4,4,4,4,3,0,0,0⟩] else []
      else
        if k = 37999 then [⟨4,4,4,3,4,0,0,0⟩] else []
    else
      if k < 40055 then
        if k = 39028 then [⟨4,4,3,4,4,0,0,0⟩] else []
      else
        if k = 40055 then [⟨4,3,4,4,4,0,0,0⟩] else []
  else
    if k < 42131 then
      if k < 41080 then
        if k = 40067 then [⟨4,4,4,4,0,3,0,0⟩] else []
      else
        if k = 41080 then [⟨3,4,4,4,4,0,0,0⟩] else []
    else
      if k < 43160 then
        if k = 42131 then [⟨4,4,4,3,0,4,0,0⟩] else []
      else
        if k = 43160 then [⟨4,4,3,4,0,4,0,0⟩] else []

def index1975Part1 (k : ℕ) : List Row :=
  if k < 45224 then
    if k < 44191 then
      if k < 44187 then
        if k = 43172 then [⟨4,4,4,4,0,0,3,0⟩] else []
      else
        if k = 44187 then [⟨4,3,4,4,0,4,0,0⟩] else []
    else
      if k < 45212 then
        if k = 44191 then [⟨4,4,4,0,4,3,0,0⟩] else []
      else
        if k = 45212 then [⟨3,4,4,4,0,4,0,0⟩] else []
  else
    if k < 46283 then
      if k < 46271 then
        if k = 45224 then [⟨4,4,4,0,3,4,0,0⟩] else []
      else
        if k = 46271 then [⟨4,4,4,3,0,0,4,0⟩] else []
    else
      if k < 47284 then
        if k = 46283 then [⟨4,4,4,4,0,0,0,3⟩] else []
      else
        if k = 47284 then [⟨4,4,3,0,4,4,0,0⟩] else []

def index1975Part2 (k : ℕ) : List Row :=
  if k < 48327 then
    if k < 48307 then
      if k < 47300 then
        if k = 47296 then [⟨4,4,4,0,4,0,3,0⟩] else []
      else
        if k = 47300 then [⟨4,4,3,4,0,0,4,0⟩] else []
    else
      if k < 48311 then
        if k = 48307 then [⟨4,4,0,4,4,3,0,0⟩] else []
      else
        if k = 48311 then [⟨4,3,4,0,4,4,0,0⟩] else []
  else
    if k < 49340 then
      if k < 49336 then
        if k = 48327 then [⟨4,3,4,4,0,0,4,0⟩] else []
      else
        if k = 49336 then [⟨3,4,4,0,4,4,0,0⟩] else []
    else
      if k < 49352 then
        if k = 49340 then [⟨4,4,0,4,3,4,0,0⟩] else []
      else
        if k = 49352 then [⟨3,4,4,4,0,0,4,0⟩] else []

def index1975Part3 (k : ℕ) : List Row :=
  if k < 51412 then
    if k < 50407 then
      if k < 50371 then
        if k = 49364 then [⟨4,4,4,0,3,0,4,0⟩] else []
      else
        if k = 50371 then [⟨4,4,0,3,4,4,0,0⟩] else []
    else
      if k < 50419 then
        if k = 50407 then [⟨4,4,4,0,4,0,0,3⟩] else []
      else
        if k = 50419 then [⟨4,4,4,3,0,0,0,4⟩] else []
  else
    if k < 51428 then
      if k < 51424 then
        if k = 51412 then [⟨4,4,0,4,4,0,3,0⟩] else []
      else
        if k = 51424 then [⟨4,4,3,0,4,0,4,0⟩] else []
    else
      if k < 51448 then
        if k = 51428 then [⟨4,4,4,0,0,4,3,0⟩] else []
      else
        if k = 51448 then [⟨4,4,3,4,0,0,0,4⟩] else []

def index1975Part4 (k : ℕ) : List Row :=
  if k < 52475 then
    if k < 52451 then
      if k < 52427 then
        if k = 52415 then [⟨4,0,4,4,4,3,0,0⟩] else []
      else
        if k = 52427 then [⟨4,3,0,4,4,4,0,0⟩] else []
    else
      if k < 52463 then
        if k = 52451 then [⟨4,3,4,0,4,0,4,0⟩] else []
      else
        if k = 52463 then [⟨4,4,4,0,0,3,4,0⟩] else []
  else
    if k < 53452 then
      if k < 53448 then
        if k = 52475 then [⟨4,3,4,4,0,0,0,4⟩] else []
      else
        if k = 53448 then [⟨4,0,4,4,3,4,0,0⟩] else []
    else
      if k < 53476 then
        if k = 53452 then [⟨3,4,0,4,4,4,0,0⟩] else []
      else
        if k = 53476 then [⟨3,4,4,0,4,0,4,0⟩] else []

def index1975Part5 (k : ℕ) : List Row :=
  if k < 54511 then
    if k < 53512 then
      if k < 53500 then
        if k = 53480 then [⟨4,4,0,4,3,0,4,0⟩] else []
      else
        if k = 53500 then [⟨3,4,4,4,0,0,0,4⟩] else []
    else
      if k < 54479 then
        if k = 53512 then [⟨4,4,4,0,3,0,0,4⟩] else []
      else
        if k = 54479 then [⟨4,0,4,3,4,4,0,0⟩] else []
  else
    if k < 54539 then
      if k < 54523 then
        if k = 54511 then [⟨4,4,0,3,4,0,4,0⟩] else []
      else
        if k = 54523 then [⟨4,4,0,4,4,0,0,3⟩] else []
    else
      if k < 55508 then
        if k = 54539 then [⟨4,4,4,0,0,4,0,3⟩] else []
      else
        if k = 55508 then [⟨4,0,3,4,4,4,0,0⟩] else []

def index1975Part6 (k : ℕ) : List Row :=
  if k < 56515 then
    if k < 55556 then
      if k < 55544 then
        if k = 55520 then [⟨4,0,4,4,4,0,3,0⟩] else []
      else
        if k = 55544 then [⟨4,4,0,4,0,4,3,0⟩] else []
    else
      if k < 55572 then
        if k = 55556 then [⟨4,4,3,0,0,4,4,0⟩] else []
      else
        if k = 55572 then [⟨4,4,3,0,4,0,0,4⟩] else []
  else
    if k < 56579 then
      if k < 56567 then
        if k = 56515 then [⟨0,4,4,4,4,3,0,0⟩] else []
      else
        if k = 56567 then [⟨4,3,0,4,4,0,4,0⟩] else []
    else
      if k < 56583 then
        if k = 56579 then [⟨4,4,0,4,0,3,4,0⟩] else []
      else
        if k = 56583 then [⟨4,3,4,0,0,4,4,0⟩] else []

def index1975Part7 (k : ℕ) : List Row :=
  if k < 57588 then
    if k < 57548 then
      if k < 56611 then
        if k = 56599 then [⟨4,3,4,0,4,0,0,4⟩] else []
      else
        if k = 56611 then [⟨4,4,4,0,0,3,0,4⟩] else []
    else
      if k < 57560 then
        if k = 57548 then [⟨0,4,4,4,3,4,0,0⟩] else []
      else
        if k = 57560 then [⟨3,0,4,4,4,4,0,0⟩] else []
  else
    if k < 57608 then
      if k < 57592 then
        if k = 57588 then [⟨4,0,4,4,3,0,4,0⟩] else []
      else
        if k = 57592 then [⟨3,4,0,4,4,0,4,0⟩] else []
    else
      if k < 57624 then
        if k = 57608 then [⟨3,4,4,0,0,4,4,0⟩] else []
      else
        if k = 57624 then [⟨3,4,4,0,4,0,0,4⟩] else []

def index1975Part8 (k : ℕ) : List Row :=
  if k < 58643 then
    if k < 58619 then
      if k < 58579 then
        if k = 57628 then [⟨4,4,0,4,3,0,0,4⟩] else []
      else
        if k = 58579 then [⟨0,4,4,3,4,4,0,0⟩] else []
    else
      if k < 58631 then
        if k = 58619 then [⟨4,0,4,3,4,0,4,0⟩] else []
      else
        if k = 58631 then [⟨4,0,4,4,4,0,0,3⟩] else []
  else
    if k < 58659 then
      if k < 58655 then
        if k = 58643 then [⟨4,4,0,3,0,4,4,0⟩] else []
      else
        if k = 58655 then [⟨4,4,0,4,0,4,0,3⟩] else []
    else
      if k < 58679 then
        if k = 58659 then [⟨4,4,0,3,4,0,0,4⟩] else []
      else
        if k = 58679 then [⟨4,4,4,0,0,0,4,3⟩] else []

def index1975Part9 (k : ℕ) : List Row :=
  if k < 59668 then
    if k < 59648 then
      if k < 59620 then
        if k = 59608 then [⟨0,4,3,4,4,4,0,0⟩] else []
      else
        if k = 59620 then [⟨0,4,4,4,4,0,3,0⟩] else []
    else
      if k < 59652 then
        if k = 59648 then [⟨4,0,3,4,4,0,4,0⟩] else []
      else
        if k = 59652 then [⟨4,0,4,4,0,4,3,0⟩] else []
  else
    if k < 59716 then
      if k < 59704 then
        if k = 59668 then [⟨4,4,0,0,4,4,3,0⟩] else []
      else
        if k = 59704 then [⟨4,4,3,0,0,4,0,4⟩] else []
    else
      if k < 60635 then
        if k = 59716 then [⟨4,4,4,0,0,0,3,4⟩] else []
      else
        if k = 60635 then [⟨0,3,4,4,4,4,0,0⟩] else []

def index1975Part10 (k : ℕ) : List Row :=
  if k < 60727 then
    if k < 60703 then
      if k < 60699 then
        if k = 60687 then [⟨4,0,4,4,0,3,4,0⟩] else []
      else
        if k = 60699 then [⟨4,3,0,4,0,4,4,0⟩] else []
    else
      if k < 60715 then
        if k = 60703 then [⟨4,4,0,0,4,3,4,0⟩] else []
      else
        if k = 60715 then [⟨4,3,0,4,4,0,0,4⟩] else []
  else
    if k < 61688 then
      if k < 60731 then
        if k = 60727 then [⟨4,4,0,4,0,3,0,4⟩] else []
      else
        if k = 60731 then [⟨4,3,4,0,0,4,0,4⟩] else []
    else
      if k < 61700 then
        if k = 61688 then [⟨0,4,4,4,3,0,4,0⟩] else []
      else
        if k = 61700 then [⟨3,0,4,4,4,0,4,0⟩] else []

def index1975Part11 (k : ℕ) : List Row :=
  if k < 62719 then
    if k < 61740 then
      if k < 61736 then
        if k = 61724 then [⟨3,4,0,4,0,4,4,0⟩] else []
      else
        if k = 61736 then [⟨4,0,4,4,3,0,0,4⟩,⟨4,4,0,0,3,4,4,0⟩] else []
    else
      if k < 61756 then
        if k = 61740 then [⟨3,4,0,4,4,0,0,4⟩] else []
      else
        if k = 61756 then [⟨3,4,4,0,0,4,0,4⟩] else []
  else
    if k < 62751 then
      if k < 62731 then
        if k = 62719 then [⟨0,4,4,3,4,0,4,0⟩] else []
      else
        if k = 62731 then [⟨0,4,4,4,4,0,0,3⟩] else []
    else
      if k < 62763 then
        if k = 62751 then [⟨4,0,4,3,0,4,4,0⟩] else []
      else
        if k = 62763 then [⟨4,0,4,4,0,4,0,3⟩] else []

def index1975Part12 (k : ℕ) : List Row :=
  if k < 63748 then
    if k < 62791 then
      if k < 62779 then
        if k = 62767 then [⟨4,0,4,3,4,0,0,4⟩] else []
      else
        if k = 62779 then [⟨4,4,0,0,4,4,0,3⟩] else []
    else
      if k < 62795 then
        if k = 62791 then [⟨4,4,0,3,0,4,0,4⟩] else []
      else
        if k = 62795 then [⟨4,4,0,4,0,0,4,3⟩] else []
  else
    if k < 63776 then
      if k < 63752 then
        if k = 63748 then [⟨0,4,3,4,4,0,4,0⟩] else []
      else
        if k = 63752 then [⟨0,4,4,4,0,4,3,0⟩] else []
    else
      if k < 63780 then
        if k = 63776 then [⟨4,0,4,0,4,4,3,0⟩] else []
      else
        if k = 63780 then [⟨4,0,3,4,0,4,4,0⟩] else []

def index1975Part13 (k : ℕ) : List Row :=
  if k < 64787 then
    if k < 63844 then
      if k < 63832 then
        if k = 63796 then [⟨4,0,3,4,4,0,0,4⟩] else []
      else
        if k = 63832 then [⟨4,4,0,4,0,0,3,4⟩] else []
    else
      if k < 64775 then
        if k = 63844 then [⟨4,4,3,0,0,0,4,4⟩] else []
      else
        if k = 64775 then [⟨0,3,4,4,4,0,4,0⟩] else []
  else
    if k < 64823 then
      if k < 64811 then
        if k = 64787 then [⟨0,4,4,4,0,3,4,0⟩] else []
      else
        if k = 64811 then [⟨4,0,4,0,4,3,4,0⟩] else []
    else
      if k < 64835 then
        if k = 64823 then [⟨4,3,0,0,4,4,4,0⟩] else []
      else
        if k = 64835 then [⟨4,0,4,4,0,3,0,4⟩] else []

def index1975Part14 (k : ℕ) : List Row :=
  if k < 65836 then
    if k < 64871 then
      if k < 64851 then
        if k = 64847 then [⟨4,3,0,4,0,4,0,4⟩] else []
      else
        if k = 64851 then [⟨4,4,0,0,4,3,0,4⟩] else []
    else
      if k < 65832 then
        if k = 64871 then [⟨4,3,4,0,0,0,4,4⟩] else []
      else
        if k = 65832 then [⟨3,0,4,4,0,4,4,0⟩] else []
  else
    if k < 65848 then
      if k < 65844 then
        if k = 65836 then [⟨0,4,4,4,3,0,0,4⟩] else []
      else
        if k = 65844 then [⟨4,0,4,0,3,4,4,0⟩] else []
    else
      if k < 65872 then
        if k = 65848 then [⟨3,0,4,4,4,0,0,4⟩,⟨3,4,0,0,4,4,4,0⟩] else []
      else
        if k = 65872 then [⟨3,4,0,4,0,4,0,4⟩] else []

def index1975Part15 (k : ℕ) : List Row :=
  if k < 66867 then
    if k < 66851 then
      if k < 65896 then
        if k = 65884 then [⟨4,4,0,0,3,4,0,4⟩] else []
      else
        if k = 65896 then [⟨3,4,4,0,0,0,4,4⟩] else []
    else
      if k < 66863 then
        if k = 66851 then [⟨0,4,4,3,0,4,4,0⟩] else []
      else
        if k = 66863 then [⟨0,4,4,4,0,4,0,3⟩] else []
  else
    if k < 66899 then
      if k < 66887 then
        if k = 66867 then [⟨0,4,4,3,4,0,0,4⟩] else []
      else
        if k = 66887 then [⟨4,0,4,0,4,4,0,3⟩] else []
    else
      if k < 66903 then
        if k = 66899 then [⟨4,0,4,3,0,4,0,4⟩] else []
      else
        if k = 66903 then [⟨4,0,4,4,0,0,4,3⟩] else []

def index1975Part16 (k : ℕ) : List Row :=
  if k < 67892 then
    if k < 67876 then
      if k < 66931 then
        if k = 66919 then [⟨4,4,0,0,4,0,4,3⟩] else []
      else
        if k = 66931 then [⟨4,4,0,3,0,0,4,4⟩] else []
    else
      if k < 67880 then
        if k = 67876 then [⟨0,4,4,0,4,4,3,0⟩] else []
      else
        if k = 67880 then [⟨0,4,3,4,0,4,4,0⟩] else []
  else
    if k < 67904 then
      if k < 67896 then
        if k = 67892 then [⟨4,0,0,4,4,4,3,0⟩] else []
      else
        if k = 67896 then [⟨0,4,3,4,4,0,0,4⟩] else []
    else
      if k < 67928 then
        if k = 67904 then [⟨4,0,3,0,4,4,4,0⟩] else []
      else
        if k = 67928 then [⟨4,0,3,4,0,4,0,4⟩] else []

def index1975Part17 (k : ℕ) : List Row :=
  if k < 68923 then
    if k < 68907 then
      if k < 67956 then
        if k = 67940 then [⟨4,0,4,4,0,0,3,4⟩] else []
      else
        if k = 67956 then [⟨4,4,0,0,4,0,3,4⟩] else []
    else
      if k < 68911 then
        if k = 68907 then [⟨0,3,4,4,0,4,4,0⟩] else []
      else
        if k = 68911 then [⟨0,4,4,0,4,3,4,0⟩] else []
  else
    if k < 68935 then
      if k < 68927 then
        if k = 68923 then [⟨0,3,4,4,4,0,0,4⟩] else []
      else
        if k = 68927 then [⟨4,0,0,4,4,3,4,0⟩] else []
    else
      if k < 68959 then
        if k = 68935 then [⟨0,4,4,4,0,3,0,4⟩] else []
      else
        if k = 68959 then [⟨4,0,4,0,4,3,0,4⟩] else []

def index1975Part18 (k : ℕ) : List Row :=
  if k < 69960 then
    if k < 69944 then
      if k < 68987 then
        if k = 68971 then [⟨4,3,0,0,4,4,0,4⟩] else []
      else
        if k = 68987 then [⟨4,3,0,4,0,0,4,4⟩] else []
    else
      if k < 69956 then
        if k = 69944 then [⟨0,4,4,0,3,4,4,0⟩] else []
      else
        if k = 69956 then [⟨3,0,4,0,4,4,4,0⟩] else []
  else
    if k < 69992 then
      if k < 69980 then
        if k = 69960 then [⟨4,0,0,4,3,4,4,0⟩] else []
      else
        if k = 69980 then [⟨3,0,4,4,0,4,0,4⟩] else []
    else
      if k < 69996 then
        if k = 69992 then [⟨4,0,4,0,3,4,0,4⟩] else []
      else
        if k = 69996 then [⟨3,4,0,0,4,4,0,4⟩] else []

def index1975Part19 (k : ℕ) : List Row :=
  if k < 70999 then
    if k < 70987 then
      if k < 70024 then
        if k = 70012 then [⟨3,4,0,4,0,0,4,4⟩] else []
      else
        if k = 70024 then [⟨4,4,0,0,3,0,4,4⟩] else []
    else
      if k < 70991 then
        if k = 70987 then [⟨0,4,4,0,4,4,0,3⟩] else []
      else
        if k = 70991 then [⟨4,0,0,3,4,4,4,0⟩] else []
  else
    if k < 71027 then
      if k < 71003 then
        if k = 70999 then [⟨0,4,4,3,0,4,0,4⟩] else []
      else
        if k = 71003 then [⟨0,4,4,4,0,0,4,3⟩,⟨4,0,0,4,4,4,0,3⟩] else []
    else
      if k < 71039 then
        if k = 71027 then [⟨4,0,4,0,4,0,4,3⟩] else []
      else
        if k = 71039 then [⟨4,0,4,3,0,0,4,4⟩] else []

def index1975Part20 (k : ℕ) : List Row :=
  if k < 72040 then
    if k < 72004 then
      if k < 71992 then
        if k = 71051 then [⟨4,4,0,0,0,4,4,3⟩] else []
      else
        if k = 71992 then [⟨0,4,0,4,4,4,3,0⟩] else []
    else
      if k < 72028 then
        if k = 72004 then [⟨0,4,3,0,4,4,4,0⟩] else []
      else
        if k = 72028 then [⟨0,4,3,4,0,4,0,4⟩] else []
  else
    if k < 72064 then
      if k < 72052 then
        if k = 72040 then [⟨0,4,4,4,0,0,3,4⟩] else []
      else
        if k = 72052 then [⟨4,0,3,0,4,4,0,4⟩] else []
    else
      if k < 72068 then
        if k = 72064 then [⟨4,0,4,0,4,0,3,4⟩] else []
      else
        if k = 72068 then [⟨4,0,3,4,0,0,4,4⟩] else []

def index1975Part21 (k : ℕ) : List Row :=
  if k < 73059 then
    if k < 73031 then
      if k < 73027 then
        if k = 72088 then [⟨4,4,0,0,0,4,3,4⟩] else []
      else
        if k = 73027 then [⟨0,4,0,4,4,3,4,0⟩] else []
    else
      if k < 73055 then
        if k = 73031 then [⟨0,3,4,0,4,4,4,0⟩] else []
      else
        if k = 73055 then [⟨0,3,4,4,0,4,0,4⟩] else []
  else
    if k < 73111 then
      if k < 73075 then
        if k = 73059 then [⟨0,4,4,0,4,3,0,4⟩] else []
      else
        if k = 73075 then [⟨4,0,0,4,4,3,0,4⟩] else []
    else
      if k < 73123 then
        if k = 73111 then [⟨4,3,0,0,4,0,4,4⟩] else []
      else
        if k = 73123 then [⟨4,4,0,0,0,3,4,4⟩] else []

def index1975Part22 (k : ℕ) : List Row :=
  if k < 74108 then
    if k < 74092 then
      if k < 74072 then
        if k = 74060 then [⟨0,4,0,4,3,4,4,0⟩] else []
      else
        if k = 74072 then [⟨3,0,0,4,4,4,4,0⟩] else []
    else
      if k < 74104 then
        if k = 74092 then [⟨0,4,4,0,3,4,0,4⟩] else []
      else
        if k = 74104 then [⟨3,0,4,0,4,4,0,4⟩] else []
  else
    if k < 74132 then
      if k < 74120 then
        if k = 74108 then [⟨4,0,0,4,3,4,0,4⟩] else []
      else
        if k = 74120 then [⟨3,0,4,4,0,0,4,4⟩] else []
    else
      if k < 74136 then
        if k = 74132 then [⟨4,0,4,0,3,0,4,4⟩] else []
      else
        if k = 74136 then [⟨3,4,0,0,4,0,4,4⟩] else []

def index1975Part23 (k : ℕ) : List Row :=
  if k < 75143 then
    if k < 75127 then
      if k < 75103 then
        if k = 75091 then [⟨0,4,0,3,4,4,4,0⟩] else []
      else
        if k = 75103 then [⟨0,4,0,4,4,4,0,3⟩] else []
    else
      if k < 75139 then
        if k = 75127 then [⟨0,4,4,0,4,0,4,3⟩] else []
      else
        if k = 75139 then [⟨0,4,4,3,0,0,4,4⟩,⟨4,0,0,3,4,4,0,4⟩] else []
  else
    if k < 76100 then
      if k < 75159 then
        if k = 75143 then [⟨4,0,0,4,4,0,4,3⟩] else []
      else
        if k = 75159 then [⟨4,0,4,0,0,4,4,3⟩] else []
    else
      if k < 76152 then
        if k = 76100 then [⟨0,0,4,4,4,4,3,0⟩] else []
      else
        if k = 76152 then [⟨0,4,3,0,4,4,0,4⟩] else []

def index1975Part24 (k : ℕ) : List Row :=
  if k < 76196 then
    if k < 76180 then
      if k < 76168 then
        if k = 76164 then [⟨0,4,4,0,4,0,3,4⟩] else []
      else
        if k = 76168 then [⟨0,4,3,4,0,0,4,4⟩] else []
    else
      if k < 76192 then
        if k = 76180 then [⟨4,0,0,4,4,0,3,4⟩] else []
      else
        if k = 76192 then [⟨4,0,3,0,4,0,4,4⟩] else []
  else
    if k < 77147 then
      if k < 77135 then
        if k = 76196 then [⟨4,0,4,0,0,4,3,4⟩] else []
      else
        if k = 77135 then [⟨0,0,4,4,4,3,4,0⟩] else []
    else
      if k < 77175 then
        if k = 77147 then [⟨0,3,0,4,4,4,4,0⟩] else []
      else
        if k = 77175 then [⟨0,4,0,4,4,3,0,4⟩] else []

def index1975Part25 (k : ℕ) : List Row :=
  if k < 78168 then
    if k < 77231 then
      if k < 77195 then
        if k = 77179 then [⟨0,3,4,0,4,4,0,4⟩] else []
      else
        if k = 77195 then [⟨0,3,4,4,0,0,4,4⟩] else []
    else
      if k < 77243 then
        if k = 77231 then [⟨4,0,4,0,0,3,4,4⟩] else []
      else
        if k = 77243 then [⟨4,3,0,0,0,4,4,4⟩] else []
  else
    if k < 78220 then
      if k < 78208 then
        if k = 78168 then [⟨0,0,4,4,3,4,4,0⟩] else []
      else
        if k = 78208 then [⟨0,4,0,4,3,4,0,4⟩] else []
    else
      if k < 78232 then
        if k = 78220 then [⟨3,0,0,4,4,4,0,4⟩] else []
      else
        if k = 78232 then [⟨0,4,4,0,3,0,4,4⟩] else []

def index1975Part26 (k : ℕ) : List Row :=
  if k < 79211 then
    if k < 78268 then
      if k < 78248 then
        if k = 78244 then [⟨3,0,4,0,4,0,4,4⟩] else []
      else
        if k = 78248 then [⟨4,0,0,4,3,0,4,4⟩] else []
    else
      if k < 79199 then
        if k = 78268 then [⟨3,4,0,0,0,4,4,4⟩] else []
      else
        if k = 79199 then [⟨0,0,4,3,4,4,4,0⟩] else []
  else
    if k < 79243 then
      if k < 79239 then
        if k = 79211 then [⟨0,0,4,4,4,4,0,3⟩] else []
      else
        if k = 79239 then [⟨0,4,0,3,4,4,0,4⟩] else []
    else
      if k < 79259 then
        if k = 79243 then [⟨0,4,0,4,4,0,4,3⟩] else []
      else
        if k = 79259 then [⟨0,4,4,0,0,4,4,3⟩] else []

def index1975Part27 (k : ℕ) : List Row :=
  if k < 80292 then
    if k < 80228 then
      if k < 79279 then
        if k = 79275 then [⟨4,0,0,4,0,4,4,3⟩] else []
      else
        if k = 79279 then [⟨4,0,0,3,4,0,4,4⟩] else []
    else
      if k < 80280 then
        if k = 80228 then [⟨0,0,3,4,4,4,4,0⟩] else []
      else
        if k = 80280 then [⟨0,4,0,4,4,0,3,4⟩] else []
  else
    if k < 80312 then
      if k < 80296 then
        if k = 80292 then [⟨0,4,3,0,4,0,4,4⟩] else []
      else
        if k = 80296 then [⟨0,4,4,0,0,4,3,4⟩] else []
    else
      if k < 80324 then
        if k = 80312 then [⟨4,0,0,4,0,4,3,4⟩] else []
      else
        if k = 80324 then [⟨4,0,3,0,0,4,4,4⟩] else []

def index1975Part28 (k : ℕ) : List Row :=
  if k < 81347 then
    if k < 81319 then
      if k < 81295 then
        if k = 81283 then [⟨0,0,4,4,4,3,0,4⟩] else []
      else
        if k = 81295 then [⟨0,3,0,4,4,4,0,4⟩] else []
    else
      if k < 81331 then
        if k = 81319 then [⟨0,3,4,0,4,0,4,4⟩] else []
      else
        if k = 81331 then [⟨0,4,4,0,0,3,4,4⟩] else []
  else
    if k < 82348 then
      if k < 82316 then
        if k = 81347 then [⟨4,0,0,4,0,3,4,4⟩] else []
      else
        if k = 82316 then [⟨0,0,4,4,3,4,0,4⟩] else []
    else
      if k < 82360 then
        if k = 82348 then [⟨0,4,0,4,3,0,4,4⟩] else []
      else
        if k = 82360 then [⟨3,0,0,4,4,0,4,4⟩] else []

def index1975Part29 (k : ℕ) : List Row :=
  if k < 83379 then
    if k < 83351 then
      if k < 83347 then
        if k = 82376 then [⟨3,0,4,0,0,4,4,4⟩] else []
      else
        if k = 83347 then [⟨0,0,4,3,4,4,0,4⟩] else []
    else
      if k < 83375 then
        if k = 83351 then [⟨0,0,4,4,4,0,4,3⟩] else []
      else
        if k = 83375 then [⟨0,4,0,4,0,4,4,3⟩] else []
  else
    if k < 83411 then
      if k < 83399 then
        if k = 83379 then [⟨0,4,0,3,4,0,4,4⟩] else []
      else
        if k = 83399 then [⟨4,0,0,0,4,4,4,3⟩] else []
    else
      if k < 84376 then
        if k = 83411 then [⟨4,0,0,3,0,4,4,4⟩] else []
      else
        if k = 84376 then [⟨0,0,3,4,4,4,0,4⟩] else []

def index1975Part30 (k : ℕ) : List Row :=
  if k < 85435 then
    if k < 84424 then
      if k < 84412 then
        if k = 84388 then [⟨0,0,4,4,4,0,3,4⟩] else []
      else
        if k = 84412 then [⟨0,4,0,4,0,4,3,4⟩] else []
    else
      if k < 84436 then
        if k = 84424 then [⟨0,4,3,0,0,4,4,4⟩] else []
      else
        if k = 84436 then [⟨4,0,0,0,4,4,3,4⟩] else []
  else
    if k < 85451 then
      if k < 85447 then
        if k = 85435 then [⟨0,3,0,4,4,0,4,4⟩] else []
      else
        if k = 85447 then [⟨0,4,0,4,0,3,4,4⟩] else []
    else
      if k < 85471 then
        if k = 85451 then [⟨0,3,4,0,0,4,4,4⟩] else []
      else
        if k = 85471 then [⟨4,0,0,0,4,3,4,4⟩] else []

def index1975Part31 (k : ℕ) : List Row :=
  if k < 87487 then
    if k < 86504 then
      if k < 86492 then
        if k = 86456 then [⟨0,0,4,4,3,0,4,4⟩] else []
      else
        if k = 86492 then [⟨3,0,0,4,0,4,4,4⟩] else []
    else
      if k < 87483 then
        if k = 86504 then [⟨4,0,0,0,3,4,4,4⟩] else []
      else
        if k = 87483 then [⟨0,0,4,4,0,4,4,3⟩] else []
  else
    if k < 87511 then
      if k < 87499 then
        if k = 87487 then [⟨0,0,4,3,4,0,4,4⟩] else []
      else
        if k = 87499 then [⟨0,4,0,0,4,4,4,3⟩] else []
    else
      if k < 88516 then
        if k = 87511 then [⟨0,4,0,3,0,4,4,4⟩] else []
      else
        if k = 88516 then [⟨0,0,3,4,4,0,4,4⟩] else []

def index1975Part32 (k : ℕ) : List Row :=
  if k < 89571 then
    if k < 89555 then
      if k < 88536 then
        if k = 88520 then [⟨0,0,4,4,0,4,3,4⟩] else []
      else
        if k = 88536 then [⟨0,4,0,0,4,4,3,4⟩] else []
    else
      if k < 89567 then
        if k = 89555 then [⟨0,0,4,4,0,3,4,4⟩] else []
      else
        if k = 89567 then [⟨0,3,0,4,0,4,4,4⟩] else []
  else
    if k < 90616 then
      if k < 90604 then
        if k = 89571 then [⟨0,4,0,0,4,3,4,4⟩] else []
      else
        if k = 90604 then [⟨0,4,0,0,3,4,4,4⟩] else []
    else
      if k < 91607 then
        if k = 90616 then [⟨3,0,0,0,4,4,4,4⟩] else []
      else
        if k = 91607 then [⟨0,0,4,0,4,4,4,3⟩] else []

def index1975Part33 (k : ℕ) : List Row :=
  if k < 93691 then
    if k < 92648 then
      if k < 92644 then
        if k = 91619 then [⟨0,0,4,3,0,4,4,4⟩] else []
      else
        if k = 92644 then [⟨0,0,4,0,4,4,3,4⟩] else []
    else
      if k < 93679 then
        if k = 92648 then [⟨0,0,3,4,0,4,4,4⟩] else []
      else
        if k = 93679 then [⟨0,0,4,0,4,3,4,4⟩] else []
  else
    if k < 95723 then
      if k < 94712 then
        if k = 93691 then [⟨0,3,0,0,4,4,4,4⟩] else []
      else
        if k = 94712 then [⟨0,0,4,0,3,4,4,4⟩] else []
    else
      if k < 96760 then
        if k = 95723 then [⟨0,0,0,4,4,4,4,3⟩] else []
      else
        if k = 96760 then [⟨0,0,0,4,4,4,3,4⟩] else []

def index1975Part34 (k : ℕ) : List Row :=
  if k < 98828 then
    if k < 97795 then
      if k = 96772 then [⟨0,0,3,0,4,4,4,4⟩] else []
    else
      if k = 97795 then [⟨0,0,0,4,4,3,4,4⟩] else []
  else
    if k < 99859 then
      if k = 98828 then [⟨0,0,0,4,3,4,4,4⟩] else []
    else
      if k = 99859 then [⟨0,0,0,3,4,4,4,4⟩] else []

def index1975 (k : ℕ) : List Row :=
  if k < 67940 then
    if k < 57628 then
      if k < 52415 then
        if k < 47296 then
          if k < 43172 then
            index1975Part0 k
          else
            index1975Part1 k
        else
          if k < 49364 then
            index1975Part2 k
          else
            index1975Part3 k
      else
        if k < 55520 then
          if k < 53480 then
            index1975Part4 k
          else
            index1975Part5 k
        else
          if k < 56599 then
            index1975Part6 k
          else
            index1975Part7 k
    else
      if k < 62767 then
        if k < 60687 then
          if k < 59608 then
            index1975Part8 k
          else
            index1975Part9 k
        else
          if k < 61724 then
            index1975Part10 k
          else
            index1975Part11 k
      else
        if k < 64847 then
          if k < 63796 then
            index1975Part12 k
          else
            index1975Part13 k
        else
          if k < 65884 then
            index1975Part14 k
          else
            if k < 66919 then
              index1975Part15 k
            else
              index1975Part16 k
  else
    if k < 78244 then
      if k < 72088 then
        if k < 70012 then
          if k < 68971 then
            index1975Part17 k
          else
            index1975Part18 k
        else
          if k < 71051 then
            index1975Part19 k
          else
            index1975Part20 k
      else
        if k < 75091 then
          if k < 74060 then
            index1975Part21 k
          else
            index1975Part22 k
        else
          if k < 76164 then
            index1975Part23 k
          else
            if k < 77179 then
              index1975Part24 k
            else
              index1975Part25 k
    else
      if k < 84388 then
        if k < 81283 then
          if k < 79275 then
            index1975Part26 k
          else
            index1975Part27 k
        else
          if k < 82376 then
            index1975Part28 k
          else
            index1975Part29 k
      else
        if k < 88520 then
          if k < 86456 then
            index1975Part30 k
          else
            index1975Part31 k
        else
          if k < 91619 then
            index1975Part32 k
          else
            if k < 96772 then
              index1975Part33 k
            else
              index1975Part34 k

private theorem coverage :
    (rowList 19 7 5 0).all (fun r => (index1975 (200000 * weight 19 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1975 {r : Row} (h : OnRow 19 7 5 0 r) :
    r ∈ index1975 (200000 * weight 19 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
