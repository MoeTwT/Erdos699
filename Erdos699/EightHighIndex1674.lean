module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 16, row 7 with 4 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1674Part0 (k : ℕ) : List Row :=
  if k < 36980 then
    if k < 32872 then
      if k < 28756 then
        if k = 24632 then [⟨4,4,4,4,0,0,0,0⟩] else []
      else
        if k = 28756 then [⟨4,4,4,0,4,0,0,0⟩] else []
    else
      if k < 32888 then
        if k = 32872 then [⟨4,4,0,4,4,0,0,0⟩] else []
      else
        if k = 32888 then [⟨4,4,4,0,0,4,0,0⟩] else []
  else
    if k < 37028 then
      if k < 37004 then
        if k = 36980 then [⟨4,0,4,4,4,0,0,0⟩] else []
      else
        if k = 37004 then [⟨4,4,0,4,0,4,0,0⟩] else []
    else
      if k < 41080 then
        if k = 37028 then [⟨4,4,4,0,0,0,4,0⟩] else []
      else
        if k = 41080 then [⟨0,4,4,4,4,0,0,0⟩] else []

def index1674Part1 (k : ℕ) : List Row :=
  if k < 45212 then
    if k < 41144 then
      if k < 41128 then
        if k = 41112 then [⟨4,0,4,4,0,4,0,0⟩] else []
      else
        if k = 41128 then [⟨4,4,0,0,4,4,0,0⟩] else []
    else
      if k < 41176 then
        if k = 41144 then [⟨4,4,0,4,0,0,4,0⟩] else []
      else
        if k = 41176 then [⟨4,4,4,0,0,0,0,4⟩] else []
  else
    if k < 45252 then
      if k < 45236 then
        if k = 45212 then [⟨0,4,4,4,0,4,0,0⟩] else []
      else
        if k = 45236 then [⟨4,0,4,0,4,4,0,0⟩] else []
    else
      if k < 45268 then
        if k = 45252 then [⟨4,0,4,4,0,0,4,0⟩] else []
      else
        if k = 45268 then [⟨4,4,0,0,4,0,4,0⟩] else []

def index1674Part2 (k : ℕ) : List Row :=
  if k < 49400 then
    if k < 49352 then
      if k < 49336 then
        if k = 45292 then [⟨4,4,0,4,0,0,0,4⟩] else []
      else
        if k = 49336 then [⟨0,4,4,0,4,4,0,0⟩] else []
    else
      if k < 49376 then
        if k = 49352 then [⟨0,4,4,4,0,0,4,0⟩,⟨4,0,0,4,4,4,0,0⟩] else []
      else
        if k = 49376 then [⟨4,0,4,0,4,0,4,0⟩] else []
  else
    if k < 53452 then
      if k < 49416 then
        if k = 49400 then [⟨4,0,4,4,0,0,0,4⟩,⟨4,4,0,0,0,4,4,0⟩] else []
      else
        if k = 49416 then [⟨4,4,0,0,4,0,0,4⟩] else []
    else
      if k < 53476 then
        if k = 53452 then [⟨0,4,0,4,4,4,0,0⟩] else []
      else
        if k = 53476 then [⟨0,4,4,0,4,0,4,0⟩] else []

def index1674Part3 (k : ℕ) : List Row :=
  if k < 53548 then
    if k < 53508 then
      if k < 53500 then
        if k = 53492 then [⟨4,0,0,4,4,0,4,0⟩] else []
      else
        if k = 53500 then [⟨0,4,4,4,0,0,0,4⟩] else []
    else
      if k < 53524 then
        if k = 53508 then [⟨4,0,4,0,0,4,4,0⟩] else []
      else
        if k = 53524 then [⟨4,0,4,0,4,0,0,4⟩] else []
  else
    if k < 57592 then
      if k < 57560 then
        if k = 53548 then [⟨4,4,0,0,0,4,0,4⟩] else []
      else
        if k = 57560 then [⟨0,0,4,4,4,4,0,0⟩] else []
    else
      if k < 57608 then
        if k = 57592 then [⟨0,4,0,4,4,0,4,0⟩] else []
      else
        if k = 57608 then [⟨0,4,4,0,0,4,4,0⟩] else []

def index1674Part4 (k : ℕ) : List Row :=
  if k < 61700 then
    if k < 57656 then
      if k < 57640 then
        if k = 57624 then [⟨0,4,4,0,4,0,0,4⟩,⟨4,0,0,4,0,4,4,0⟩] else []
      else
        if k = 57640 then [⟨4,0,0,4,4,0,0,4⟩] else []
    else
      if k < 57688 then
        if k = 57656 then [⟨4,0,4,0,0,4,0,4⟩] else []
      else
        if k = 57688 then [⟨4,4,0,0,0,0,4,4⟩] else []
  else
    if k < 61740 then
      if k < 61724 then
        if k = 61700 then [⟨0,0,4,4,4,0,4,0⟩] else []
      else
        if k = 61724 then [⟨0,4,0,4,0,4,4,0⟩] else []
    else
      if k < 61748 then
        if k = 61740 then [⟨0,4,0,4,4,0,0,4⟩] else []
      else
        if k = 61748 then [⟨4,0,0,0,4,4,4,0⟩] else []

def index1674Part5 (k : ℕ) : List Row :=
  if k < 65848 then
    if k < 61796 then
      if k < 61772 then
        if k = 61756 then [⟨0,4,4,0,0,4,0,4⟩] else []
      else
        if k = 61772 then [⟨4,0,0,4,0,4,0,4⟩] else []
    else
      if k < 65832 then
        if k = 61796 then [⟨4,0,4,0,0,0,4,4⟩] else []
      else
        if k = 65832 then [⟨0,0,4,4,0,4,4,0⟩] else []
  else
    if k < 65896 then
      if k < 65872 then
        if k = 65848 then [⟨0,0,4,4,4,0,0,4⟩,⟨0,4,0,0,4,4,4,0⟩] else []
      else
        if k = 65872 then [⟨0,4,0,4,0,4,0,4⟩] else []
    else
      if k < 65912 then
        if k = 65896 then [⟨0,4,4,0,0,0,4,4⟩,⟨4,0,0,0,4,4,0,4⟩] else []
      else
        if k = 65912 then [⟨4,0,0,4,0,0,4,4⟩] else []

def index1674Part6 (k : ℕ) : List Row :=
  if k < 70036 then
    if k < 69996 then
      if k < 69980 then
        if k = 69956 then [⟨0,0,4,0,4,4,4,0⟩] else []
      else
        if k = 69980 then [⟨0,0,4,4,0,4,0,4⟩] else []
    else
      if k < 70012 then
        if k = 69996 then [⟨0,4,0,0,4,4,0,4⟩] else []
      else
        if k = 70012 then [⟨0,4,0,4,0,0,4,4⟩] else []
  else
    if k < 74104 then
      if k < 74072 then
        if k = 70036 then [⟨4,0,0,0,4,0,4,4⟩] else []
      else
        if k = 74072 then [⟨0,0,0,4,4,4,4,0⟩] else []
    else
      if k < 74120 then
        if k = 74104 then [⟨0,0,4,0,4,4,0,4⟩] else []
      else
        if k = 74120 then [⟨0,0,4,4,0,0,4,4⟩] else []

def index1674Part7 (k : ℕ) : List Row :=
  if k < 78268 then
    if k < 78220 then
      if k < 74168 then
        if k = 74136 then [⟨0,4,0,0,4,0,4,4⟩] else []
      else
        if k = 74168 then [⟨4,0,0,0,0,4,4,4⟩] else []
    else
      if k < 78244 then
        if k = 78220 then [⟨0,0,0,4,4,4,0,4⟩] else []
      else
        if k = 78244 then [⟨0,0,4,0,4,0,4,4⟩] else []
  else
    if k < 82376 then
      if k < 82360 then
        if k = 78268 then [⟨0,4,0,0,0,4,4,4⟩] else []
      else
        if k = 82360 then [⟨0,0,0,4,4,0,4,4⟩] else []
    else
      if k < 86492 then
        if k = 82376 then [⟨0,0,4,0,0,4,4,4⟩] else []
      else
        if k = 86492 then [⟨0,0,0,4,0,4,4,4⟩] else []

def index1674Part8 (k : ℕ) : List Row :=
  if k < 223603 then
    if k < 222576 then
      if k < 221551 then
        if k = 90616 then [⟨0,0,0,0,4,4,4,4⟩] else []
      else
        if k = 221551 then [⟨5,4,4,3,0,0,0,0⟩] else []
    else
      if k < 222580 then
        if k = 222576 then [⟨4,5,4,3,0,0,0,0⟩] else []
      else
        if k = 222580 then [⟨5,4,3,4,0,0,0,0⟩] else []
  else
    if k < 223607 then
      if k < 223605 then
        if k = 223603 then [⟨4,4,5,3,0,0,0,0⟩] else []
      else
        if k = 223605 then [⟨4,5,3,4,0,0,0,0⟩] else []
    else
      if k < 224644 then
        if k = 223607 then [⟨5,3,4,4,0,0,0,0⟩] else []
      else
        if k = 224644 then [⟨5,4,4,0,3,0,0,0⟩] else []

def index1674Part9 (k : ℕ) : List Row :=
  if k < 226684 then
    if k < 225661 then
      if k < 225659 then
        if k = 225657 then [⟨3,5,4,4,0,0,0,0⟩] else []
      else
        if k = 225659 then [⟨4,3,5,4,0,0,0,0⟩] else []
    else
      if k < 225669 then
        if k = 225661 then [⟨4,4,3,5,0,0,0,0⟩] else []
      else
        if k = 225669 then [⟨4,5,4,0,3,0,0,0⟩] else []
  else
    if k < 226696 then
      if k < 226688 then
        if k = 226684 then [⟨3,4,5,4,0,0,0,0⟩] else []
      else
        if k = 226688 then [⟨4,3,4,5,0,0,0,0⟩] else []
    else
      if k < 226704 then
        if k = 226696 then [⟨4,4,5,0,3,0,0,0⟩] else []
      else
        if k = 226704 then [⟨5,4,3,0,4,0,0,0⟩] else []

def index1674Part10 (k : ℕ) : List Row :=
  if k < 228760 then
    if k < 227731 then
      if k < 227729 then
        if k = 227713 then [⟨3,4,4,5,0,0,0,0⟩] else []
      else
        if k = 227729 then [⟨4,5,3,0,4,0,0,0⟩] else []
    else
      if k < 227743 then
        if k = 227731 then [⟨5,3,4,0,4,0,0,0⟩] else []
      else
        if k = 227743 then [⟨5,4,4,0,0,3,0,0⟩] else []
  else
    if k < 229781 then
      if k < 228768 then
        if k = 228760 then [⟨5,4,0,4,3,0,0,0⟩] else []
      else
        if k = 228768 then [⟨4,5,4,0,0,3,0,0⟩] else []
    else
      if k < 229783 then
        if k = 229781 then [⟨3,5,4,0,4,0,0,0⟩] else []
      else
        if k = 229783 then [⟨4,3,5,0,4,0,0,0⟩] else []

def index1674Part11 (k : ℕ) : List Row :=
  if k < 230816 then
    if k < 229795 then
      if k < 229791 then
        if k = 229785 then [⟨4,5,0,4,3,0,0,0⟩] else []
      else
        if k = 229791 then [⟨5,4,0,3,4,0,0,0⟩] else []
    else
      if k < 230808 then
        if k = 229795 then [⟨4,4,5,0,0,3,0,0⟩] else []
      else
        if k = 230808 then [⟨3,4,5,0,4,0,0,0⟩] else []
  else
    if k < 230848 then
      if k < 230836 then
        if k = 230816 then [⟨4,4,3,0,5,0,0,0⟩,⟨4,5,0,3,4,0,0,0⟩] else []
      else
        if k = 230836 then [⟨5,4,3,0,0,4,0,0⟩] else []
    else
      if k < 231841 then
        if k = 230848 then [⟨5,4,4,0,0,0,3,0⟩] else []
      else
        if k = 231841 then [⟨4,4,0,5,3,0,0,0⟩] else []

def index1674Part12 (k : ℕ) : List Row :=
  if k < 231863 then
    if k < 231859 then
      if k < 231847 then
        if k = 231843 then [⟨4,3,4,0,5,0,0,0⟩] else []
      else
        if k = 231847 then [⟨5,3,0,4,4,0,0,0⟩] else []
    else
      if k < 231861 then
        if k = 231859 then [⟨5,4,0,4,0,3,0,0⟩] else []
      else
        if k = 231861 then [⟨4,5,3,0,0,4,0,0⟩] else []
  else
    if k < 232868 then
      if k < 231873 then
        if k = 231863 then [⟨5,3,4,0,0,4,0,0⟩] else []
      else
        if k = 231873 then [⟨4,5,4,0,0,0,3,0⟩] else []
    else
      if k < 232884 then
        if k = 232868 then [⟨3,4,4,0,5,0,0,0⟩,⟨5,0,4,4,3,0,0,0⟩] else []
      else
        if k = 232884 then [⟨4,5,0,4,0,3,0,0⟩] else []

def index1674Part13 (k : ℕ) : List Row :=
  if k < 233913 then
    if k < 233899 then
      if k < 233897 then
        if k = 232900 then [⟨4,4,5,0,0,0,3,0⟩] else []
      else
        if k = 233897 then [⟨3,5,0,4,4,0,0,0⟩] else []
    else
      if k < 233903 then
        if k = 233899 then [⟨5,0,4,3,4,0,0,0⟩] else []
      else
        if k = 233903 then [⟨4,4,0,3,5,0,0,0⟩] else []
  else
    if k < 233923 then
      if k < 233915 then
        if k = 233913 then [⟨3,5,4,0,0,4,0,0⟩] else []
      else
        if k = 233915 then [⟨4,3,5,0,0,4,0,0⟩] else []
    else
      if k < 233959 then
        if k = 233923 then [⟨5,4,0,3,0,4,0,0⟩] else []
      else
        if k = 233959 then [⟨5,4,4,0,0,0,0,3⟩] else []

def index1674Part14 (k : ℕ) : List Row :=
  if k < 234964 then
    if k < 234940 then
      if k < 234928 then
        if k = 234920 then [⟨4,0,5,4,3,0,0,0⟩] else []
      else
        if k = 234928 then [⟨4,3,0,5,4,0,0,0⟩,⟨5,0,3,4,4,0,0,0⟩] else []
    else
      if k < 234948 then
        if k = 234940 then [⟨3,4,5,0,0,4,0,0⟩,⟨4,4,0,5,0,3,0,0⟩] else []
      else
        if k = 234948 then [⟨4,5,0,3,0,4,0,0⟩] else []
  else
    if k < 234984 then
      if k < 234976 then
        if k = 234964 then [⟨5,4,0,4,0,0,3,0⟩] else []
      else
        if k = 234976 then [⟨5,4,3,0,0,0,4,0⟩] else []
    else
      if k < 235949 then
        if k = 234984 then [⟨4,5,4,0,0,0,0,3⟩] else []
      else
        if k = 235949 then [⟨4,0,4,5,3,0,0,0⟩] else []

def index1674Part15 (k : ℕ) : List Row :=
  if k < 235979 then
    if k < 235959 then
      if k < 235953 then
        if k = 235951 then [⟨4,0,5,3,4,0,0,0⟩] else []
      else
        if k = 235953 then [⟨3,4,0,5,4,0,0,0⟩] else []
    else
      if k < 235967 then
        if k = 235959 then [⟨4,3,0,4,5,0,0,0⟩] else []
      else
        if k = 235967 then [⟨5,0,4,4,0,3,0,0⟩] else []
  else
    if k < 235983 then
      if k < 235981 then
        if k = 235979 then [⟨5,3,0,4,0,4,0,0⟩] else []
      else
        if k = 235981 then [⟨4,4,3,0,0,5,0,0⟩] else []
    else
      if k < 235989 then
        if k = 235983 then [⟨5,4,0,0,4,3,0,0⟩] else []
      else
        if k = 235989 then [⟨4,5,0,4,0,0,3,0⟩] else []

def index1674Part16 (k : ℕ) : List Row :=
  if k < 237008 then
    if k < 236011 then
      if k < 236003 then
        if k = 236001 then [⟨4,5,3,0,0,0,4,0⟩] else []
      else
        if k = 236003 then [⟨5,3,4,0,0,0,4,0⟩] else []
    else
      if k < 236984 then
        if k = 236011 then [⟨4,4,5,0,0,0,0,3⟩] else []
      else
        if k = 236984 then [⟨3,4,0,4,5,0,0,0⟩] else []
  else
    if k < 237993 then
      if k < 237016 then
        if k = 237008 then [⟨4,3,4,0,0,5,0,0⟩,⟨4,5,0,0,4,3,0,0⟩] else []
      else
        if k = 237016 then [⟨5,4,0,0,3,4,0,0⟩] else []
    else
      if k < 238009 then
        if k = 237993 then [⟨0,5,4,4,3,0,0,0⟩] else []
      else
        if k = 238009 then [⟨4,0,3,5,4,0,0,0⟩] else []

def index1674Part17 (k : ℕ) : List Row :=
  if k < 238033 then
    if k < 238029 then
      if k < 238019 then
        if k = 238011 then [⟨4,0,4,3,5,0,0,0⟩] else []
      else
        if k = 238019 then [⟨4,0,5,4,0,3,0,0⟩] else []
    else
      if k < 238031 then
        if k = 238029 then [⟨3,5,0,4,0,4,0,0⟩] else []
      else
        if k = 238031 then [⟨5,0,4,3,0,4,0,0⟩] else []
  else
    if k < 238045 then
      if k < 238041 then
        if k = 238033 then [⟨3,4,4,0,0,5,0,0⟩] else []
      else
        if k = 238041 then [⟨4,5,0,0,3,4,0,0⟩] else []
    else
      if k < 238053 then
        if k = 238045 then [⟨4,4,0,5,0,0,3,0⟩] else []
      else
        if k = 238053 then [⟨3,5,4,0,0,0,4,0⟩] else []

def index1674Part18 (k : ℕ) : List Row :=
  if k < 239024 then
    if k < 238075 then
      if k < 238063 then
        if k = 238055 then [⟨4,3,5,0,0,0,4,0⟩] else []
      else
        if k = 238063 then [⟨5,4,0,3,0,0,4,0⟩] else []
    else
      if k < 239020 then
        if k = 238075 then [⟨5,4,0,4,0,0,0,3⟩] else []
      else
        if k = 239020 then [⟨0,4,5,4,3,0,0,0⟩] else []
  else
    if k < 239040 then
      if k < 239032 then
        if k = 239024 then [⟨0,5,4,3,4,0,0,0⟩] else []
      else
        if k = 239032 then [⟨3,0,5,4,4,0,0,0⟩] else []
    else
      if k < 239048 then
        if k = 239040 then [⟨4,0,3,4,5,0,0,0⟩] else []
      else
        if k = 239048 then [⟨4,0,4,5,0,3,0,0⟩] else []

def index1674Part19 (k : ℕ) : List Row :=
  if k < 239088 then
    if k < 239072 then
      if k < 239068 then
        if k = 239060 then [⟨4,3,0,5,0,4,0,0⟩,⟨5,0,3,4,0,4,0,0⟩] else []
      else
        if k = 239068 then [⟨4,4,0,3,0,5,0,0⟩] else []
    else
      if k < 239080 then
        if k = 239072 then [⟨5,0,4,4,0,0,3,0⟩] else []
      else
        if k = 239080 then [⟨3,4,5,0,0,0,4,0⟩] else []
  else
    if k < 239124 then
      if k < 239100 then
        if k = 239088 then [⟨4,5,0,3,0,0,4,0⟩,⟨5,4,0,0,4,0,3,0⟩] else []
      else
        if k = 239100 then [⟨4,5,0,4,0,0,0,3⟩] else []
    else
      if k < 240049 then
        if k = 239124 then [⟨5,4,3,0,0,0,0,4⟩] else []
      else
        if k = 240049 then [⟨0,4,4,5,3,0,0,0⟩] else []

def index1674Part20 (k : ℕ) : List Row :=
  if k < 240085 then
    if k < 240061 then
      if k < 240053 then
        if k = 240051 then [⟨0,4,5,3,4,0,0,0⟩] else []
      else
        if k = 240053 then [⟨0,5,3,4,4,0,0,0⟩] else []
    else
      if k < 240083 then
        if k = 240061 then [⟨3,0,4,5,4,0,0,0⟩] else []
      else
        if k = 240083 then [⟨4,0,5,3,0,4,0,0⟩] else []
  else
    if k < 240095 then
      if k < 240091 then
        if k = 240085 then [⟨3,4,0,5,0,4,0,0⟩] else []
      else
        if k = 240091 then [⟨5,0,4,0,4,3,0,0⟩] else []
    else
      if k < 240103 then
        if k = 240095 then [⟨4,4,0,0,5,3,0,0⟩] else []
      else
        if k = 240103 then [⟨5,3,0,0,4,4,0,0⟩] else []

def index1674Part21 (k : ℕ) : List Row :=
  if k < 241092 then
    if k < 240149 then
      if k < 240119 then
        if k = 240113 then [⟨4,5,0,0,4,0,3,0⟩] else []
      else
        if k = 240119 then [⟨5,3,0,4,0,0,4,0⟩] else []
    else
      if k < 240151 then
        if k = 240149 then [⟨4,5,3,0,0,0,0,4⟩] else []
      else
        if k = 240151 then [⟨5,3,4,0,0,0,0,4⟩] else []
  else
    if k < 241156 then
      if k < 241124 then
        if k = 241092 then [⟨0,5,4,4,0,3,0,0⟩,⟨3,0,4,4,5,0,0,0⟩] else []
      else
        if k = 241124 then [⟨4,0,5,4,0,0,3,0⟩,⟨4,3,0,4,0,5,0,0⟩,⟨5,0,4,0,3,4,0,0⟩] else []
    else
      if k < 242107 then
        if k = 241156 then [⟨4,4,0,5,0,0,0,3⟩,⟨4,4,3,0,0,0,5,0⟩,⟨5,4,0,0,3,0,4,0⟩] else []
      else
        if k = 242107 then [⟨0,3,5,4,4,0,0,0⟩] else []

def index1674Part22 (k : ℕ) : List Row :=
  if k < 242143 then
    if k < 242119 then
      if k < 242111 then
        if k = 242109 then [⟨0,4,3,5,4,0,0,0⟩] else []
      else
        if k = 242111 then [⟨0,4,4,3,5,0,0,0⟩] else []
    else
      if k < 242141 then
        if k = 242119 then [⟨0,4,5,4,0,3,0,0⟩] else []
      else
        if k = 242141 then [⟨4,0,3,5,0,4,0,0⟩] else []
  else
    if k < 242153 then
      if k < 242149 then
        if k = 242143 then [⟨4,0,5,0,4,3,0,0⟩] else []
      else
        if k = 242149 then [⟨3,4,0,4,0,5,0,0⟩] else []
    else
      if k < 242161 then
        if k = 242153 then [⟨3,5,0,0,4,4,0,0⟩,⟨4,0,4,5,0,0,3,0⟩] else []
      else
        if k = 242161 then [⟨4,4,0,0,3,5,0,0⟩] else []

def index1674Part23 (k : ℕ) : List Row :=
  if k < 242199 then
    if k < 242181 then
      if k < 242171 then
        if k = 242169 then [⟨3,5,0,4,0,0,4,0⟩] else []
      else
        if k = 242171 then [⟨5,0,4,3,0,0,4,0⟩] else []
    else
      if k < 242183 then
        if k = 242181 then [⟨4,5,0,0,3,0,4,0⟩] else []
      else
        if k = 242183 then [⟨4,3,4,0,0,0,5,0⟩,⟨5,0,4,4,0,0,0,3⟩] else []
  else
    if k < 242203 then
      if k < 242201 then
        if k = 242199 then [⟨5,4,0,0,4,0,0,3⟩] else []
      else
        if k = 242201 then [⟨3,5,4,0,0,0,0,4⟩] else []
    else
      if k < 242211 then
        if k = 242203 then [⟨4,3,5,0,0,0,0,4⟩] else []
      else
        if k = 242211 then [⟨5,4,0,3,0,0,0,4⟩] else []

def index1674Part24 (k : ℕ) : List Row :=
  if k < 243164 then
    if k < 243148 then
      if k < 243140 then
        if k = 243136 then [⟨0,3,4,5,4,0,0,0⟩] else []
      else
        if k = 243140 then [⟨0,4,3,4,5,0,0,0⟩] else []
    else
      if k < 243156 then
        if k = 243148 then [⟨0,4,4,5,0,3,0,0⟩] else []
      else
        if k = 243156 then [⟨0,5,4,3,0,4,0,0⟩] else []
  else
    if k < 243184 then
      if k < 243176 then
        if k = 243164 then [⟨3,0,5,4,0,4,0,0⟩] else []
      else
        if k = 243176 then [⟨4,0,4,3,0,5,0,0⟩,⟨4,0,5,0,3,4,0,0⟩] else []
    else
      if k < 243196 then
        if k = 243184 then [⟨5,0,3,0,4,4,0,0⟩] else []
      else
        if k = 243196 then [⟨5,0,4,0,4,0,3,0⟩] else []

def index1674Part25 (k : ℕ) : List Row :=
  if k < 243228 then
    if k < 243220 then
      if k < 243208 then
        if k = 243200 then [⟨4,3,0,5,0,0,4,0⟩,⟨4,4,0,0,5,0,3,0⟩,⟨5,0,3,4,0,0,4,0⟩] else []
      else
        if k = 243208 then [⟨3,4,4,0,0,0,5,0⟩] else []
    else
      if k < 243224 then
        if k = 243220 then [⟨5,4,0,0,0,4,3,0⟩] else []
      else
        if k = 243224 then [⟨4,5,0,0,4,0,0,3⟩] else []
  else
    if k < 244167 then
      if k < 243236 then
        if k = 243228 then [⟨3,4,5,0,0,0,0,4⟩] else []
      else
        if k = 243236 then [⟨4,5,0,3,0,0,0,4⟩] else []
    else
      if k < 244183 then
        if k = 244167 then [⟨0,3,4,4,5,0,0,0⟩] else []
      else
        if k = 244183 then [⟨0,4,5,3,0,4,0,0⟩] else []

def index1674Part26 (k : ℕ) : List Row :=
  if k < 244205 then
    if k < 244197 then
      if k < 244193 then
        if k = 244185 then [⟨0,5,3,4,0,4,0,0⟩] else []
      else
        if k = 244193 then [⟨3,0,4,5,0,4,0,0⟩] else []
    else
      if k < 244203 then
        if k = 244197 then [⟨0,5,4,4,0,0,3,0⟩] else []
      else
        if k = 244203 then [⟨4,0,4,0,5,3,0,0⟩] else []
  else
    if k < 244215 then
      if k < 244207 then
        if k = 244205 then [⟨4,0,3,4,0,5,0,0⟩] else []
      else
        if k = 244207 then [⟨5,0,0,4,4,3,0,0⟩] else []
    else
      if k < 244223 then
        if k = 244215 then [⟨4,3,0,0,5,4,0,0⟩] else []
      else
        if k = 244223 then [⟨4,0,5,3,0,0,4,0⟩] else []

def index1674Part27 (k : ℕ) : List Row :=
  if k < 244255 then
    if k < 244243 then
      if k < 244235 then
        if k = 244225 then [⟨3,4,0,5,0,0,4,0⟩] else []
      else
        if k = 244235 then [⟨4,0,5,4,0,0,0,3⟩] else []
    else
      if k < 244245 then
        if k = 244243 then [⟨4,4,0,3,0,0,5,0⟩,⟨5,3,0,0,4,0,4,0⟩] else []
      else
        if k = 244245 then [⟨4,5,0,0,0,4,3,0⟩] else []
  else
    if k < 245216 then
      if k < 244267 then
        if k = 244255 then [⟨5,4,0,0,0,3,4,0⟩] else []
      else
        if k = 244267 then [⟨5,3,0,4,0,0,0,4⟩] else []
    else
      if k < 245224 then
        if k = 245216 then [⟨0,5,4,0,4,3,0,0⟩] else []
      else
        if k = 245224 then [⟨0,4,5,4,0,0,3,0⟩] else []

def index1674Part28 (k : ℕ) : List Row :=
  if k < 245304 then
    if k < 245264 then
      if k < 245248 then
        if k = 245240 then [⟨3,4,0,0,5,4,0,0⟩,⟨5,0,0,4,3,4,0,0⟩] else []
      else
        if k = 245248 then [⟨4,0,5,0,4,0,3,0⟩,⟨4,3,0,0,4,5,0,0⟩] else []
    else
      if k < 245280 then
        if k = 245264 then [⟨4,0,4,5,0,0,0,3⟩,⟨5,0,4,0,3,0,4,0⟩] else []
      else
        if k = 245280 then [⟨4,5,0,0,0,3,4,0⟩] else []
  else
    if k < 246241 then
      if k < 246239 then
        if k = 245304 then [⟨5,4,0,0,3,0,0,4⟩] else []
      else
        if k = 246239 then [⟨0,3,5,4,0,4,0,0⟩] else []
    else
      if k < 246243 then
        if k = 246241 then [⟨0,4,3,5,0,4,0,0⟩] else []
      else
        if k = 246243 then [⟨0,4,5,0,4,3,0,0⟩] else []

def index1674Part29 (k : ℕ) : List Row :=
  if k < 246271 then
    if k < 246257 then
      if k < 246253 then
        if k = 246249 then [⟨0,5,4,0,3,4,0,0⟩] else []
      else
        if k = 246253 then [⟨0,4,4,5,0,0,3,0⟩] else []
    else
      if k < 246269 then
        if k = 246257 then [⟨3,0,4,4,0,5,0,0⟩] else []
      else
        if k = 246269 then [⟨4,0,4,0,3,5,0,0⟩] else []
  else
    if k < 246281 then
      if k < 246273 then
        if k = 246271 then [⟨5,0,0,3,4,4,0,0⟩] else []
      else
        if k = 246273 then [⟨3,4,0,0,4,5,0,0⟩] else []
    else
      if k < 246293 then
        if k = 246281 then [⟨4,0,3,5,0,0,4,0⟩] else []
      else
        if k = 246293 then [⟨3,5,0,0,4,0,4,0⟩] else []

def index1674Part30 (k : ℕ) : List Row :=
  if k < 246319 then
    if k < 246311 then
      if k < 246307 then
        if k = 246299 then [⟨4,3,0,4,0,0,5,0⟩] else []
      else
        if k = 246307 then [⟨5,0,4,0,4,0,0,3⟩] else []
    else
      if k < 246317 then
        if k = 246311 then [⟨4,4,0,0,5,0,0,3⟩] else []
      else
        if k = 246317 then [⟨3,5,0,4,0,0,0,4⟩] else []
  else
    if k < 246331 then
      if k < 246329 then
        if k = 246319 then [⟨5,0,4,3,0,0,0,4⟩] else []
      else
        if k = 246329 then [⟨4,5,0,0,3,0,0,4⟩] else []
    else
      if k < 246341 then
        if k = 246331 then [⟨5,4,0,0,0,4,0,3⟩] else []
      else
        if k = 246341 then [⟨4,4,3,0,0,0,0,5⟩] else []

def index1674Part31 (k : ℕ) : List Row :=
  if k < 247304 then
    if k < 247288 then
      if k < 247276 then
        if k = 247268 then [⟨0,3,4,5,0,4,0,0⟩] else []
      else
        if k = 247276 then [⟨0,4,4,3,0,5,0,0⟩,⟨0,4,5,0,3,4,0,0⟩] else []
    else
      if k < 247296 then
        if k = 247288 then [⟨3,0,5,0,4,4,0,0⟩,⟨4,0,0,5,4,3,0,0⟩] else []
      else
        if k = 247296 then [⟨0,5,4,3,0,0,4,0⟩,⟨4,0,3,0,5,4,0,0⟩] else []
  else
    if k < 247312 then
      if k < 247308 then
        if k = 247304 then [⟨3,0,5,4,0,0,4,0⟩] else []
      else
        if k = 247308 then [⟨0,5,4,4,0,0,0,3⟩,⟨4,0,4,0,5,0,3,0⟩] else []
    else
      if k < 247316 then
        if k = 247312 then [⟨5,0,0,4,4,0,3,0⟩] else []
      else
        if k = 247316 then [⟨4,0,5,0,3,0,4,0⟩] else []

def index1674Part32 (k : ℕ) : List Row :=
  if k < 247356 then
    if k < 247336 then
      if k < 247328 then
        if k = 247324 then [⟨3,4,0,4,0,0,5,0⟩,⟨5,0,3,0,4,0,4,0⟩] else []
      else
        if k = 247328 then [⟨5,0,4,0,0,4,3,0⟩] else []
    else
      if k < 247348 then
        if k = 247336 then [⟨4,4,0,0,3,0,5,0⟩] else []
      else
        if k = 247348 then [⟨4,3,0,5,0,0,0,4⟩,⟨5,0,3,4,0,0,0,4⟩] else []
  else
    if k < 248303 then
      if k < 247368 then
        if k = 247356 then [⟨4,5,0,0,0,4,0,3⟩] else []
      else
        if k = 247368 then [⟨4,3,4,0,0,0,0,5⟩] else []
    else
      if k < 248305 then
        if k = 248303 then [⟨0,4,4,0,5,3,0,0⟩] else []
      else
        if k = 248305 then [⟨0,4,3,4,0,5,0,0⟩] else []

def index1674Part33 (k : ℕ) : List Row :=
  if k < 248325 then
    if k < 248321 then
      if k < 248319 then
        if k = 248309 then [⟨0,5,3,0,4,4,0,0⟩] else []
      else
        if k = 248319 then [⟨4,0,0,4,5,3,0,0⟩] else []
    else
      if k < 248323 then
        if k = 248321 then [⟨0,5,4,0,4,0,3,0⟩,⟨4,0,0,5,3,4,0,0⟩] else []
      else
        if k = 248323 then [⟨0,4,5,3,0,0,4,0⟩] else []
  else
    if k < 248333 then
      if k < 248329 then
        if k = 248325 then [⟨0,5,3,4,0,0,4,0⟩] else []
      else
        if k = 248329 then [⟨4,0,3,0,4,5,0,0⟩] else []
    else
      if k < 248335 then
        if k = 248333 then [⟨3,0,4,5,0,0,4,0⟩] else []
      else
        if k = 248335 then [⟨0,4,5,4,0,0,0,3⟩] else []

def index1674Part34 (k : ℕ) : List Row :=
  if k < 248365 then
    if k < 248359 then
      if k < 248355 then
        if k = 248351 then [⟨4,0,4,3,0,0,5,0⟩] else []
      else
        if k = 248355 then [⟨4,3,0,0,5,0,4,0⟩] else []
    else
      if k < 248363 then
        if k = 248359 then [⟨4,0,5,0,4,0,0,3⟩] else []
      else
        if k = 248363 then [⟨5,0,4,0,0,3,4,0⟩] else []
  else
    if k < 248373 then
      if k < 248371 then
        if k = 248365 then [⟨4,4,0,0,0,5,3,0⟩] else []
      else
        if k = 248371 then [⟨4,0,5,3,0,0,0,4⟩] else []
    else
      if k < 248375 then
        if k = 248373 then [⟨3,4,0,5,0,0,0,4⟩] else []
      else
        if k = 248375 then [⟨5,3,0,0,0,4,4,0⟩] else []

def index1674Part35 (k : ℕ) : List Row :=
  if k < 249348 then
    if k < 248403 then
      if k < 248393 then
        if k = 248391 then [⟨5,3,0,0,4,0,0,4⟩] else []
      else
        if k = 248393 then [⟨3,4,4,0,0,0,0,5⟩] else []
    else
      if k < 249332 then
        if k = 248403 then [⟨5,4,0,0,0,3,0,4⟩] else []
      else
        if k = 249332 then [⟨0,3,4,4,0,5,0,0⟩,⟨0,5,0,4,4,3,0,0⟩] else []
  else
    if k < 249380 then
      if k < 249364 then
        if k = 249348 then [⟨0,4,5,0,4,0,3,0⟩,⟨3,0,4,0,5,4,0,0⟩] else []
      else
        if k = 249364 then [⟨0,4,4,5,0,0,0,3⟩] else []
    else
      if k < 249412 then
        if k = 249380 then [⟨3,4,0,0,5,0,4,0⟩,⟨4,0,3,4,0,0,5,0⟩,⟨4,0,5,0,0,4,3,0⟩,⟨5,0,0,4,3,0,4,0⟩] else []
      else
        if k = 249412 then [⟨5,0,4,0,3,0,0,4⟩] else []

def index1674Part36 (k : ℕ) : List Row :=
  if k < 250379 then
    if k < 250365 then
      if k < 250363 then
        if k = 249428 then [⟨4,4,0,3,0,0,0,5⟩,⟨4,5,0,0,0,3,0,4⟩] else []
      else
        if k = 250363 then [⟨0,3,5,0,4,4,0,0⟩] else []
    else
      if k < 250369 then
        if k = 250365 then [⟨0,5,0,4,3,4,0,0⟩] else []
      else
        if k = 250369 then [⟨0,4,4,0,3,5,0,0⟩] else []
  else
    if k < 250383 then
      if k < 250381 then
        if k = 250379 then [⟨0,3,5,4,0,0,4,0⟩] else []
      else
        if k = 250381 then [⟨0,4,3,5,0,0,4,0⟩,⟨3,0,4,0,4,5,0,0⟩] else []
    else
      if k < 250385 then
        if k = 250383 then [⟨4,0,0,3,5,4,0,0⟩] else []
      else
        if k = 250385 then [⟨4,0,0,4,3,5,0,0⟩] else []

def index1674Part37 (k : ℕ) : List Row :=
  if k < 250419 then
    if k < 250411 then
      if k < 250393 then
        if k = 250389 then [⟨0,5,4,0,3,0,4,0⟩] else []
      else
        if k = 250393 then [⟨4,0,0,5,4,0,3,0⟩] else []
    else
      if k < 250415 then
        if k = 250411 then [⟨5,0,0,3,4,0,4,0⟩] else []
      else
        if k = 250415 then [⟨4,0,5,0,0,3,4,0⟩] else []
  else
    if k < 250425 then
      if k < 250423 then
        if k = 250419 then [⟨4,0,4,0,5,0,0,3⟩] else []
      else
        if k = 250423 then [⟨4,3,0,0,4,0,5,0⟩,⟨5,0,0,4,4,0,0,3⟩] else []
    else
      if k < 250429 then
        if k = 250425 then [⟨3,5,0,0,0,4,4,0⟩] else []
      else
        if k = 250429 then [⟨4,0,3,5,0,0,0,4⟩] else []

def index1674Part38 (k : ℕ) : List Row :=
  if k < 251388 then
    if k < 250441 then
      if k < 250439 then
        if k = 250435 then [⟨4,4,0,0,0,3,5,0⟩] else []
      else
        if k = 250439 then [⟨5,0,4,0,0,4,0,3⟩] else []
    else
      if k < 250471 then
        if k = 250441 then [⟨3,5,0,0,4,0,0,4⟩] else []
      else
        if k = 250471 then [⟨5,4,0,0,0,0,4,3⟩] else []
  else
    if k < 251408 then
      if k < 251396 then
        if k = 251388 then [⟨0,4,0,5,4,3,0,0⟩] else []
      else
        if k = 251396 then [⟨0,4,3,0,5,4,0,0⟩,⟨0,5,0,3,4,4,0,0⟩] else []
    else
      if k < 251416 then
        if k = 251408 then [⟨0,3,4,5,0,0,4,0⟩,⟨0,4,4,0,5,0,3,0⟩] else []
      else
        if k = 251416 then [⟨0,4,5,0,3,0,4,0⟩,⟨4,0,0,3,4,5,0,0⟩] else []

def index1674Part39 (k : ℕ) : List Row :=
  if k < 251444 then
    if k < 251432 then
      if k < 251428 then
        if k = 251424 then [⟨4,0,0,4,5,0,3,0⟩] else []
      else
        if k = 251428 then [⟨3,0,5,0,4,0,4,0⟩] else []
    else
      if k < 251436 then
        if k = 251432 then [⟨0,5,4,0,4,0,0,3⟩,⟨3,0,4,4,0,0,5,0⟩] else []
      else
        if k = 251436 then [⟨4,0,3,0,5,0,4,0⟩] else []
  else
    if k < 251452 then
      if k < 251448 then
        if k = 251444 then [⟨0,5,4,3,0,0,0,4⟩,⟨4,0,4,0,3,0,5,0⟩,⟨5,0,0,4,0,4,3,0⟩] else []
      else
        if k = 251448 then [⟨3,4,0,0,4,0,5,0⟩] else []
    else
      if k < 251456 then
        if k = 251452 then [⟨3,0,5,4,0,0,0,4⟩] else []
      else
        if k = 251456 then [⟨5,0,3,0,0,4,4,0⟩] else []

def index1674Part40 (k : ℕ) : List Row :=
  if k < 251496 then
    if k < 251476 then
      if k < 251472 then
        if k = 251464 then [⟨4,0,5,0,3,0,0,4⟩] else []
      else
        if k = 251472 then [⟨5,0,3,0,4,0,0,4⟩] else []
    else
      if k < 251484 then
        if k = 251476 then [⟨4,4,0,0,0,5,0,3⟩] else []
      else
        if k = 251484 then [⟨4,3,0,4,0,0,0,5⟩] else []
  else
    if k < 252419 then
      if k < 251508 then
        if k = 251496 then [⟨4,5,0,0,0,0,4,3⟩] else []
      else
        if k = 251508 then [⟨5,4,0,0,0,0,3,4⟩] else []
    else
      if k < 252421 then
        if k = 252419 then [⟨0,4,0,4,5,3,0,0⟩] else []
      else
        if k = 252421 then [⟨0,4,0,5,3,4,0,0⟩] else []

def index1674Part41 (k : ℕ) : List Row :=
  if k < 252449 then
    if k < 252433 then
      if k < 252429 then
        if k = 252423 then [⟨0,3,4,0,5,4,0,0⟩] else []
      else
        if k = 252429 then [⟨0,4,3,0,4,5,0,0⟩] else []
    else
      if k < 252437 then
        if k = 252433 then [⟨3,0,0,5,4,4,0,0⟩] else []
      else
        if k = 252437 then [⟨0,5,0,4,4,0,3,0⟩] else []
  else
    if k < 252453 then
      if k < 252451 then
        if k = 252449 then [⟨0,5,3,0,4,0,4,0⟩] else []
      else
        if k = 252451 then [⟨0,4,4,3,0,0,5,0⟩] else []
    else
      if k < 252459 then
        if k = 252453 then [⟨0,5,4,0,0,4,3,0⟩] else []
      else
        if k = 252459 then [⟨0,4,5,0,4,0,0,3⟩] else []

def index1674Part42 (k : ℕ) : List Row :=
  if k < 252481 then
    if k < 252473 then
      if k < 252471 then
        if k = 252461 then [⟨4,0,0,5,3,0,4,0⟩] else []
      else
        if k = 252471 then [⟨0,4,5,3,0,0,0,4⟩] else []
    else
      if k < 252479 then
        if k = 252473 then [⟨0,5,3,4,0,0,0,4⟩,⟨4,0,4,0,0,5,3,0⟩] else []
      else
        if k = 252479 then [⟨5,0,0,4,0,3,4,0⟩] else []
  else
    if k < 252503 then
      if k < 252491 then
        if k = 252481 then [⟨3,0,4,5,0,0,0,4⟩] else []
      else
        if k = 252491 then [⟨4,0,5,0,0,4,0,3⟩] else []
    else
      if k < 252509 then
        if k = 252503 then [⟨4,3,0,0,5,0,0,4⟩] else []
      else
        if k = 252509 then [⟨3,4,0,4,0,0,0,5⟩] else []

def index1674Part43 (k : ℕ) : List Row :=
  if k < 253456 then
    if k < 252523 then
      if k < 252521 then
        if k = 252511 then [⟨5,0,4,0,0,3,0,4⟩] else []
      else
        if k = 252521 then [⟨4,4,0,0,3,0,0,5⟩] else []
    else
      if k < 252533 then
        if k = 252523 then [⟨5,3,0,0,0,4,0,4⟩] else []
      else
        if k = 252533 then [⟨4,5,0,0,0,0,3,4⟩] else []
  else
    if k < 253480 then
      if k < 253464 then
        if k = 253456 then [⟨0,3,4,0,4,5,0,0⟩] else []
      else
        if k = 253464 then [⟨3,0,0,4,5,4,0,0⟩] else []
    else
      if k < 253488 then
        if k = 253480 then [⟨0,4,3,4,0,0,5,0⟩,⟨0,4,5,0,0,4,3,0⟩] else []
      else
        if k = 253488 then [⟨0,5,4,0,0,3,4,0⟩,⟨3,0,4,0,5,0,4,0⟩] else []

def index1674Part44 (k : ℕ) : List Row :=
  if k < 254467 then
    if k < 253528 then
      if k < 253520 then
        if k = 253504 then [⟨4,0,0,5,4,0,0,3⟩,⟨4,0,3,0,4,0,5,0⟩] else []
      else
        if k = 253520 then [⟨4,3,0,0,0,5,4,0⟩] else []
    else
      if k < 253536 then
        if k = 253528 then [⟨3,4,0,0,5,0,0,4⟩,⟨5,0,0,4,3,0,0,4⟩] else []
      else
        if k = 253536 then [⟨4,0,4,3,0,0,0,5⟩] else []
  else
    if k < 254485 then
      if k < 254483 then
        if k = 254467 then [⟨0,0,5,4,4,3,0,0⟩] else []
      else
        if k = 254483 then [⟨0,4,0,3,5,4,0,0⟩] else []
    else
      if k < 254493 then
        if k = 254485 then [⟨0,4,0,4,3,5,0,0⟩] else []
      else
        if k = 254493 then [⟨0,4,0,5,4,0,3,0⟩] else []

def index1674Part45 (k : ℕ) : List Row :=
  if k < 254515 then
    if k < 254505 then
      if k < 254503 then
        if k = 254497 then [⟨3,0,0,4,4,5,0,0⟩] else []
      else
        if k = 254503 then [⟨0,3,5,0,4,0,4,0⟩] else []
    else
      if k < 254507 then
        if k = 254505 then [⟨0,5,0,4,3,0,4,0⟩] else []
      else
        if k = 254507 then [⟨0,3,4,4,0,0,5,0⟩] else []
  else
    if k < 254523 then
      if k < 254519 then
        if k = 254515 then [⟨0,4,5,0,0,3,4,0⟩] else []
      else
        if k = 254519 then [⟨0,4,4,0,5,0,0,3⟩] else []
    else
      if k < 254525 then
        if k = 254523 then [⟨4,0,0,3,5,0,4,0⟩] else []
      else
        if k = 254525 then [⟨4,0,0,5,0,4,3,0⟩] else []

def index1674Part46 (k : ℕ) : List Row :=
  if k < 254543 then
    if k < 254535 then
      if k < 254529 then
        if k = 254527 then [⟨0,3,5,4,0,0,0,4⟩] else []
      else
        if k = 254529 then [⟨0,4,3,5,0,0,0,4⟩] else []
    else
      if k < 254537 then
        if k = 254535 then [⟨4,0,0,4,5,0,0,3⟩] else []
      else
        if k = 254537 then [⟨0,5,4,0,3,0,0,4⟩] else []
  else
    if k < 254555 then
      if k < 254545 then
        if k = 254543 then [⟨4,0,4,0,0,3,5,0⟩,⟨5,0,0,3,0,4,4,0⟩] else []
      else
        if k = 254545 then [⟨3,4,0,0,0,5,4,0⟩] else []
    else
      if k < 254559 then
        if k = 254555 then [⟨4,3,0,0,0,4,5,0⟩,⟨5,0,0,4,0,4,0,3⟩] else []
      else
        if k = 254559 then [⟨5,0,0,3,4,0,0,4⟩] else []

def index1674Part47 (k : ℕ) : List Row :=
  if k < 255496 then
    if k < 254573 then
      if k < 254565 then
        if k = 254563 then [⟨4,0,5,0,0,3,0,4⟩] else []
      else
        if k = 254565 then [⟨4,0,3,4,0,0,0,5⟩] else []
    else
      if k < 254579 then
        if k = 254573 then [⟨3,5,0,0,0,4,0,4⟩] else []
      else
        if k = 254579 then [⟨5,0,4,0,0,0,4,3⟩] else []
  else
    if k < 255508 then
      if k < 255500 then
        if k = 255496 then [⟨0,0,4,5,4,3,0,0⟩] else []
      else
        if k = 255500 then [⟨0,0,5,4,3,4,0,0⟩] else []
    else
      if k < 255516 then
        if k = 255508 then [⟨0,3,0,5,4,4,0,0⟩] else []
      else
        if k = 255516 then [⟨0,4,0,3,4,5,0,0⟩] else []

def index1674Part48 (k : ℕ) : List Row :=
  if k < 255556 then
    if k < 255544 then
      if k < 255536 then
        if k = 255524 then [⟨0,4,0,4,5,0,3,0⟩] else []
      else
        if k = 255536 then [⟨0,4,3,0,5,0,4,0⟩,⟨0,5,0,3,4,0,4,0⟩] else []
    else
      if k < 255548 then
        if k = 255544 then [⟨0,4,4,0,3,0,5,0⟩] else []
      else
        if k = 255548 then [⟨0,5,0,4,4,0,0,3⟩] else []
  else
    if k < 255564 then
      if k < 255560 then
        if k = 255556 then [⟨0,3,4,5,0,0,0,4⟩,⟨3,0,4,0,4,0,5,0⟩] else []
      else
        if k = 255560 then [⟨3,0,5,0,0,4,4,0⟩,⟨4,0,0,4,3,0,5,0⟩,⟨4,0,0,5,0,3,4,0⟩] else []
    else
      if k < 255568 then
        if k = 255564 then [⟨0,4,5,0,3,0,0,4⟩,⟨0,5,4,0,0,4,0,3⟩] else []
      else
        if k = 255568 then [⟨5,0,0,0,4,4,3,0⟩] else []

def index1674Part49 (k : ℕ) : List Row :=
  if k < 255608 then
    if k < 255584 then
      if k < 255580 then
        if k = 255576 then [⟨3,0,5,0,4,0,0,4⟩] else []
      else
        if k = 255580 then [⟨3,4,0,0,0,4,5,0⟩] else []
    else
      if k < 255604 then
        if k = 255584 then [⟨4,0,3,0,5,0,0,4⟩,⟨4,0,4,0,0,5,0,3⟩] else []
      else
        if k = 255604 then [⟨5,0,3,0,0,4,0,4⟩] else []
  else
    if k < 255620 then
      if k < 255616 then
        if k = 255608 then [⟨4,3,0,0,4,0,0,5⟩] else []
      else
        if k = 255616 then [⟨5,0,4,0,0,0,3,4⟩] else []
    else
      if k < 256527 then
        if k = 255620 then [⟨4,4,0,0,0,3,0,5⟩] else []
      else
        if k = 256527 then [⟨0,0,4,4,5,3,0,0⟩] else []

def index1674Part50 (k : ℕ) : List Row :=
  if k < 256563 then
    if k < 256539 then
      if k < 256531 then
        if k = 256529 then [⟨0,0,4,5,3,4,0,0⟩] else []
      else
        if k = 256531 then [⟨0,0,5,3,4,4,0,0⟩] else []
    else
      if k < 256561 then
        if k = 256539 then [⟨0,3,0,4,5,4,0,0⟩] else []
      else
        if k = 256561 then [⟨0,4,0,5,3,0,4,0⟩] else []
  else
    if k < 256573 then
      if k < 256569 then
        if k = 256563 then [⟨0,3,4,0,5,0,4,0⟩] else []
      else
        if k = 256569 then [⟨0,5,0,4,0,4,3,0⟩] else []
    else
      if k < 256581 then
        if k = 256573 then [⟨0,4,4,0,0,5,3,0⟩,⟨3,0,0,5,4,0,4,0⟩] else []
      else
        if k = 256581 then [⟨0,5,3,0,0,4,4,0⟩] else []

def index1674Part51 (k : ℕ) : List Row :=
  if k < 256603 then
    if k < 256597 then
      if k < 256591 then
        if k = 256589 then [⟨4,0,0,4,0,5,3,0⟩] else []
      else
        if k = 256591 then [⟨0,4,5,0,0,4,0,3⟩,⟨4,0,0,3,4,0,5,0⟩] else []
    else
      if k < 256601 then
        if k = 256597 then [⟨0,5,3,0,4,0,0,4⟩] else []
      else
        if k = 256601 then [⟨4,0,3,0,0,5,4,0⟩] else []
  else
    if k < 256617 then
      if k < 256609 then
        if k = 256603 then [⟨5,0,0,0,4,3,4,0⟩] else []
      else
        if k = 256609 then [⟨4,0,0,5,3,0,0,4⟩] else []
    else
      if k < 256627 then
        if k = 256617 then [⟨3,0,4,4,0,0,0,5⟩] else []
      else
        if k = 256627 then [⟨5,0,0,4,0,3,0,4⟩] else []

def index1674Part52 (k : ℕ) : List Row :=
  if k < 256663 then
    if k < 256633 then
      if k < 256631 then
        if k = 256629 then [⟨4,0,4,0,3,0,0,5⟩] else []
      else
        if k = 256631 then [⟨4,0,5,0,0,0,4,3⟩] else []
    else
      if k < 256651 then
        if k = 256633 then [⟨3,4,0,0,4,0,0,5⟩] else []
      else
        if k = 256651 then [⟨4,4,0,0,0,0,5,3⟩] else []
  else
    if k < 257604 then
      if k < 257572 then
        if k = 256663 then [⟨5,3,0,0,0,0,4,4⟩] else []
      else
        if k = 257572 then [⟨0,0,5,4,4,0,3,0⟩,⟨0,3,0,4,4,5,0,0⟩] else []
    else
      if k < 257636 then
        if k = 257604 then [⟨0,4,0,5,4,0,0,3⟩,⟨0,4,3,0,4,0,5,0⟩,⟨0,5,0,4,0,3,4,0⟩,⟨3,0,0,4,5,0,4,0⟩] else []
      else
        if k = 257636 then [⟨0,4,4,3,0,0,0,5⟩,⟨0,5,4,0,0,3,0,4⟩,⟨3,0,4,0,5,0,0,4⟩,⟨4,0,0,5,0,4,0,3⟩,⟨4,0,3,0,0,4,5,0⟩,⟨5,0,0,0,3,4,4,0⟩] else []

def index1674Part53 (k : ℕ) : List Row :=
  if k < 258601 then
    if k < 258591 then
      if k < 258589 then
        if k = 257668 then [⟨4,0,5,0,0,0,3,4⟩,⟨4,3,0,0,0,5,0,4⟩] else []
      else
        if k = 258589 then [⟨0,0,3,5,4,4,0,0⟩] else []
    else
      if k < 258593 then
        if k = 258591 then [⟨0,0,4,3,5,4,0,0⟩] else []
      else
        if k = 258593 then [⟨0,0,4,4,3,5,0,0⟩] else []
  else
    if k < 258625 then
      if k < 258623 then
        if k = 258601 then [⟨0,0,4,5,4,0,3,0⟩] else []
      else
        if k = 258623 then [⟨0,4,0,3,5,0,4,0⟩] else []
    else
      if k < 258631 then
        if k = 258625 then [⟨0,4,0,5,0,4,3,0⟩] else []
      else
        if k = 258631 then [⟨0,3,4,0,4,0,5,0⟩] else []

def index1674Part54 (k : ℕ) : List Row :=
  if k < 258659 then
    if k < 258651 then
      if k < 258643 then
        if k = 258635 then [⟨0,3,5,0,0,4,4,0⟩,⟨0,4,0,4,5,0,0,3⟩] else []
      else
        if k = 258643 then [⟨0,4,4,0,0,3,5,0⟩] else []
    else
      if k < 258653 then
        if k = 258651 then [⟨0,3,5,0,4,0,0,4⟩] else []
      else
        if k = 258653 then [⟨0,5,0,4,3,0,0,4⟩,⟨3,0,4,0,0,5,4,0⟩] else []
  else
    if k < 258665 then
      if k < 258663 then
        if k = 258659 then [⟨4,0,0,4,0,3,5,0⟩] else []
      else
        if k = 258663 then [⟨0,4,5,0,0,3,0,4⟩] else []
    else
      if k < 258671 then
        if k = 258665 then [⟨0,4,3,4,0,0,0,5⟩] else []
      else
        if k = 258671 then [⟨4,0,0,3,5,0,0,4⟩] else []

def index1674Part55 (k : ℕ) : List Row :=
  if k < 258695 then
    if k < 258691 then
      if k < 258689 then
        if k = 258679 then [⟨5,0,0,0,4,4,0,3⟩] else []
      else
        if k = 258689 then [⟨4,0,3,0,4,0,0,5⟩] else []
    else
      if k < 258693 then
        if k = 258691 then [⟨5,0,0,3,0,4,0,4⟩] else []
      else
        if k = 258693 then [⟨3,4,0,0,0,5,0,4⟩] else []
  else
    if k < 258725 then
      if k < 258713 then
        if k = 258695 then [⟨5,0,0,4,0,0,4,3⟩] else []
      else
        if k = 258713 then [⟨3,5,0,0,0,0,4,4⟩] else []
    else
      if k < 259620 then
        if k = 258725 then [⟨4,4,0,0,0,0,3,5⟩] else []
      else
        if k = 259620 then [⟨0,0,3,4,5,4,0,0⟩] else []

def index1674Part56 (k : ℕ) : List Row :=
  if k < 259660 then
    if k < 259640 then
      if k < 259632 then
        if k = 259624 then [⟨0,0,4,3,4,5,0,0⟩] else []
      else
        if k = 259632 then [⟨0,0,4,4,5,0,3,0⟩] else []
    else
      if k < 259648 then
        if k = 259640 then [⟨0,0,5,4,3,0,4,0⟩] else []
      else
        if k = 259648 then [⟨0,3,0,5,4,0,4,0⟩] else []
  else
    if k < 259672 then
      if k < 259668 then
        if k = 259660 then [⟨0,4,0,4,3,0,5,0⟩,⟨0,4,0,5,0,3,4,0⟩] else []
      else
        if k = 259668 then [⟨0,5,0,3,0,4,4,0⟩] else []
    else
      if k < 259680 then
        if k = 259672 then [⟨3,0,0,4,4,0,5,0⟩] else []
      else
        if k = 259680 then [⟨0,5,0,4,0,4,0,3⟩,⟨4,0,0,0,5,4,3,0⟩] else []

def index1674Part57 (k : ℕ) : List Row :=
  if k < 259704 then
    if k < 259692 then
      if k < 259688 then
        if k = 259684 then [⟨0,4,3,0,5,0,0,4⟩,⟨0,4,4,0,0,5,0,3⟩,⟨0,5,0,3,4,0,0,4⟩] else []
      else
        if k = 259688 then [⟨3,0,4,0,0,4,5,0⟩,⟨4,0,0,3,0,5,4,0⟩] else []
    else
      if k < 259700 then
        if k = 259692 then [⟨0,3,4,4,0,0,0,5⟩] else []
      else
        if k = 259700 then [⟨4,0,0,4,0,5,0,3⟩] else []
  else
    if k < 259728 then
      if k < 259708 then
        if k = 259704 then [⟨0,5,4,0,0,0,4,3⟩] else []
      else
        if k = 259708 then [⟨3,0,5,0,0,4,0,4⟩,⟨4,0,0,5,0,3,0,4⟩] else []
    else
      if k < 259732 then
        if k = 259728 then [⟨4,0,4,0,0,3,0,5⟩] else []
      else
        if k = 259732 then [⟨5,0,0,4,0,0,3,4⟩] else []

def index1674Part58 (k : ℕ) : List Row :=
  if k < 260671 then
    if k < 260653 then
      if k < 259744 then
        if k = 259740 then [⟨4,3,0,0,0,4,0,5⟩] else []
      else
        if k = 259744 then [⟨5,0,3,0,0,0,4,4⟩] else []
    else
      if k < 260669 then
        if k = 260653 then [⟨0,0,3,4,4,5,0,0⟩] else []
      else
        if k = 260669 then [⟨0,0,4,5,3,0,4,0⟩] else []
  else
    if k < 260683 then
      if k < 260679 then
        if k = 260671 then [⟨0,0,5,3,4,0,4,0⟩] else []
      else
        if k = 260679 then [⟨0,3,0,4,5,0,4,0⟩] else []
    else
      if k < 260689 then
        if k = 260683 then [⟨0,0,5,4,4,0,0,3⟩] else []
      else
        if k = 260689 then [⟨0,4,0,4,0,5,3,0⟩] else []

def index1674Part59 (k : ℕ) : List Row :=
  if k < 260709 then
    if k < 260701 then
      if k < 260693 then
        if k = 260691 then [⟨0,4,0,3,4,0,5,0⟩] else []
      else
        if k = 260693 then [⟨0,5,0,0,4,4,3,0⟩] else []
    else
      if k < 260705 then
        if k = 260701 then [⟨0,4,3,0,0,5,4,0⟩] else []
      else
        if k = 260705 then [⟨3,0,0,5,0,4,4,0⟩] else []
  else
    if k < 260713 then
      if k < 260711 then
        if k = 260709 then [⟨0,4,0,5,3,0,0,4⟩] else []
      else
        if k = 260711 then [⟨0,3,4,0,5,0,0,4⟩] else []
    else
      if k < 260715 then
        if k = 260713 then [⟨4,0,0,0,4,5,3,0⟩] else []
      else
        if k = 260715 then [⟨4,0,0,0,5,3,4,0⟩] else []

def index1674Part60 (k : ℕ) : List Row :=
  if k < 260741 then
    if k < 260729 then
      if k < 260723 then
        if k = 260721 then [⟨3,0,0,5,4,0,0,4⟩] else []
      else
        if k = 260723 then [⟨4,0,0,3,0,4,5,0⟩] else []
    else
      if k < 260731 then
        if k = 260729 then [⟨0,4,4,0,3,0,0,5⟩,⟨0,5,3,0,0,4,0,4⟩] else []
      else
        if k = 260731 then [⟨0,4,5,0,0,0,4,3⟩] else []
  else
    if k < 260749 then
      if k < 260745 then
        if k = 260741 then [⟨0,5,4,0,0,0,3,4⟩,⟨3,0,4,0,4,0,0,5⟩] else []
      else
        if k = 260745 then [⟨4,0,0,4,3,0,0,5⟩] else []
    else
      if k < 260751 then
        if k = 260749 then [⟨4,0,3,0,0,5,0,4⟩] else []
      else
        if k = 260751 then [⟨5,0,0,0,4,3,0,4⟩] else []

def index1674Part61 (k : ℕ) : List Row :=
  if k < 261728 then
    if k < 261704 then
      if k < 260765 then
        if k = 260759 then [⟨4,0,4,0,0,0,5,3⟩] else []
      else
        if k = 260765 then [⟨3,4,0,0,0,4,0,5⟩] else []
    else
      if k < 261712 then
        if k = 261704 then [⟨0,0,5,4,0,4,3,0⟩] else []
      else
        if k = 261712 then [⟨0,0,4,5,4,0,0,3⟩] else []
  else
    if k < 261752 then
      if k < 261736 then
        if k = 261728 then [⟨0,3,4,0,0,5,4,0⟩,⟨0,5,0,0,4,3,4,0⟩] else []
      else
        if k = 261736 then [⟨0,4,0,5,0,4,0,3⟩,⟨0,4,3,0,0,4,5,0⟩] else []
    else
      if k < 261768 then
        if k = 261752 then [⟨0,5,0,4,0,3,0,4⟩,⟨3,0,0,4,5,0,0,4⟩] else []
      else
        if k = 261768 then [⟨0,4,5,0,0,0,3,4⟩] else []

def index1674Part62 (k : ℕ) : List Row :=
  if k < 262733 then
    if k < 262729 then
      if k < 261784 then
        if k = 261776 then [⟨4,0,0,3,4,0,0,5⟩,⟨4,0,0,5,0,0,4,3⟩] else []
      else
        if k = 261784 then [⟨5,0,0,0,3,4,0,4⟩] else []
    else
      if k < 262731 then
        if k = 262729 then [⟨0,0,3,5,4,0,4,0⟩] else []
      else
        if k = 262731 then [⟨0,0,4,3,5,0,4,0⟩] else []
  else
    if k < 262743 then
      if k < 262739 then
        if k = 262733 then [⟨0,0,4,5,0,4,3,0⟩] else []
      else
        if k = 262739 then [⟨0,0,5,4,0,3,4,0⟩] else []
    else
      if k < 262747 then
        if k = 262743 then [⟨0,0,4,4,5,0,0,3⟩] else []
      else
        if k = 262747 then [⟨0,3,0,4,4,0,5,0⟩] else []

def index1674Part63 (k : ℕ) : List Row :=
  if k < 262771 then
    if k < 262763 then
      if k < 262761 then
        if k = 262759 then [⟨0,4,0,4,0,3,5,0⟩] else []
      else
        if k = 262761 then [⟨0,5,0,0,3,4,4,0⟩] else []
    else
      if k < 262769 then
        if k = 262763 then [⟨0,3,4,0,0,4,5,0⟩] else []
      else
        if k = 262769 then [⟨3,0,0,4,0,5,4,0⟩] else []
  else
    if k < 262783 then
      if k < 262781 then
        if k = 262771 then [⟨0,4,0,3,5,0,0,4⟩] else []
      else
        if k = 262781 then [⟨4,0,0,0,3,5,4,0⟩] else []
    else
      if k < 262789 then
        if k = 262783 then [⟨0,3,5,0,0,4,0,4⟩,⟨4,0,0,0,4,3,5,0⟩] else []
      else
        if k = 262789 then [⟨0,4,3,0,4,0,0,5⟩] else []

def index1674Part64 (k : ℕ) : List Row :=
  if k < 262821 then
    if k < 262813 then
      if k < 262801 then
        if k = 262791 then [⟨4,0,0,0,5,4,0,3⟩] else []
      else
        if k = 262801 then [⟨3,0,4,0,0,5,0,4⟩] else []
    else
      if k < 262819 then
        if k = 262813 then [⟨4,0,0,5,0,0,3,4⟩] else []
      else
        if k = 262819 then [⟨5,0,0,0,4,0,4,3⟩] else []
  else
    if k < 262833 then
      if k < 262831 then
        if k = 262821 then [⟨4,0,3,0,0,4,0,5⟩] else []
      else
        if k = 262831 then [⟨5,0,0,3,0,0,4,4⟩] else []
    else
      if k < 262843 then
        if k = 262833 then [⟨4,0,4,0,0,0,3,5⟩] else []
      else
        if k = 262843 then [⟨4,3,0,0,0,0,5,4⟩] else []

def index1674Part65 (k : ℕ) : List Row :=
  if k < 263796 then
    if k < 263780 then
      if k < 263768 then
        if k = 263760 then [⟨0,0,3,4,5,0,4,0⟩] else []
      else
        if k = 263768 then [⟨0,0,4,4,3,0,5,0⟩,⟨0,0,4,5,0,3,4,0⟩] else []
    else
      if k < 263788 then
        if k = 263780 then [⟨0,3,0,5,0,4,4,0⟩,⟨0,4,0,0,5,4,3,0⟩] else []
      else
        if k = 263788 then [⟨0,0,5,4,3,0,0,4⟩,⟨0,4,0,3,0,5,4,0⟩] else []
  else
    if k < 263804 then
      if k < 263800 then
        if k = 263796 then [⟨0,3,0,5,4,0,0,4⟩] else []
      else
        if k = 263800 then [⟨0,4,0,4,0,5,0,3⟩] else []
    else
      if k < 263808 then
        if k = 263804 then [⟨0,5,0,0,4,4,0,3⟩,⟨3,0,0,4,0,4,5,0⟩] else []
      else
        if k = 263808 then [⟨0,4,0,5,0,3,0,4⟩] else []

def index1674Part66 (k : ℕ) : List Row :=
  if k < 263836 then
    if k < 263824 then
      if k < 263820 then
        if k = 263816 then [⟨0,3,4,0,4,0,0,5⟩,⟨0,5,0,3,0,4,0,4⟩,⟨4,0,0,0,3,4,5,0⟩] else []
      else
        if k = 263820 then [⟨0,5,0,4,0,0,4,3⟩] else []
    else
      if k < 263828 then
        if k = 263824 then [⟨4,0,0,0,4,5,0,3⟩] else []
      else
        if k = 263828 then [⟨0,4,4,0,0,3,0,5⟩] else []
  else
    if k < 263848 then
      if k < 263844 then
        if k = 263836 then [⟨4,0,0,3,0,5,0,4⟩] else []
      else
        if k = 263844 then [⟨4,0,0,4,0,3,0,5⟩] else []
    else
      if k < 263856 then
        if k = 263848 then [⟨3,0,5,0,0,0,4,4⟩] else []
      else
        if k = 263856 then [⟨5,0,0,0,4,0,3,4⟩] else []

def index1674Part67 (k : ℕ) : List Row :=
  if k < 264803 then
    if k < 264797 then
      if k < 263880 then
        if k = 263868 then [⟨3,4,0,0,0,0,5,4⟩] else []
      else
        if k = 263880 then [⟨4,3,0,0,0,0,4,5⟩] else []
    else
      if k < 264799 then
        if k = 264797 then [⟨0,0,4,4,0,5,3,0⟩] else []
      else
        if k = 264799 then [⟨0,0,4,3,4,0,5,0⟩] else []
  else
    if k < 264815 then
      if k < 264813 then
        if k = 264803 then [⟨0,0,5,3,0,4,4,0⟩] else []
      else
        if k = 264813 then [⟨0,4,0,0,4,5,3,0⟩] else []
    else
      if k < 264817 then
        if k = 264815 then [⟨0,0,5,4,0,4,0,3⟩,⟨0,4,0,0,5,3,4,0⟩] else []
      else
        if k = 264817 then [⟨0,0,4,5,3,0,0,4⟩] else []

def index1674Part68 (k : ℕ) : List Row :=
  if k < 264849 then
    if k < 264827 then
      if k < 264823 then
        if k = 264819 then [⟨0,0,5,3,4,0,0,4⟩] else []
      else
        if k = 264823 then [⟨0,4,0,3,0,4,5,0⟩] else []
    else
      if k < 264845 then
        if k = 264827 then [⟨0,3,0,4,5,0,0,4⟩] else []
      else
        if k = 264845 then [⟨0,4,0,4,3,0,0,5⟩] else []
  else
    if k < 264857 then
      if k < 264853 then
        if k = 264849 then [⟨0,4,3,0,0,5,0,4⟩] else []
      else
        if k = 264853 then [⟨3,0,0,5,0,4,0,4⟩] else []
    else
      if k < 264859 then
        if k = 264857 then [⟨0,5,0,4,0,0,3,4⟩,⟨3,0,0,4,4,0,0,5⟩] else []
      else
        if k = 264859 then [⟨0,4,4,0,0,0,5,3⟩] else []

def index1674Part69 (k : ℕ) : List Row :=
  if k < 264905 then
    if k < 264873 then
      if k < 264869 then
        if k = 264863 then [⟨4,0,0,0,5,3,0,4⟩] else []
      else
        if k = 264869 then [⟨0,5,3,0,0,0,4,4⟩] else []
    else
      if k < 264875 then
        if k = 264873 then [⟨3,0,4,0,0,4,0,5⟩] else []
      else
        if k = 264875 then [⟨4,0,0,4,0,0,5,3⟩] else []
  else
    if k < 265844 then
      if k < 265828 then
        if k = 264905 then [⟨3,4,0,0,0,0,4,5⟩] else []
      else
        if k = 265828 then [⟨0,0,3,4,4,0,5,0⟩,⟨0,0,5,0,4,4,3,0⟩] else []
    else
      if k < 265860 then
        if k = 265844 then [⟨0,0,4,5,0,4,0,3⟩,⟨0,3,0,4,0,5,4,0⟩] else []
      else
        if k = 265860 then [⟨3,0,0,0,5,4,4,0⟩] else []

def index1674Part70 (k : ℕ) : List Row :=
  if k < 266863 then
    if k < 265924 then
      if k < 265908 then
        if k = 265876 then [⟨0,3,4,0,0,5,0,4⟩,⟨0,4,0,3,4,0,0,5⟩,⟨0,4,0,5,0,0,4,3⟩,⟨0,5,0,0,4,3,0,4⟩] else []
      else
        if k = 265908 then [⟨4,0,0,3,0,4,0,5⟩] else []
    else
      if k < 266861 then
        if k = 265924 then [⟨4,0,3,0,0,0,5,4⟩,⟨5,0,0,0,3,0,4,4⟩] else []
      else
        if k = 266861 then [⟨0,0,3,5,0,4,4,0⟩] else []
  else
    if k < 266877 then
      if k < 266867 then
        if k = 266863 then [⟨0,0,5,0,4,3,4,0⟩] else []
      else
        if k = 266867 then [⟨0,0,4,4,0,3,5,0⟩] else []
    else
      if k < 266879 then
        if k = 266877 then [⟨0,0,3,5,4,0,0,4⟩] else []
      else
        if k = 266879 then [⟨0,0,4,3,5,0,0,4⟩,⟨0,3,0,4,0,4,5,0⟩] else []

def index1674Part71 (k : ℕ) : List Row :=
  if k < 266893 then
    if k < 266887 then
      if k < 266883 then
        if k = 266881 then [⟨0,4,0,0,3,5,4,0⟩] else []
      else
        if k = 266883 then [⟨0,4,0,0,4,3,5,0⟩] else []
    else
      if k < 266891 then
        if k = 266887 then [⟨0,0,5,4,0,3,0,4⟩] else []
      else
        if k = 266891 then [⟨0,4,0,0,5,4,0,3⟩] else []
  else
    if k < 266913 then
      if k < 266909 then
        if k = 266893 then [⟨3,0,0,0,4,5,4,0⟩] else []
      else
        if k = 266909 then [⟨0,5,0,0,3,4,0,4⟩] else []
    else
      if k < 266917 then
        if k = 266913 then [⟨0,4,0,5,0,0,3,4⟩] else []
      else
        if k = 266917 then [⟨3,0,0,4,0,5,0,4⟩] else []

def index1674Part72 (k : ℕ) : List Row :=
  if k < 266933 then
    if k < 266929 then
      if k < 266923 then
        if k = 266921 then [⟨0,4,3,0,0,4,0,5⟩] else []
      else
        if k = 266923 then [⟨0,3,5,0,0,0,4,4⟩] else []
    else
      if k < 266931 then
        if k = 266929 then [⟨4,0,0,0,3,5,0,4⟩] else []
      else
        if k = 266931 then [⟨4,0,0,0,5,0,4,3⟩] else []
  else
    if k < 266951 then
      if k < 266949 then
        if k = 266933 then [⟨0,4,4,0,0,0,3,5⟩] else []
      else
        if k = 266949 then [⟨4,0,0,4,0,0,3,5⟩] else []
    else
      if k < 266961 then
        if k = 266951 then [⟨5,0,0,0,0,4,4,3⟩] else []
      else
        if k = 266961 then [⟨4,0,3,0,0,0,4,5⟩] else []

def index1674Part73 (k : ℕ) : List Row :=
  if k < 267924 then
    if k < 267908 then
      if k < 267896 then
        if k = 267888 then [⟨0,0,4,0,5,4,3,0⟩] else []
      else
        if k = 267896 then [⟨0,0,4,3,0,5,4,0⟩,⟨0,0,5,0,3,4,4,0⟩] else []
    else
      if k < 267916 then
        if k = 267908 then [⟨0,0,3,4,5,0,0,4⟩,⟨0,0,4,4,0,5,0,3⟩] else []
      else
        if k = 267916 then [⟨0,0,4,5,0,3,0,4⟩,⟨0,4,0,0,3,4,5,0⟩] else []
  else
    if k < 267932 then
      if k < 267928 then
        if k = 267924 then [⟨0,4,0,0,4,5,0,3⟩] else []
      else
        if k = 267928 then [⟨0,3,0,5,0,4,0,4⟩,⟨3,0,0,0,4,4,5,0⟩] else []
    else
      if k < 267936 then
        if k = 267932 then [⟨0,3,0,4,4,0,0,5⟩] else []
      else
        if k = 267936 then [⟨0,4,0,3,0,5,0,4⟩] else []

def index1674Part74 (k : ℕ) : List Row :=
  if k < 267976 then
    if k < 267956 then
      if k < 267948 then
        if k = 267944 then [⟨0,4,0,4,0,3,0,5⟩,⟨0,5,0,0,4,0,4,3⟩] else []
      else
        if k = 267948 then [⟨0,3,4,0,0,4,0,5⟩] else []
    else
      if k < 267968 then
        if k = 267956 then [⟨0,5,0,3,0,0,4,4⟩] else []
      else
        if k = 267968 then [⟨4,0,0,0,4,3,0,5⟩,⟨4,0,0,0,5,0,3,4⟩] else []
  else
    if k < 268921 then
      if k < 267988 then
        if k = 267976 then [⟨3,0,4,0,0,0,5,4⟩] else []
      else
        if k = 267988 then [⟨5,0,0,0,0,4,3,4⟩] else []
    else
      if k < 268923 then
        if k = 268921 then [⟨0,0,4,0,4,5,3,0⟩] else []
      else
        if k = 268923 then [⟨0,0,4,0,5,3,4,0⟩] else []

def index1674Part75 (k : ℕ) : List Row :=
  if k < 268951 then
    if k < 268935 then
      if k < 268931 then
        if k = 268925 then [⟨0,0,3,4,0,5,4,0⟩] else []
      else
        if k = 268931 then [⟨0,0,4,3,0,4,5,0⟩] else []
    else
      if k < 268939 then
        if k = 268935 then [⟨0,3,0,0,5,4,4,0⟩] else []
      else
        if k = 268939 then [⟨0,0,5,0,4,4,0,3⟩] else []
  else
    if k < 268955 then
      if k < 268953 then
        if k = 268951 then [⟨0,0,5,3,0,4,0,4⟩] else []
      else
        if k = 268953 then [⟨0,0,4,4,3,0,0,5⟩] else []
    else
      if k < 268963 then
        if k = 268955 then [⟨0,0,5,4,0,0,4,3⟩] else []
      else
        if k = 268963 then [⟨0,4,0,0,5,3,0,4⟩] else []

def index1674Part76 (k : ℕ) : List Row :=
  if k < 268999 then
    if k < 268989 then
      if k < 268981 then
        if k = 268975 then [⟨0,4,0,4,0,0,5,3⟩] else []
      else
        if k = 268981 then [⟨0,5,0,0,4,0,3,4⟩] else []
    else
      if k < 268993 then
        if k = 268989 then [⟨3,0,0,4,0,4,0,5⟩] else []
      else
        if k = 268993 then [⟨3,0,0,5,0,0,4,4⟩] else []
  else
    if k < 269011 then
      if k < 269001 then
        if k = 268999 then [⟨4,0,0,0,4,0,5,3⟩] else []
      else
        if k = 269001 then [⟨4,0,0,0,3,4,0,5⟩] else []
    else
      if k < 269013 then
        if k = 269011 then [⟨4,0,0,3,0,0,5,4⟩] else []
      else
        if k = 269013 then [⟨3,0,4,0,0,0,4,5⟩] else []

def index1674Part77 (k : ℕ) : List Row :=
  if k < 269992 then
    if k < 269968 then
      if k < 269960 then
        if k = 269023 then [⟨5,0,0,0,0,3,4,4⟩] else []
      else
        if k = 269960 then [⟨0,0,3,4,0,4,5,0⟩] else []
    else
      if k < 269984 then
        if k = 269968 then [⟨0,3,0,0,4,5,4,0⟩] else []
      else
        if k = 269984 then [⟨0,0,4,3,4,0,0,5⟩,⟨0,0,4,5,0,0,4,3⟩] else []
  else
    if k < 270024 then
      if k < 270008 then
        if k = 269992 then [⟨0,0,5,4,0,0,3,4⟩,⟨0,3,0,4,0,5,0,4⟩] else []
      else
        if k = 270008 then [⟨0,4,0,3,0,4,0,5⟩,⟨3,0,0,0,5,4,0,4⟩] else []
    else
      if k < 270048 then
        if k = 270024 then [⟨0,4,3,0,0,0,5,4⟩] else []
      else
        if k = 270048 then [⟨4,0,0,3,0,0,4,5⟩] else []

def index1674Part78 (k : ℕ) : List Row :=
  if k < 271003 then
    if k < 270991 then
      if k < 270989 then
        if k = 270973 then [⟨0,0,0,5,4,4,3,0⟩] else []
      else
        if k = 270989 then [⟨0,0,4,0,3,5,4,0⟩] else []
    else
      if k < 270999 then
        if k = 270991 then [⟨0,0,4,0,4,3,5,0⟩] else []
      else
        if k = 270999 then [⟨0,0,4,0,5,4,0,3⟩] else []
  else
    if k < 271011 then
      if k < 271009 then
        if k = 271003 then [⟨0,3,0,0,4,4,5,0⟩] else []
      else
        if k = 271009 then [⟨0,0,3,5,0,4,0,4⟩] else []
    else
      if k < 271013 then
        if k = 271011 then [⟨0,0,5,0,4,3,0,4⟩] else []
      else
        if k = 271013 then [⟨0,0,3,4,4,0,0,5⟩] else []

def index1674Part79 (k : ℕ) : List Row :=
  if k < 271049 then
    if k < 271031 then
      if k < 271029 then
        if k = 271021 then [⟨0,0,4,5,0,0,3,4⟩] else []
      else
        if k = 271029 then [⟨0,4,0,0,3,5,0,4⟩] else []
    else
      if k < 271041 then
        if k = 271031 then [⟨0,4,0,0,5,0,4,3⟩] else []
      else
        if k = 271041 then [⟨3,0,0,0,4,5,0,4⟩] else []
  else
    if k < 271061 then
      if k < 271051 then
        if k = 271049 then [⟨0,4,0,4,0,0,3,5⟩,⟨0,5,0,0,3,0,4,4⟩] else []
      else
        if k = 271051 then [⟨0,3,4,0,0,0,5,4⟩] else []
    else
      if k < 271073 then
        if k = 271061 then [⟨0,4,3,0,0,0,4,5⟩] else []
      else
        if k = 271073 then [⟨4,0,0,0,4,0,3,5⟩] else []

def index1674Part80 (k : ℕ) : List Row :=
  if k < 272032 then
    if k < 272016 then
      if k < 272008 then
        if k = 272004 then [⟨0,0,0,4,5,4,3,0⟩] else []
      else
        if k = 272008 then [⟨0,0,0,5,4,3,4,0⟩] else []
    else
      if k < 272024 then
        if k = 272016 then [⟨0,0,3,0,5,4,4,0⟩] else []
      else
        if k = 272024 then [⟨0,0,4,0,3,4,5,0⟩] else []
  else
    if k < 272052 then
      if k < 272044 then
        if k = 272032 then [⟨0,0,4,0,4,5,0,3⟩] else []
      else
        if k = 272044 then [⟨0,0,4,3,0,5,0,4⟩,⟨0,0,5,0,3,4,0,4⟩] else []
    else
      if k < 272064 then
        if k = 272052 then [⟨0,0,4,4,0,3,0,5⟩] else []
      else
        if k = 272064 then [⟨0,3,0,4,0,4,0,5⟩] else []

def index1674Part81 (k : ℕ) : List Row :=
  if k < 272096 then
    if k < 272088 then
      if k < 272076 then
        if k = 272068 then [⟨0,3,0,5,0,0,4,4⟩,⟨0,4,0,0,4,3,0,5⟩,⟨0,4,0,0,5,0,3,4⟩] else []
      else
        if k = 272076 then [⟨0,5,0,0,0,4,4,3⟩] else []
    else
      if k < 272092 then
        if k = 272088 then [⟨0,3,4,0,0,0,4,5⟩] else []
      else
        if k = 272092 then [⟨3,0,0,4,0,0,5,4⟩] else []
  else
    if k < 273037 then
      if k < 272104 then
        if k = 272096 then [⟨4,0,0,0,0,5,4,3⟩] else []
      else
        if k = 272104 then [⟨4,0,0,0,3,0,5,4⟩] else []
    else
      if k < 273039 then
        if k = 273037 then [⟨0,0,0,4,4,5,3,0⟩] else []
      else
        if k = 273039 then [⟨0,0,0,4,5,3,4,0⟩] else []

def index1674Part82 (k : ℕ) : List Row :=
  if k < 273079 then
    if k < 273071 then
      if k < 273049 then
        if k = 273041 then [⟨0,0,0,5,3,4,4,0⟩] else []
      else
        if k = 273049 then [⟨0,0,3,0,4,5,4,0⟩] else []
    else
      if k < 273073 then
        if k = 273071 then [⟨0,0,4,0,5,3,0,4⟩] else []
      else
        if k = 273073 then [⟨0,0,3,4,0,5,0,4⟩] else []
  else
    if k < 273091 then
      if k < 273083 then
        if k = 273079 then [⟨0,0,5,0,4,0,4,3⟩] else []
      else
        if k = 273083 then [⟨0,0,4,4,0,0,5,3⟩,⟨0,3,0,0,5,4,0,4⟩] else []
    else
      if k < 273099 then
        if k = 273091 then [⟨0,0,5,3,0,0,4,4⟩] else []
      else
        if k = 273099 then [⟨0,4,0,0,4,0,5,3⟩] else []

def index1674Part83 (k : ℕ) : List Row :=
  if k < 273131 then
    if k < 273113 then
      if k < 273111 then
        if k = 273101 then [⟨0,4,0,0,3,4,0,5⟩] else []
      else
        if k = 273111 then [⟨0,4,0,3,0,0,5,4⟩] else []
    else
      if k < 273129 then
        if k = 273113 then [⟨0,5,0,0,0,4,3,4⟩,⟨3,0,0,0,4,4,0,5⟩] else []
      else
        if k = 273129 then [⟨3,0,0,4,0,0,4,5⟩] else []
  else
    if k < 273141 then
      if k < 273133 then
        if k = 273131 then [⟨4,0,0,0,0,4,5,3⟩] else []
      else
        if k = 273133 then [⟨4,0,0,0,0,5,3,4⟩] else []
    else
      if k < 274084 then
        if k = 273141 then [⟨4,0,0,0,3,0,4,5⟩] else []
      else
        if k = 274084 then [⟨0,0,0,5,4,4,0,3⟩,⟨0,0,3,0,4,4,5,0⟩] else []

def index1674Part84 (k : ℕ) : List Row :=
  if k < 275107 then
    if k < 275103 then
      if k < 274148 then
        if k = 274116 then [⟨0,0,4,3,0,4,0,5⟩,⟨0,0,5,0,4,0,3,4⟩,⟨0,3,0,0,4,5,0,4⟩] else []
      else
        if k = 274148 then [⟨0,4,0,3,0,0,4,5⟩,⟨0,5,0,0,0,3,4,4⟩,⟨3,0,0,0,5,0,4,4⟩] else []
    else
      if k < 275105 then
        if k = 275103 then [⟨0,0,0,3,5,4,4,0⟩] else []
      else
        if k = 275105 then [⟨0,0,0,4,3,5,4,0⟩] else []
  else
    if k < 275137 then
      if k < 275115 then
        if k = 275107 then [⟨0,0,0,4,4,3,5,0⟩] else []
      else
        if k = 275115 then [⟨0,0,0,4,5,4,0,3⟩] else []
    else
      if k < 275139 then
        if k = 275137 then [⟨0,0,4,0,3,5,0,4⟩] else []
      else
        if k = 275139 then [⟨0,0,4,0,5,0,4,3⟩] else []

def index1674Part85 (k : ℕ) : List Row :=
  if k < 275173 then
    if k < 275157 then
      if k < 275149 then
        if k = 275145 then [⟨0,0,3,4,0,4,0,5⟩] else []
      else
        if k = 275149 then [⟨0,0,3,5,0,0,4,4⟩] else []
    else
      if k < 275167 then
        if k = 275157 then [⟨0,0,4,4,0,0,3,5⟩] else []
      else
        if k = 275167 then [⟨0,3,0,4,0,0,5,4⟩] else []
  else
    if k < 275205 then
      if k < 275203 then
        if k = 275173 then [⟨0,4,0,0,4,0,3,5⟩] else []
      else
        if k = 275203 then [⟨4,0,0,0,0,3,5,4⟩] else []
    else
      if k < 276136 then
        if k = 275205 then [⟨4,0,0,0,0,4,3,5⟩] else []
      else
        if k = 276136 then [⟨0,0,0,3,4,5,4,0⟩] else []

def index1674Part86 (k : ℕ) : List Row :=
  if k < 276176 then
    if k < 276156 then
      if k < 276148 then
        if k = 276140 then [⟨0,0,0,4,3,4,5,0⟩] else []
      else
        if k = 276148 then [⟨0,0,0,4,4,5,0,3⟩] else []
    else
      if k < 276164 then
        if k = 276156 then [⟨0,0,0,5,4,3,0,4⟩] else []
      else
        if k = 276164 then [⟨0,0,3,0,5,4,0,4⟩] else []
  else
    if k < 276188 then
      if k < 276184 then
        if k = 276176 then [⟨0,0,4,0,4,3,0,5⟩,⟨0,0,4,0,5,0,3,4⟩] else []
      else
        if k = 276184 then [⟨0,0,5,0,3,0,4,4⟩] else []
    else
      if k < 276196 then
        if k = 276188 then [⟨0,3,0,0,4,4,0,5⟩] else []
      else
        if k = 276196 then [⟨0,4,0,0,0,5,4,3⟩] else []

def index1674Part87 (k : ℕ) : List Row :=
  if k < 277187 then
    if k < 276240 then
      if k < 276216 then
        if k = 276204 then [⟨0,3,0,4,0,0,4,5⟩,⟨0,4,0,0,3,0,5,4⟩] else []
      else
        if k = 276216 then [⟨3,0,0,0,4,0,5,4⟩] else []
    else
      if k < 277171 then
        if k = 276240 then [⟨4,0,0,0,0,3,4,5⟩] else []
      else
        if k = 277171 then [⟨0,0,0,3,4,4,5,0⟩] else []
  else
    if k < 277197 then
      if k < 277189 then
        if k = 277187 then [⟨0,0,0,4,5,3,0,4⟩] else []
      else
        if k = 277189 then [⟨0,0,0,5,3,4,0,4⟩] else []
    else
      if k < 277207 then
        if k = 277197 then [⟨0,0,3,0,4,5,0,4⟩] else []
      else
        if k = 277207 then [⟨0,0,4,0,4,0,5,3⟩] else []

def index1674Part88 (k : ℕ) : List Row :=
  if k < 277231 then
    if k < 277219 then
      if k < 277211 then
        if k = 277209 then [⟨0,0,4,0,3,4,0,5⟩] else []
      else
        if k = 277211 then [⟨0,0,5,0,0,4,4,3⟩] else []
    else
      if k < 277223 then
        if k = 277219 then [⟨0,0,4,3,0,0,5,4⟩] else []
      else
        if k = 277223 then [⟨0,3,0,0,5,0,4,4⟩] else []
  else
    if k < 277241 then
      if k < 277233 then
        if k = 277231 then [⟨0,4,0,0,0,4,5,3⟩] else []
      else
        if k = 277233 then [⟨0,4,0,0,0,5,3,4⟩] else []
    else
      if k < 277253 then
        if k = 277241 then [⟨0,4,0,0,3,0,4,5⟩] else []
      else
        if k = 277253 then [⟨3,0,0,0,4,0,4,5⟩] else []

def index1674Part89 (k : ℕ) : List Row :=
  if k < 279253 then
    if k < 278256 then
      if k < 278248 then
        if k = 278224 then [⟨0,0,0,5,4,0,4,3⟩] else []
      else
        if k = 278248 then [⟨0,0,3,4,0,0,5,4⟩,⟨0,0,5,0,0,4,3,4⟩] else []
    else
      if k < 279251 then
        if k = 278256 then [⟨0,0,4,3,0,0,4,5⟩] else []
      else
        if k = 279251 then [⟨0,0,0,3,5,4,0,4⟩] else []
  else
    if k < 279261 then
      if k < 279255 then
        if k = 279253 then [⟨0,0,0,4,3,5,0,4⟩] else []
      else
        if k = 279255 then [⟨0,0,0,4,5,0,4,3⟩] else []
    else
      if k < 279269 then
        if k = 279261 then [⟨0,0,0,5,4,0,3,4⟩] else []
      else
        if k = 279269 then [⟨0,0,3,0,4,4,0,5⟩] else []

def index1674Part90 (k : ℕ) : List Row :=
  if k < 279303 then
    if k < 279285 then
      if k < 279283 then
        if k = 279281 then [⟨0,0,4,0,4,0,3,5⟩] else []
      else
        if k = 279283 then [⟨0,0,5,0,0,3,4,4⟩] else []
    else
      if k < 279291 then
        if k = 279285 then [⟨0,0,3,4,0,0,4,5⟩] else []
      else
        if k = 279291 then [⟨0,3,0,0,4,0,5,4⟩] else []
  else
    if k < 279313 then
      if k < 279305 then
        if k = 279303 then [⟨0,4,0,0,0,3,5,4⟩] else []
      else
        if k = 279305 then [⟨0,4,0,0,0,4,3,5⟩] else []
    else
      if k < 280284 then
        if k = 279313 then [⟨3,0,0,0,0,5,4,4⟩] else []
      else
        if k = 280284 then [⟨0,0,0,3,4,5,0,4⟩] else []

def index1674Part91 (k : ℕ) : List Row :=
  if k < 280340 then
    if k < 280312 then
      if k < 280304 then
        if k = 280292 then [⟨0,0,0,4,4,3,0,5⟩,⟨0,0,0,4,5,0,3,4⟩] else []
      else
        if k = 280304 then [⟨0,0,3,0,5,0,4,4⟩,⟨0,0,4,0,0,5,4,3⟩] else []
    else
      if k < 280328 then
        if k = 280312 then [⟨0,0,4,0,3,0,5,4⟩] else []
      else
        if k = 280328 then [⟨0,3,0,0,4,0,4,5⟩] else []
  else
    if k < 281323 then
      if k < 280348 then
        if k = 280340 then [⟨0,4,0,0,0,3,4,5⟩] else []
      else
        if k = 280348 then [⟨3,0,0,0,0,4,5,4⟩] else []
    else
      if k < 281325 then
        if k = 281323 then [⟨0,0,0,4,4,0,5,3⟩] else []
      else
        if k = 281325 then [⟨0,0,0,4,3,4,0,5⟩] else []

def index1674Part92 (k : ℕ) : List Row :=
  if k < 281385 then
    if k < 281341 then
      if k < 281339 then
        if k = 281329 then [⟨0,0,0,5,3,0,4,4⟩] else []
      else
        if k = 281339 then [⟨0,0,4,0,0,4,5,3⟩] else []
    else
      if k < 281349 then
        if k = 281341 then [⟨0,0,4,0,0,5,3,4⟩] else []
      else
        if k = 281349 then [⟨0,0,4,0,3,0,4,5⟩] else []
  else
    if k < 282372 then
      if k < 282356 then
        if k = 281385 then [⟨3,0,0,0,0,4,4,5⟩] else []
      else
        if k = 282356 then [⟨0,0,0,3,4,4,0,5⟩,⟨0,0,0,5,0,4,4,3⟩] else []
    else
      if k < 282388 then
        if k = 282372 then [⟨0,0,3,0,4,0,5,4⟩] else []
      else
        if k = 282388 then [⟨0,3,0,0,0,5,4,4⟩] else []

def index1674Part93 (k : ℕ) : List Row :=
  if k < 283411 then
    if k < 283397 then
      if k < 283393 then
        if k = 283391 then [⟨0,0,0,3,5,0,4,4⟩] else []
      else
        if k = 283393 then [⟨0,0,0,5,0,4,3,4⟩] else []
    else
      if k < 283409 then
        if k = 283397 then [⟨0,0,0,4,4,0,3,5⟩] else []
      else
        if k = 283409 then [⟨0,0,3,0,4,0,4,5⟩] else []
  else
    if k < 283423 then
      if k < 283413 then
        if k = 283411 then [⟨0,0,4,0,0,3,5,4⟩] else []
      else
        if k = 283413 then [⟨0,0,4,0,0,4,3,5⟩] else []
    else
      if k < 284420 then
        if k = 283423 then [⟨0,3,0,0,0,4,5,4⟩] else []
      else
        if k = 284420 then [⟨0,0,0,4,0,5,4,3⟩] else []

def index1674Part94 (k : ℕ) : List Row :=
  if k < 285457 then
    if k < 284460 then
      if k < 284448 then
        if k = 284428 then [⟨0,0,0,4,3,0,5,4⟩,⟨0,0,0,5,0,3,4,4⟩] else []
      else
        if k = 284448 then [⟨0,0,4,0,0,3,4,5⟩] else []
    else
      if k < 285455 then
        if k = 284460 then [⟨0,3,0,0,0,4,4,5⟩] else []
      else
        if k = 285455 then [⟨0,0,0,4,0,4,5,3⟩] else []
  else
    if k < 285465 then
      if k < 285459 then
        if k = 285457 then [⟨0,0,0,4,0,5,3,4⟩] else []
      else
        if k = 285459 then [⟨0,0,0,3,4,0,5,4⟩] else []
    else
      if k < 285469 then
        if k = 285465 then [⟨0,0,0,4,3,0,4,5⟩] else []
      else
        if k = 285469 then [⟨0,0,3,0,0,5,4,4⟩] else []

def index1674Part95 (k : ℕ) : List Row :=
  if k < 287529 then
    if k < 287511 then
      if k < 286504 then
        if k = 286496 then [⟨0,0,0,3,4,0,4,5⟩] else []
      else
        if k = 286504 then [⟨0,0,3,0,0,4,5,4⟩] else []
    else
      if k < 287527 then
        if k = 287511 then [⟨0,0,0,0,5,4,4,3⟩] else []
      else
        if k = 287527 then [⟨0,0,0,4,0,3,5,4⟩] else []
  else
    if k < 288544 then
      if k < 287541 then
        if k = 287529 then [⟨0,0,0,4,0,4,3,5⟩] else []
      else
        if k = 287541 then [⟨0,0,3,0,0,4,4,5⟩] else []
    else
      if k < 288548 then
        if k = 288544 then [⟨0,0,0,0,4,5,4,3⟩] else []
      else
        if k = 288548 then [⟨0,0,0,0,5,4,3,4⟩] else []

def index1674Part96 (k : ℕ) : List Row :=
  if k < 289583 then
    if k < 289579 then
      if k < 288564 then
        if k = 288556 then [⟨0,0,0,3,0,5,4,4⟩] else []
      else
        if k = 288564 then [⟨0,0,0,4,0,3,4,5⟩] else []
    else
      if k < 289581 then
        if k = 289579 then [⟨0,0,0,0,4,4,5,3⟩] else []
      else
        if k = 289581 then [⟨0,0,0,0,4,5,3,4⟩] else []
  else
    if k < 290628 then
      if k < 289591 then
        if k = 289583 then [⟨0,0,0,0,5,3,4,4⟩] else []
      else
        if k = 289591 then [⟨0,0,0,3,0,4,5,4⟩] else []
    else
      if k < 291649 then
        if k = 290628 then [⟨0,0,0,3,0,4,4,5⟩] else []
      else
        if k = 291649 then [⟨0,0,0,0,3,5,4,4⟩] else []

def index1674Part97 (k : ℕ) : List Row :=
  if k < 292684 then
    if k < 291653 then
      if k = 291651 then [⟨0,0,0,0,4,3,5,4⟩] else []
    else
      if k = 291653 then [⟨0,0,0,0,4,4,3,5⟩] else []
  else
    if k < 292688 then
      if k = 292684 then [⟨0,0,0,0,3,4,5,4⟩] else []
    else
      if k < 293721 then
        if k = 292688 then [⟨0,0,0,0,4,3,4,5⟩] else []
      else
        if k = 293721 then [⟨0,0,0,0,3,4,4,5⟩] else []

def index1674 (k : ℕ) : List Row :=
  if k < 255576 then
    if k < 243136 then
      if k < 231843 then
        if k < 69956 then
          if k < 53492 then
            if k < 41112 then
              index1674Part0 k
            else
              if k < 45292 then
                index1674Part1 k
              else
                index1674Part2 k
          else
            if k < 57624 then
              index1674Part3 k
            else
              if k < 61756 then
                index1674Part4 k
              else
                index1674Part5 k
        else
          if k < 225657 then
            if k < 74136 then
              index1674Part6 k
            else
              if k < 90616 then
                index1674Part7 k
              else
                index1674Part8 k
          else
            if k < 227713 then
              index1674Part9 k
            else
              if k < 229785 then
                index1674Part10 k
              else
                index1674Part11 k
      else
        if k < 238055 then
          if k < 235951 then
            if k < 232900 then
              index1674Part12 k
            else
              if k < 234920 then
                index1674Part13 k
              else
                index1674Part14 k
          else
            if k < 236001 then
              index1674Part15 k
            else
              if k < 238011 then
                index1674Part16 k
              else
                index1674Part17 k
        else
          if k < 240113 then
            if k < 239060 then
              index1674Part18 k
            else
              if k < 240051 then
                index1674Part19 k
              else
                index1674Part20 k
          else
            if k < 242109 then
              index1674Part21 k
            else
              if k < 242169 then
                index1674Part22 k
              else
                index1674Part23 k
    else
      if k < 249428 then
        if k < 246299 then
          if k < 244225 then
            if k < 243200 then
              index1674Part24 k
            else
              if k < 244185 then
                index1674Part25 k
              else
                index1674Part26 k
          else
            if k < 245240 then
              index1674Part27 k
            else
              if k < 246249 then
                index1674Part28 k
              else
                index1674Part29 k
        else
          if k < 248309 then
            if k < 247268 then
              index1674Part30 k
            else
              if k < 247324 then
                index1674Part31 k
              else
                index1674Part32 k
          else
            if k < 248351 then
              index1674Part33 k
            else
              if k < 248391 then
                index1674Part34 k
              else
                index1674Part35 k
      else
        if k < 252461 then
          if k < 251424 then
            if k < 250389 then
              index1674Part36 k
            else
              if k < 250435 then
                index1674Part37 k
              else
                index1674Part38 k
          else
            if k < 251464 then
              index1674Part39 k
            else
              if k < 252423 then
                index1674Part40 k
              else
                index1674Part41 k
        else
          if k < 254497 then
            if k < 252511 then
              index1674Part42 k
            else
              if k < 253504 then
                index1674Part43 k
              else
                index1674Part44 k
          else
            if k < 254563 then
              if k < 254527 then
                index1674Part45 k
              else
                index1674Part46 k
            else
              if k < 255524 then
                index1674Part47 k
              else
                index1674Part48 k
  else
    if k < 267888 then
      if k < 260759 then
        if k < 258679 then
          if k < 256629 then
            if k < 256529 then
              index1674Part49 k
            else
              if k < 256589 then
                index1674Part50 k
              else
                index1674Part51 k
          else
            if k < 257668 then
              index1674Part52 k
            else
              if k < 258635 then
                index1674Part53 k
              else
                index1674Part54 k
        else
          if k < 259740 then
            if k < 259624 then
              index1674Part55 k
            else
              if k < 259684 then
                index1674Part56 k
              else
                index1674Part57 k
          else
            if k < 260691 then
              index1674Part58 k
            else
              if k < 260721 then
                index1674Part59 k
              else
                index1674Part60 k
      else
        if k < 263868 then
          if k < 262791 then
            if k < 261776 then
              index1674Part61 k
            else
              if k < 262759 then
                index1674Part62 k
              else
                index1674Part63 k
          else
            if k < 263760 then
              index1674Part64 k
            else
              if k < 263816 then
                index1674Part65 k
              else
                index1674Part66 k
        else
          if k < 265876 then
            if k < 264819 then
              index1674Part67 k
            else
              if k < 264863 then
                index1674Part68 k
              else
                index1674Part69 k
          else
            if k < 266881 then
              index1674Part70 k
            else
              if k < 266921 then
                index1674Part71 k
              else
                index1674Part72 k
    else
      if k < 275145 then
        if k < 271021 then
          if k < 268975 then
            if k < 267944 then
              index1674Part73 k
            else
              if k < 268925 then
                index1674Part74 k
              else
                index1674Part75 k
          else
            if k < 269023 then
              index1674Part76 k
            else
              if k < 270973 then
                index1674Part77 k
              else
                index1674Part78 k
        else
          if k < 273041 then
            if k < 272004 then
              index1674Part79 k
            else
              if k < 272068 then
                index1674Part80 k
              else
                index1674Part81 k
          else
            if k < 273101 then
              index1674Part82 k
            else
              if k < 274116 then
                index1674Part83 k
              else
                index1674Part84 k
      else
        if k < 280292 then
          if k < 277209 then
            if k < 276140 then
              index1674Part85 k
            else
              if k < 276204 then
                index1674Part86 k
              else
                index1674Part87 k
          else
            if k < 278224 then
              index1674Part88 k
            else
              if k < 279281 then
                index1674Part89 k
              else
                index1674Part90 k
        else
          if k < 284428 then
            if k < 281329 then
              index1674Part91 k
            else
              if k < 283391 then
                index1674Part92 k
              else
                index1674Part93 k
          else
            if k < 288556 then
              if k < 286496 then
                index1674Part94 k
              else
                index1674Part95 k
            else
              if k < 291651 then
                index1674Part96 k
              else
                index1674Part97 k

private theorem coverage :
    (rowList 16 7 4 1).all (fun r => (index1674 (200000 * weight 16 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1674 {r : Row} (h : OnRow 16 7 4 1 r) :
    r ∈ index1674 (200000 * weight 16 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
