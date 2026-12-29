module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 14, row 7 with 6 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1476Part0 (k : ℕ) : List Row :=
  if k < 29793 then
    if k < 28766 then
      if k < 28762 then
        if k = 27731 then [⟨3,3,3,3,1,1,0,0⟩] else []
      else
        if k = 28762 then [⟨3,3,3,2,2,1,0,0⟩] else []
    else
      if k < 29791 then
        if k = 28766 then [⟨3,3,3,3,1,0,1,0⟩] else []
      else
        if k = 29791 then [⟨3,3,2,3,2,1,0,0⟩] else []
  else
    if k < 29797 then
      if k < 29795 then
        if k = 29793 then [⟨3,3,3,1,3,1,0,0⟩] else []
      else
        if k = 29795 then [⟨3,3,3,2,1,2,0,0⟩] else []
    else
      if k < 29799 then
        if k = 29797 then [⟨3,3,3,2,2,0,1,0⟩] else []
      else
        if k = 29799 then [⟨3,3,3,3,0,1,1,0⟩] else []

def index1476Part1 (k : ℕ) : List Row :=
  if k < 30826 then
    if k < 30822 then
      if k < 30818 then
        if k = 29803 then [⟨3,3,3,3,1,0,0,1⟩] else []
      else
        if k = 30818 then [⟨3,2,3,3,2,1,0,0⟩] else []
    else
      if k < 30824 then
        if k = 30822 then [⟨3,3,2,2,3,1,0,0⟩] else []
      else
        if k = 30824 then [⟨3,3,2,3,1,2,0,0⟩] else []
  else
    if k < 30834 then
      if k < 30828 then
        if k = 30826 then [⟨3,3,2,3,2,0,1,0⟩,⟨3,3,3,1,2,2,0,0⟩] else []
      else
        if k = 30828 then [⟨3,3,3,1,3,0,1,0⟩] else []
    else
      if k < 30836 then
        if k = 30834 then [⟨3,3,3,2,2,0,0,1⟩] else []
      else
        if k = 30836 then [⟨3,3,3,3,0,1,0,1⟩] else []

def index1476Part2 (k : ℕ) : List Row :=
  if k < 31855 then
    if k < 31851 then
      if k < 31849 then
        if k = 31843 then [⟨2,3,3,3,2,1,0,0⟩] else []
      else
        if k = 31849 then [⟨3,2,3,2,3,1,0,0⟩] else []
    else
      if k < 31853 then
        if k = 31851 then [⟨3,2,3,3,1,2,0,0⟩,⟨3,3,1,3,3,1,0,0⟩] else []
      else
        if k = 31853 then [⟨3,2,3,3,2,0,1,0⟩] else []
  else
    if k < 31859 then
      if k < 31857 then
        if k = 31855 then [⟨3,3,2,2,2,2,0,0⟩] else []
      else
        if k = 31857 then [⟨3,3,2,2,3,0,1,0⟩] else []
    else
      if k < 31863 then
        if k = 31859 then [⟨3,3,3,1,1,3,0,0⟩] else []
      else
        if k = 31863 then [⟨3,3,2,3,2,0,0,1⟩,⟨3,3,3,2,0,2,1,0⟩] else []

def index1476Part3 (k : ℕ) : List Row :=
  if k < 32878 then
    if k < 32874 then
      if k < 31871 then
        if k = 31865 then [⟨3,3,3,1,3,0,0,1⟩,⟨3,3,3,2,1,0,2,0⟩] else []
      else
        if k = 31871 then [⟨3,3,3,3,0,0,1,1⟩] else []
    else
      if k < 32876 then
        if k = 32874 then [⟨2,3,3,2,3,1,0,0⟩] else []
      else
        if k = 32876 then [⟨2,3,3,3,1,2,0,0⟩] else []
  else
    if k < 32884 then
      if k < 32882 then
        if k = 32878 then [⟨2,3,3,3,2,0,1,0⟩,⟨3,2,2,3,3,1,0,0⟩] else []
      else
        if k = 32882 then [⟨3,2,3,2,2,2,0,0⟩] else []
    else
      if k < 32886 then
        if k = 32884 then [⟨3,2,3,2,3,0,1,0⟩,⟨3,3,1,3,2,2,0,0⟩] else []
      else
        if k = 32886 then [⟨3,3,1,3,3,0,1,0⟩,⟨3,3,2,1,3,2,0,0⟩] else []

def index1476Part4 (k : ℕ) : List Row :=
  if k < 32896 then
    if k < 32892 then
      if k < 32890 then
        if k = 32888 then [⟨3,3,2,2,1,3,0,0⟩] else []
      else
        if k = 32890 then [⟨3,2,3,3,2,0,0,1⟩] else []
    else
      if k < 32894 then
        if k = 32892 then [⟨3,3,2,3,0,2,1,0⟩,⟨3,3,3,0,3,1,1,0⟩] else []
      else
        if k = 32894 then [⟨3,3,2,2,3,0,0,1⟩,⟨3,3,2,3,1,0,2,0⟩] else []
  else
    if k < 32900 then
      if k < 32898 then
        if k = 32896 then [⟨3,3,3,1,2,0,2,0⟩] else []
      else
        if k = 32898 then [⟨3,3,3,2,0,1,2,0⟩] else []
    else
      if k < 33903 then
        if k = 32900 then [⟨3,3,3,2,0,2,0,1⟩] else []
      else
        if k = 33903 then [⟨2,3,2,3,3,1,0,0⟩] else []

def index1476Part5 (k : ℕ) : List Row :=
  if k < 33913 then
    if k < 33909 then
      if k < 33907 then
        if k = 33905 then [⟨3,1,3,3,3,1,0,0⟩] else []
      else
        if k = 33907 then [⟨2,3,3,2,2,2,0,0⟩] else []
    else
      if k < 33911 then
        if k = 33909 then [⟨2,3,3,2,3,0,1,0⟩] else []
      else
        if k = 33911 then [⟨3,2,2,3,2,2,0,0⟩] else []
  else
    if k < 33917 then
      if k < 33915 then
        if k = 33913 then [⟨3,2,2,3,3,0,1,0⟩,⟨3,2,3,1,3,2,0,0⟩] else []
      else
        if k = 33915 then [⟨2,3,3,3,2,0,0,1⟩,⟨3,2,3,2,1,3,0,0⟩,⟨3,3,1,2,3,2,0,0⟩] else []
    else
      if k < 33919 then
        if k = 33917 then [⟨3,3,1,3,1,3,0,0⟩] else []
      else
        if k = 33919 then [⟨3,2,3,3,0,2,1,0⟩,⟨3,3,2,1,2,3,0,0⟩] else []

def index1476Part6 (k : ℕ) : List Row :=
  if k < 33929 then
    if k < 33925 then
      if k < 33923 then
        if k = 33921 then [⟨3,2,3,2,3,0,0,1⟩,⟨3,2,3,3,1,0,2,0⟩] else []
      else
        if k = 33923 then [⟨3,3,1,3,3,0,0,1⟩] else []
    else
      if k < 33927 then
        if k = 33925 then [⟨3,3,2,2,2,0,2,0⟩,⟨3,3,3,0,2,2,1,0⟩] else []
      else
        if k = 33927 then [⟨3,3,2,3,0,1,2,0⟩,⟨3,3,3,1,0,3,1,0⟩] else []
  else
    if k < 34930 then
      if k < 33939 then
        if k = 33929 then [⟨3,3,2,3,0,2,0,1⟩,⟨3,3,3,0,3,1,0,1⟩] else []
      else
        if k = 33939 then [⟨3,3,3,2,1,0,0,2⟩] else []
    else
      if k < 34936 then
        if k = 34930 then [⟨2,2,3,3,3,1,0,0⟩] else []
      else
        if k = 34936 then [⟨2,3,2,3,2,2,0,0⟩] else []

def index1476Part7 (k : ℕ) : List Row :=
  if k < 34946 then
    if k < 34942 then
      if k < 34940 then
        if k = 34938 then [⟨2,3,2,3,3,0,1,0⟩,⟨2,3,3,1,3,2,0,0⟩,⟨3,1,3,3,2,2,0,0⟩] else []
      else
        if k = 34940 then [⟨2,3,3,2,1,3,0,0⟩,⟨3,1,3,3,3,0,1,0⟩] else []
    else
      if k < 34944 then
        if k = 34942 then [⟨3,2,2,2,3,2,0,0⟩] else []
      else
        if k = 34944 then [⟨2,3,3,3,0,2,1,0⟩,⟨3,2,2,3,1,3,0,0⟩] else []
  else
    if k < 34950 then
      if k < 34948 then
        if k = 34946 then [⟨2,3,3,2,3,0,0,1⟩,⟨2,3,3,3,1,0,2,0⟩,⟨3,2,3,1,2,3,0,0⟩] else []
      else
        if k = 34948 then [⟨3,3,1,2,2,3,0,0⟩] else []
    else
      if k < 34952 then
        if k = 34950 then [⟨3,2,2,3,3,0,0,1⟩] else []
      else
        if k = 34952 then [⟨3,2,3,2,2,0,2,0⟩] else []

def index1476Part8 (k : ℕ) : List Row :=
  if k < 34962 then
    if k < 34958 then
      if k < 34956 then
        if k = 34954 then [⟨3,2,3,3,0,1,2,0⟩,⟨3,3,1,3,2,0,2,0⟩] else []
      else
        if k = 34956 then [⟨3,2,3,3,0,2,0,1⟩,⟨3,3,2,1,3,0,2,0⟩,⟨3,3,2,2,0,3,1,0⟩] else []
    else
      if k < 34960 then
        if k = 34958 then [⟨3,3,3,0,1,3,1,0⟩] else []
      else
        if k = 34960 then [⟨3,3,3,0,2,1,2,0⟩] else []
  else
    if k < 34968 then
      if k < 34964 then
        if k = 34962 then [⟨3,3,3,0,2,2,0,1⟩,⟨3,3,3,1,0,2,2,0⟩] else []
      else
        if k = 34964 then [⟨3,3,3,0,3,0,1,1⟩,⟨3,3,3,1,0,3,0,1⟩,⟨3,3,3,1,1,0,3,0⟩] else []
    else
      if k < 34970 then
        if k = 34968 then [⟨3,3,2,3,1,0,0,2⟩] else []
      else
        if k = 34970 then [⟨3,3,3,1,2,0,0,2⟩,⟨3,3,3,2,0,0,2,1⟩] else []

def index1476Part9 (k : ℕ) : List Row :=
  if k < 35967 then
    if k < 35963 then
      if k < 35955 then
        if k = 34972 then [⟨3,3,3,2,0,1,0,2⟩] else []
      else
        if k = 35955 then [⟨1,3,3,3,3,1,0,0⟩] else []
    else
      if k < 35965 then
        if k = 35963 then [⟨2,2,3,3,2,2,0,0⟩] else []
      else
        if k = 35965 then [⟨2,2,3,3,3,0,1,0⟩] else []
  else
    if k < 35971 then
      if k < 35969 then
        if k = 35967 then [⟨2,3,2,2,3,2,0,0⟩] else []
      else
        if k = 35969 then [⟨2,3,2,3,1,3,0,0⟩,⟨3,1,3,2,3,2,0,0⟩] else []
    else
      if k < 35975 then
        if k = 35971 then [⟨2,3,3,1,2,3,0,0⟩,⟨3,1,3,3,1,3,0,0⟩,⟨3,2,1,3,3,2,0,0⟩] else []
      else
        if k = 35975 then [⟨2,3,2,3,3,0,0,1⟩,⟨3,2,2,2,2,3,0,0⟩] else []

def index1476Part10 (k : ℕ) : List Row :=
  if k < 35985 then
    if k < 35981 then
      if k < 35979 then
        if k = 35977 then [⟨2,3,3,2,2,0,2,0⟩,⟨3,1,3,3,3,0,0,1⟩] else []
      else
        if k = 35979 then [⟨2,3,3,3,0,1,2,0⟩,⟨3,3,0,3,3,1,1,0⟩,⟨3,3,1,1,3,3,0,0⟩] else []
    else
      if k < 35983 then
        if k = 35981 then [⟨2,3,3,3,0,2,0,1⟩,⟨3,2,2,3,2,0,2,0⟩] else []
      else
        if k = 35983 then [⟨3,2,3,1,3,0,2,0⟩,⟨3,2,3,2,0,3,1,0⟩] else []
  else
    if k < 35993 then
      if k < 35991 then
        if k = 35985 then [⟨3,3,1,2,3,0,2,0⟩,⟨3,3,1,3,0,3,1,0⟩,⟨3,3,2,0,3,2,1,0⟩] else []
      else
        if k = 35991 then [⟨3,3,2,2,0,2,2,0⟩] else []
    else
      if k < 35995 then
        if k = 35993 then [⟨3,3,2,2,0,3,0,1⟩,⟨3,3,2,2,1,0,3,0⟩,⟨3,3,3,0,1,2,2,0⟩] else []
      else
        if k = 35995 then [⟨3,2,3,3,1,0,0,2⟩,⟨3,3,3,0,1,3,0,1⟩] else []

def index1476Part11 (k : ℕ) : List Row :=
  if k < 36988 then
    if k < 36001 then
      if k < 35999 then
        if k = 35997 then [⟨3,3,3,1,0,1,3,0⟩] else []
      else
        if k = 35999 then [⟨3,3,2,2,2,0,0,2⟩,⟨3,3,2,3,0,0,2,1⟩] else []
    else
      if k < 36007 then
        if k = 36001 then [⟨3,3,2,3,0,1,0,2⟩] else []
      else
        if k = 36007 then [⟨3,3,3,2,0,0,1,2⟩] else []
  else
    if k < 36994 then
      if k < 36990 then
        if k = 36988 then [⟨1,3,3,3,2,2,0,0⟩] else []
      else
        if k = 36990 then [⟨1,3,3,3,3,0,1,0⟩] else []
    else
      if k < 36996 then
        if k = 36994 then [⟨2,2,3,2,3,2,0,0⟩] else []
      else
        if k = 36996 then [⟨2,2,3,3,1,3,0,0⟩,⟨2,3,1,3,3,2,0,0⟩] else []

def index1476Part12 (k : ℕ) : List Row :=
  if k < 37006 then
    if k < 37002 then
      if k < 37000 then
        if k = 36998 then [⟨3,1,2,3,3,2,0,0⟩] else []
      else
        if k = 37000 then [⟨2,3,2,2,2,3,0,0⟩] else []
    else
      if k < 37004 then
        if k = 37002 then [⟨2,2,3,3,3,0,0,1⟩,⟨3,1,3,2,2,3,0,0⟩] else []
      else
        if k = 37004 then [⟨3,2,1,3,2,3,0,0⟩] else []
  else
    if k < 37012 then
      if k < 37008 then
        if k = 37006 then [⟨2,3,2,3,2,0,2,0⟩,⟨3,2,2,1,3,3,0,0⟩] else []
      else
        if k = 37008 then [⟨2,3,3,1,3,0,2,0⟩,⟨2,3,3,2,0,3,1,0⟩,⟨3,1,3,3,2,0,2,0⟩] else []
    else
      if k < 37016 then
        if k = 37012 then [⟨3,2,2,2,3,0,2,0⟩,⟨3,2,2,3,0,3,1,0⟩,⟨3,2,3,0,3,2,1,0⟩,⟨3,3,0,3,2,2,1,0⟩] else []
      else
        if k = 37016 then [⟨3,3,0,3,3,1,0,1⟩] else []

def index1476Part13 (k : ℕ) : List Row :=
  if k < 37026 then
    if k < 37022 then
      if k < 37020 then
        if k = 37018 then [⟨3,2,3,2,0,2,2,0⟩,⟨3,3,2,0,2,3,1,0⟩] else []
      else
        if k = 37020 then [⟨2,3,3,3,1,0,0,2⟩,⟨3,2,3,2,0,3,0,1⟩,⟨3,2,3,2,1,0,3,0⟩,⟨3,3,1,3,0,2,2,0⟩,⟨3,3,2,0,3,1,2,0⟩] else []
    else
      if k < 37024 then
        if k = 37022 then [⟨3,3,1,3,0,3,0,1⟩,⟨3,3,1,3,1,0,3,0⟩,⟨3,3,2,0,3,2,0,1⟩] else []
      else
        if k = 37024 then [⟨3,3,2,1,2,0,3,0⟩] else []
  else
    if k < 37030 then
      if k < 37028 then
        if k = 37026 then [⟨3,2,3,2,2,0,0,2⟩,⟨3,2,3,3,0,0,2,1⟩,⟨3,3,2,2,0,1,3,0⟩] else []
      else
        if k = 37028 then [⟨3,2,3,3,0,1,0,2⟩,⟨3,3,1,3,2,0,0,2⟩,⟨3,3,3,0,1,1,3,0⟩] else []
    else
      if k < 37032 then
        if k = 37030 then [⟨3,3,2,1,3,0,0,2⟩] else []
      else
        if k = 37032 then [⟨3,3,3,0,2,0,2,1⟩] else []

def index1476Part14 (k : ℕ) : List Row :=
  if k < 38023 then
    if k < 38019 then
      if k < 37036 then
        if k = 37034 then [⟨3,3,3,0,2,1,0,2⟩] else []
      else
        if k = 37036 then [⟨3,3,2,3,0,0,1,2⟩,⟨3,3,3,1,0,2,0,2⟩] else []
    else
      if k < 38021 then
        if k = 38019 then [⟨1,3,3,2,3,2,0,0⟩] else []
      else
        if k = 38021 then [⟨1,3,3,3,1,3,0,0⟩] else []
  else
    if k < 38029 then
      if k < 38027 then
        if k = 38023 then [⟨2,2,2,3,3,2,0,0⟩] else []
      else
        if k = 38027 then [⟨1,3,3,3,3,0,0,1⟩,⟨2,2,3,2,2,3,0,0⟩] else []
    else
      if k < 38031 then
        if k = 38029 then [⟨2,3,1,3,2,3,0,0⟩] else []
      else
        if k = 38031 then [⟨2,3,2,1,3,3,0,0⟩,⟨3,1,2,3,2,3,0,0⟩] else []

def index1476Part15 (k : ℕ) : List Row :=
  if k < 38041 then
    if k < 38037 then
      if k < 38035 then
        if k = 38033 then [⟨2,2,3,3,2,0,2,0⟩,⟨3,1,3,1,3,3,0,0⟩] else []
      else
        if k = 38035 then [⟨3,2,1,2,3,3,0,0⟩] else []
    else
      if k < 38039 then
        if k = 38037 then [⟨2,3,2,2,3,0,2,0⟩,⟨2,3,2,3,0,3,1,0⟩,⟨2,3,3,0,3,2,1,0⟩] else []
      else
        if k = 38039 then [⟨3,1,3,2,3,0,2,0⟩,⟨3,1,3,3,0,3,1,0⟩] else []
  else
    if k < 38045 then
      if k < 38043 then
        if k = 38041 then [⟨3,2,1,3,3,0,2,0⟩] else []
      else
        if k = 38043 then [⟨2,3,3,2,0,2,2,0⟩,⟨3,3,0,2,3,2,1,0⟩] else []
    else
      if k < 38047 then
        if k = 38045 then [⟨2,3,3,2,0,3,0,1⟩,⟨2,3,3,2,1,0,3,0⟩,⟨3,2,3,0,2,3,1,0⟩,⟨3,3,0,3,1,3,1,0⟩] else []
      else
        if k = 38047 then [⟨3,2,2,3,0,2,2,0⟩,⟨3,2,3,0,3,1,2,0⟩,⟨3,3,0,3,2,1,2,0⟩] else []

def index1476Part16 (k : ℕ) : List Row :=
  if k < 38057 then
    if k < 38053 then
      if k < 38051 then
        if k = 38049 then [⟨3,2,2,3,0,3,0,1⟩,⟨3,2,2,3,1,0,3,0⟩,⟨3,2,3,0,3,2,0,1⟩,⟨3,3,0,3,2,2,0,1⟩] else []
      else
        if k = 38051 then [⟨2,3,3,2,2,0,0,2⟩,⟨2,3,3,3,0,0,2,1⟩,⟨3,2,3,1,2,0,3,0⟩,⟨3,3,0,3,3,0,1,1⟩] else []
    else
      if k < 38055 then
        if k = 38053 then [⟨2,3,3,3,0,1,0,2⟩,⟨3,2,3,2,0,1,3,0⟩,⟨3,3,1,2,2,0,3,0⟩,⟨3,3,2,0,2,2,2,0⟩] else []
      else
        if k = 38055 then [⟨3,2,2,3,2,0,0,2⟩,⟨3,3,1,3,0,1,3,0⟩,⟨3,3,2,0,2,3,0,1⟩,⟨3,3,2,1,0,3,2,0⟩] else []
  else
    if k < 38063 then
      if k < 38059 then
        if k = 38057 then [⟨3,2,3,1,3,0,0,2⟩] else []
      else
        if k = 38059 then [⟨3,3,1,2,3,0,0,2⟩] else []
    else
      if k < 38065 then
        if k = 38063 then [⟨3,2,3,3,0,0,1,2⟩,⟨3,3,3,0,0,3,1,1⟩] else []
      else
        if k = 38065 then [⟨3,3,2,2,0,2,0,2⟩] else []

def index1476Part17 (k : ℕ) : List Row :=
  if k < 39050 then
    if k < 38075 then
      if k < 38069 then
        if k = 38067 then [⟨3,3,3,0,1,2,0,2⟩] else []
      else
        if k = 38069 then [⟨3,3,3,0,2,0,1,2⟩,⟨3,3,3,1,0,0,3,1⟩] else []
    else
      if k < 39048 then
        if k = 38075 then [⟨3,3,3,1,1,0,0,3⟩] else []
      else
        if k = 39048 then [⟨1,3,2,3,3,2,0,0⟩] else []
  else
    if k < 39056 then
      if k < 39052 then
        if k = 39050 then [⟨2,1,3,3,3,2,0,0⟩] else []
      else
        if k = 39052 then [⟨1,3,3,2,2,3,0,0⟩] else []
    else
      if k < 39058 then
        if k = 39056 then [⟨2,2,2,3,2,3,0,0⟩] else []
      else
        if k = 39058 then [⟨1,3,3,3,2,0,2,0⟩,⟨2,2,3,1,3,3,0,0⟩] else []

def index1476Part18 (k : ℕ) : List Row :=
  if k < 39068 then
    if k < 39064 then
      if k < 39062 then
        if k = 39060 then [⟨2,3,1,2,3,3,0,0⟩,⟨3,0,3,3,3,1,1,0⟩] else []
      else
        if k = 39062 then [⟨3,1,2,2,3,3,0,0⟩] else []
    else
      if k < 39066 then
        if k = 39064 then [⟨2,2,3,2,3,0,2,0⟩,⟨2,2,3,3,0,3,1,0⟩] else []
      else
        if k = 39066 then [⟨2,3,1,3,3,0,2,0⟩] else []
  else
    if k < 39072 then
      if k < 39070 then
        if k = 39068 then [⟨3,1,2,3,3,0,2,0⟩] else []
      else
        if k = 39070 then [⟨2,3,3,0,2,3,1,0⟩] else []
    else
      if k < 39074 then
        if k = 39072 then [⟨2,3,2,3,0,2,2,0⟩,⟨2,3,3,0,3,1,2,0⟩] else []
      else
        if k = 39074 then [⟨2,3,2,3,0,3,0,1⟩,⟨2,3,2,3,1,0,3,0⟩,⟨2,3,3,0,3,2,0,1⟩,⟨3,1,3,3,0,2,2,0⟩] else []

def index1476Part19 (k : ℕ) : List Row :=
  if k < 39084 then
    if k < 39080 then
      if k < 39078 then
        if k = 39076 then [⟨2,3,3,1,2,0,3,0⟩,⟨3,1,3,3,0,3,0,1⟩,⟨3,1,3,3,1,0,3,0⟩,⟨3,3,0,2,2,3,1,0⟩] else []
      else
        if k = 39078 then [⟨2,3,3,2,0,1,3,0⟩,⟨3,3,0,2,3,1,2,0⟩,⟨3,3,1,0,3,3,1,0⟩] else []
    else
      if k < 39082 then
        if k = 39080 then [⟨2,3,2,3,2,0,0,2⟩,⟨3,2,2,2,2,0,3,0⟩,⟨3,2,3,0,2,2,2,0⟩,⟨3,3,0,2,3,2,0,1⟩,⟨3,3,0,3,1,2,2,0⟩] else []
      else
        if k = 39082 then [⟨2,3,3,1,3,0,0,2⟩,⟨3,1,3,3,2,0,0,2⟩,⟨3,2,2,3,0,1,3,0⟩,⟨3,2,3,0,2,3,0,1⟩,⟨3,2,3,1,0,3,2,0⟩,⟨3,3,0,3,1,3,0,1⟩] else []
  else
    if k < 39088 then
      if k < 39086 then
        if k = 39084 then [⟨3,3,1,1,3,0,3,0⟩,⟨3,3,1,2,0,3,2,0⟩] else []
      else
        if k = 39086 then [⟨3,2,2,2,3,0,0,2⟩,⟨3,3,2,0,1,3,2,0⟩] else []
    else
      if k < 39090 then
        if k = 39088 then [⟨2,3,3,3,0,0,1,2⟩,⟨3,3,2,0,2,1,3,0⟩] else []
      else
        if k = 39090 then [⟨3,3,2,1,0,2,3,0⟩] else []

def index1476Part20 (k : ℕ) : List Row :=
  if k < 39104 then
    if k < 39098 then
      if k < 39094 then
        if k = 39092 then [⟨3,2,3,2,0,2,0,2⟩,⟨3,3,2,0,3,0,2,1⟩] else []
      else
        if k = 39094 then [⟨3,3,1,3,0,2,0,2⟩,⟨3,3,2,0,3,1,0,2⟩] else []
    else
      if k < 39100 then
        if k = 39098 then [⟨3,3,2,2,0,0,3,1⟩,⟨3,3,3,0,0,2,2,1⟩] else []
      else
        if k = 39100 then [⟨3,3,3,0,1,0,3,1⟩] else []
  else
    if k < 39108 then
      if k < 39106 then
        if k = 39104 then [⟨3,3,2,2,1,0,0,3⟩] else []
      else
        if k = 39106 then [⟨3,3,3,1,0,0,2,2⟩] else []
    else
      if k < 40075 then
        if k = 39108 then [⟨3,3,3,1,0,1,0,3⟩] else []
      else
        if k = 40075 then [⟨1,2,3,3,3,2,0,0⟩] else []

def index1476Part21 (k : ℕ) : List Row :=
  if k < 40091 then
    if k < 40087 then
      if k < 40083 then
        if k = 40081 then [⟨1,3,2,3,2,3,0,0⟩] else []
      else
        if k = 40083 then [⟨1,3,3,1,3,3,0,0⟩,⟨2,1,3,3,2,3,0,0⟩] else []
    else
      if k < 40089 then
        if k = 40087 then [⟨2,2,2,2,3,3,0,0⟩] else []
      else
        if k = 40089 then [⟨1,3,3,2,3,0,2,0⟩,⟨1,3,3,3,0,3,1,0⟩] else []
  else
    if k < 40097 then
      if k < 40093 then
        if k = 40091 then [⟨3,1,1,3,3,3,0,0⟩] else []
      else
        if k = 40093 then [⟨2,2,2,3,3,0,2,0⟩,⟨3,0,3,3,2,2,1,0⟩] else []
    else
      if k < 40099 then
        if k = 40097 then [⟨3,0,3,3,3,1,0,1⟩] else []
      else
        if k = 40099 then [⟨2,2,3,3,0,2,2,0⟩,⟨3,2,0,3,3,2,1,0⟩] else []

def index1476Part22 (k : ℕ) : List Row :=
  if k < 40111 then
    if k < 40107 then
      if k < 40105 then
        if k = 40101 then [⟨2,2,3,3,0,3,0,1⟩,⟨2,2,3,3,1,0,3,0⟩] else []
      else
        if k = 40105 then [⟨2,3,2,2,2,0,3,0⟩,⟨2,3,3,0,2,2,2,0⟩,⟨3,2,2,0,3,3,1,0⟩] else []
    else
      if k < 40109 then
        if k = 40107 then [⟨2,2,3,3,2,0,0,2⟩,⟨2,3,2,3,0,1,3,0⟩,⟨2,3,3,0,2,3,0,1⟩,⟨2,3,3,1,0,3,2,0⟩,⟨3,1,3,2,2,0,3,0⟩,⟨3,3,0,1,3,3,1,0⟩] else []
      else
        if k = 40109 then [⟨3,1,3,3,0,1,3,0⟩,⟨3,2,1,3,2,0,3,0⟩] else []
  else
    if k < 40115 then
      if k < 40113 then
        if k = 40111 then [⟨2,3,2,2,3,0,0,2⟩,⟨3,2,2,1,3,0,3,0⟩,⟨3,2,2,2,0,3,2,0⟩,⟨3,3,0,2,2,2,2,0⟩] else []
      else
        if k = 40113 then [⟨3,1,3,2,3,0,0,2⟩,⟨3,2,3,0,1,3,2,0⟩,⟨3,3,0,2,2,3,0,1⟩,⟨3,3,1,0,3,2,2,0⟩] else []
    else
      if k < 40117 then
        if k = 40115 then [⟨3,2,1,3,3,0,0,2⟩,⟨3,2,3,0,2,1,3,0⟩,⟨3,3,0,3,1,1,3,0⟩,⟨3,3,1,0,3,3,0,1⟩] else []
      else
        if k = 40117 then [⟨2,3,3,2,0,2,0,2⟩,⟨3,2,3,1,0,2,3,0⟩] else []

def index1476Part23 (k : ℕ) : List Row :=
  if k < 40129 then
    if k < 40125 then
      if k < 40121 then
        if k = 40119 then [⟨3,2,3,0,3,0,2,1⟩,⟨3,3,0,3,2,0,2,1⟩,⟨3,3,1,2,0,2,3,0⟩] else []
      else
        if k = 40121 then [⟨3,2,2,3,0,2,0,2⟩,⟨3,2,3,0,3,1,0,2⟩,⟨3,3,0,3,2,1,0,2⟩,⟨3,3,2,0,1,2,3,0⟩] else []
    else
      if k < 40127 then
        if k = 40125 then [⟨3,2,3,2,0,0,3,1⟩] else []
      else
        if k = 40127 then [⟨3,3,1,3,0,0,3,1⟩,⟨3,3,2,0,2,2,0,2⟩] else []
  else
    if k < 40133 then
      if k < 40131 then
        if k = 40129 then [⟨3,3,2,0,3,0,1,2⟩,⟨3,3,2,1,0,3,0,2⟩] else []
      else
        if k = 40131 then [⟨3,2,3,2,1,0,0,3⟩] else []
    else
      if k < 40135 then
        if k = 40133 then [⟨3,3,1,3,1,0,0,3⟩,⟨3,3,3,0,0,1,3,1⟩] else []
      else
        if k = 40135 then [⟨3,3,2,1,2,0,0,3⟩,⟨3,3,2,2,0,0,2,2⟩,⟨3,3,3,0,0,2,1,2⟩] else []

def index1476Part24 (k : ℕ) : List Row :=
  if k < 41112 then
    if k < 40143 then
      if k < 40139 then
        if k = 40137 then [⟨3,3,2,2,0,1,0,3⟩,⟨3,3,3,0,1,0,2,2⟩] else []
      else
        if k = 40139 then [⟨3,3,3,0,1,1,0,3⟩] else []
    else
      if k < 41108 then
        if k = 40143 then [⟨3,3,3,1,0,0,1,3⟩] else []
      else
        if k = 41108 then [⟨1,2,3,3,2,3,0,0⟩] else []
  else
    if k < 41116 then
      if k < 41114 then
        if k = 41112 then [⟨1,3,2,2,3,3,0,0⟩] else []
      else
        if k = 41114 then [⟨2,1,3,2,3,3,0,0⟩] else []
    else
      if k < 41118 then
        if k = 41116 then [⟨2,2,1,3,3,3,0,0⟩] else []
      else
        if k = 41118 then [⟨1,3,2,3,3,0,2,0⟩] else []

def index1476Part25 (k : ℕ) : List Row :=
  if k < 41130 then
    if k < 41126 then
      if k < 41124 then
        if k = 41120 then [⟨2,1,3,3,3,0,2,0⟩] else []
      else
        if k = 41124 then [⟨1,3,3,3,0,2,2,0⟩,⟨2,3,0,3,3,2,1,0⟩,⟨3,0,3,2,3,2,1,0⟩] else []
    else
      if k < 41128 then
        if k = 41126 then [⟨1,3,3,3,0,3,0,1⟩,⟨1,3,3,3,1,0,3,0⟩,⟨3,0,3,3,1,3,1,0⟩] else []
      else
        if k = 41128 then [⟨3,0,3,3,2,1,2,0⟩] else []
  else
    if k < 41134 then
      if k < 41132 then
        if k = 41130 then [⟨2,3,2,0,3,3,1,0⟩,⟨3,0,3,3,2,2,0,1⟩] else []
      else
        if k = 41132 then [⟨1,3,3,3,2,0,0,2⟩,⟨2,2,3,2,2,0,3,0⟩,⟨3,0,3,3,3,0,1,1⟩,⟨3,1,3,0,3,3,1,0⟩,⟨3,2,0,3,2,3,1,0⟩] else []
    else
      if k < 41136 then
        if k = 41134 then [⟨2,2,3,3,0,1,3,0⟩,⟨2,3,1,3,2,0,3,0⟩,⟨3,2,0,3,3,1,2,0⟩] else []
      else
        if k = 41136 then [⟨2,3,2,1,3,0,3,0⟩,⟨2,3,2,2,0,3,2,0⟩,⟨3,1,2,3,2,0,3,0⟩,⟨3,2,0,3,3,2,0,1⟩] else []

def index1476Part26 (k : ℕ) : List Row :=
  if k < 41146 then
    if k < 41142 then
      if k < 41140 then
        if k = 41138 then [⟨2,2,3,2,3,0,0,2⟩,⟨2,3,3,0,1,3,2,0⟩,⟨3,1,3,1,3,0,3,0⟩,⟨3,1,3,2,0,3,2,0⟩] else []
      else
        if k = 41140 then [⟨2,3,1,3,3,0,0,2⟩,⟨2,3,3,0,2,1,3,0⟩,⟨3,2,1,2,3,0,3,0⟩,⟨3,2,1,3,0,3,2,0⟩,⟨3,2,2,0,3,2,2,0⟩] else []
    else
      if k < 41144 then
        if k = 41142 then [⟨2,3,3,1,0,2,3,0⟩,⟨3,1,2,3,3,0,0,2⟩,⟨3,2,2,0,3,3,0,1⟩,⟨3,3,0,1,3,2,2,0⟩] else []
      else
        if k = 41144 then [⟨2,3,3,0,3,0,2,1⟩,⟨3,3,0,1,3,3,0,1⟩,⟨3,3,0,2,1,3,2,0⟩] else []
  else
    if k < 41150 then
      if k < 41148 then
        if k = 41146 then [⟨2,3,2,3,0,2,0,2⟩,⟨2,3,3,0,3,1,0,2⟩,⟨3,2,2,2,0,2,3,0⟩,⟨3,3,0,2,2,1,3,0⟩,⟨3,3,1,0,2,3,2,0⟩] else []
      else
        if k = 41148 then [⟨3,1,3,3,0,2,0,2⟩,⟨3,2,3,0,1,2,3,0⟩,⟨3,3,1,0,3,1,3,0⟩] else []
    else
      if k < 41152 then
        if k = 41150 then [⟨2,3,3,2,0,0,3,1⟩,⟨3,3,0,2,3,0,2,1⟩,⟨3,3,0,3,0,3,1,1⟩] else []
      else
        if k = 41152 then [⟨3,3,0,2,3,1,0,2⟩] else []

def index1476Part27 (k : ℕ) : List Row :=
  if k < 41162 then
    if k < 41158 then
      if k < 41156 then
        if k = 41154 then [⟨3,2,2,3,0,0,3,1⟩,⟨3,2,3,0,2,2,0,2⟩,⟨3,3,0,3,1,2,0,2⟩] else []
      else
        if k = 41156 then [⟨2,3,3,2,1,0,0,3⟩,⟨3,2,3,0,3,0,1,2⟩,⟨3,2,3,1,0,3,0,2⟩,⟨3,3,0,3,2,0,1,2⟩] else []
    else
      if k < 41160 then
        if k = 41158 then [⟨3,3,1,2,0,3,0,2⟩] else []
      else
        if k = 41160 then [⟨3,2,2,3,1,0,0,3⟩,⟨3,3,2,0,1,3,0,2⟩,⟨3,3,2,0,2,0,3,1⟩] else []
  else
    if k < 41166 then
      if k < 41164 then
        if k = 41162 then [⟨3,2,3,1,2,0,0,3⟩,⟨3,2,3,2,0,0,2,2⟩] else []
      else
        if k = 41164 then [⟨3,2,3,2,0,1,0,3⟩,⟨3,3,1,2,2,0,0,3⟩,⟨3,3,1,3,0,0,2,2⟩] else []
    else
      if k < 41170 then
        if k = 41166 then [⟨3,3,1,3,0,1,0,3⟩] else []
      else
        if k = 41170 then [⟨3,3,3,0,0,1,2,2⟩] else []

def index1476Part28 (k : ℕ) : List Row :=
  if k < 42141 then
    if k < 42135 then
      if k < 41174 then
        if k = 41172 then [⟨3,3,2,2,0,0,1,3⟩] else []
      else
        if k = 41174 then [⟨3,3,3,0,1,0,1,3⟩] else []
    else
      if k < 42139 then
        if k = 42135 then [⟨0,3,3,3,3,1,1,0⟩] else []
      else
        if k = 42139 then [⟨1,2,3,2,3,3,0,0⟩] else []
  else
    if k < 42145 then
      if k < 42143 then
        if k = 42141 then [⟨1,3,1,3,3,3,0,0⟩] else []
      else
        if k = 42143 then [⟨2,1,2,3,3,3,0,0⟩] else []
    else
      if k < 42153 then
        if k = 42145 then [⟨1,2,3,3,3,0,2,0⟩] else []
      else
        if k = 42153 then [⟨3,0,2,3,3,2,1,0⟩] else []

def index1476Part29 (k : ℕ) : List Row :=
  if k < 42165 then
    if k < 42161 then
      if k < 42159 then
        if k = 42157 then [⟨1,3,3,2,2,0,3,0⟩,⟨2,2,3,0,3,3,1,0⟩,⟨2,3,0,3,2,3,1,0⟩,⟨3,0,3,2,2,3,1,0⟩] else []
      else
        if k = 42159 then [⟨1,3,3,3,0,1,3,0⟩,⟨2,3,0,3,3,1,2,0⟩,⟨3,0,3,2,3,1,2,0⟩] else []
    else
      if k < 42163 then
        if k = 42161 then [⟨2,2,2,3,2,0,3,0⟩,⟨2,3,0,3,3,2,0,1⟩,⟨3,0,3,2,3,2,0,1⟩,⟨3,0,3,3,1,2,2,0⟩] else []
      else
        if k = 42163 then [⟨1,3,3,2,3,0,0,2⟩,⟨2,2,3,1,3,0,3,0⟩,⟨2,2,3,2,0,3,2,0⟩,⟨3,0,3,3,1,3,0,1⟩,⟨3,2,0,2,3,3,1,0⟩] else []
  else
    if k < 42169 then
      if k < 42167 then
        if k = 42165 then [⟨2,3,1,2,3,0,3,0⟩,⟨2,3,1,3,0,3,2,0⟩,⟨2,3,2,0,3,2,2,0⟩] else []
      else
        if k = 42167 then [⟨2,2,2,3,3,0,0,2⟩,⟨2,3,2,0,3,3,0,1⟩,⟨3,1,2,2,3,0,3,0⟩,⟨3,1,2,3,0,3,2,0⟩,⟨3,1,3,0,3,2,2,0⟩,⟨3,2,0,3,2,2,2,0⟩] else []
    else
      if k < 42171 then
        if k = 42169 then [⟨3,1,3,0,3,3,0,1⟩,⟨3,2,0,3,2,3,0,1⟩] else []
      else
        if k = 42171 then [⟨2,3,2,2,0,2,3,0⟩] else []

def index1476Part30 (k : ℕ) : List Row :=
  if k < 42181 then
    if k < 42177 then
      if k < 42175 then
        if k = 42173 then [⟨2,2,3,3,0,2,0,2⟩,⟨2,3,3,0,1,2,3,0⟩,⟨3,1,3,2,0,2,3,0⟩,⟨3,2,2,0,2,3,2,0⟩] else []
      else
        if k = 42175 then [⟨3,2,1,3,0,2,3,0⟩,⟨3,2,2,0,3,1,3,0⟩,⟨3,3,0,1,2,3,2,0⟩] else []
    else
      if k < 42179 then
        if k = 42177 then [⟨3,3,0,1,3,1,3,0⟩] else []
      else
        if k = 42179 then [⟨2,3,2,3,0,0,3,1⟩,⟨2,3,3,0,2,2,0,2⟩,⟨3,3,0,2,1,2,3,0⟩] else []
  else
    if k < 42185 then
      if k < 42183 then
        if k = 42181 then [⟨2,3,3,0,3,0,1,2⟩,⟨2,3,3,1,0,3,0,2⟩,⟨3,1,3,3,0,0,3,1⟩,⟨3,3,1,0,2,2,3,0⟩] else []
      else
        if k = 42183 then [⟨3,3,1,1,0,3,3,0⟩] else []
    else
      if k < 42187 then
        if k = 42185 then [⟨2,3,2,3,1,0,0,3⟩,⟨3,2,2,2,0,3,0,2⟩,⟨3,3,0,2,2,2,0,2⟩,⟨3,3,0,3,0,2,2,1⟩] else []
      else
        if k = 42187 then [⟨2,3,3,1,2,0,0,3⟩,⟨2,3,3,2,0,0,2,2⟩,⟨3,1,3,3,1,0,0,3⟩,⟨3,2,3,0,1,3,0,2⟩,⟨3,2,3,0,2,0,3,1⟩,⟨3,3,0,2,3,0,1,2⟩,⟨3,3,0,3,1,0,3,1⟩,⟨3,3,1,0,3,2,0,2⟩] else []

def index1476Part31 (k : ℕ) : List Row :=
  if k < 42197 then
    if k < 42193 then
      if k < 42191 then
        if k = 42189 then [⟨2,3,3,2,0,1,0,3⟩] else []
      else
        if k = 42191 then [⟨3,2,2,2,2,0,0,3⟩,⟨3,2,2,3,0,0,2,2⟩,⟨3,3,2,0,0,3,2,1⟩] else []
    else
      if k < 42195 then
        if k = 42193 then [⟨3,2,2,3,0,1,0,3⟩] else []
      else
        if k = 42195 then [⟨3,3,1,1,3,0,0,3⟩] else []
  else
    if k < 42201 then
      if k < 42199 then
        if k = 42197 then [⟨3,3,2,0,2,0,2,2⟩] else []
      else
        if k = 42199 then [⟨3,2,3,2,0,0,1,3⟩,⟨3,3,2,0,2,1,0,3⟩] else []
    else
      if k < 42207 then
        if k = 42201 then [⟨3,3,1,3,0,0,1,3⟩,⟨3,3,2,1,0,2,0,3⟩] else []
      else
        if k = 42207 then [⟨3,3,3,0,0,1,1,3⟩] else []

def index1476Part32 (k : ℕ) : List Row :=
  if k < 43188 then
    if k < 43182 then
      if k < 43172 then
        if k = 43168 then [⟨0,3,3,3,2,2,1,0⟩,⟨1,2,2,3,3,3,0,0⟩] else []
      else
        if k = 43172 then [⟨0,3,3,3,3,1,0,1⟩] else []
    else
      if k < 43186 then
        if k = 43182 then [⟨1,3,3,0,3,3,1,0⟩] else []
      else
        if k = 43186 then [⟨1,3,2,3,2,0,3,0⟩,⟨3,0,2,3,2,3,1,0⟩] else []
  else
    if k < 43192 then
      if k < 43190 then
        if k = 43188 then [⟨1,3,3,1,3,0,3,0⟩,⟨1,3,3,2,0,3,2,0⟩,⟨2,1,3,3,2,0,3,0⟩,⟨2,3,0,2,3,3,1,0⟩,⟨3,0,2,3,3,1,2,0⟩,⟨3,0,3,1,3,3,1,0⟩] else []
      else
        if k = 43190 then [⟨3,0,2,3,3,2,0,1⟩] else []
    else
      if k < 43194 then
        if k = 43192 then [⟨1,3,2,3,3,0,0,2⟩,⟨2,2,2,2,3,0,3,0⟩,⟨2,2,2,3,0,3,2,0⟩,⟨2,2,3,0,3,2,2,0⟩,⟨2,3,0,3,2,2,2,0⟩,⟨3,0,3,2,2,2,2,0⟩] else []
      else
        if k = 43194 then [⟨2,1,3,3,3,0,0,2⟩,⟨2,2,3,0,3,3,0,1⟩,⟨2,3,0,3,2,3,0,1⟩,⟨3,0,3,2,2,3,0,1⟩] else []

def index1476Part33 (k : ℕ) : List Row :=
  if k < 43206 then
    if k < 43200 then
      if k < 43198 then
        if k = 43196 then [⟨3,0,3,3,1,1,3,0⟩,⟨3,1,1,3,3,0,3,0⟩] else []
      else
        if k = 43198 then [⟨1,3,3,3,0,2,0,2⟩,⟨2,2,3,2,0,2,3,0⟩,⟨2,3,2,0,2,3,2,0⟩,⟨3,2,0,2,3,2,2,0⟩] else []
    else
      if k < 43202 then
        if k = 43200 then [⟨2,3,1,3,0,2,3,0⟩,⟨2,3,2,0,3,1,3,0⟩,⟨3,0,3,3,2,0,2,1⟩,⟨3,1,3,0,2,3,2,0⟩,⟨3,2,0,2,3,3,0,1⟩,⟨3,2,0,3,1,3,2,0⟩] else []
      else
        if k = 43202 then [⟨3,0,3,3,2,1,0,2⟩,⟨3,1,2,3,0,2,3,0⟩,⟨3,1,3,0,3,1,3,0⟩,⟨3,2,0,3,2,1,3,0⟩] else []
  else
    if k < 43210 then
      if k < 43208 then
        if k = 43206 then [⟨2,2,3,3,0,0,3,1⟩,⟨3,2,0,3,3,0,2,1⟩] else []
      else
        if k = 43208 then [⟨3,2,0,3,3,1,0,2⟩,⟨3,2,2,0,2,2,3,0⟩] else []
    else
      if k < 43212 then
        if k = 43210 then [⟨2,3,2,2,0,3,0,2⟩,⟨3,2,2,1,0,3,3,0⟩,⟨3,3,0,1,2,2,3,0⟩] else []
      else
        if k = 43212 then [⟨2,2,3,3,1,0,0,3⟩,⟨2,3,3,0,1,3,0,2⟩,⟨2,3,3,0,2,0,3,1⟩,⟨3,1,3,2,0,3,0,2⟩] else []

def index1476Part34 (k : ℕ) : List Row :=
  if k < 43222 then
    if k < 43218 then
      if k < 43216 then
        if k = 43214 then [⟨3,2,1,3,0,3,0,2⟩,⟨3,2,2,0,3,2,0,2⟩,⟨3,3,1,0,1,3,3,0⟩] else []
      else
        if k = 43216 then [⟨2,3,2,2,2,0,0,3⟩,⟨2,3,2,3,0,0,2,2⟩,⟨3,3,0,1,3,2,0,2⟩] else []
    else
      if k < 43220 then
        if k = 43218 then [⟨2,3,2,3,0,1,0,3⟩,⟨3,1,3,2,2,0,0,3⟩,⟨3,1,3,3,0,0,2,2⟩,⟨3,2,3,0,0,3,2,1⟩,⟨3,3,0,2,1,3,0,2⟩,⟨3,3,0,2,2,0,3,1⟩] else []
      else
        if k = 43220 then [⟨3,1,3,3,0,1,0,3⟩,⟨3,2,1,3,2,0,0,3⟩,⟨3,3,0,3,0,1,3,1⟩,⟨3,3,1,0,2,3,0,2⟩,⟨3,3,1,0,3,0,3,1⟩] else []
  else
    if k < 43226 then
      if k < 43224 then
        if k = 43222 then [⟨3,2,2,1,3,0,0,3⟩,⟨3,3,0,3,0,2,1,2⟩] else []
      else
        if k = 43224 then [⟨2,3,3,2,0,0,1,3⟩,⟨3,2,3,0,2,0,2,2⟩,⟨3,3,0,3,1,0,2,2⟩] else []
    else
      if k < 43228 then
        if k = 43226 then [⟨3,2,3,0,2,1,0,3⟩,⟨3,3,0,3,1,1,0,3⟩,⟨3,3,2,0,0,2,3,1⟩] else []
      else
        if k = 43228 then [⟨3,2,2,3,0,0,1,3⟩,⟨3,2,3,1,0,2,0,3⟩,⟨3,3,2,0,0,3,1,2⟩] else []

def index1476Part35 (k : ℕ) : List Row :=
  if k < 44199 then
    if k < 43234 then
      if k < 43232 then
        if k = 43230 then [⟨3,3,1,2,0,2,0,3⟩] else []
      else
        if k = 43232 then [⟨3,3,2,0,1,2,0,3⟩] else []
    else
      if k < 44195 then
        if k = 43234 then [⟨3,3,2,0,2,0,1,3⟩,⟨3,3,2,1,0,0,3,2⟩] else []
      else
        if k = 44195 then [⟨1,1,3,3,3,3,0,0⟩] else []
  else
    if k < 44203 then
      if k < 44201 then
        if k = 44199 then [⟨0,3,3,2,3,2,1,0⟩] else []
      else
        if k = 44201 then [⟨0,3,3,3,1,3,1,0⟩] else []
    else
      if k < 44205 then
        if k = 44203 then [⟨0,3,3,3,2,1,2,0⟩] else []
      else
        if k = 44205 then [⟨0,3,3,3,2,2,0,1⟩,⟨2,0,3,3,3,2,1,0⟩] else []

def index1476Part36 (k : ℕ) : List Row :=
  if k < 44221 then
    if k < 44217 then
      if k < 44213 then
        if k = 44207 then [⟨0,3,3,3,3,0,1,1⟩] else []
      else
        if k = 44213 then [⟨1,2,3,3,2,0,3,0⟩] else []
    else
      if k < 44219 then
        if k = 44217 then [⟨1,3,2,2,3,0,3,0⟩,⟨1,3,2,3,0,3,2,0⟩,⟨1,3,3,0,3,2,2,0⟩,⟨3,0,2,2,3,3,1,0⟩] else []
      else
        if k = 44219 then [⟨1,2,3,3,3,0,0,2⟩,⟨1,3,3,0,3,3,0,1⟩,⟨2,1,3,2,3,0,3,0⟩,⟨2,1,3,3,0,3,2,0⟩,⟨3,1,0,3,3,3,1,0⟩] else []
  else
    if k < 44225 then
      if k < 44223 then
        if k = 44221 then [⟨2,2,1,3,3,0,3,0⟩,⟨3,0,2,3,2,2,2,0⟩] else []
      else
        if k = 44223 then [⟨1,3,3,2,0,2,3,0⟩,⟨2,3,0,2,3,2,2,0⟩,⟨3,0,2,3,2,3,0,1⟩,⟨3,0,3,1,3,2,2,0⟩] else []
    else
      if k < 44227 then
        if k = 44225 then [⟨2,2,3,0,2,3,2,0⟩,⟨2,3,0,2,3,3,0,1⟩,⟨2,3,0,3,1,3,2,0⟩,⟨3,0,3,1,3,3,0,1⟩,⟨3,0,3,2,1,3,2,0⟩] else []
      else
        if k = 44227 then [⟨2,2,2,3,0,2,3,0⟩,⟨2,2,3,0,3,1,3,0⟩,⟨2,3,0,3,2,1,3,0⟩,⟨3,0,3,2,2,1,3,0⟩] else []

def index1476Part37 (k : ℕ) : List Row :=
  if k < 44239 then
    if k < 44235 then
      if k < 44233 then
        if k = 44231 then [⟨1,3,3,3,0,0,3,1⟩,⟨2,3,0,3,3,0,2,1⟩,⟨3,0,3,2,3,0,2,1⟩,⟨3,0,3,3,0,3,1,1⟩,⟨3,2,0,2,2,3,2,0⟩] else []
      else
        if k = 44233 then [⟨2,3,0,3,3,1,0,2⟩,⟨2,3,2,0,2,2,3,0⟩,⟨3,0,3,2,3,1,0,2⟩,⟨3,2,0,2,3,1,3,0⟩,⟨3,2,1,0,3,3,2,0⟩] else []
    else
      if k < 44237 then
        if k = 44235 then [⟨2,3,2,1,0,3,3,0⟩,⟨3,0,3,3,1,2,0,2⟩,⟨3,1,3,0,2,2,3,0⟩,⟨3,2,0,3,1,2,3,0⟩] else []
      else
        if k = 44237 then [⟨1,3,3,3,1,0,0,3⟩,⟨2,2,3,2,0,3,0,2⟩,⟨3,0,3,3,2,0,1,2⟩,⟨3,1,3,1,0,3,3,0⟩] else []
  else
    if k < 44243 then
      if k < 44241 then
        if k = 44239 then [⟨2,3,1,3,0,3,0,2⟩,⟨2,3,2,0,3,2,0,2⟩,⟨3,2,1,2,0,3,3,0⟩] else []
      else
        if k = 44241 then [⟨3,1,2,3,0,3,0,2⟩,⟨3,1,3,0,3,2,0,2⟩,⟨3,2,0,3,2,2,0,2⟩,⟨3,2,2,0,1,3,3,0⟩] else []
    else
      if k < 44245 then
        if k = 44243 then [⟨2,2,3,2,2,0,0,3⟩,⟨2,2,3,3,0,0,2,2⟩,⟨2,3,3,0,0,3,2,1⟩,⟨3,2,0,3,3,0,1,2⟩,⟨3,3,0,0,3,3,1,1⟩,⟨3,3,0,1,1,3,3,0⟩] else []
      else
        if k = 44245 then [⟨2,2,3,3,0,1,0,3⟩,⟨2,3,1,3,2,0,0,3⟩] else []

def index1476Part38 (k : ℕ) : List Row :=
  if k < 44255 then
    if k < 44251 then
      if k < 44249 then
        if k = 44247 then [⟨2,3,2,1,3,0,0,3⟩,⟨3,1,2,3,2,0,0,3⟩,⟨3,2,2,0,2,3,0,2⟩,⟨3,2,2,0,3,0,3,1⟩] else []
      else
        if k = 44249 then [⟨2,3,3,0,2,0,2,2⟩,⟨3,1,3,1,3,0,0,3⟩,⟨3,3,0,1,2,3,0,2⟩,⟨3,3,0,1,3,0,3,1⟩,⟨3,3,0,2,0,3,2,1⟩] else []
    else
      if k < 44253 then
        if k = 44251 then [⟨2,3,3,0,2,1,0,3⟩,⟨3,2,1,2,3,0,0,3⟩] else []
      else
        if k = 44253 then [⟨2,3,2,3,0,0,1,3⟩,⟨2,3,3,1,0,2,0,3⟩,⟨3,2,3,0,0,2,3,1⟩] else []
  else
    if k < 44259 then
      if k < 44257 then
        if k = 44255 then [⟨3,1,3,3,0,0,1,3⟩,⟨3,2,3,0,0,3,1,2⟩,⟨3,3,0,2,2,0,2,2⟩] else []
      else
        if k = 44257 then [⟨3,2,2,2,0,2,0,3⟩,⟨3,3,0,2,2,1,0,3⟩,⟨3,3,0,3,0,1,2,2⟩,⟨3,3,1,0,3,0,2,2⟩] else []
    else
      if k < 44261 then
        if k = 44259 then [⟨3,2,3,0,1,2,0,3⟩,⟨3,3,1,0,3,1,0,3⟩] else []
      else
        if k = 44261 then [⟨3,2,3,0,2,0,1,3⟩,⟨3,2,3,1,0,0,3,2⟩,⟨3,3,0,3,1,0,1,3⟩] else []

def index1476Part39 (k : ℕ) : List Row :=
  if k < 45232 then
    if k < 44271 then
      if k < 44265 then
        if k = 44263 then [⟨3,3,1,2,0,0,3,2⟩,⟨3,3,2,0,0,2,2,2⟩] else []
      else
        if k = 44265 then [⟨3,3,2,0,1,0,3,2⟩] else []
    else
      if k < 45228 then
        if k = 44271 then [⟨3,3,2,1,0,0,2,3⟩] else []
      else
        if k = 45228 then [⟨0,3,2,3,3,2,1,0⟩] else []
  else
    if k < 45236 then
      if k < 45234 then
        if k = 45232 then [⟨0,3,3,2,2,3,1,0⟩] else []
      else
        if k = 45234 then [⟨0,3,3,2,3,1,2,0⟩] else []
    else
      if k < 45238 then
        if k = 45236 then [⟨0,3,3,2,3,2,0,1⟩,⟨0,3,3,3,1,2,2,0⟩] else []
      else
        if k = 45238 then [⟨0,3,3,3,1,3,0,1⟩,⟨2,0,3,3,2,3,1,0⟩] else []

def index1476Part40 (k : ℕ) : List Row :=
  if k < 45248 then
    if k < 45244 then
      if k < 45242 then
        if k = 45240 then [⟨2,0,3,3,3,1,2,0⟩] else []
      else
        if k = 45242 then [⟨2,0,3,3,3,2,0,1⟩] else []
    else
      if k < 45246 then
        if k = 45244 then [⟨1,2,3,2,3,0,3,0⟩,⟨1,2,3,3,0,3,2,0⟩,⟨2,2,0,3,3,3,1,0⟩] else []
      else
        if k = 45246 then [⟨1,3,1,3,3,0,3,0⟩,⟨3,0,1,3,3,3,1,0⟩] else []
  else
    if k < 45252 then
      if k < 45250 then
        if k = 45248 then [⟨2,1,2,3,3,0,3,0⟩] else []
      else
        if k = 45250 then [⟨1,3,3,0,2,3,2,0⟩] else []
    else
      if k < 45254 then
        if k = 45252 then [⟨1,3,2,3,0,2,3,0⟩,⟨1,3,3,0,3,1,3,0⟩,⟨3,0,2,2,3,2,2,0⟩] else []
      else
        if k = 45254 then [⟨2,1,3,3,0,2,3,0⟩,⟨3,0,2,2,3,3,0,1⟩,⟨3,0,2,3,1,3,2,0⟩,⟨3,1,0,3,3,2,2,0⟩] else []

def index1476Part41 (k : ℕ) : List Row :=
  if k < 45264 then
    if k < 45260 then
      if k < 45258 then
        if k = 45256 then [⟨2,3,0,2,2,3,2,0⟩,⟨3,0,2,3,2,1,3,0⟩,⟨3,0,3,1,2,3,2,0⟩,⟨3,1,0,3,3,3,0,1⟩] else []
      else
        if k = 45258 then [⟨2,3,0,2,3,1,3,0⟩,⟨2,3,1,0,3,3,2,0⟩,⟨3,0,3,1,3,1,3,0⟩] else []
    else
      if k < 45262 then
        if k = 45260 then [⟨2,2,3,0,2,2,3,0⟩,⟨2,3,0,3,1,2,3,0⟩,⟨3,0,2,3,3,0,2,1⟩,⟨3,0,3,2,1,2,3,0⟩,⟨3,1,2,0,3,3,2,0⟩] else []
      else
        if k = 45262 then [⟨1,3,3,2,0,3,0,2⟩,⟨2,2,3,1,0,3,3,0⟩,⟨3,0,2,3,3,1,0,2⟩,⟨3,2,0,1,3,3,2,0⟩] else []
  else
    if k < 45268 then
      if k < 45266 then
        if k = 45264 then [⟨2,3,1,2,0,3,3,0⟩] else []
      else
        if k = 45266 then [⟨2,2,2,3,0,3,0,2⟩,⟨2,2,3,0,3,2,0,2⟩,⟨2,3,0,3,2,2,0,2⟩,⟨2,3,2,0,1,3,3,0⟩,⟨3,0,3,2,2,2,0,2⟩,⟨3,0,3,3,0,2,2,1⟩,⟨3,1,2,2,0,3,3,0⟩,⟨3,2,0,2,2,2,3,0⟩] else []
    else
      if k < 45270 then
        if k = 45268 then [⟨1,3,3,2,2,0,0,3⟩,⟨1,3,3,3,0,0,2,2⟩,⟨2,3,0,3,3,0,1,2⟩,⟨3,0,3,2,3,0,1,2⟩,⟨3,0,3,3,1,0,3,1⟩,⟨3,1,3,0,1,3,3,0⟩,⟨3,2,1,0,3,2,3,0⟩] else []
      else
        if k = 45270 then [⟨1,3,3,3,0,1,0,3⟩] else []

def index1476Part42 (k : ℕ) : List Row :=
  if k < 45280 then
    if k < 45276 then
      if k < 45274 then
        if k = 45272 then [⟨2,2,2,3,2,0,0,3⟩,⟨2,3,2,0,2,3,0,2⟩,⟨2,3,2,0,3,0,3,1⟩,⟨3,2,0,2,3,2,0,2⟩] else []
      else
        if k = 45274 then [⟨2,2,3,1,3,0,0,3⟩,⟨3,1,3,0,2,3,0,2⟩,⟨3,1,3,0,3,0,3,1⟩,⟨3,2,0,3,1,3,0,2⟩,⟨3,2,0,3,2,0,3,1⟩] else []
    else
      if k < 45278 then
        if k = 45276 then [⟨2,3,1,2,3,0,0,3⟩] else []
      else
        if k = 45278 then [⟨2,3,3,0,0,2,3,1⟩,⟨3,1,2,2,3,0,0,3⟩,⟨3,3,0,0,3,2,2,1⟩] else []
  else
    if k < 45284 then
      if k < 45282 then
        if k = 45280 then [⟨2,2,3,3,0,0,1,3⟩,⟨2,3,3,0,0,3,1,2⟩] else []
      else
        if k = 45282 then [⟨2,3,2,2,0,2,0,3⟩] else []
    else
      if k < 45286 then
        if k = 45284 then [⟨2,3,3,0,1,2,0,3⟩,⟨3,1,3,2,0,2,0,3⟩,⟨3,2,2,0,3,0,2,2⟩,⟨3,3,0,2,0,2,3,1⟩] else []
      else
        if k = 45286 then [⟨2,3,3,0,2,0,1,3⟩,⟨2,3,3,1,0,0,3,2⟩,⟨3,2,1,3,0,2,0,3⟩,⟨3,2,2,0,3,1,0,3⟩,⟨3,3,0,1,3,0,2,2⟩,⟨3,3,0,2,0,3,1,2⟩] else []

def index1476Part43 (k : ℕ) : List Row :=
  if k < 45298 then
    if k < 45292 then
      if k < 45290 then
        if k = 45288 then [⟨3,3,0,1,3,1,0,3⟩] else []
      else
        if k = 45290 then [⟨3,2,2,2,0,0,3,2⟩,⟨3,2,3,0,0,2,2,2⟩,⟨3,3,0,2,1,2,0,3⟩] else []
    else
      if k < 45294 then
        if k = 45292 then [⟨3,2,3,0,1,0,3,2⟩,⟨3,3,0,2,2,0,1,3⟩,⟨3,3,1,0,2,2,0,3⟩] else []
      else
        if k = 45294 then [⟨3,3,0,3,0,1,1,3⟩,⟨3,3,1,0,3,0,1,3⟩,⟨3,3,1,1,0,3,0,3⟩] else []
  else
    if k < 45302 then
      if k < 45300 then
        if k = 45298 then [⟨3,2,3,1,0,0,2,3⟩,⟨3,3,2,0,0,1,3,2⟩] else []
      else
        if k = 45300 then [⟨3,3,1,2,0,0,2,3⟩,⟨3,3,2,0,0,2,1,3⟩] else []
    else
      if k < 46255 then
        if k = 45302 then [⟨3,3,2,0,1,0,2,3⟩] else []
      else
        if k = 46255 then [⟨0,2,3,3,3,2,1,0⟩] else []

def index1476Part44 (k : ℕ) : List Row :=
  if k < 46269 then
    if k < 46265 then
      if k < 46263 then
        if k = 46261 then [⟨0,3,2,3,2,3,1,0⟩] else []
      else
        if k = 46263 then [⟨0,3,2,3,3,1,2,0⟩,⟨0,3,3,1,3,3,1,0⟩] else []
    else
      if k < 46267 then
        if k = 46265 then [⟨0,3,2,3,3,2,0,1⟩] else []
      else
        if k = 46267 then [⟨0,3,3,2,2,2,2,0⟩] else []
  else
    if k < 46273 then
      if k < 46271 then
        if k = 46269 then [⟨0,3,3,2,2,3,0,1⟩,⟨1,3,0,3,3,3,1,0⟩,⟨2,0,3,2,3,3,1,0⟩] else []
      else
        if k = 46271 then [⟨0,3,3,3,1,1,3,0⟩] else []
    else
      if k < 46275 then
        if k = 46273 then [⟨1,2,2,3,3,0,3,0⟩,⟨2,0,3,3,2,2,2,0⟩] else []
      else
        if k = 46275 then [⟨0,3,3,3,2,0,2,1⟩,⟨2,0,3,3,2,3,0,1⟩] else []

def index1476Part45 (k : ℕ) : List Row :=
  if k < 46285 then
    if k < 46281 then
      if k < 46279 then
        if k = 46277 then [⟨0,3,3,3,2,1,0,2⟩] else []
      else
        if k = 46279 then [⟨1,2,3,3,0,2,3,0⟩,⟨2,2,0,3,3,2,2,0⟩] else []
    else
      if k < 46283 then
        if k = 46281 then [⟨2,2,0,3,3,3,0,1⟩,⟨3,0,1,3,3,2,2,0⟩] else []
      else
        if k = 46283 then [⟨3,0,1,3,3,3,0,1⟩] else []
  else
    if k < 46289 then
      if k < 46287 then
        if k = 46285 then [⟨1,3,3,0,2,2,3,0⟩,⟨2,2,2,0,3,3,2,0⟩,⟨3,0,2,2,2,3,2,0⟩] else []
      else
        if k = 46287 then [⟨1,3,3,1,0,3,3,0⟩,⟨2,3,0,1,3,3,2,0⟩,⟨3,0,2,2,3,1,3,0⟩,⟨3,1,0,3,2,3,2,0⟩] else []
    else
      if k < 46291 then
        if k = 46289 then [⟨3,0,2,3,1,2,3,0⟩,⟨3,1,0,3,3,1,3,0⟩] else []
      else
        if k = 46291 then [⟨1,3,2,3,0,3,0,2⟩,⟨1,3,3,0,3,2,0,2⟩,⟨2,2,2,2,0,3,3,0⟩,⟨2,3,0,2,2,2,3,0⟩,⟨3,0,3,1,2,2,3,0⟩] else []

def index1476Part46 (k : ℕ) : List Row :=
  if k < 46301 then
    if k < 46297 then
      if k < 46295 then
        if k = 46293 then [⟨2,1,3,3,0,3,0,2⟩,⟨2,2,3,0,1,3,3,0⟩,⟨2,3,1,0,3,2,3,0⟩] else []
      else
        if k = 46295 then [⟨3,0,2,3,2,2,0,2⟩,⟨3,1,1,3,0,3,3,0⟩,⟨3,1,2,0,3,2,3,0⟩] else []
    else
      if k < 46299 then
        if k = 46297 then [⟨1,3,2,3,2,0,0,3⟩,⟨2,3,0,2,3,2,0,2⟩,⟨3,0,2,3,3,0,1,2⟩,⟨3,0,3,1,3,2,0,2⟩,⟨3,2,0,1,3,2,3,0⟩] else []
      else
        if k = 46299 then [⟨1,3,3,1,3,0,0,3⟩,⟨2,1,3,3,2,0,0,3⟩,⟨2,2,3,0,2,3,0,2⟩,⟨2,2,3,0,3,0,3,1⟩,⟨2,3,0,3,1,3,0,2⟩,⟨2,3,0,3,2,0,3,1⟩,⟨3,0,3,2,1,3,0,2⟩,⟨3,0,3,2,2,0,3,1⟩,⟨3,2,0,2,1,3,3,0⟩] else []
  else
    if k < 46305 then
      if k < 46303 then
        if k = 46301 then [⟨3,0,3,3,0,1,3,1⟩,⟨3,2,1,0,2,3,3,0⟩] else []
      else
        if k = 46303 then [⟨2,2,2,2,3,0,0,3⟩,⟨3,0,3,3,0,2,1,2⟩] else []
    else
      if k < 46307 then
        if k = 46305 then [⟨1,3,3,3,0,0,1,3⟩,⟨3,0,3,3,1,0,2,2⟩,⟨3,2,0,2,2,3,0,2⟩,⟨3,2,0,2,3,0,3,1⟩,⟨3,2,0,3,0,3,2,1⟩] else []
      else
        if k = 46307 then [⟨3,0,3,3,1,1,0,3⟩,⟨3,1,1,3,3,0,0,3⟩,⟨3,2,1,0,3,3,0,2⟩] else []

def index1476Part47 (k : ℕ) : List Row :=
  if k < 46317 then
    if k < 46313 then
      if k < 46311 then
        if k = 46309 then [⟨2,2,3,2,0,2,0,3⟩,⟨2,3,2,0,3,0,2,2⟩] else []
      else
        if k = 46311 then [⟨2,3,1,3,0,2,0,3⟩,⟨2,3,2,0,3,1,0,3⟩,⟨3,1,3,0,3,0,2,2⟩,⟨3,2,0,3,2,0,2,2⟩,⟨3,3,0,0,2,3,2,1⟩] else []
    else
      if k < 46315 then
        if k = 46313 then [⟨3,1,2,3,0,2,0,3⟩,⟨3,1,3,0,3,1,0,3⟩,⟨3,2,0,3,2,1,0,3⟩,⟨3,3,0,0,3,1,3,1⟩] else []
      else
        if k = 46315 then [⟨2,3,2,2,0,0,3,2⟩,⟨2,3,3,0,0,2,2,2⟩,⟨3,3,0,0,3,2,1,2⟩] else []
  else
    if k < 46321 then
      if k < 46319 then
        if k = 46317 then [⟨2,3,3,0,1,0,3,2⟩,⟨3,1,3,2,0,0,3,2⟩] else []
      else
        if k = 46319 then [⟨3,2,1,3,0,0,3,2⟩,⟨3,2,2,0,2,2,0,3⟩,⟨3,3,1,0,0,3,3,1⟩] else []
    else
      if k < 46323 then
        if k = 46321 then [⟨3,2,2,0,3,0,1,3⟩,⟨3,2,2,1,0,3,0,3⟩,⟨3,3,0,1,2,2,0,3⟩,⟨3,3,0,2,0,2,2,2⟩] else []
      else
        if k = 46323 then [⟨2,3,3,1,0,0,2,3⟩,⟨3,3,0,1,3,0,1,3⟩,⟨3,3,0,2,1,0,3,2⟩] else []

def index1476Part48 (k : ℕ) : List Row :=
  if k < 47288 then
    if k < 46329 then
      if k < 46327 then
        if k = 46325 then [⟨3,2,3,0,0,1,3,2⟩,⟨3,3,1,0,1,3,0,3⟩,⟨3,3,1,0,2,0,3,2⟩] else []
      else
        if k = 46327 then [⟨3,2,2,2,0,0,2,3⟩,⟨3,2,3,0,0,2,1,3⟩] else []
    else
      if k < 46335 then
        if k = 46329 then [⟨3,2,3,0,1,0,2,3⟩] else []
      else
        if k = 46335 then [⟨3,3,2,0,0,1,2,3⟩] else []
  else
    if k < 47292 then
      if k < 47290 then
        if k = 47288 then [⟨0,2,3,3,2,3,1,0⟩] else []
      else
        if k = 47290 then [⟨0,2,3,3,3,1,2,0⟩] else []
    else
      if k < 47296 then
        if k = 47292 then [⟨0,2,3,3,3,2,0,1⟩,⟨0,3,2,2,3,3,1,0⟩] else []
      else
        if k = 47296 then [⟨0,3,2,3,2,2,2,0⟩] else []

def index1476Part49 (k : ℕ) : List Row :=
  if k < 47306 then
    if k < 47302 then
      if k < 47300 then
        if k = 47298 then [⟨0,3,2,3,2,3,0,1⟩,⟨0,3,3,1,3,2,2,0⟩,⟨2,0,2,3,3,3,1,0⟩] else []
      else
        if k = 47300 then [⟨0,3,3,1,3,3,0,1⟩,⟨0,3,3,2,1,3,2,0⟩,⟨1,1,3,3,3,0,3,0⟩] else []
    else
      if k < 47304 then
        if k = 47302 then [⟨0,3,3,2,2,1,3,0⟩] else []
      else
        if k = 47304 then [⟨1,3,0,3,3,2,2,0⟩,⟨2,0,3,2,3,2,2,0⟩] else []
  else
    if k < 47310 then
      if k < 47308 then
        if k = 47306 then [⟨0,3,3,2,3,0,2,1⟩,⟨0,3,3,3,0,3,1,1⟩,⟨1,3,0,3,3,3,0,1⟩,⟨2,0,3,2,3,3,0,1⟩,⟨2,0,3,3,1,3,2,0⟩] else []
      else
        if k = 47308 then [⟨0,3,3,2,3,1,0,2⟩,⟨2,0,3,3,2,1,3,0⟩] else []
    else
      if k < 47312 then
        if k = 47310 then [⟨0,3,3,3,1,2,0,2⟩,⟨1,3,2,0,3,3,2,0⟩] else []
      else
        if k = 47312 then [⟨0,3,3,3,2,0,1,2⟩,⟨2,0,3,3,3,0,2,1⟩,⟨2,1,3,0,3,3,2,0⟩,⟨2,2,0,3,2,3,2,0⟩] else []

def index1476Part50 (k : ℕ) : List Row :=
  if k < 47322 then
    if k < 47318 then
      if k < 47316 then
        if k = 47314 then [⟨2,0,3,3,3,1,0,2⟩,⟨2,2,0,3,3,1,3,0⟩,⟨3,0,1,3,2,3,2,0⟩] else []
      else
        if k = 47316 then [⟨1,3,2,2,0,3,3,0⟩,⟨3,0,1,3,3,1,3,0⟩,⟨3,0,2,1,3,3,2,0⟩] else []
    else
      if k < 47320 then
        if k = 47318 then [⟨1,2,3,3,0,3,0,2⟩,⟨1,3,3,0,1,3,3,0⟩,⟨2,1,3,2,0,3,3,0⟩,⟨3,1,0,2,3,3,2,0⟩] else []
      else
        if k = 47320 then [⟨2,2,1,3,0,3,3,0⟩,⟨2,2,2,0,3,2,3,0⟩,⟨3,0,2,2,2,2,3,0⟩] else []
  else
    if k < 47326 then
      if k < 47324 then
        if k = 47322 then [⟨2,3,0,1,3,2,3,0⟩,⟨3,1,0,3,2,2,3,0⟩] else []
      else
        if k = 47324 then [⟨1,2,3,3,2,0,0,3⟩,⟨1,3,3,0,2,3,0,2⟩,⟨1,3,3,0,3,0,3,1⟩,⟨2,3,0,2,1,3,3,0⟩,⟨3,0,3,0,3,3,1,1⟩,⟨3,0,3,1,1,3,3,0⟩] else []
    else
      if k < 47328 then
        if k = 47326 then [⟨2,3,1,0,2,3,3,0⟩,⟨3,0,2,2,3,2,0,2⟩] else []
      else
        if k = 47328 then [⟨1,3,2,2,3,0,0,3⟩,⟨3,0,2,3,1,3,0,2⟩,⟨3,0,2,3,2,0,3,1⟩,⟨3,1,0,3,3,2,0,2⟩,⟨3,1,2,0,2,3,3,0⟩] else []

def index1476Part51 (k : ℕ) : List Row :=
  if k < 47338 then
    if k < 47334 then
      if k < 47332 then
        if k = 47330 then [⟨2,1,3,2,3,0,0,3⟩,⟨2,3,0,2,2,3,0,2⟩,⟨2,3,0,2,3,0,3,1⟩,⟨2,3,0,3,0,3,2,1⟩,⟨3,0,3,1,2,3,0,2⟩,⟨3,0,3,1,3,0,3,1⟩,⟨3,0,3,2,0,3,2,1⟩,⟨3,2,0,1,2,3,3,0⟩] else []
      else
        if k = 47332 then [⟨2,2,1,3,3,0,0,3⟩,⟨2,3,1,0,3,3,0,2⟩] else []
    else
      if k < 47336 then
        if k = 47334 then [⟨1,3,3,2,0,2,0,3⟩,⟨3,1,2,0,3,3,0,2⟩] else []
      else
        if k = 47336 then [⟨2,2,3,0,3,0,2,2⟩,⟨2,3,0,3,2,0,2,2⟩,⟨3,0,3,2,2,0,2,2⟩,⟨3,2,0,1,3,3,0,2⟩] else []
  else
    if k < 47342 then
      if k < 47340 then
        if k = 47338 then [⟨2,2,2,3,0,2,0,3⟩,⟨2,2,3,0,3,1,0,3⟩,⟨2,3,0,3,2,1,0,3⟩,⟨3,0,3,2,2,1,0,3⟩,⟨3,0,3,3,0,1,2,2⟩] else []
      else
        if k = 47340 then [⟨3,2,0,3,0,2,3,1⟩] else []
    else
      if k < 47344 then
        if k = 47342 then [⟨2,2,3,2,0,0,3,2⟩,⟨3,0,3,3,1,0,1,3⟩,⟨3,2,0,2,3,0,2,2⟩,⟨3,2,0,3,0,3,1,2⟩] else []
      else
        if k = 47344 then [⟨2,3,1,3,0,0,3,2⟩,⟨2,3,2,0,2,2,0,3⟩,⟨3,2,0,2,3,1,0,3⟩] else []

def index1476Part52 (k : ℕ) : List Row :=
  if k < 47354 then
    if k < 47350 then
      if k < 47348 then
        if k = 47346 then [⟨2,3,2,0,3,0,1,3⟩,⟨2,3,2,1,0,3,0,3⟩,⟨3,1,2,3,0,0,3,2⟩,⟨3,1,3,0,2,2,0,3⟩,⟨3,2,0,3,1,2,0,3⟩,⟨3,2,2,0,0,3,3,1⟩,⟨3,3,0,0,2,2,3,1⟩] else []
      else
        if k = 47348 then [⟨3,1,3,0,3,0,1,3⟩,⟨3,1,3,1,0,3,0,3⟩,⟨3,2,0,3,2,0,1,3⟩,⟨3,3,0,0,2,3,1,2⟩,⟨3,3,0,1,0,3,3,1⟩] else []
    else
      if k < 47352 then
        if k = 47350 then [⟨2,3,3,0,0,1,3,2⟩,⟨3,2,1,2,0,3,0,3⟩,⟨3,3,0,0,3,1,2,2⟩] else []
      else
        if k = 47352 then [⟨2,3,2,2,0,0,2,3⟩,⟨2,3,3,0,0,2,1,3⟩,⟨3,2,2,0,1,3,0,3⟩,⟨3,2,2,0,2,0,3,2⟩] else []
  else
    if k < 47358 then
      if k < 47356 then
        if k = 47354 then [⟨2,3,3,0,1,0,2,3⟩,⟨3,1,3,2,0,0,2,3⟩,⟨3,3,0,1,1,3,0,3⟩,⟨3,3,0,1,2,0,3,2⟩] else []
      else
        if k = 47356 then [⟨3,2,1,3,0,0,2,3⟩,⟨3,3,0,2,0,1,3,2⟩,⟨3,3,1,0,0,3,2,2⟩] else []
    else
      if k < 47360 then
        if k = 47358 then [⟨3,3,0,2,0,2,1,3⟩] else []
      else
        if k = 47360 then [⟨3,3,0,2,1,0,2,3⟩] else []

def index1476Part53 (k : ℕ) : List Row :=
  if k < 48325 then
    if k < 48321 then
      if k < 48319 then
        if k = 47362 then [⟨3,2,3,0,0,1,2,3⟩,⟨3,3,1,0,2,0,2,3⟩] else []
      else
        if k = 48319 then [⟨0,2,3,2,3,3,1,0⟩] else []
    else
      if k < 48323 then
        if k = 48321 then [⟨0,3,1,3,3,3,1,0⟩] else []
      else
        if k = 48323 then [⟨0,2,3,3,2,2,2,0⟩] else []
  else
    if k < 48329 then
      if k < 48327 then
        if k = 48325 then [⟨0,2,3,3,2,3,0,1⟩] else []
      else
        if k = 48327 then [⟨0,3,2,2,3,2,2,0⟩] else []
    else
      if k < 48331 then
        if k = 48329 then [⟨0,3,2,2,3,3,0,1⟩,⟨0,3,2,3,1,3,2,0⟩] else []
      else
        if k = 48331 then [⟨0,3,2,3,2,1,3,0⟩,⟨0,3,3,1,2,3,2,0⟩] else []

def index1476Part54 (k : ℕ) : List Row :=
  if k < 48341 then
    if k < 48337 then
      if k < 48335 then
        if k = 48333 then [⟨0,3,3,1,3,1,3,0⟩,⟨2,0,2,3,3,2,2,0⟩] else []
      else
        if k = 48335 then [⟨0,3,2,3,3,0,2,1⟩,⟨0,3,3,2,1,2,3,0⟩,⟨2,0,2,3,3,3,0,1⟩] else []
    else
      if k < 48339 then
        if k = 48337 then [⟨0,3,2,3,3,1,0,2⟩,⟨1,2,3,0,3,3,2,0⟩,⟨1,3,0,3,2,3,2,0⟩,⟨2,0,3,2,2,3,2,0⟩] else []
      else
        if k = 48339 then [⟨1,3,0,3,3,1,3,0⟩,⟨2,0,3,2,3,1,3,0⟩] else []
  else
    if k < 48345 then
      if k < 48343 then
        if k = 48341 then [⟨0,3,3,2,2,2,0,2⟩,⟨0,3,3,3,0,2,2,1⟩,⟨2,0,3,3,1,2,3,0⟩] else []
      else
        if k = 48343 then [⟨0,3,3,2,3,0,1,2⟩,⟨0,3,3,3,1,0,3,1⟩,⟨1,2,3,2,0,3,3,0⟩,⟨2,2,0,2,3,3,2,0⟩] else []
    else
      if k < 48347 then
        if k = 48345 then [⟨1,3,1,3,0,3,3,0⟩,⟨1,3,2,0,3,2,3,0⟩,⟨3,0,1,2,3,3,2,0⟩] else []
      else
        if k = 48347 then [⟨2,0,3,3,2,2,0,2⟩,⟨2,1,2,3,0,3,3,0⟩,⟨2,1,3,0,3,2,3,0⟩,⟨2,2,0,3,2,2,3,0⟩] else []

def index1476Part55 (k : ℕ) : List Row :=
  if k < 48357 then
    if k < 48353 then
      if k < 48351 then
        if k = 48349 then [⟨2,0,3,3,3,0,1,2⟩,⟨3,0,1,3,2,2,3,0⟩] else []
      else
        if k = 48351 then [⟨3,0,2,1,3,2,3,0⟩] else []
    else
      if k < 48355 then
        if k = 48353 then [⟨2,2,0,3,3,2,0,2⟩,⟨2,2,2,0,2,3,3,0⟩,⟨3,0,2,2,1,3,3,0⟩,⟨3,1,0,2,3,2,3,0⟩] else []
      else
        if k = 48355 then [⟨1,2,3,2,3,0,0,3⟩,⟨2,3,0,1,2,3,3,0⟩,⟨3,0,1,3,3,2,0,2⟩,⟨3,1,0,3,1,3,3,0⟩] else []
  else
    if k < 48361 then
      if k < 48359 then
        if k = 48357 then [⟨1,3,1,3,3,0,0,3⟩] else []
      else
        if k = 48359 then [⟨2,1,2,3,3,0,0,3⟩,⟨2,2,2,0,3,3,0,2⟩,⟨3,0,2,2,2,3,0,2⟩,⟨3,0,2,2,3,0,3,1⟩,⟨3,0,2,3,0,3,2,1⟩,⟨3,0,3,0,3,2,2,1⟩] else []
    else
      if k < 48363 then
        if k = 48361 then [⟨1,3,3,0,3,0,2,2⟩,⟨2,3,0,1,3,3,0,2⟩,⟨3,1,0,3,2,3,0,2⟩,⟨3,1,0,3,3,0,3,1⟩] else []
      else
        if k = 48363 then [⟨1,3,2,3,0,2,0,3⟩,⟨1,3,3,0,3,1,0,3⟩] else []

def index1476Part56 (k : ℕ) : List Row :=
  if k < 48373 then
    if k < 48369 then
      if k < 48367 then
        if k = 48365 then [⟨2,1,3,3,0,2,0,3⟩,⟨2,3,0,3,0,2,3,1⟩,⟨3,0,2,3,2,0,2,2⟩,⟨3,0,3,2,0,2,3,1⟩] else []
      else
        if k = 48367 then [⟨1,3,3,2,0,0,3,2⟩,⟨2,3,0,2,3,0,2,2⟩,⟨2,3,0,3,0,3,1,2⟩,⟨3,0,2,3,2,1,0,3⟩,⟨3,0,3,1,3,0,2,2⟩,⟨3,0,3,2,0,3,1,2⟩] else []
    else
      if k < 48371 then
        if k = 48369 then [⟨2,3,0,2,3,1,0,3⟩,⟨3,0,3,1,3,1,0,3⟩] else []
      else
        if k = 48371 then [⟨2,2,2,3,0,0,3,2⟩,⟨2,2,3,0,2,2,0,3⟩,⟨2,3,0,3,1,2,0,3⟩,⟨2,3,2,0,0,3,3,1⟩,⟨3,0,3,2,1,2,0,3⟩] else []
  else
    if k < 48377 then
      if k < 48375 then
        if k = 48373 then [⟨2,2,3,0,3,0,1,3⟩,⟨2,2,3,1,0,3,0,3⟩,⟨2,3,0,3,2,0,1,3⟩,⟨3,0,3,2,2,0,1,3⟩,⟨3,1,3,0,0,3,3,1⟩] else []
      else
        if k = 48375 then [⟨2,3,1,2,0,3,0,3⟩,⟨3,0,3,3,0,1,1,3⟩] else []
    else
      if k < 48379 then
        if k = 48377 then [⟨2,3,2,0,1,3,0,3⟩,⟨2,3,2,0,2,0,3,2⟩,⟨3,1,2,2,0,3,0,3⟩,⟨3,2,0,2,2,2,0,3⟩,⟨3,2,0,3,0,2,2,2⟩] else []
      else
        if k = 48379 then [⟨2,2,3,2,0,0,2,3⟩,⟨3,1,3,0,1,3,0,3⟩,⟨3,1,3,0,2,0,3,2⟩,⟨3,2,0,2,3,0,1,3⟩,⟨3,2,0,3,1,0,3,2⟩,⟨3,2,1,0,3,2,0,3⟩,⟨3,3,0,0,1,3,3,1⟩] else []

def index1476Part57 (k : ℕ) : List Row :=
  if k < 48389 then
    if k < 48385 then
      if k < 48383 then
        if k = 48381 then [⟨2,3,1,3,0,0,2,3⟩] else []
      else
        if k = 48383 then [⟨3,1,2,3,0,0,2,3⟩,⟨3,2,2,0,0,3,2,2⟩,⟨3,3,0,0,2,2,2,2⟩] else []
    else
      if k < 48387 then
        if k = 48385 then [⟨3,3,0,1,0,3,2,2⟩] else []
      else
        if k = 48387 then [⟨2,3,3,0,0,1,2,3⟩,⟨3,3,0,0,3,1,1,3⟩] else []
  else
    if k < 48393 then
      if k < 48391 then
        if k = 48389 then [⟨3,2,2,0,2,0,2,3⟩] else []
      else
        if k = 48391 then [⟨3,3,0,1,2,0,2,3⟩,⟨3,3,1,0,0,2,3,2⟩] else []
    else
      if k < 48399 then
        if k = 48393 then [⟨3,3,0,2,0,1,2,3⟩,⟨3,3,1,0,0,3,1,3⟩] else []
      else
        if k = 48399 then [⟨3,3,1,1,0,0,3,3⟩] else []

def index1476Part58 (k : ℕ) : List Row :=
  if k < 49358 then
    if k < 49354 then
      if k < 49350 then
        if k = 49348 then [⟨0,2,2,3,3,3,1,0⟩] else []
      else
        if k = 49350 then [⟨1,0,3,3,3,3,1,0⟩] else []
    else
      if k < 49356 then
        if k = 49354 then [⟨0,2,3,2,3,2,2,0⟩] else []
      else
        if k = 49356 then [⟨0,2,3,2,3,3,0,1⟩,⟨0,2,3,3,1,3,2,0⟩,⟨0,3,1,3,3,2,2,0⟩] else []
  else
    if k < 49362 then
      if k < 49360 then
        if k = 49358 then [⟨0,2,3,3,2,1,3,0⟩,⟨0,3,1,3,3,3,0,1⟩] else []
      else
        if k = 49360 then [⟨0,3,2,2,2,3,2,0⟩] else []
    else
      if k < 49364 then
        if k = 49362 then [⟨0,2,3,3,3,0,2,1⟩,⟨0,3,2,2,3,1,3,0⟩] else []
      else
        if k = 49364 then [⟨0,2,3,3,3,1,0,2⟩,⟨0,3,2,3,1,2,3,0⟩] else []

def index1476Part59 (k : ℕ) : List Row :=
  if k < 49374 then
    if k < 49370 then
      if k < 49368 then
        if k = 49366 then [⟨0,3,3,1,2,2,3,0⟩,⟨2,0,2,3,2,3,2,0⟩] else []
      else
        if k = 49368 then [⟨1,3,0,2,3,3,2,0⟩,⟨2,0,2,3,3,1,3,0⟩,⟨2,0,3,1,3,3,2,0⟩] else []
    else
      if k < 49372 then
        if k = 49370 then [⟨0,3,2,3,2,2,0,2⟩] else []
      else
        if k = 49372 then [⟨0,3,2,3,3,0,1,2⟩,⟨0,3,3,1,3,2,0,2⟩,⟨1,2,2,3,0,3,3,0⟩,⟨1,2,3,0,3,2,3,0⟩,⟨1,3,0,3,2,2,3,0⟩,⟨2,0,3,2,2,2,3,0⟩] else []
  else
    if k < 49378 then
      if k < 49376 then
        if k = 49374 then [⟨0,3,3,2,1,3,0,2⟩,⟨0,3,3,2,2,0,3,1⟩] else []
      else
        if k = 49376 then [⟨0,3,3,3,0,1,3,1⟩] else []
    else
      if k < 49380 then
        if k = 49378 then [⟨0,3,3,3,0,2,1,2⟩,⟨1,3,0,3,3,2,0,2⟩,⟨1,3,2,0,2,3,3,0⟩,⟨2,0,3,2,3,2,0,2⟩,⟨2,2,0,2,3,2,3,0⟩] else []
      else
        if k = 49380 then [⟨0,3,3,3,1,0,2,2⟩,⟨2,0,3,3,1,3,0,2⟩,⟨2,0,3,3,2,0,3,1⟩,⟨2,1,3,0,2,3,3,0⟩,⟨2,2,0,3,1,3,3,0⟩,⟨3,0,1,2,3,2,3,0⟩] else []

def index1476Part60 (k : ℕ) : List Row :=
  if k < 49390 then
    if k < 49386 then
      if k < 49384 then
        if k = 49382 then [⟨0,3,3,3,1,1,0,3⟩,⟨3,0,1,3,1,3,3,0⟩] else []
      else
        if k = 49384 then [⟨1,2,2,3,3,0,0,3⟩,⟨1,3,2,0,3,3,0,2⟩,⟨3,0,2,1,2,3,3,0⟩] else []
    else
      if k < 49388 then
        if k = 49386 then [⟨2,1,3,0,3,3,0,2⟩,⟨2,2,0,3,2,3,0,2⟩,⟨2,2,0,3,3,0,3,1⟩,⟨3,1,0,2,2,3,3,0⟩] else []
      else
        if k = 49388 then [⟨3,0,1,3,2,3,0,2⟩,⟨3,0,1,3,3,0,3,1⟩,⟨3,1,1,0,3,3,3,0⟩] else []
  else
    if k < 49394 then
      if k < 49392 then
        if k = 49390 then [⟨1,2,3,3,0,2,0,3⟩,⟨3,0,2,1,3,3,0,2⟩] else []
      else
        if k = 49392 then [⟨3,0,3,0,2,3,2,1⟩,⟨3,1,0,2,3,3,0,2⟩] else []
    else
      if k < 49396 then
        if k = 49394 then [⟨3,0,2,3,0,2,3,1⟩,⟨3,0,3,0,3,1,3,1⟩] else []
      else
        if k = 49396 then [⟨1,3,2,3,0,0,3,2⟩,⟨1,3,3,0,2,2,0,3⟩,⟨3,0,2,2,3,0,2,2⟩,⟨3,0,2,3,0,3,1,2⟩,⟨3,0,3,0,3,2,1,2⟩] else []

def index1476Part61 (k : ℕ) : List Row :=
  if k < 49406 then
    if k < 49402 then
      if k < 49400 then
        if k = 49398 then [⟨1,3,3,0,3,0,1,3⟩,⟨1,3,3,1,0,3,0,3⟩,⟨2,1,3,3,0,0,3,2⟩,⟨2,2,3,0,0,3,3,1⟩,⟨3,0,2,2,3,1,0,3⟩,⟨3,1,0,3,3,0,2,2⟩,⟨3,2,0,0,3,3,2,1⟩] else []
      else
        if k = 49400 then [⟨3,0,2,3,1,2,0,3⟩,⟨3,1,0,3,3,1,0,3⟩] else []
    else
      if k < 49404 then
        if k = 49402 then [⟨2,2,2,2,0,3,0,3⟩,⟨2,3,0,2,2,2,0,3⟩,⟨2,3,0,3,0,2,2,2⟩,⟨3,0,2,3,2,0,1,3⟩,⟨3,0,3,1,2,2,0,3⟩,⟨3,0,3,2,0,2,2,2⟩] else []
      else
        if k = 49404 then [⟨1,3,3,2,0,0,2,3⟩,⟨2,2,3,0,1,3,0,3⟩,⟨2,2,3,0,2,0,3,2⟩,⟨2,3,0,2,3,0,1,3⟩,⟨2,3,0,3,1,0,3,2⟩,⟨2,3,1,0,3,2,0,3⟩,⟨3,0,3,1,3,0,1,3⟩,⟨3,0,3,2,1,0,3,2⟩,⟨3,2,0,2,0,3,3,1⟩] else []
  else
    if k < 49410 then
      if k < 49408 then
        if k = 49406 then [⟨3,1,1,3,0,3,0,3⟩,⟨3,1,2,0,3,2,0,3⟩] else []
      else
        if k = 49408 then [⟨2,2,2,3,0,0,2,3⟩,⟨2,3,2,0,0,3,2,2⟩,⟨3,2,0,1,3,2,0,3⟩] else []
    else
      if k < 49412 then
        if k = 49410 then [⟨3,1,3,0,0,3,2,2⟩,⟨3,2,0,2,1,3,0,3⟩,⟨3,2,0,2,2,0,3,2⟩] else []
      else
        if k = 49412 then [⟨3,2,0,3,0,1,3,2⟩,⟨3,2,1,0,2,3,0,3⟩,⟨3,2,1,0,3,0,3,2⟩] else []

def index1476Part62 (k : ℕ) : List Row :=
  if k < 49422 then
    if k < 49418 then
      if k < 49416 then
        if k = 49414 then [⟨2,3,2,0,2,0,2,3⟩,⟨3,2,0,3,0,2,1,3⟩] else []
      else
        if k = 49416 then [⟨3,1,3,0,2,0,2,3⟩,⟨3,2,0,3,1,0,2,3⟩,⟨3,3,0,0,1,3,2,2⟩] else []
    else
      if k < 49420 then
        if k = 49418 then [⟨3,2,2,0,0,2,3,2⟩,⟨3,3,0,0,2,1,3,2⟩] else []
      else
        if k = 49420 then [⟨3,2,2,0,0,3,1,3⟩,⟨3,3,0,0,2,2,1,3⟩,⟨3,3,0,1,0,2,3,2⟩] else []
  else
    if k < 49428 then
      if k < 49426 then
        if k = 49422 then [⟨3,3,0,1,0,3,1,3⟩] else []
      else
        if k = 49426 then [⟨3,2,2,1,0,0,3,3⟩] else []
    else
      if k < 49430 then
        if k = 49428 then [⟨3,3,1,0,0,2,2,3⟩] else []
      else
        if k = 49430 then [⟨3,3,1,0,1,0,3,3⟩] else []

def index1476Part63 (k : ℕ) : List Row :=
  if k < 50389 then
    if k < 50385 then
      if k < 50383 then
        if k = 50375 then [⟨0,1,3,3,3,3,1,0⟩] else []
      else
        if k = 50383 then [⟨0,2,2,3,3,2,2,0⟩] else []
    else
      if k < 50387 then
        if k = 50385 then [⟨0,2,2,3,3,3,0,1⟩,⟨1,0,3,3,3,2,2,0⟩] else []
      else
        if k = 50387 then [⟨0,2,3,2,2,3,2,0⟩,⟨1,0,3,3,3,3,0,1⟩] else []
  else
    if k < 50395 then
      if k < 50391 then
        if k = 50389 then [⟨0,2,3,2,3,1,3,0⟩,⟨0,3,1,3,2,3,2,0⟩] else []
      else
        if k = 50391 then [⟨0,2,3,3,1,2,3,0⟩,⟨0,3,1,3,3,1,3,0⟩,⟨0,3,2,1,3,3,2,0⟩] else []
    else
      if k < 50397 then
        if k = 50395 then [⟨0,3,2,2,2,2,3,0⟩] else []
      else
        if k = 50397 then [⟨0,2,3,3,2,2,0,2⟩,⟨2,0,2,2,3,3,2,0⟩] else []

def index1476Part64 (k : ℕ) : List Row :=
  if k < 50407 then
    if k < 50403 then
      if k < 50401 then
        if k = 50399 then [⟨0,2,3,3,3,0,1,2⟩,⟨0,3,3,0,3,3,1,1⟩,⟨0,3,3,1,1,3,3,0⟩,⟨1,1,3,3,0,3,3,0⟩,⟨2,1,0,3,3,3,2,0⟩] else []
      else
        if k = 50401 then [⟨0,3,2,2,3,2,0,2⟩,⟨2,0,2,3,2,2,3,0⟩] else []
    else
      if k < 50405 then
        if k = 50403 then [⟨0,3,2,3,1,3,0,2⟩,⟨0,3,2,3,2,0,3,1⟩,⟨1,3,0,2,3,2,3,0⟩,⟨2,0,3,1,3,2,3,0⟩] else []
      else
        if k = 50405 then [⟨0,3,3,1,2,3,0,2⟩,⟨0,3,3,1,3,0,3,1⟩,⟨0,3,3,2,0,3,2,1⟩,⟨1,2,3,0,2,3,3,0⟩,⟨1,3,0,3,1,3,3,0⟩,⟨2,0,3,2,1,3,3,0⟩] else []
  else
    if k < 50413 then
      if k < 50411 then
        if k = 50407 then [⟨2,0,2,3,3,2,0,2⟩] else []
      else
        if k = 50411 then [⟨0,3,3,2,2,0,2,2⟩,⟨1,1,3,3,3,0,0,3⟩,⟨1,2,3,0,3,3,0,2⟩,⟨1,3,0,3,2,3,0,2⟩,⟨1,3,0,3,3,0,3,1⟩,⟨2,0,3,2,2,3,0,2⟩,⟨2,0,3,2,3,0,3,1⟩,⟨2,0,3,3,0,3,2,1⟩,⟨2,2,0,2,2,3,3,0⟩,⟨3,0,0,3,3,3,1,1⟩] else []
    else
      if k < 50417 then
        if k = 50413 then [⟨0,3,3,2,2,1,0,3⟩,⟨0,3,3,3,0,1,2,2⟩,⟨2,2,1,0,3,3,3,0⟩,⟨3,0,1,2,2,3,3,0⟩] else []
      else
        if k = 50417 then [⟨0,3,3,3,1,0,1,3⟩,⟨2,0,3,3,2,0,2,2⟩,⟨2,2,0,2,3,3,0,2⟩,⟨3,1,0,1,3,3,3,0⟩] else []

def index1476Part65 (k : ℕ) : List Row :=
  if k < 50429 then
    if k < 50425 then
      if k < 50423 then
        if k = 50419 then [⟨2,0,3,3,2,1,0,3⟩,⟨3,0,1,2,3,3,0,2⟩] else []
      else
        if k = 50423 then [⟨1,2,3,3,0,0,3,2⟩,⟨1,3,3,0,0,3,3,1⟩,⟨2,2,0,3,3,0,2,2⟩,⟨2,3,0,0,3,3,2,1⟩] else []
    else
      if k < 50427 then
        if k = 50425 then [⟨2,2,0,3,3,1,0,3⟩,⟨3,0,1,3,3,0,2,2⟩] else []
      else
        if k = 50427 then [⟨1,3,2,2,0,3,0,3⟩,⟨3,0,1,3,3,1,0,3⟩,⟨3,0,3,0,2,2,3,1⟩] else []
  else
    if k < 50433 then
      if k < 50431 then
        if k = 50429 then [⟨1,3,3,0,1,3,0,3⟩,⟨1,3,3,0,2,0,3,2⟩,⟨2,1,3,2,0,3,0,3⟩,⟨2,3,0,2,0,3,3,1⟩,⟨3,0,3,0,2,3,1,2⟩,⟨3,0,3,1,0,3,3,1⟩] else []
      else
        if k = 50431 then [⟨2,2,1,3,0,3,0,3⟩,⟨2,2,2,0,3,2,0,3⟩,⟨3,0,2,2,2,2,0,3⟩,⟨3,0,2,3,0,2,2,2⟩,⟨3,0,3,0,3,1,2,2⟩] else []
    else
      if k < 50435 then
        if k = 50433 then [⟨1,3,2,3,0,0,2,3⟩,⟨2,3,0,1,3,2,0,3⟩,⟨3,0,2,2,3,0,1,3⟩,⟨3,0,2,3,1,0,3,2⟩,⟨3,1,0,3,2,2,0,3⟩,⟨3,2,0,0,3,2,3,1⟩] else []
      else
        if k = 50435 then [⟨2,1,3,3,0,0,2,3⟩,⟨2,2,3,0,0,3,2,2⟩,⟨2,3,0,2,1,3,0,3⟩,⟨2,3,0,2,2,0,3,2⟩,⟨3,0,3,1,1,3,0,3⟩,⟨3,0,3,1,2,0,3,2⟩,⟨3,1,0,3,3,0,1,3⟩,⟨3,2,0,0,3,3,1,2⟩] else []

def index1476Part66 (k : ℕ) : List Row :=
  if k < 50445 then
    if k < 50441 then
      if k < 50439 then
        if k = 50437 then [⟨2,3,0,3,0,1,3,2⟩,⟨2,3,1,0,2,3,0,3⟩,⟨2,3,1,0,3,0,3,2⟩,⟨3,0,3,2,0,1,3,2⟩] else []
      else
        if k = 50439 then [⟨2,3,0,3,0,2,1,3⟩,⟨3,0,3,2,0,2,1,3⟩,⟨3,1,2,0,2,3,0,3⟩,⟨3,1,2,0,3,0,3,2⟩] else []
    else
      if k < 50443 then
        if k = 50441 then [⟨2,2,3,0,2,0,2,3⟩,⟨2,3,0,3,1,0,2,3⟩,⟨3,0,3,2,1,0,2,3⟩,⟨3,2,0,1,2,3,0,3⟩,⟨3,2,0,1,3,0,3,2⟩,⟨3,2,0,2,0,3,2,2⟩] else []
      else
        if k = 50443 then [⟨2,3,2,0,0,2,3,2⟩] else []
  else
    if k < 50449 then
      if k < 50447 then
        if k = 50445 then [⟨2,3,2,0,0,3,1,3⟩,⟨3,1,3,0,0,2,3,2⟩] else []
      else
        if k = 50447 then [⟨3,1,3,0,0,3,1,3⟩,⟨3,2,0,2,2,0,2,3⟩] else []
    else
      if k < 50451 then
        if k = 50449 then [⟨3,2,0,3,0,1,2,3⟩,⟨3,2,1,0,3,0,2,3⟩] else []
      else
        if k = 50451 then [⟨2,3,2,1,0,0,3,3⟩,⟨3,3,0,0,1,2,3,2⟩] else []

def index1476Part67 (k : ℕ) : List Row :=
  if k < 50463 then
    if k < 50457 then
      if k < 50455 then
        if k = 50453 then [⟨3,1,3,1,0,0,3,3⟩,⟨3,3,0,0,1,3,1,3⟩] else []
      else
        if k = 50455 then [⟨3,2,1,2,0,0,3,3⟩,⟨3,2,2,0,0,2,2,3⟩,⟨3,3,0,0,2,1,2,3⟩] else []
    else
      if k < 50459 then
        if k = 50457 then [⟨3,2,2,0,1,0,3,3⟩,⟨3,3,0,1,0,2,2,3⟩] else []
      else
        if k = 50459 then [⟨3,3,0,1,1,0,3,3⟩] else []
  else
    if k < 51412 then
      if k < 51410 then
        if k = 50463 then [⟨3,3,1,0,0,1,3,3⟩] else []
      else
        if k = 51410 then [⟨0,1,3,3,3,2,2,0⟩] else []
    else
      if k < 51416 then
        if k = 51412 then [⟨0,1,3,3,3,3,0,1⟩] else []
      else
        if k = 51416 then [⟨0,2,2,3,2,3,2,0⟩] else []

def index1476Part68 (k : ℕ) : List Row :=
  if k < 51426 then
    if k < 51422 then
      if k < 51420 then
        if k = 51418 then [⟨0,2,2,3,3,1,3,0⟩,⟨0,2,3,1,3,3,2,0⟩,⟨1,0,3,3,2,3,2,0⟩] else []
      else
        if k = 51420 then [⟨0,3,1,2,3,3,2,0⟩,⟨1,0,3,3,3,1,3,0⟩] else []
    else
      if k < 51424 then
        if k = 51422 then [⟨0,2,3,2,2,2,3,0⟩] else []
      else
        if k = 51424 then [⟨0,3,1,3,2,2,3,0⟩,⟨1,2,0,3,3,3,2,0⟩] else []
  else
    if k < 51430 then
      if k < 51428 then
        if k = 51426 then [⟨0,3,2,1,3,2,3,0⟩,⟨2,0,1,3,3,3,2,0⟩] else []
      else
        if k = 51428 then [⟨0,2,3,2,3,2,0,2⟩,⟨0,3,2,2,1,3,3,0⟩] else []
    else
      if k < 51432 then
        if k = 51430 then [⟨0,2,3,3,1,3,0,2⟩,⟨0,2,3,3,2,0,3,1⟩,⟨0,3,1,3,3,2,0,2⟩] else []
      else
        if k = 51432 then [⟨2,0,2,2,3,2,3,0⟩] else []

def index1476Part69 (k : ℕ) : List Row :=
  if k < 51442 then
    if k < 51438 then
      if k < 51436 then
        if k = 51434 then [⟨0,3,2,2,2,3,0,2⟩,⟨0,3,2,2,3,0,3,1⟩,⟨0,3,2,3,0,3,2,1⟩,⟨0,3,3,0,3,2,2,1⟩,⟨2,0,2,3,1,3,3,0⟩,⟨2,1,0,3,3,2,3,0⟩] else []
      else
        if k = 51436 then [⟨1,3,0,2,2,3,3,0⟩,⟨2,0,3,1,2,3,3,0⟩] else []
    else
      if k < 51440 then
        if k = 51438 then [⟨1,3,1,0,3,3,3,0⟩] else []
      else
        if k = 51440 then [⟨0,3,2,3,2,0,2,2⟩,⟨0,3,3,2,0,2,3,1⟩,⟨2,0,2,3,2,3,0,2⟩,⟨2,0,2,3,3,0,3,1⟩,⟨2,1,2,0,3,3,3,0⟩] else []
  else
    if k < 51446 then
      if k < 51444 then
        if k = 51442 then [⟨0,3,2,3,2,1,0,3⟩,⟨0,3,3,1,3,0,2,2⟩,⟨0,3,3,2,0,3,1,2⟩,⟨1,3,0,2,3,3,0,2⟩,⟨2,0,3,1,3,3,0,2⟩,⟨2,2,0,1,3,3,3,0⟩] else []
      else
        if k = 51444 then [⟨0,3,3,1,3,1,0,3⟩,⟨3,0,1,1,3,3,3,0⟩] else []
    else
      if k < 51448 then
        if k = 51446 then [⟨0,3,3,2,1,2,0,3⟩,⟨2,0,3,3,0,2,3,1⟩,⟨3,0,0,3,3,2,2,1⟩] else []
      else
        if k = 51448 then [⟨0,3,3,2,2,0,1,3⟩,⟨1,3,0,3,3,0,2,2⟩,⟨2,0,3,2,3,0,2,2⟩,⟨2,0,3,3,0,3,1,2⟩] else []

def index1476Part70 (k : ℕ) : List Row :=
  if k < 51458 then
    if k < 51454 then
      if k < 51452 then
        if k = 51450 then [⟨0,3,3,3,0,1,1,3⟩,⟨1,3,0,3,3,1,0,3⟩,⟨2,0,3,2,3,1,0,3⟩] else []
      else
        if k = 51452 then [⟨2,0,3,3,1,2,0,3⟩,⟨3,0,2,0,3,3,2,1⟩] else []
    else
      if k < 51456 then
        if k = 51454 then [⟨1,2,3,2,0,3,0,3⟩,⟨2,0,3,3,2,0,1,3⟩] else []
      else
        if k = 51456 then [⟨1,3,1,3,0,3,0,3⟩,⟨1,3,2,0,3,2,0,3⟩] else []
  else
    if k < 51462 then
      if k < 51460 then
        if k = 51458 then [⟨2,1,2,3,0,3,0,3⟩,⟨2,1,3,0,3,2,0,3⟩,⟨2,2,0,3,2,2,0,3⟩,⟨2,3,0,0,3,2,3,1⟩,⟨3,0,2,2,0,3,3,1⟩] else []
      else
        if k = 51460 then [⟨1,2,3,3,0,0,2,3⟩,⟨1,3,3,0,0,3,2,2⟩,⟨2,2,0,3,3,0,1,3⟩,⟨2,3,0,0,3,3,1,2⟩,⟨3,0,1,3,2,2,0,3⟩,⟨3,0,3,0,1,3,3,1⟩,⟨3,1,0,3,0,3,3,1⟩] else []
    else
      if k < 51464 then
        if k = 51462 then [⟨3,0,1,3,3,0,1,3⟩,⟨3,0,2,1,3,2,0,3⟩] else []
      else
        if k = 51464 then [⟨2,2,2,0,2,3,0,3⟩,⟨2,2,2,0,3,0,3,2⟩,⟨3,0,2,2,1,3,0,3⟩,⟨3,0,2,2,2,0,3,2⟩,⟨3,0,3,0,2,2,2,2⟩,⟨3,1,0,2,3,2,0,3⟩] else []

def index1476Part71 (k : ℕ) : List Row :=
  if k < 51474 then
    if k < 51470 then
      if k < 51468 then
        if k = 51466 then [⟨1,3,3,0,2,0,2,3⟩,⟨2,3,0,1,2,3,0,3⟩,⟨2,3,0,1,3,0,3,2⟩,⟨2,3,0,2,0,3,2,2⟩,⟨3,0,2,3,0,1,3,2⟩,⟨3,0,3,1,0,3,2,2⟩,⟨3,1,0,3,1,3,0,3⟩,⟨3,1,0,3,2,0,3,2⟩,⟨3,2,0,0,2,3,3,1⟩] else []
      else
        if k = 51468 then [⟨3,0,2,3,0,2,1,3⟩,⟨3,0,3,0,3,1,1,3⟩] else []
    else
      if k < 51472 then
        if k = 51470 then [⟨2,2,3,0,0,2,3,2⟩,⟨3,0,2,3,1,0,2,3⟩,⟨3,2,0,0,3,2,2,2⟩] else []
      else
        if k = 51472 then [⟨2,2,3,0,0,3,1,3⟩,⟨2,3,0,2,2,0,2,3⟩,⟨3,0,3,1,2,0,2,3⟩] else []
  else
    if k < 51478 then
      if k < 51476 then
        if k = 51474 then [⟨2,3,0,3,0,1,2,3⟩,⟨2,3,1,0,3,0,2,3⟩,⟨3,0,3,2,0,1,2,3⟩] else []
      else
        if k = 51476 then [⟨3,1,2,0,3,0,2,3⟩,⟨3,2,0,2,0,2,3,2⟩] else []
    else
      if k < 51480 then
        if k = 51478 then [⟨2,2,3,1,0,0,3,3⟩,⟨3,2,0,1,3,0,2,3⟩,⟨3,2,0,2,0,3,1,3⟩] else []
      else
        if k = 51480 then [⟨2,3,1,2,0,0,3,3⟩,⟨2,3,2,0,0,2,2,3⟩] else []

def index1476Part72 (k : ℕ) : List Row :=
  if k < 51492 then
    if k < 51488 then
      if k < 51484 then
        if k = 51482 then [⟨2,3,2,0,1,0,3,3⟩,⟨3,1,2,2,0,0,3,3⟩,⟨3,1,3,0,0,2,2,3⟩] else []
      else
        if k = 51484 then [⟨3,1,3,0,1,0,3,3⟩] else []
    else
      if k < 51490 then
        if k = 51488 then [⟨3,3,0,0,1,2,2,3⟩] else []
      else
        if k = 51490 then [⟨3,2,2,0,0,1,3,3⟩] else []
  else
    if k < 52445 then
      if k < 52443 then
        if k = 51492 then [⟨3,3,0,1,0,1,3,3⟩] else []
      else
        if k = 52443 then [⟨0,1,3,3,2,3,2,0⟩] else []
    else
      if k < 52447 then
        if k = 52445 then [⟨0,1,3,3,3,1,3,0⟩] else []
      else
        if k = 52447 then [⟨0,2,2,2,3,3,2,0⟩] else []

def index1476Part73 (k : ℕ) : List Row :=
  if k < 52457 then
    if k < 52453 then
      if k < 52451 then
        if k = 52449 then [⟨1,0,3,2,3,3,2,0⟩] else []
      else
        if k = 52451 then [⟨0,2,2,3,2,2,3,0⟩] else []
    else
      if k < 52455 then
        if k = 52453 then [⟨0,2,3,1,3,2,3,0⟩,⟨1,0,3,3,2,2,3,0⟩] else []
      else
        if k = 52455 then [⟨0,2,3,2,1,3,3,0⟩,⟨0,3,1,2,3,2,3,0⟩] else []
  else
    if k < 52461 then
      if k < 52459 then
        if k = 52457 then [⟨0,2,2,3,3,2,0,2⟩,⟨0,3,1,3,1,3,3,0⟩] else []
      else
        if k = 52459 then [⟨0,3,2,1,2,3,3,0⟩,⟨1,0,3,3,3,2,0,2⟩,⟨1,2,0,3,3,2,3,0⟩] else []
    else
      if k < 52463 then
        if k = 52461 then [⟨0,2,3,2,2,3,0,2⟩,⟨0,2,3,2,3,0,3,1⟩,⟨0,2,3,3,0,3,2,1⟩,⟨2,0,1,3,3,2,3,0⟩] else []
      else
        if k = 52463 then [⟨0,3,1,3,2,3,0,2⟩,⟨0,3,1,3,3,0,3,1⟩] else []

def index1476Part74 (k : ℕ) : List Row :=
  if k < 52473 then
    if k < 52469 then
      if k < 52467 then
        if k = 52465 then [⟨0,3,2,1,3,3,0,2⟩,⟨1,2,2,0,3,3,3,0⟩,⟨2,0,2,2,2,3,3,0⟩] else []
      else
        if k = 52467 then [⟨0,2,3,3,2,0,2,2⟩,⟨0,3,3,0,2,3,2,1⟩,⟨1,3,0,1,3,3,3,0⟩,⟨2,1,0,3,2,3,3,0⟩] else []
    else
      if k < 52471 then
        if k = 52469 then [⟨0,2,3,3,2,1,0,3⟩,⟨0,3,2,3,0,2,3,1⟩,⟨0,3,3,0,3,1,3,1⟩] else []
      else
        if k = 52471 then [⟨0,3,2,2,3,0,2,2⟩,⟨0,3,2,3,0,3,1,2⟩,⟨0,3,3,0,3,2,1,2⟩,⟨2,0,2,2,3,3,0,2⟩] else []
  else
    if k < 52477 then
      if k < 52475 then
        if k = 52473 then [⟨0,3,2,2,3,1,0,3⟩,⟨2,1,0,3,3,3,0,2⟩] else []
      else
        if k = 52475 then [⟨0,3,2,3,1,2,0,3⟩] else []
    else
      if k < 52479 then
        if k = 52477 then [⟨0,3,2,3,2,0,1,3⟩,⟨0,3,3,1,2,2,0,3⟩,⟨0,3,3,2,0,2,2,2⟩,⟨2,0,2,3,3,0,2,2⟩] else []
      else
        if k = 52479 then [⟨0,3,3,1,3,0,1,3⟩,⟨0,3,3,2,1,0,3,2⟩,⟨2,0,2,3,3,1,0,3⟩,⟨3,0,0,3,2,3,2,1⟩] else []

def index1476Part75 (k : ℕ) : List Row :=
  if k < 52489 then
    if k < 52485 then
      if k < 52483 then
        if k = 52481 then [⟨3,0,0,3,3,1,3,1⟩] else []
      else
        if k = 52483 then [⟨1,2,2,3,0,3,0,3⟩,⟨1,2,3,0,3,2,0,3⟩,⟨1,3,0,3,2,2,0,3⟩,⟨2,0,3,2,2,2,0,3⟩,⟨2,0,3,3,0,2,2,2⟩,⟨3,0,0,3,3,2,1,2⟩] else []
    else
      if k < 52487 then
        if k = 52485 then [⟨1,3,0,3,3,0,1,3⟩,⟨2,0,3,2,3,0,1,3⟩,⟨2,0,3,3,1,0,3,2⟩,⟨2,2,0,3,0,3,3,1⟩] else []
      else
        if k = 52487 then [⟨3,0,1,3,0,3,3,1⟩,⟨3,0,2,0,3,2,3,1⟩] else []
  else
    if k < 52493 then
      if k < 52491 then
        if k = 52489 then [⟨1,3,2,0,2,3,0,3⟩,⟨1,3,2,0,3,0,3,2⟩,⟨2,2,0,2,3,2,0,3⟩,⟨3,0,2,0,3,3,1,2⟩] else []
      else
        if k = 52491 then [⟨2,1,3,0,2,3,0,3⟩,⟨2,1,3,0,3,0,3,2⟩,⟨2,2,0,3,1,3,0,3⟩,⟨2,2,0,3,2,0,3,2⟩,⟨2,3,0,0,2,3,3,1⟩,⟨3,0,1,2,3,2,0,3⟩] else []
    else
      if k < 52495 then
        if k = 52493 then [⟨3,0,1,3,1,3,0,3⟩,⟨3,0,1,3,2,0,3,2⟩] else []
      else
        if k = 52495 then [⟨1,3,3,0,0,2,3,2⟩,⟨2,3,0,0,3,2,2,2⟩,⟨3,0,2,1,2,3,0,3⟩,⟨3,0,2,1,3,0,3,2⟩,⟨3,0,2,2,0,3,2,2⟩] else []

def index1476Part76 (k : ℕ) : List Row :=
  if k < 52505 then
    if k < 52501 then
      if k < 52499 then
        if k = 52497 then [⟨1,3,3,0,0,3,1,3⟩,⟨3,0,3,0,1,3,2,2⟩,⟨3,1,0,2,2,3,0,3⟩,⟨3,1,0,2,3,0,3,2⟩,⟨3,1,0,3,0,3,2,2⟩] else []
      else
        if k = 52499 then [⟨3,0,3,0,2,1,3,2⟩,⟨3,1,1,0,3,3,0,3⟩] else []
    else
      if k < 52503 then
        if k = 52501 then [⟨2,2,2,0,3,0,2,3⟩,⟨2,3,0,2,0,2,3,2⟩,⟨3,0,2,2,2,0,2,3⟩,⟨3,0,3,0,2,2,1,3⟩,⟨3,0,3,1,0,2,3,2⟩] else []
      else
        if k = 52503 then [⟨1,3,3,1,0,0,3,3⟩,⟨2,3,0,1,3,0,2,3⟩,⟨2,3,0,2,0,3,1,3⟩,⟨3,0,2,3,0,1,2,3⟩,⟨3,0,3,1,0,3,1,3⟩,⟨3,1,0,3,2,0,2,3⟩,⟨3,2,0,0,2,3,2,2⟩] else []
  else
    if k < 52509 then
      if k < 52507 then
        if k = 52505 then [⟨3,2,0,0,3,1,3,2⟩] else []
      else
        if k = 52507 then [⟨2,2,2,2,0,0,3,3⟩,⟨2,2,3,0,0,2,2,3⟩,⟨3,2,0,0,3,2,1,3⟩] else []
    else
      if k < 52511 then
        if k = 52509 then [⟨2,2,3,0,1,0,3,3⟩] else []
      else
        if k = 52511 then [⟨3,1,1,3,0,0,3,3⟩,⟨3,2,1,0,0,3,3,2⟩] else []

def index1476Part77 (k : ℕ) : List Row :=
  if k < 53474 then
    if k < 52517 then
      if k < 52515 then
        if k = 52513 then [⟨3,2,0,2,0,2,2,3⟩] else []
      else
        if k = 52515 then [⟨2,3,2,0,0,1,3,3⟩,⟨3,2,0,2,1,0,3,3⟩] else []
    else
      if k < 52523 then
        if k = 52517 then [⟨3,1,3,0,0,1,3,3⟩,⟨3,2,1,0,2,0,3,3⟩] else []
      else
        if k = 52523 then [⟨3,3,0,0,1,1,3,3⟩] else []
  else
    if k < 53478 then
      if k < 53476 then
        if k = 53474 then [⟨0,1,3,2,3,3,2,0⟩] else []
      else
        if k = 53476 then [⟨0,2,1,3,3,3,2,0⟩] else []
    else
      if k < 53482 then
        if k = 53478 then [⟨0,1,3,3,2,2,3,0⟩,⟨1,0,2,3,3,3,2,0⟩] else []
      else
        if k = 53482 then [⟨0,2,2,2,3,2,3,0⟩] else []

def index1476Part78 (k : ℕ) : List Row :=
  if k < 53492 then
    if k < 53488 then
      if k < 53486 then
        if k = 53484 then [⟨0,1,3,3,3,2,0,2⟩,⟨0,2,2,3,1,3,3,0⟩,⟨1,0,3,2,3,2,3,0⟩] else []
      else
        if k = 53486 then [⟨0,2,3,1,2,3,3,0⟩,⟨0,3,0,3,3,3,1,1⟩,⟨1,0,3,3,1,3,3,0⟩] else []
    else
      if k < 53490 then
        if k = 53488 then [⟨0,3,1,2,2,3,3,0⟩] else []
      else
        if k = 53490 then [⟨0,2,2,3,2,3,0,2⟩,⟨0,2,2,3,3,0,3,1⟩] else []
  else
    if k < 53496 then
      if k < 53494 then
        if k = 53492 then [⟨0,2,3,1,3,3,0,2⟩,⟨1,0,3,3,2,3,0,2⟩,⟨1,0,3,3,3,0,3,1⟩,⟨1,1,3,0,3,3,3,0⟩,⟨1,2,0,3,2,3,3,0⟩] else []
      else
        if k = 53494 then [⟨0,3,1,2,3,3,0,2⟩,⟨2,0,1,3,2,3,3,0⟩] else []
    else
      if k < 53498 then
        if k = 53496 then [⟨0,2,3,3,0,2,3,1⟩,⟨2,0,2,1,3,3,3,0⟩] else []
      else
        if k = 53498 then [⟨0,2,3,2,3,0,2,2⟩,⟨0,2,3,3,0,3,1,2⟩,⟨1,2,0,3,3,3,0,2⟩,⟨2,1,0,2,3,3,3,0⟩] else []

def index1476Part79 (k : ℕ) : List Row :=
  if k < 53508 then
    if k < 53504 then
      if k < 53502 then
        if k = 53500 then [⟨0,2,3,2,3,1,0,3⟩,⟨0,3,1,3,3,0,2,2⟩,⟨2,0,1,3,3,3,0,2⟩] else []
      else
        if k = 53502 then [⟨0,2,3,3,1,2,0,3⟩,⟨0,3,1,3,3,1,0,3⟩,⟨0,3,3,0,2,2,3,1⟩] else []
    else
      if k < 53506 then
        if k = 53504 then [⟨0,2,3,3,2,0,1,3⟩,⟨0,3,3,0,2,3,1,2⟩,⟨0,3,3,1,0,3,3,1⟩,⟨2,0,3,0,3,3,2,1⟩] else []
      else
        if k = 53506 then [⟨0,3,2,2,2,2,0,3⟩,⟨0,3,2,3,0,2,2,2⟩,⟨0,3,3,0,3,1,2,2⟩] else []
  else
    if k < 53512 then
      if k < 53510 then
        if k = 53508 then [⟨0,3,2,2,3,0,1,3⟩,⟨0,3,2,3,1,0,3,2⟩] else []
      else
        if k = 53510 then [⟨0,3,3,1,1,3,0,3⟩,⟨0,3,3,1,2,0,3,2⟩,⟨1,1,3,3,0,3,0,3⟩,⟨1,3,0,3,0,3,3,1⟩,⟨2,0,3,2,0,3,3,1⟩,⟨3,0,0,2,3,3,2,1⟩] else []
    else
      if k < 53514 then
        if k = 53512 then [⟨0,3,3,2,0,1,3,2⟩,⟨2,0,2,3,2,2,0,3⟩] else []
      else
        if k = 53514 then [⟨0,3,3,2,0,2,1,3⟩,⟨1,3,0,2,3,2,0,3⟩,⟨2,0,2,3,3,0,1,3⟩,⟨2,0,3,1,3,2,0,3⟩,⟨3,0,0,3,2,2,3,1⟩] else []

def index1476Part80 (k : ℕ) : List Row :=
  if k < 53524 then
    if k < 53520 then
      if k < 53518 then
        if k = 53516 then [⟨0,3,3,2,1,0,2,3⟩,⟨1,2,3,0,2,3,0,3⟩,⟨1,2,3,0,3,0,3,2⟩,⟨1,3,0,3,1,3,0,3⟩,⟨1,3,0,3,2,0,3,2⟩,⟨2,0,3,2,1,3,0,3⟩,⟨2,0,3,2,2,0,3,2⟩,⟨3,0,0,3,2,3,1,2⟩] else []
      else
        if k = 53518 then [⟨2,0,3,3,0,1,3,2⟩,⟨3,0,0,3,3,1,2,2⟩] else []
    else
      if k < 53522 then
        if k = 53520 then [⟨2,0,3,3,0,2,1,3⟩,⟨3,0,2,0,2,3,3,1⟩] else []
      else
        if k = 53522 then [⟨2,0,3,3,1,0,2,3⟩,⟨2,2,0,2,2,3,0,3⟩,⟨2,2,0,2,3,0,3,2⟩,⟨2,2,0,3,0,3,2,2⟩] else []
  else
    if k < 53528 then
      if k < 53526 then
        if k = 53524 then [⟨2,2,1,0,3,3,0,3⟩,⟨3,0,1,2,2,3,0,3⟩,⟨3,0,1,2,3,0,3,2⟩,⟨3,0,1,3,0,3,2,2⟩,⟨3,0,2,0,3,2,2,2⟩] else []
      else
        if k = 53526 then [⟨1,3,2,0,3,0,2,3⟩] else []
    else
      if k < 53530 then
        if k = 53528 then [⟨2,1,3,0,3,0,2,3⟩,⟨2,2,0,3,2,0,2,3⟩,⟨2,3,0,0,2,3,2,2⟩,⟨3,1,0,1,3,3,0,3⟩] else []
      else
        if k = 53530 then [⟨2,3,0,0,3,1,3,2⟩,⟨3,0,1,3,2,0,2,3⟩,⟨3,0,2,2,0,2,3,2⟩] else []

def index1476Part81 (k : ℕ) : List Row :=
  if k < 53540 then
    if k < 53536 then
      if k < 53534 then
        if k = 53532 then [⟨1,3,2,2,0,0,3,3⟩,⟨1,3,3,0,0,2,2,3⟩,⟨2,3,0,0,3,2,1,3⟩,⟨3,0,2,1,3,0,2,3⟩,⟨3,0,2,2,0,3,1,3⟩,⟨3,0,3,0,1,2,3,2⟩,⟨3,1,0,3,0,2,3,2⟩] else []
      else
        if k = 53534 then [⟨1,3,3,0,1,0,3,3⟩,⟨2,1,3,2,0,0,3,3⟩,⟨3,0,3,0,1,3,1,3⟩,⟨3,1,0,2,3,0,2,3⟩,⟨3,1,0,3,0,3,1,3⟩] else []
    else
      if k < 53538 then
        if k = 53536 then [⟨2,2,1,3,0,0,3,3⟩,⟨2,3,1,0,0,3,3,2⟩,⟨3,0,3,0,2,1,2,3⟩] else []
      else
        if k = 53538 then [⟨2,3,0,2,0,2,2,3⟩,⟨3,0,3,1,0,2,2,3⟩,⟨3,1,2,0,0,3,3,2⟩,⟨3,2,0,0,2,2,3,2⟩] else []
  else
    if k < 53544 then
      if k < 53542 then
        if k = 53540 then [⟨2,3,0,2,1,0,3,3⟩,⟨3,0,3,1,1,0,3,3⟩,⟨3,2,0,0,2,3,1,3⟩,⟨3,2,0,1,0,3,3,2⟩] else []
      else
        if k = 53542 then [⟨2,2,3,0,0,1,3,3⟩,⟨2,3,1,0,2,0,3,3⟩,⟨3,2,0,0,3,1,2,3⟩] else []
    else
      if k < 53546 then
        if k = 53544 then [⟨3,1,2,0,2,0,3,3⟩] else []
      else
        if k = 53546 then [⟨3,2,0,1,2,0,3,3⟩] else []

def index1476Part82 (k : ℕ) : List Row :=
  if k < 54513 then
    if k < 54509 then
      if k < 54503 then
        if k = 53548 then [⟨3,2,0,2,0,1,3,3⟩,⟨3,2,1,0,0,3,2,3⟩] else []
      else
        if k = 54503 then [⟨0,1,2,3,3,3,2,0⟩] else []
    else
      if k < 54511 then
        if k = 54509 then [⟨0,1,3,2,3,2,3,0⟩] else []
      else
        if k = 54511 then [⟨0,1,3,3,1,3,3,0⟩,⟨0,2,1,3,3,2,3,0⟩] else []
  else
    if k < 54517 then
      if k < 54515 then
        if k = 54513 then [⟨1,0,2,3,3,2,3,0⟩] else []
      else
        if k = 54515 then [⟨0,2,2,2,2,3,3,0⟩] else []
    else
      if k < 54519 then
        if k = 54517 then [⟨0,1,3,3,2,3,0,2⟩,⟨0,1,3,3,3,0,3,1⟩,⟨1,0,3,2,2,3,3,0⟩] else []
      else
        if k = 54519 then [⟨0,3,1,1,3,3,3,0⟩] else []

def index1476Part83 (k : ℕ) : List Row :=
  if k < 54529 then
    if k < 54525 then
      if k < 54523 then
        if k = 54521 then [⟨0,2,2,2,3,3,0,2⟩,⟨0,3,0,3,3,2,2,1⟩] else []
      else
        if k = 54523 then [⟨1,0,3,2,3,3,0,2⟩,⟨1,2,0,2,3,3,3,0⟩] else []
    else
      if k < 54527 then
        if k = 54525 then [⟨2,0,1,2,3,3,3,0⟩] else []
      else
        if k = 54527 then [⟨0,2,2,3,3,0,2,2⟩,⟨0,3,2,0,3,3,2,1⟩] else []
  else
    if k < 54533 then
      if k < 54531 then
        if k = 54529 then [⟨0,2,2,3,3,1,0,3⟩,⟨1,0,3,3,3,0,2,2⟩] else []
      else
        if k = 54531 then [⟨1,0,3,3,3,1,0,3⟩] else []
    else
      if k < 54535 then
        if k = 54533 then [⟨0,2,3,2,2,2,0,3⟩,⟨0,2,3,3,0,2,2,2⟩,⟨0,3,2,2,0,3,3,1⟩] else []
      else
        if k = 54535 then [⟨0,2,3,2,3,0,1,3⟩,⟨0,2,3,3,1,0,3,2⟩,⟨0,3,1,3,2,2,0,3⟩,⟨0,3,3,0,1,3,3,1⟩] else []

def index1476Part84 (k : ℕ) : List Row :=
  if k < 54545 then
    if k < 54541 then
      if k < 54539 then
        if k = 54537 then [⟨0,3,1,3,3,0,1,3⟩,⟨0,3,2,1,3,2,0,3⟩] else []
      else
        if k = 54539 then [⟨0,3,2,2,1,3,0,3⟩,⟨0,3,2,2,2,0,3,2⟩,⟨0,3,3,0,2,2,2,2⟩,⟨2,0,2,3,0,3,3,1⟩,⟨2,0,3,0,3,2,3,1⟩] else []
    else
      if k < 54543 then
        if k = 54541 then [⟨0,3,2,3,0,1,3,2⟩,⟨0,3,3,1,0,3,2,2⟩,⟨2,0,3,0,3,3,1,2⟩] else []
      else
        if k = 54543 then [⟨0,3,2,3,0,2,1,3⟩,⟨0,3,3,0,3,1,1,3⟩,⟨2,0,2,2,3,2,0,3⟩] else []
  else
    if k < 54549 then
      if k < 54547 then
        if k = 54545 then [⟨0,3,2,3,1,0,2,3⟩,⟨2,0,2,3,1,3,0,3⟩,⟨2,0,2,3,2,0,3,2⟩,⟨2,1,0,3,3,2,0,3⟩,⟨3,0,0,2,3,2,3,1⟩] else []
      else
        if k = 54547 then [⟨0,3,3,1,2,0,2,3⟩,⟨1,3,0,2,2,3,0,3⟩,⟨1,3,0,2,3,0,3,2⟩,⟨1,3,0,3,0,3,2,2⟩,⟨2,0,3,1,2,3,0,3⟩,⟨2,0,3,1,3,0,3,2⟩,⟨2,0,3,2,0,3,2,2⟩,⟨3,0,0,2,3,3,1,2⟩,⟨3,0,0,3,1,3,3,1⟩] else []
    else
      if k < 54551 then
        if k = 54549 then [⟨0,3,3,2,0,1,2,3⟩,⟨1,3,1,0,3,3,0,3⟩] else []
      else
        if k = 54551 then [⟨2,1,2,0,3,3,0,3⟩,⟨3,0,0,3,2,2,2,2⟩] else []

def index1476Part85 (k : ℕ) : List Row :=
  if k < 54561 then
    if k < 54557 then
      if k < 54555 then
        if k = 54553 then [⟨1,2,3,0,3,0,2,3⟩,⟨1,3,0,3,2,0,2,3⟩,⟨2,0,3,2,2,0,2,3⟩,⟨2,2,0,1,3,3,0,3⟩,⟨3,1,0,0,3,3,3,1⟩] else []
      else
        if k = 54555 then [⟨2,0,3,3,0,1,2,3⟩,⟨3,0,0,3,3,1,1,3⟩,⟨3,0,1,1,3,3,0,3⟩] else []
    else
      if k < 54559 then
        if k = 54557 then [⟨2,2,0,3,0,2,3,2⟩,⟨3,0,2,0,2,3,2,2⟩] else []
      else
        if k = 54559 then [⟨1,2,3,2,0,0,3,3⟩,⟨2,2,0,2,3,0,2,3⟩,⟨2,2,0,3,0,3,1,3⟩,⟨3,0,1,3,0,2,3,2⟩,⟨3,0,2,0,3,1,3,2⟩] else []
  else
    if k < 54565 then
      if k < 54563 then
        if k = 54561 then [⟨1,3,1,3,0,0,3,3⟩,⟨3,0,1,2,3,0,2,3⟩,⟨3,0,1,3,0,3,1,3⟩,⟨3,0,2,0,3,2,1,3⟩] else []
      else
        if k = 54563 then [⟨2,1,2,3,0,0,3,3⟩,⟨2,2,2,0,0,3,3,2⟩,⟨2,3,0,0,2,2,3,2⟩] else []
    else
      if k < 54567 then
        if k = 54565 then [⟨2,3,0,0,2,3,1,3⟩,⟨2,3,0,1,0,3,3,2⟩] else []
      else
        if k = 54567 then [⟨1,3,3,0,0,1,3,3⟩,⟨2,3,0,0,3,1,2,3⟩,⟨3,0,2,2,0,2,2,3⟩] else []

def index1476Part86 (k : ℕ) : List Row :=
  if k < 54577 then
    if k < 54573 then
      if k < 54571 then
        if k = 54569 then [⟨2,2,2,0,2,0,3,3⟩,⟨3,0,2,2,1,0,3,3⟩,⟨3,0,3,0,1,2,2,3⟩,⟨3,1,0,3,0,2,2,3⟩] else []
      else
        if k = 54571 then [⟨2,3,0,1,2,0,3,3⟩,⟨3,1,0,3,1,0,3,3⟩,⟨3,2,0,0,1,3,3,2⟩] else []
    else
      if k < 54575 then
        if k = 54573 then [⟨2,3,0,2,0,1,3,3⟩,⟨2,3,1,0,0,3,2,3⟩,⟨3,0,3,1,0,1,3,3⟩] else []
      else
        if k = 54575 then [⟨3,1,2,0,0,3,2,3⟩,⟨3,2,0,0,2,2,2,3⟩] else []
  else
    if k < 55538 then
      if k < 54583 then
        if k = 54577 then [⟨3,2,0,1,0,3,2,3⟩] else []
      else
        if k = 54583 then [⟨3,2,1,0,0,2,3,3⟩] else []
    else
      if k < 55542 then
        if k = 55538 then [⟨0,1,2,3,3,2,3,0⟩] else []
      else
        if k = 55542 then [⟨0,1,3,2,2,3,3,0⟩] else []

def index1476Part87 (k : ℕ) : List Row :=
  if k < 55552 then
    if k < 55548 then
      if k < 55546 then
        if k = 55544 then [⟨0,2,1,3,2,3,3,0⟩] else []
      else
        if k = 55546 then [⟨0,2,2,1,3,3,3,0⟩,⟨1,0,2,3,2,3,3,0⟩] else []
    else
      if k < 55550 then
        if k = 55548 then [⟨0,1,3,2,3,3,0,2⟩,⟨1,0,3,1,3,3,3,0⟩] else []
      else
        if k = 55550 then [⟨0,2,1,3,3,3,0,2⟩] else []
  else
    if k < 55556 then
      if k < 55554 then
        if k = 55552 then [⟨1,0,2,3,3,3,0,2⟩] else []
      else
        if k = 55554 then [⟨0,1,3,3,3,0,2,2⟩,⟨0,2,3,0,3,3,2,1⟩,⟨0,3,0,3,2,3,2,1⟩] else []
    else
      if k < 55558 then
        if k = 55556 then [⟨0,1,3,3,3,1,0,3⟩,⟨0,3,0,3,3,1,3,1⟩] else []
      else
        if k = 55558 then [⟨0,3,0,3,3,2,1,2⟩] else []

def index1476Part88 (k : ℕ) : List Row :=
  if k < 55568 then
    if k < 55564 then
      if k < 55562 then
        if k = 55560 then [⟨0,2,3,2,0,3,3,1⟩] else []
      else
        if k = 55562 then [⟨0,2,2,3,2,2,0,3⟩,⟨0,3,1,3,0,3,3,1⟩,⟨0,3,2,0,3,2,3,1⟩] else []
    else
      if k < 55566 then
        if k = 55564 then [⟨0,2,2,3,3,0,1,3⟩,⟨0,2,3,1,3,2,0,3⟩,⟨0,3,2,0,3,3,1,2⟩,⟨1,0,3,3,2,2,0,3⟩] else []
      else
        if k = 55566 then [⟨0,2,3,2,1,3,0,3⟩,⟨0,2,3,2,2,0,3,2⟩,⟨0,3,1,2,3,2,0,3⟩,⟨1,0,3,3,3,0,1,3⟩] else []
  else
    if k < 55572 then
      if k < 55570 then
        if k = 55568 then [⟨0,2,3,3,0,1,3,2⟩,⟨0,3,1,3,1,3,0,3⟩,⟨0,3,1,3,2,0,3,2⟩] else []
      else
        if k = 55570 then [⟨0,2,3,3,0,2,1,3⟩,⟨0,3,2,1,2,3,0,3⟩,⟨0,3,2,1,3,0,3,2⟩,⟨0,3,2,2,0,3,2,2⟩,⟨1,2,0,3,3,2,0,3⟩] else []
    else
      if k < 55574 then
        if k = 55572 then [⟨0,2,3,3,1,0,2,3⟩,⟨0,3,3,0,1,3,2,2⟩,⟨2,0,1,3,3,2,0,3⟩,⟨2,0,3,0,2,3,3,1⟩] else []
      else
        if k = 55574 then [⟨0,3,3,0,2,1,3,2⟩] else []

def index1476Part89 (k : ℕ) : List Row :=
  if k < 55584 then
    if k < 55580 then
      if k < 55578 then
        if k = 55576 then [⟨0,3,2,2,2,0,2,3⟩,⟨0,3,3,0,2,2,1,3⟩,⟨0,3,3,1,0,2,3,2⟩,⟨1,2,2,0,3,3,0,3⟩,⟨2,0,2,2,2,3,0,3⟩,⟨2,0,2,2,3,0,3,2⟩,⟨2,0,2,3,0,3,2,2⟩,⟨2,0,3,0,3,2,2,2⟩] else []
      else
        if k = 55578 then [⟨0,3,2,3,0,1,2,3⟩,⟨0,3,3,1,0,3,1,3⟩,⟨1,3,0,1,3,3,0,3⟩,⟨2,1,0,3,2,3,0,3⟩,⟨2,1,0,3,3,0,3,2⟩,⟨2,2,0,0,3,3,3,1⟩,⟨3,0,0,2,2,3,3,1⟩] else []
    else
      if k < 55582 then
        if k = 55580 then [⟨3,0,1,0,3,3,3,1⟩] else []
      else
        if k = 55582 then [⟨1,3,0,3,0,2,3,2⟩,⟨2,0,2,3,2,0,2,3⟩,⟨2,0,3,2,0,2,3,2⟩,⟨3,0,0,2,3,2,2,2⟩] else []
  else
    if k < 55588 then
      if k < 55586 then
        if k = 55584 then [⟨1,3,0,2,3,0,2,3⟩,⟨1,3,0,3,0,3,1,3⟩,⟨2,0,3,1,3,0,2,3⟩,⟨2,0,3,2,0,3,1,3⟩,⟨3,0,0,3,1,3,2,2⟩] else []
      else
        if k = 55586 then [⟨3,0,0,3,2,1,3,2⟩] else []
    else
      if k < 55590 then
        if k = 55588 then [⟨1,2,2,3,0,0,3,3⟩,⟨1,3,2,0,0,3,3,2⟩,⟨3,0,0,3,2,2,1,3⟩] else []
      else
        if k = 55590 then [⟨2,1,3,0,0,3,3,2⟩,⟨3,1,0,0,3,3,2,2⟩] else []

def index1476Part90 (k : ℕ) : List Row :=
  if k < 55600 then
    if k < 55596 then
      if k < 55594 then
        if k = 55592 then [⟨3,0,2,0,2,2,3,2⟩] else []
      else
        if k = 55594 then [⟨1,3,2,0,2,0,3,3⟩,⟨2,2,0,3,0,2,2,3⟩,⟨3,0,2,0,2,3,1,3⟩,⟨3,0,2,1,0,3,3,2⟩] else []
    else
      if k < 55598 then
        if k = 55596 then [⟨2,1,3,0,2,0,3,3⟩,⟨2,2,0,3,1,0,3,3⟩,⟨2,3,0,0,1,3,3,2⟩,⟨3,0,1,3,0,2,2,3⟩,⟨3,0,2,0,3,1,2,3⟩,⟨3,1,0,2,0,3,3,2⟩] else []
      else
        if k = 55598 then [⟨3,0,1,3,1,0,3,3⟩] else []
  else
    if k < 55604 then
      if k < 55602 then
        if k = 55600 then [⟨2,2,2,0,0,3,2,3⟩,⟨2,3,0,0,2,2,2,3⟩,⟨3,0,2,1,2,0,3,3⟩] else []
      else
        if k = 55602 then [⟨2,3,0,1,0,3,2,3⟩,⟨3,0,2,2,0,1,3,3⟩,⟨3,1,0,2,2,0,3,3⟩] else []
    else
      if k < 55608 then
        if k = 55604 then [⟨3,0,3,0,1,1,3,3⟩,⟨3,1,0,3,0,1,3,3⟩,⟨3,1,1,0,3,0,3,3⟩] else []
      else
        if k = 55608 then [⟨2,3,1,0,0,2,3,3⟩,⟨3,2,0,0,1,3,2,3⟩] else []

def index1476Part91 (k : ℕ) : List Row :=
  if k < 56573 then
    if k < 56567 then
      if k < 55612 then
        if k = 55610 then [⟨3,1,2,0,0,2,3,3⟩,⟨3,2,0,0,2,1,3,3⟩] else []
      else
        if k = 55612 then [⟨3,2,0,1,0,2,3,3⟩] else []
    else
      if k < 56571 then
        if k = 56567 then [⟨0,0,3,3,3,3,1,1⟩] else []
      else
        if k = 56571 then [⟨0,1,2,3,2,3,3,0⟩] else []
  else
    if k < 56577 then
      if k < 56575 then
        if k = 56573 then [⟨0,1,3,1,3,3,3,0⟩] else []
      else
        if k = 56575 then [⟨0,2,1,2,3,3,3,0⟩] else []
    else
      if k < 56579 then
        if k = 56577 then [⟨0,1,2,3,3,3,0,2⟩,⟨1,0,2,2,3,3,3,0⟩] else []
      else
        if k = 56579 then [⟨1,1,0,3,3,3,3,0⟩] else []

def index1476Part92 (k : ℕ) : List Row :=
  if k < 56595 then
    if k < 56591 then
      if k < 56589 then
        if k = 56585 then [⟨0,3,0,2,3,3,2,1⟩] else []
      else
        if k = 56589 then [⟨0,1,3,3,2,2,0,3⟩,⟨0,2,2,3,0,3,3,1⟩,⟨0,2,3,0,3,2,3,1⟩,⟨0,3,0,3,2,2,3,1⟩] else []
    else
      if k < 56593 then
        if k = 56591 then [⟨0,1,3,3,3,0,1,3⟩,⟨0,2,3,0,3,3,1,2⟩,⟨0,3,0,3,2,3,1,2⟩,⟨1,0,3,3,0,3,3,1⟩,⟨2,0,0,3,3,3,2,1⟩] else []
      else
        if k = 56593 then [⟨0,2,2,2,3,2,0,3⟩,⟨0,3,0,3,3,1,2,2⟩] else []
  else
    if k < 56599 then
      if k < 56597 then
        if k = 56595 then [⟨0,2,2,3,1,3,0,3⟩,⟨0,2,2,3,2,0,3,2⟩,⟨0,3,2,0,2,3,3,1⟩,⟨1,0,3,2,3,2,0,3⟩] else []
      else
        if k = 56597 then [⟨0,2,3,1,2,3,0,3⟩,⟨0,2,3,1,3,0,3,2⟩,⟨0,2,3,2,0,3,2,2⟩,⟨1,0,3,3,1,3,0,3⟩,⟨1,0,3,3,2,0,3,2⟩] else []
    else
      if k < 56603 then
        if k = 56599 then [⟨0,3,1,2,2,3,0,3⟩,⟨0,3,1,2,3,0,3,2⟩,⟨0,3,1,3,0,3,2,2⟩,⟨0,3,2,0,3,2,2,2⟩] else []
      else
        if k = 56603 then [⟨0,2,3,2,2,0,2,3⟩,⟨1,1,3,0,3,3,0,3⟩,⟨1,2,0,3,2,3,0,3⟩,⟨1,2,0,3,3,0,3,2⟩,⟨1,3,0,0,3,3,3,1⟩] else []

def index1476Part93 (k : ℕ) : List Row :=
  if k < 56613 then
    if k < 56609 then
      if k < 56607 then
        if k = 56605 then [⟨0,2,3,3,0,1,2,3⟩,⟨0,3,1,3,2,0,2,3⟩,⟨0,3,2,2,0,2,3,2⟩,⟨2,0,1,3,2,3,0,3⟩,⟨2,0,1,3,3,0,3,2⟩] else []
      else
        if k = 56607 then [⟨0,3,2,1,3,0,2,3⟩,⟨0,3,2,2,0,3,1,3⟩,⟨0,3,3,0,1,2,3,2⟩,⟨2,0,2,1,3,3,0,3⟩] else []
    else
      if k < 56611 then
        if k = 56609 then [⟨0,3,3,0,1,3,1,3⟩,⟨2,0,3,0,2,3,2,2⟩,⟨2,1,0,2,3,3,0,3⟩,⟨3,0,0,1,3,3,3,1⟩] else []
      else
        if k = 56611 then [⟨0,3,3,0,2,1,2,3⟩,⟨2,0,2,3,0,2,3,2⟩,⟨2,0,3,0,3,1,3,2⟩] else []
  else
    if k < 56617 then
      if k < 56615 then
        if k = 56613 then [⟨0,3,3,1,0,2,2,3⟩,⟨2,0,2,2,3,0,2,3⟩,⟨2,0,2,3,0,3,1,3⟩,⟨2,0,3,0,3,2,1,3⟩] else []
      else
        if k = 56615 then [⟨0,3,3,1,1,0,3,3⟩,⟨1,1,3,3,0,0,3,3⟩,⟨1,2,3,0,0,3,3,2⟩,⟨2,1,0,3,3,0,2,3⟩,⟨2,2,0,0,3,3,2,2⟩,⟨3,0,0,2,2,3,2,2⟩] else []
    else
      if k < 56619 then
        if k = 56617 then [⟨3,0,0,2,3,1,3,2⟩,⟨3,0,1,0,3,3,2,2⟩] else []
      else
        if k = 56619 then [⟨1,3,0,3,0,2,2,3⟩,⟨2,0,3,2,0,2,2,3⟩,⟨3,0,0,2,3,2,1,3⟩,⟨3,0,0,3,1,2,3,2⟩] else []

def index1476Part94 (k : ℕ) : List Row :=
  if k < 56629 then
    if k < 56625 then
      if k < 56623 then
        if k = 56621 then [⟨1,2,3,0,2,0,3,3⟩,⟨1,3,0,3,1,0,3,3⟩,⟨2,0,3,2,1,0,3,3⟩,⟨2,2,0,2,0,3,3,2⟩,⟨3,0,0,3,1,3,1,3⟩] else []
      else
        if k = 56623 then [⟨3,0,0,3,2,1,2,3⟩,⟨3,0,1,2,0,3,3,2⟩] else []
    else
      if k < 56627 then
        if k = 56625 then [⟨1,3,2,0,0,3,2,3⟩,⟨3,0,2,0,1,3,3,2⟩,⟨3,1,0,0,3,2,3,2⟩] else []
      else
        if k = 56627 then [⟨2,1,3,0,0,3,2,3⟩,⟨2,2,0,2,2,0,3,3⟩,⟨3,1,0,0,3,3,1,3⟩] else []
  else
    if k < 56633 then
      if k < 56631 then
        if k = 56629 then [⟨2,2,0,3,0,1,3,3⟩,⟨2,2,1,0,3,0,3,3⟩,⟨3,0,1,2,2,0,3,3⟩,⟨3,0,2,0,2,2,2,3⟩] else []
      else
        if k = 56631 then [⟨3,0,1,3,0,1,3,3⟩,⟨3,0,2,1,0,3,2,3⟩] else []
    else
      if k < 56635 then
        if k = 56633 then [⟨2,3,0,0,1,3,2,3⟩,⟨3,1,0,1,3,0,3,3⟩,⟨3,1,0,2,0,3,2,3⟩] else []
      else
        if k = 56635 then [⟨2,2,2,0,0,2,3,3⟩,⟨2,3,0,0,2,1,3,3⟩] else []

def index1476Part95 (k : ℕ) : List Row :=
  if k < 57616 then
    if k < 57602 then
      if k < 56643 then
        if k = 56637 then [⟨2,3,0,1,0,2,3,3⟩] else []
      else
        if k = 56643 then [⟨3,2,0,0,1,2,3,3⟩] else []
    else
      if k < 57606 then
        if k = 57602 then [⟨0,0,3,3,3,2,2,1⟩,⟨0,1,2,2,3,3,3,0⟩] else []
      else
        if k = 57606 then [⟨1,0,1,3,3,3,3,0⟩] else []
  else
    if k < 57622 then
      if k < 57620 then
        if k = 57616 then [⟨0,1,3,3,0,3,3,1⟩] else []
      else
        if k = 57620 then [⟨0,1,3,2,3,2,0,3⟩,⟨0,3,0,2,3,2,3,1⟩] else []
    else
      if k < 57624 then
        if k = 57622 then [⟨0,1,3,3,1,3,0,3⟩,⟨0,1,3,3,2,0,3,2⟩,⟨0,2,1,3,3,2,0,3⟩,⟨0,2,3,0,2,3,3,1⟩,⟨0,3,0,2,3,3,1,2⟩,⟨0,3,0,3,1,3,3,1⟩] else []
      else
        if k = 57624 then [⟨1,0,2,3,3,2,0,3⟩] else []

def index1476Part96 (k : ℕ) : List Row :=
  if k < 57634 then
    if k < 57630 then
      if k < 57628 then
        if k = 57626 then [⟨0,2,2,2,2,3,0,3⟩,⟨0,2,2,2,3,0,3,2⟩,⟨0,2,2,3,0,3,2,2⟩,⟨0,2,3,0,3,2,2,2⟩,⟨0,3,0,3,2,2,2,2⟩,⟨2,0,0,3,3,2,3,1⟩] else []
      else
        if k = 57628 then [⟨1,0,3,2,2,3,0,3⟩,⟨1,0,3,2,3,0,3,2⟩,⟨1,0,3,3,0,3,2,2⟩,⟨2,0,0,3,3,3,1,2⟩] else []
    else
      if k < 57632 then
        if k = 57630 then [⟨0,3,0,3,3,1,1,3⟩,⟨0,3,1,1,3,3,0,3⟩] else []
      else
        if k = 57632 then [⟨0,2,2,3,2,0,2,3⟩,⟨0,2,3,2,0,2,3,2⟩,⟨0,3,2,0,2,3,2,2⟩,⟨2,0,2,0,3,3,3,1⟩] else []
  else
    if k < 57640 then
      if k < 57636 then
        if k = 57634 then [⟨0,2,3,1,3,0,2,3⟩,⟨0,2,3,2,0,3,1,3⟩,⟨0,3,1,3,0,2,3,2⟩,⟨0,3,2,0,3,1,3,2⟩,⟨1,0,3,3,2,0,2,3⟩,⟨1,2,0,2,3,3,0,3⟩] else []
      else
        if k = 57636 then [⟨0,3,1,2,3,0,2,3⟩,⟨0,3,1,3,0,3,1,3⟩,⟨0,3,2,0,3,2,1,3⟩,⟨2,0,1,2,3,3,0,3⟩] else []
    else
      if k < 57642 then
        if k = 57640 then [⟨1,2,0,3,3,0,2,3⟩,⟨1,3,0,0,3,3,2,2⟩] else []
      else
        if k = 57642 then [⟨0,3,2,2,0,2,2,3⟩,⟨2,0,1,3,3,0,2,3⟩] else []

def index1476Part97 (k : ℕ) : List Row :=
  if k < 57652 then
    if k < 57648 then
      if k < 57646 then
        if k = 57644 then [⟨0,3,2,2,1,0,3,3⟩,⟨0,3,3,0,1,2,2,3⟩,⟨2,0,3,0,2,2,3,2⟩] else []
      else
        if k = 57646 then [⟨1,3,0,2,0,3,3,2⟩,⟨2,0,3,0,2,3,1,3⟩,⟨2,0,3,1,0,3,3,2⟩,⟨3,0,0,1,3,3,2,2⟩] else []
    else
      if k < 57650 then
        if k = 57648 then [⟨0,3,3,1,0,1,3,3⟩,⟨2,0,2,3,0,2,2,3⟩,⟨2,0,3,0,3,1,2,3⟩] else []
      else
        if k = 57650 then [⟨2,0,2,3,1,0,3,3⟩,⟨2,2,0,0,3,2,3,2⟩,⟨3,0,0,2,2,2,3,2⟩] else []
  else
    if k < 57656 then
      if k < 57654 then
        if k = 57652 then [⟨1,2,3,0,0,3,2,3⟩,⟨1,3,0,2,2,0,3,3⟩,⟨2,0,3,1,2,0,3,3⟩,⟨2,2,0,0,3,3,1,3⟩,⟨3,0,0,2,2,3,1,3⟩,⟨3,0,1,0,3,2,3,2⟩] else []
      else
        if k = 57654 then [⟨1,3,0,3,0,1,3,3⟩,⟨1,3,1,0,3,0,3,3⟩,⟨2,0,3,2,0,1,3,3⟩,⟨3,0,0,2,3,1,2,3⟩,⟨3,0,1,0,3,3,1,3⟩] else []
    else
      if k < 57658 then
        if k = 57656 then [⟨2,1,2,0,3,0,3,3⟩,⟨3,0,0,3,1,2,2,3⟩] else []
      else
        if k = 57658 then [⟨2,2,0,1,3,0,3,3⟩,⟨2,2,0,2,0,3,2,3⟩,⟨3,1,0,0,2,3,3,2⟩] else []

def index1476Part98 (k : ℕ) : List Row :=
  if k < 57668 then
    if k < 57664 then
      if k < 57662 then
        if k = 57660 then [⟨1,3,2,0,0,2,3,3⟩,⟨3,0,1,1,3,0,3,3⟩,⟨3,0,1,2,0,3,2,3⟩] else []
      else
        if k = 57662 then [⟨2,1,3,0,0,2,3,3⟩,⟨3,0,2,0,1,3,2,3⟩,⟨3,1,0,0,3,2,2,3⟩] else []
    else
      if k < 57666 then
        if k = 57664 then [⟨3,0,2,0,2,1,3,3⟩] else []
      else
        if k = 57666 then [⟨3,0,2,1,0,2,3,3⟩] else []
  else
    if k < 58635 then
      if k < 58631 then
        if k = 57668 then [⟨2,3,0,0,1,2,3,3⟩,⟨3,1,0,2,0,2,3,3⟩] else []
      else
        if k = 58631 then [⟨0,1,1,3,3,3,3,0⟩] else []
    else
      if k < 58637 then
        if k = 58635 then [⟨0,0,3,3,2,3,2,1⟩] else []
      else
        if k = 58637 then [⟨0,0,3,3,3,1,3,1⟩] else []

def index1476Part99 (k : ℕ) : List Row :=
  if k < 58655 then
    if k < 58649 then
      if k < 58641 then
        if k = 58639 then [⟨0,0,3,3,3,2,1,2⟩] else []
      else
        if k = 58641 then [⟨0,2,0,3,3,3,2,1⟩] else []
    else
      if k < 58653 then
        if k = 58649 then [⟨0,1,2,3,3,2,0,3⟩] else []
      else
        if k = 58653 then [⟨0,1,3,2,2,3,0,3⟩,⟨0,1,3,2,3,0,3,2⟩,⟨0,1,3,3,0,3,2,2⟩,⟨0,3,0,2,2,3,3,1⟩] else []
  else
    if k < 58659 then
      if k < 58657 then
        if k = 58655 then [⟨0,2,1,3,2,3,0,3⟩,⟨0,2,1,3,3,0,3,2⟩,⟨0,3,1,0,3,3,3,1⟩] else []
      else
        if k = 58657 then [⟨0,2,2,1,3,3,0,3⟩,⟨0,3,0,2,3,2,2,2⟩,⟨1,0,2,3,2,3,0,3⟩,⟨1,0,2,3,3,0,3,2⟩] else []
    else
      if k < 58661 then
        if k = 58659 then [⟨0,1,3,3,2,0,2,3⟩,⟨0,2,3,0,2,3,2,2⟩,⟨0,3,0,3,1,3,2,2⟩,⟨1,0,3,1,3,3,0,3⟩,⟨2,0,0,3,2,3,3,1⟩] else []
      else
        if k = 58661 then [⟨0,2,2,3,0,2,3,2⟩,⟨0,2,3,0,3,1,3,2⟩,⟨0,3,0,3,2,1,3,2⟩] else []

def index1476Part100 (k : ℕ) : List Row :=
  if k < 58671 then
    if k < 58667 then
      if k < 58665 then
        if k = 58663 then [⟨0,2,2,2,3,0,2,3⟩,⟨0,2,2,3,0,3,1,3⟩,⟨0,2,3,0,3,2,1,3⟩,⟨0,3,0,3,2,2,1,3⟩,⟨1,0,3,3,0,2,3,2⟩,⟨2,0,0,3,3,2,2,2⟩] else []
      else
        if k = 58665 then [⟨1,0,3,2,3,0,2,3⟩,⟨1,0,3,3,0,3,1,3⟩] else []
    else
      if k < 58669 then
        if k = 58667 then [⟨0,3,2,0,2,2,3,2⟩] else []
      else
        if k = 58669 then [⟨0,2,3,2,0,2,2,3⟩,⟨0,3,2,0,2,3,1,3⟩,⟨0,3,2,1,0,3,3,2⟩,⟨2,0,2,0,3,3,2,2⟩] else []
  else
    if k < 58675 then
      if k < 58673 then
        if k = 58671 then [⟨0,2,3,2,1,0,3,3⟩,⟨0,3,1,3,0,2,2,3⟩,⟨0,3,2,0,3,1,2,3⟩] else []
      else
        if k = 58673 then [⟨0,3,1,3,1,0,3,3⟩] else []
    else
      if k < 58677 then
        if k = 58675 then [⟨0,3,2,1,2,0,3,3⟩,⟨1,3,0,0,3,2,3,2⟩,⟨2,0,2,2,0,3,3,2⟩] else []
      else
        if k = 58677 then [⟨0,3,2,2,0,1,3,3⟩,⟨1,3,0,0,3,3,1,3⟩,⟨2,0,3,0,1,3,3,2⟩,⟨2,1,0,3,0,3,3,2⟩] else []

def index1476Part101 (k : ℕ) : List Row :=
  if k < 58687 then
    if k < 58683 then
      if k < 58681 then
        if k = 58679 then [⟨0,3,3,0,1,1,3,3⟩] else []
      else
        if k = 58681 then [⟨1,2,2,0,3,0,3,3⟩,⟨2,0,2,2,2,0,3,3⟩,⟨2,0,3,0,2,2,2,3⟩,⟨3,0,0,1,3,2,3,2⟩] else []
    else
      if k < 58685 then
        if k = 58683 then [⟨1,3,0,1,3,0,3,3⟩,⟨1,3,0,2,0,3,2,3⟩,⟨2,0,2,3,0,1,3,3⟩,⟨2,0,3,1,0,3,2,3⟩,⟨2,1,0,3,2,0,3,3⟩,⟨2,2,0,0,2,3,3,2⟩,⟨3,0,0,1,3,3,1,3⟩,⟨3,0,0,2,1,3,3,2⟩] else []
      else
        if k = 58685 then [⟨3,0,1,0,2,3,3,2⟩] else []
  else
    if k < 58691 then
      if k < 58689 then
        if k = 58687 then [⟨1,2,3,0,0,2,3,3⟩,⟨2,2,0,0,3,2,2,3⟩,⟨3,0,0,2,2,2,2,3⟩] else []
      else
        if k = 58689 then [⟨3,0,1,0,3,2,2,3⟩] else []
    else
      if k < 58693 then
        if k = 58691 then [⟨3,0,0,3,1,1,3,3⟩] else []
      else
        if k = 58693 then [⟨2,2,0,2,0,2,3,3⟩] else []

def index1476Part102 (k : ℕ) : List Row :=
  if k < 59670 then
    if k < 58703 then
      if k < 58697 then
        if k = 58695 then [⟨3,0,1,2,0,2,3,3⟩,⟨3,1,0,0,2,3,2,3⟩] else []
      else
        if k = 58697 then [⟨3,0,2,0,1,2,3,3⟩,⟨3,1,0,0,3,1,3,3⟩] else []
    else
      if k < 59666 then
        if k = 58703 then [⟨3,1,1,0,0,3,3,3⟩] else []
      else
        if k = 59666 then [⟨0,0,3,2,3,3,2,1⟩] else []
  else
    if k < 59674 then
      if k < 59672 then
        if k = 59670 then [⟨0,0,3,3,2,2,3,1⟩] else []
      else
        if k = 59672 then [⟨0,0,3,3,2,3,1,2⟩] else []
    else
      if k < 59676 then
        if k = 59674 then [⟨0,0,3,3,3,1,2,2⟩] else []
      else
        if k = 59676 then [⟨0,2,0,3,3,2,3,1⟩] else []

def index1476Part103 (k : ℕ) : List Row :=
  if k < 59688 then
    if k < 59684 then
      if k < 59682 then
        if k = 59678 then [⟨0,2,0,3,3,3,1,2⟩] else []
      else
        if k = 59682 then [⟨0,1,2,3,2,3,0,3⟩,⟨0,1,2,3,3,0,3,2⟩,⟨0,2,2,0,3,3,3,1⟩] else []
    else
      if k < 59686 then
        if k = 59684 then [⟨0,1,3,1,3,3,0,3⟩,⟨0,3,0,1,3,3,3,1⟩,⟨1,0,3,0,3,3,3,1⟩] else []
      else
        if k = 59686 then [⟨0,2,1,2,3,3,0,3⟩] else []
  else
    if k < 59692 then
      if k < 59690 then
        if k = 59688 then [⟨0,1,3,3,0,2,3,2⟩,⟨1,0,2,2,3,3,0,3⟩] else []
      else
        if k = 59690 then [⟨0,1,3,2,3,0,2,3⟩,⟨0,1,3,3,0,3,1,3⟩,⟨0,3,0,2,2,3,2,2⟩,⟨1,1,0,3,3,3,0,3⟩,⟨2,0,0,2,3,3,3,1⟩] else []
    else
      if k < 59694 then
        if k = 59692 then [⟨0,2,1,3,3,0,2,3⟩,⟨0,3,0,2,3,1,3,2⟩,⟨0,3,1,0,3,3,2,2⟩] else []
      else
        if k = 59694 then [⟨0,2,3,0,2,2,3,2⟩,⟨0,3,0,2,3,2,1,3⟩,⟨0,3,0,3,1,2,3,2⟩,⟨1,0,2,3,3,0,2,3⟩] else []

def index1476Part104 (k : ℕ) : List Row :=
  if k < 59704 then
    if k < 59700 then
      if k < 59698 then
        if k = 59696 then [⟨0,2,3,0,2,3,1,3⟩,⟨0,2,3,1,0,3,3,2⟩,⟨0,3,0,3,1,3,1,3⟩,⟨2,0,0,3,2,3,2,2⟩] else []
      else
        if k = 59698 then [⟨0,2,2,3,0,2,2,3⟩,⟨0,2,3,0,3,1,2,3⟩,⟨0,3,0,3,2,1,2,3⟩,⟨0,3,1,2,0,3,3,2⟩,⟨2,0,0,3,3,1,3,2⟩] else []
    else
      if k < 59702 then
        if k = 59700 then [⟨0,2,2,3,1,0,3,3⟩,⟨0,3,2,0,1,3,3,2⟩,⟨1,0,3,3,0,2,2,3⟩,⟨2,0,0,3,3,2,1,3⟩] else []
      else
        if k = 59702 then [⟨0,2,3,1,2,0,3,3⟩,⟨1,0,3,3,1,0,3,3⟩,⟨1,2,0,3,0,3,3,2⟩] else []
  else
    if k < 59708 then
      if k < 59706 then
        if k = 59704 then [⟨0,2,3,2,0,1,3,3⟩,⟨0,3,1,2,2,0,3,3⟩,⟨0,3,2,0,2,2,2,3⟩,⟨2,0,1,3,0,3,3,2⟩,⟨2,0,2,0,3,2,3,2⟩] else []
      else
        if k = 59706 then [⟨0,3,1,3,0,1,3,3⟩,⟨0,3,2,1,0,3,2,3⟩,⟨2,0,2,0,3,3,1,3⟩] else []
    else
      if k < 59710 then
        if k = 59708 then [⟨1,1,3,0,3,0,3,3⟩,⟨1,2,0,3,2,0,3,3⟩,⟨1,3,0,0,2,3,3,2⟩] else []
      else
        if k = 59710 then [⟨2,0,1,3,2,0,3,3⟩] else []

def index1476Part105 (k : ℕ) : List Row :=
  if k < 59720 then
    if k < 59716 then
      if k < 59714 then
        if k = 59712 then [⟨1,3,0,0,3,2,2,3⟩,⟨2,0,2,1,3,0,3,3⟩,⟨2,0,2,2,0,3,2,3⟩] else []
      else
        if k = 59714 then [⟨2,0,3,0,1,3,2,3⟩,⟨2,1,0,2,3,0,3,3⟩,⟨2,1,0,3,0,3,2,3⟩,⟨3,0,0,1,2,3,3,2⟩] else []
    else
      if k < 59718 then
        if k = 59716 then [⟨2,0,3,0,2,1,3,3⟩] else []
      else
        if k = 59718 then [⟨1,3,0,2,0,2,3,3⟩,⟨2,0,3,1,0,2,3,3⟩,⟨3,0,0,1,3,2,2,3⟩] else []
  else
    if k < 59724 then
      if k < 59722 then
        if k = 59720 then [⟨2,2,0,0,2,3,2,3⟩,⟨3,0,0,2,1,3,2,3⟩] else []
      else
        if k = 59722 then [⟨2,2,0,0,3,1,3,3⟩,⟨3,0,0,2,2,1,3,3⟩,⟨3,0,1,0,2,3,2,3⟩] else []
    else
      if k < 59728 then
        if k = 59724 then [⟨3,0,1,0,3,1,3,3⟩] else []
      else
        if k = 59728 then [⟨2,2,1,0,0,3,3,3⟩] else []

def index1476Part106 (k : ℕ) : List Row :=
  if k < 60703 then
    if k < 60695 then
      if k < 59732 then
        if k = 59730 then [⟨3,1,0,0,2,2,3,3⟩] else []
      else
        if k = 59732 then [⟨3,1,0,1,0,3,3,3⟩] else []
    else
      if k < 60701 then
        if k = 60695 then [⟨0,0,2,3,3,3,2,1⟩] else []
      else
        if k = 60701 then [⟨0,0,3,2,3,2,3,1⟩] else []
  else
    if k < 60709 then
      if k < 60707 then
        if k = 60703 then [⟨0,0,3,2,3,3,1,2⟩,⟨0,0,3,3,1,3,3,1⟩] else []
      else
        if k = 60707 then [⟨0,0,3,3,2,2,2,2⟩] else []
    else
      if k < 60711 then
        if k = 60709 then [⟨0,1,3,0,3,3,3,1⟩,⟨0,2,0,3,2,3,3,1⟩] else []
      else
        if k = 60711 then [⟨0,0,3,3,3,1,1,3⟩] else []

def index1476Part107 (k : ℕ) : List Row :=
  if k < 60725 then
    if k < 60719 then
      if k < 60717 then
        if k = 60713 then [⟨0,1,2,2,3,3,0,3⟩,⟨0,2,0,3,3,2,2,2⟩] else []
      else
        if k = 60717 then [⟨1,0,1,3,3,3,0,3⟩] else []
    else
      if k < 60721 then
        if k = 60719 then [⟨0,1,2,3,3,0,2,3⟩,⟨0,2,2,0,3,3,2,2⟩] else []
      else
        if k = 60721 then [⟨0,3,0,1,3,3,2,2⟩,⟨1,0,3,0,3,3,2,2⟩] else []
  else
    if k < 60729 then
      if k < 60727 then
        if k = 60725 then [⟨0,1,3,3,0,2,2,3⟩,⟨0,2,2,2,0,3,3,2⟩,⟨0,3,0,2,2,2,3,2⟩] else []
      else
        if k = 60727 then [⟨0,1,3,3,1,0,3,3⟩,⟨0,2,3,0,1,3,3,2⟩,⟨0,3,0,2,2,3,1,3⟩,⟨0,3,1,0,3,2,3,2⟩,⟨1,0,3,2,0,3,3,2⟩,⟨2,0,0,2,3,3,2,2⟩] else []
    else
      if k < 60731 then
        if k = 60729 then [⟨0,3,0,2,3,1,2,3⟩,⟨0,3,1,0,3,3,1,3⟩] else []
      else
        if k = 60731 then [⟨0,2,2,2,2,0,3,3⟩,⟨0,2,3,0,2,2,2,3⟩,⟨0,3,0,3,1,2,2,3⟩,⟨2,0,0,3,2,2,3,2⟩] else []

def index1476Part108 (k : ℕ) : List Row :=
  if k < 60741 then
    if k < 60737 then
      if k < 60735 then
        if k = 60733 then [⟨0,2,2,3,0,1,3,3⟩,⟨0,2,3,1,0,3,2,3⟩,⟨1,0,3,2,2,0,3,3⟩,⟨2,0,0,3,2,3,1,3⟩] else []
      else
        if k = 60735 then [⟨0,3,1,1,3,0,3,3⟩,⟨0,3,1,2,0,3,2,3⟩,⟨1,0,3,3,0,1,3,3⟩,⟨2,0,0,3,3,1,2,3⟩] else []
    else
      if k < 60739 then
        if k = 60737 then [⟨0,3,2,0,1,3,2,3⟩,⟨2,0,2,0,2,3,3,2⟩] else []
      else
        if k = 60739 then [⟨0,3,2,0,2,1,3,3⟩,⟨1,2,0,2,3,0,3,3⟩,⟨1,2,0,3,0,3,2,3⟩] else []
  else
    if k < 60747 then
      if k < 60745 then
        if k = 60741 then [⟨0,3,2,1,0,2,3,3⟩,⟨2,0,1,2,3,0,3,3⟩,⟨2,0,1,3,0,3,2,3⟩,⟨2,0,2,0,3,2,2,3⟩] else []
      else
        if k = 60745 then [⟨1,3,0,0,2,3,2,3⟩] else []
    else
      if k < 60749 then
        if k = 60747 then [⟨1,3,0,0,3,1,3,3⟩,⟨2,0,2,2,0,2,3,3⟩] else []
      else
        if k = 60749 then [⟨2,0,3,0,1,2,3,3⟩,⟨2,1,0,3,0,2,3,3⟩] else []

def index1476Part109 (k : ℕ) : List Row :=
  if k < 60759 then
    if k < 60755 then
      if k < 60753 then
        if k = 60751 then [⟨3,0,0,1,2,3,2,3⟩] else []
      else
        if k = 60753 then [⟨1,3,1,0,0,3,3,3⟩,⟨3,0,0,1,3,1,3,3⟩] else []
    else
      if k < 60757 then
        if k = 60755 then [⟨2,1,2,0,0,3,3,3⟩,⟨2,2,0,0,2,2,3,3⟩,⟨3,0,0,2,1,2,3,3⟩] else []
      else
        if k = 60757 then [⟨2,2,0,1,0,3,3,3⟩,⟨3,0,1,0,2,2,3,3⟩] else []
  else
    if k < 61730 then
      if k < 60763 then
        if k = 60759 then [⟨3,0,1,1,0,3,3,3⟩] else []
      else
        if k = 60763 then [⟨3,1,0,0,1,3,3,3⟩] else []
    else
      if k < 61732 then
        if k = 61730 then [⟨0,0,2,3,3,2,3,1⟩] else []
      else
        if k = 61732 then [⟨0,0,2,3,3,3,1,2⟩] else []

def index1476Part110 (k : ℕ) : List Row :=
  if k < 61744 then
    if k < 61740 then
      if k < 61738 then
        if k = 61734 then [⟨0,0,3,2,2,3,3,1⟩] else []
      else
        if k = 61738 then [⟨0,0,3,2,3,2,2,2⟩] else []
    else
      if k < 61742 then
        if k = 61740 then [⟨0,0,3,3,1,3,2,2⟩,⟨0,2,0,2,3,3,3,1⟩] else []
      else
        if k = 61742 then [⟨0,0,3,3,2,1,3,2⟩,⟨0,1,1,3,3,3,0,3⟩] else []
  else
    if k < 61748 then
      if k < 61746 then
        if k = 61744 then [⟨0,0,3,3,2,2,1,3⟩] else []
      else
        if k = 61746 then [⟨0,1,3,0,3,3,2,2⟩,⟨0,2,0,3,2,3,2,2⟩] else []
    else
      if k < 61750 then
        if k = 61748 then [⟨0,2,0,3,3,1,3,2⟩] else []
      else
        if k = 61750 then [⟨0,2,0,3,3,2,1,3⟩] else []

def index1476Part111 (k : ℕ) : List Row :=
  if k < 61760 then
    if k < 61756 then
      if k < 61754 then
        if k = 61752 then [⟨0,1,3,2,0,3,3,2⟩] else []
      else
        if k = 61754 then [⟨0,2,1,3,0,3,3,2⟩,⟨0,2,2,0,3,2,3,2⟩] else []
    else
      if k < 61758 then
        if k = 61756 then [⟨0,2,2,0,3,3,1,3⟩,⟨0,3,0,1,3,2,3,2⟩,⟨1,0,2,3,0,3,3,2⟩,⟨1,0,3,0,3,2,3,2⟩] else []
      else
        if k = 61758 then [⟨0,1,3,2,2,0,3,3⟩,⟨0,3,0,1,3,3,1,3⟩,⟨0,3,0,2,1,3,3,2⟩,⟨1,0,3,0,3,3,1,3⟩] else []
  else
    if k < 61764 then
      if k < 61762 then
        if k = 61760 then [⟨0,1,3,3,0,1,3,3⟩,⟨0,2,1,3,2,0,3,3⟩,⟨0,3,1,0,2,3,3,2⟩] else []
      else
        if k = 61762 then [⟨0,2,2,1,3,0,3,3⟩,⟨0,2,2,2,0,3,2,3⟩,⟨0,3,0,2,2,2,2,3⟩,⟨1,0,2,3,2,0,3,3⟩,⟨2,0,0,2,3,2,3,2⟩] else []
    else
      if k < 61766 then
        if k = 61764 then [⟨0,2,3,0,1,3,2,3⟩,⟨0,3,1,0,3,2,2,3⟩,⟨1,0,3,1,3,0,3,3⟩,⟨1,0,3,2,0,3,2,3⟩,⟨2,0,0,2,3,3,1,3⟩,⟨2,0,0,3,1,3,3,2⟩] else []
      else
        if k = 61766 then [⟨0,2,3,0,2,1,3,3⟩,⟨0,3,0,3,1,1,3,3⟩] else []

def index1476Part112 (k : ℕ) : List Row :=
  if k < 61776 then
    if k < 61772 then
      if k < 61770 then
        if k = 61768 then [⟨0,2,3,1,0,2,3,3⟩,⟨2,0,0,3,2,2,2,3⟩] else []
      else
        if k = 61770 then [⟨0,3,1,2,0,2,3,3⟩,⟨2,1,0,0,3,3,3,2⟩] else []
    else
      if k < 61774 then
        if k = 61772 then [⟨0,3,2,0,1,2,3,3⟩] else []
      else
        if k = 61774 then [⟨1,2,0,3,0,2,3,3⟩,⟨2,0,2,0,2,3,2,3⟩] else []
  else
    if k < 61782 then
      if k < 61780 then
        if k = 61776 then [⟨2,0,1,3,0,2,3,3⟩,⟨2,0,2,0,3,1,3,3⟩] else []
      else
        if k = 61780 then [⟨1,2,2,0,0,3,3,3⟩,⟨1,3,0,0,2,2,3,3⟩] else []
    else
      if k < 61786 then
        if k = 61782 then [⟨1,3,0,1,0,3,3,3⟩] else []
      else
        if k = 61786 then [⟨3,0,0,1,2,2,3,3⟩] else []

def index1476Part113 (k : ℕ) : List Row :=
  if k < 62767 then
    if k < 62763 then
      if k < 61790 then
        if k = 61788 then [⟨2,2,0,0,1,3,3,3⟩] else []
      else
        if k = 61790 then [⟨3,0,1,0,1,3,3,3⟩] else []
    else
      if k < 62765 then
        if k = 62763 then [⟨0,0,2,3,2,3,3,1⟩] else []
      else
        if k = 62765 then [⟨0,0,3,1,3,3,3,1⟩] else []
  else
    if k < 62773 then
      if k < 62771 then
        if k = 62767 then [⟨0,0,2,3,3,2,2,2⟩] else []
      else
        if k = 62771 then [⟨0,0,3,2,2,3,2,2⟩,⟨1,0,0,3,3,3,3,1⟩] else []
    else
      if k < 62775 then
        if k = 62773 then [⟨0,0,3,2,3,1,3,2⟩] else []
      else
        if k = 62775 then [⟨0,0,3,2,3,2,1,3⟩,⟨0,0,3,3,1,2,3,2⟩] else []

def index1476Part114 (k : ℕ) : List Row :=
  if k < 62785 then
    if k < 62781 then
      if k < 62779 then
        if k = 62777 then [⟨0,0,3,3,1,3,1,3⟩,⟨0,2,0,2,3,3,2,2⟩] else []
      else
        if k = 62779 then [⟨0,0,3,3,2,1,2,3⟩] else []
    else
      if k < 62783 then
        if k = 62781 then [⟨0,1,2,3,0,3,3,2⟩,⟨0,1,3,0,3,2,3,2⟩,⟨0,2,0,3,2,2,3,2⟩] else []
      else
        if k = 62783 then [⟨0,1,3,0,3,3,1,3⟩,⟨0,2,0,3,2,3,1,3⟩] else []
  else
    if k < 62789 then
      if k < 62787 then
        if k = 62785 then [⟨0,2,0,3,3,1,2,3⟩] else []
      else
        if k = 62787 then [⟨0,1,2,3,2,0,3,3⟩,⟨0,2,2,0,2,3,3,2⟩] else []
    else
      if k < 62791 then
        if k = 62789 then [⟨0,1,3,1,3,0,3,3⟩,⟨0,1,3,2,0,3,2,3⟩,⟨0,3,0,1,2,3,3,2⟩,⟨1,0,3,0,2,3,3,2⟩] else []
      else
        if k = 62791 then [⟨0,2,1,2,3,0,3,3⟩,⟨0,2,1,3,0,3,2,3⟩,⟨0,2,2,0,3,2,2,3⟩] else []

def index1476Part115 (k : ℕ) : List Row :=
  if k < 62801 then
    if k < 62797 then
      if k < 62795 then
        if k = 62793 then [⟨0,3,0,1,3,2,2,3⟩,⟨1,0,2,2,3,0,3,3⟩,⟨1,0,2,3,0,3,2,3⟩,⟨1,0,3,0,3,2,2,3⟩] else []
      else
        if k = 62795 then [⟨0,3,0,2,1,3,2,3⟩,⟨1,1,0,3,3,0,3,3⟩,⟨1,2,0,0,3,3,3,2⟩,⟨2,0,0,2,2,3,3,2⟩] else []
    else
      if k < 62799 then
        if k = 62797 then [⟨0,2,2,2,0,2,3,3⟩,⟨0,3,0,2,2,1,3,3⟩,⟨0,3,1,0,2,3,2,3⟩,⟨2,0,1,0,3,3,3,2⟩] else []
      else
        if k = 62799 then [⟨0,2,3,0,1,2,3,3⟩,⟨0,3,1,0,3,1,3,3⟩,⟨1,0,3,2,0,2,3,3⟩,⟨2,0,0,2,3,2,2,3⟩] else []
  else
    if k < 62807 then
      if k < 62803 then
        if k = 62801 then [⟨2,0,0,3,1,3,2,3⟩] else []
      else
        if k = 62803 then [⟨2,0,0,3,2,1,3,3⟩] else []
    else
      if k < 62809 then
        if k = 62807 then [⟨1,1,3,0,0,3,3,3⟩,⟨2,1,0,0,3,3,2,3⟩] else []
      else
        if k = 62809 then [⟨2,0,2,0,2,2,3,3⟩] else []

def index1476Part116 (k : ℕ) : List Row :=
  if k < 63796 then
    if k < 62819 then
      if k < 62813 then
        if k = 62811 then [⟨2,0,2,1,0,3,3,3⟩] else []
      else
        if k = 62813 then [⟨1,3,0,0,1,3,3,3⟩,⟨2,1,0,2,0,3,3,3⟩] else []
    else
      if k < 63794 then
        if k = 62819 then [⟨3,0,0,1,1,3,3,3⟩] else []
      else
        if k = 63794 then [⟨0,0,2,2,3,3,3,1⟩] else []
  else
    if k < 63802 then
      if k < 63800 then
        if k = 63796 then [⟨0,1,0,3,3,3,3,1⟩] else []
      else
        if k = 63800 then [⟨0,0,2,3,2,3,2,2⟩] else []
    else
      if k < 63804 then
        if k = 63802 then [⟨0,0,2,3,3,1,3,2⟩,⟨0,0,3,1,3,3,2,2⟩] else []
      else
        if k = 63804 then [⟨0,0,2,3,3,2,1,3⟩] else []

def index1476Part117 (k : ℕ) : List Row :=
  if k < 63814 then
    if k < 63810 then
      if k < 63808 then
        if k = 63806 then [⟨0,0,3,2,2,2,3,2⟩] else []
      else
        if k = 63808 then [⟨0,0,3,2,2,3,1,3⟩,⟨1,0,0,3,3,3,2,2⟩] else []
    else
      if k < 63812 then
        if k = 63810 then [⟨0,0,3,2,3,1,2,3⟩] else []
      else
        if k = 63812 then [⟨0,0,3,3,1,2,2,3⟩,⟨0,2,0,2,3,2,3,2⟩] else []
  else
    if k < 63822 then
      if k < 63818 then
        if k = 63814 then [⟨0,1,3,0,2,3,3,2⟩,⟨0,2,0,2,3,3,1,3⟩,⟨0,2,0,3,1,3,3,2⟩] else []
      else
        if k = 63818 then [⟨0,1,2,2,3,0,3,3⟩,⟨0,1,2,3,0,3,2,3⟩,⟨0,1,3,0,3,2,2,3⟩,⟨0,2,0,3,2,2,2,3⟩] else []
    else
      if k < 63824 then
        if k = 63822 then [⟨1,0,1,3,3,0,3,3⟩] else []
      else
        if k = 63824 then [⟨0,1,3,2,0,2,3,3⟩,⟨0,2,2,0,2,3,2,3⟩] else []

def index1476Part118 (k : ℕ) : List Row :=
  if k < 63834 then
    if k < 63830 then
      if k < 63828 then
        if k = 63826 then [⟨0,2,1,3,0,2,3,3⟩,⟨0,2,2,0,3,1,3,3⟩,⟨0,3,0,1,2,3,2,3⟩,⟨1,0,3,0,2,3,2,3⟩,⟨2,0,0,1,3,3,3,2⟩] else []
      else
        if k = 63828 then [⟨0,3,0,1,3,1,3,3⟩,⟨1,0,2,3,0,2,3,3⟩,⟨1,0,3,0,3,1,3,3⟩] else []
    else
      if k < 63832 then
        if k = 63830 then [⟨0,3,0,2,1,2,3,3⟩] else []
      else
        if k = 63832 then [⟨0,3,1,0,2,2,3,3⟩,⟨1,2,0,0,3,3,2,3⟩,⟨2,0,0,2,2,3,2,3⟩] else []
  else
    if k < 63838 then
      if k < 63836 then
        if k = 63834 then [⟨0,3,1,1,0,3,3,3⟩,⟨2,0,0,2,3,1,3,3⟩,⟨2,0,1,0,3,3,2,3⟩] else []
      else
        if k = 63836 then [⟨2,0,0,3,1,2,3,3⟩] else []
    else
      if k < 63840 then
        if k = 63838 then [⟨1,2,0,2,0,3,3,3⟩] else []
      else
        if k = 63840 then [⟨2,0,1,2,0,3,3,3⟩] else []

def index1476Part119 (k : ℕ) : List Row :=
  if k < 64835 then
    if k < 64831 then
      if k < 64823 then
        if k = 63842 then [⟨2,0,2,0,1,3,3,3⟩,⟨2,1,0,0,3,2,3,3⟩] else []
      else
        if k = 64823 then [⟨0,0,1,3,3,3,3,1⟩] else []
    else
      if k < 64833 then
        if k = 64831 then [⟨0,0,2,2,3,3,2,2⟩] else []
      else
        if k = 64833 then [⟨0,1,0,3,3,3,2,2⟩] else []
  else
    if k < 64839 then
      if k < 64837 then
        if k = 64835 then [⟨0,0,2,3,2,2,3,2⟩] else []
      else
        if k = 64837 then [⟨0,0,2,3,2,3,1,3⟩,⟨0,0,3,1,3,2,3,2⟩] else []
    else
      if k < 64843 then
        if k = 64839 then [⟨0,0,2,3,3,1,2,3⟩,⟨0,0,3,1,3,3,1,3⟩,⟨0,0,3,2,1,3,3,2⟩] else []
      else
        if k = 64843 then [⟨0,0,3,2,2,2,2,3⟩,⟨1,0,0,3,3,2,3,2⟩] else []

def index1476Part120 (k : ℕ) : List Row :=
  if k < 64853 then
    if k < 64849 then
      if k < 64847 then
        if k = 64845 then [⟨0,2,0,2,2,3,3,2⟩,⟨1,0,0,3,3,3,1,3⟩] else []
      else
        if k = 64847 then [⟨0,0,3,3,1,1,3,3⟩,⟨0,1,1,3,3,0,3,3⟩,⟨0,2,1,0,3,3,3,2⟩] else []
    else
      if k < 64851 then
        if k = 64849 then [⟨0,2,0,2,3,2,2,3⟩,⟨1,0,2,0,3,3,3,2⟩] else []
      else
        if k = 64851 then [⟨0,1,3,0,2,3,2,3⟩,⟨0,2,0,3,1,3,2,3⟩] else []
  else
    if k < 64861 then
      if k < 64859 then
        if k = 64853 then [⟨0,1,2,3,0,2,3,3⟩,⟨0,1,3,0,3,1,3,3⟩,⟨0,2,0,3,2,1,3,3⟩] else []
      else
        if k = 64859 then [⟨0,2,2,0,2,2,3,3⟩] else []
    else
      if k < 64863 then
        if k = 64861 then [⟨0,2,2,1,0,3,3,3⟩,⟨0,3,0,1,2,2,3,3⟩,⟨1,0,3,0,2,2,3,3⟩] else []
      else
        if k = 64863 then [⟨1,0,3,1,0,3,3,3⟩,⟨2,0,0,1,3,3,2,3⟩] else []

def index1476Part121 (k : ℕ) : List Row :=
  if k < 65860 then
    if k < 64869 then
      if k < 64867 then
        if k = 64865 then [⟨0,3,1,0,1,3,3,3⟩] else []
      else
        if k = 64867 then [⟨1,2,0,0,3,2,3,3⟩,⟨2,0,0,2,2,2,3,3⟩] else []
    else
      if k < 64875 then
        if k = 64869 then [⟨2,0,1,0,3,2,3,3⟩] else []
      else
        if k = 64875 then [⟨2,1,0,0,2,3,3,3⟩] else []
  else
    if k < 65868 then
      if k < 65866 then
        if k = 65860 then [⟨0,0,1,3,3,3,2,2⟩] else []
      else
        if k = 65866 then [⟨0,0,2,2,3,2,3,2⟩] else []
    else
      if k < 65870 then
        if k = 65868 then [⟨0,0,2,2,3,3,1,3⟩,⟨0,0,2,3,1,3,3,2⟩,⟨0,1,0,3,3,2,3,2⟩] else []
      else
        if k = 65870 then [⟨0,0,3,1,2,3,3,2⟩,⟨0,1,0,3,3,3,1,3⟩] else []

def index1476Part122 (k : ℕ) : List Row :=
  if k < 65880 then
    if k < 65876 then
      if k < 65874 then
        if k = 65872 then [⟨0,0,2,3,2,2,2,3⟩] else []
      else
        if k = 65874 then [⟨0,0,3,1,3,2,2,3⟩,⟨0,1,2,0,3,3,3,2⟩] else []
    else
      if k < 65878 then
        if k = 65876 then [⟨0,0,3,2,1,3,2,3⟩,⟨0,2,0,1,3,3,3,2⟩,⟨1,0,0,3,2,3,3,2⟩] else []
      else
        if k = 65878 then [⟨0,0,3,2,2,1,3,3⟩] else []
  else
    if k < 65884 then
      if k < 65882 then
        if k = 65880 then [⟨1,0,0,3,3,2,2,3⟩] else []
      else
        if k = 65882 then [⟨0,2,0,2,2,3,2,3⟩] else []
    else
      if k < 65886 then
        if k = 65884 then [⟨0,2,0,2,3,1,3,3⟩,⟨0,2,1,0,3,3,2,3⟩] else []
      else
        if k = 65886 then [⟨0,1,3,0,2,2,3,3⟩,⟨0,2,0,3,1,2,3,3⟩,⟨1,0,2,0,3,3,2,3⟩] else []

def index1476Part123 (k : ℕ) : List Row :=
  if k < 65898 then
    if k < 65892 then
      if k < 65890 then
        if k = 65888 then [⟨0,1,3,1,0,3,3,3⟩] else []
      else
        if k = 65890 then [⟨0,2,1,2,0,3,3,3⟩] else []
    else
      if k < 65894 then
        if k = 65892 then [⟨0,2,2,0,1,3,3,3⟩,⟨1,0,2,2,0,3,3,3⟩] else []
      else
        if k = 65894 then [⟨0,3,0,1,1,3,3,3⟩,⟨1,0,3,0,1,3,3,3⟩,⟨1,1,0,3,0,3,3,3⟩] else []
  else
    if k < 65902 then
      if k < 65900 then
        if k = 65898 then [⟨2,0,0,1,3,2,3,3⟩] else []
      else
        if k = 65900 then [⟨1,2,0,0,2,3,3,3⟩,⟨2,0,0,2,1,3,3,3⟩] else []
    else
      if k < 66895 then
        if k = 65902 then [⟨2,0,1,0,2,3,3,3⟩] else []
      else
        if k = 66895 then [⟨0,0,1,3,3,2,3,2⟩] else []

def index1476Part124 (k : ℕ) : List Row :=
  if k < 66905 then
    if k < 66901 then
      if k < 66899 then
        if k = 66897 then [⟨0,0,1,3,3,3,1,3⟩] else []
      else
        if k = 66899 then [⟨0,0,2,2,2,3,3,2⟩] else []
    else
      if k < 66903 then
        if k = 66901 then [⟨0,1,0,3,2,3,3,2⟩] else []
      else
        if k = 66903 then [⟨0,0,2,2,3,2,2,3⟩] else []
  else
    if k < 66909 then
      if k < 66907 then
        if k = 66905 then [⟨0,0,2,3,1,3,2,3⟩,⟨0,1,0,3,3,2,2,3⟩] else []
      else
        if k = 66907 then [⟨0,0,2,3,2,1,3,3⟩,⟨0,0,3,1,2,3,2,3⟩,⟨1,0,0,2,3,3,3,2⟩] else []
    else
      if k < 66911 then
        if k = 66909 then [⟨0,0,3,1,3,1,3,3⟩] else []
      else
        if k = 66911 then [⟨0,0,3,2,1,2,3,3⟩,⟨0,1,2,0,3,3,2,3⟩] else []

def index1476Part125 (k : ℕ) : List Row :=
  if k < 66921 then
    if k < 66917 then
      if k < 66915 then
        if k = 66913 then [⟨0,2,0,1,3,3,2,3⟩,⟨1,0,0,3,2,3,2,3⟩] else []
      else
        if k = 66915 then [⟨1,0,0,3,3,1,3,3⟩] else []
    else
      if k < 66919 then
        if k = 66917 then [⟨0,1,2,2,0,3,3,3⟩,⟨0,2,0,2,2,2,3,3⟩] else []
      else
        if k = 66919 then [⟨0,1,3,0,1,3,3,3⟩,⟨0,2,1,0,3,2,3,3⟩] else []
  else
    if k < 67928 then
      if k < 66931 then
        if k = 66921 then [⟨1,0,1,3,0,3,3,3⟩,⟨1,0,2,0,3,2,3,3⟩] else []
      else
        if k = 66931 then [⟨2,0,0,1,2,3,3,3⟩] else []
    else
      if k < 67930 then
        if k = 67928 then [⟨0,0,1,3,2,3,3,2⟩] else []
      else
        if k = 67930 then [⟨0,0,2,1,3,3,3,2⟩] else []

def index1476Part126 (k : ℕ) : List Row :=
  if k < 67942 then
    if k < 67938 then
      if k < 67936 then
        if k = 67932 then [⟨0,0,1,3,3,2,2,3⟩,⟨0,1,0,2,3,3,3,2⟩] else []
      else
        if k = 67936 then [⟨0,0,2,2,2,3,2,3⟩] else []
    else
      if k < 67940 then
        if k = 67938 then [⟨0,0,2,2,3,1,3,3⟩,⟨0,1,0,3,2,3,2,3⟩] else []
      else
        if k = 67940 then [⟨0,0,2,3,1,2,3,3⟩,⟨0,1,0,3,3,1,3,3⟩] else []
  else
    if k < 67946 then
      if k < 67944 then
        if k = 67942 then [⟨0,0,3,1,2,2,3,3⟩] else []
      else
        if k = 67944 then [⟨1,0,0,2,3,3,2,3⟩] else []
    else
      if k < 67948 then
        if k = 67946 then [⟨0,1,1,3,0,3,3,3⟩,⟨0,1,2,0,3,2,3,3⟩] else []
      else
        if k = 67948 then [⟨0,2,0,1,3,2,3,3⟩,⟨1,0,0,3,2,2,3,3⟩] else []

def index1476Part127 (k : ℕ) : List Row :=
  if k < 68965 then
    if k < 67954 then
      if k < 67952 then
        if k = 67950 then [⟨0,2,0,2,1,3,3,3⟩] else []
      else
        if k = 67952 then [⟨0,2,1,0,2,3,3,3⟩] else []
    else
      if k < 68959 then
        if k = 67954 then [⟨1,0,2,0,2,3,3,3⟩] else []
      else
        if k = 68959 then [⟨0,0,1,2,3,3,3,2⟩] else []
  else
    if k < 68969 then
      if k < 68967 then
        if k = 68965 then [⟨0,0,1,3,2,3,2,3⟩] else []
      else
        if k = 68967 then [⟨0,0,1,3,3,1,3,3⟩,⟨0,0,2,1,3,3,2,3⟩] else []
    else
      if k < 68971 then
        if k = 68969 then [⟨0,1,0,2,3,3,2,3⟩] else []
      else
        if k = 68971 then [⟨0,0,2,2,2,2,3,3⟩] else []

def index1476Part128 (k : ℕ) : List Row :=
  if k < 68987 then
    if k < 68979 then
      if k < 68975 then
        if k = 68973 then [⟨0,1,0,3,2,2,3,3⟩] else []
      else
        if k = 68975 then [⟨0,0,3,1,1,3,3,3⟩] else []
    else
      if k < 68981 then
        if k = 68979 then [⟨0,1,2,0,2,3,3,3⟩,⟨1,0,0,2,3,2,3,3⟩] else []
      else
        if k = 68981 then [⟨0,2,0,1,2,3,3,3⟩,⟨1,0,0,3,1,3,3,3⟩] else []
  else
    if k < 70000 then
      if k < 69996 then
        if k = 68987 then [⟨1,1,0,0,3,3,3,3⟩] else []
      else
        if k = 69996 then [⟨0,0,1,2,3,3,2,3⟩] else []
    else
      if k < 70002 then
        if k = 70000 then [⟨0,0,1,3,2,2,3,3⟩] else []
      else
        if k = 70002 then [⟨0,0,2,1,3,2,3,3⟩] else []

def index1476Part129 (k : ℕ) : List Row :=
  if k < 71031 then
    if k < 70012 then
      if k < 70006 then
        if k = 70004 then [⟨0,0,2,2,1,3,3,3⟩,⟨0,1,0,2,3,2,3,3⟩] else []
      else
        if k = 70006 then [⟨0,1,0,3,1,3,3,3⟩] else []
    else
      if k < 70014 then
        if k = 70012 then [⟨1,0,0,2,2,3,3,3⟩] else []
      else
        if k = 70014 then [⟨1,0,1,0,3,3,3,3⟩] else []
  else
    if k < 71035 then
      if k < 71033 then
        if k = 71031 then [⟨0,0,1,2,3,2,3,3⟩] else []
      else
        if k = 71033 then [⟨0,0,1,3,1,3,3,3⟩] else []
    else
      if k < 71037 then
        if k = 71035 then [⟨0,0,2,1,2,3,3,3⟩] else []
      else
        if k = 71037 then [⟨0,1,0,2,2,3,3,3⟩] else []

def index1476Part130 (k : ℕ) : List Row :=
  if k < 72064 then
    if k < 71043 then
      if k = 71039 then [⟨0,1,1,0,3,3,3,3⟩] else []
    else
      if k = 71043 then [⟨1,0,0,1,3,3,3,3⟩] else []
  else
    if k < 72068 then
      if k = 72064 then [⟨0,0,1,2,2,3,3,3⟩] else []
    else
      if k < 73095 then
        if k = 72068 then [⟨0,1,0,1,3,3,3,3⟩] else []
      else
        if k = 73095 then [⟨0,0,1,1,3,3,3,3⟩] else []

def index1476 (k : ℕ) : List Row :=
  if k < 50419 then
    if k < 43168 then
      if k < 38049 then
        if k < 34954 then
          if k < 32888 then
            if k < 31843 then
              if k < 29803 then
                index1476Part0 k
              else
                index1476Part1 k
            else
              if k < 31865 then
                index1476Part2 k
              else
                index1476Part3 k
          else
            if k < 33921 then
              if k < 33905 then
                index1476Part4 k
              else
                index1476Part5 k
            else
              if k < 34938 then
                index1476Part6 k
              else
                index1476Part7 k
        else
          if k < 36998 then
            if k < 35977 then
              if k < 34972 then
                index1476Part8 k
              else
                index1476Part9 k
            else
              if k < 35997 then
                index1476Part10 k
              else
                index1476Part11 k
          else
            if k < 37034 then
              if k < 37018 then
                index1476Part12 k
              else
                index1476Part13 k
            else
              if k < 38033 then
                index1476Part14 k
              else
                index1476Part15 k
      else
        if k < 40137 then
          if k < 39092 then
            if k < 39060 then
              if k < 38067 then
                index1476Part16 k
              else
                index1476Part17 k
            else
              if k < 39076 then
                index1476Part18 k
              else
                index1476Part19 k
          else
            if k < 40101 then
              if k < 40081 then
                index1476Part20 k
              else
                index1476Part21 k
            else
              if k < 40119 then
                index1476Part22 k
              else
                index1476Part23 k
        else
          if k < 41172 then
            if k < 41138 then
              if k < 41120 then
                index1476Part24 k
              else
                index1476Part25 k
            else
              if k < 41154 then
                index1476Part26 k
              else
                index1476Part27 k
          else
            if k < 42173 then
              if k < 42157 then
                index1476Part28 k
              else
                index1476Part29 k
            else
              if k < 42189 then
                index1476Part30 k
              else
                index1476Part31 k
    else
      if k < 46325 then
        if k < 45240 then
          if k < 44207 then
            if k < 43214 then
              if k < 43196 then
                index1476Part32 k
              else
                index1476Part33 k
            else
              if k < 43230 then
                index1476Part34 k
              else
                index1476Part35 k
          else
            if k < 44247 then
              if k < 44231 then
                index1476Part36 k
              else
                index1476Part37 k
            else
              if k < 44263 then
                index1476Part38 k
              else
                index1476Part39 k
        else
          if k < 46261 then
            if k < 45272 then
              if k < 45256 then
                index1476Part40 k
              else
                index1476Part41 k
            else
              if k < 45288 then
                index1476Part42 k
              else
                index1476Part43 k
          else
            if k < 46293 then
              if k < 46277 then
                index1476Part44 k
              else
                index1476Part45 k
            else
              if k < 46309 then
                index1476Part46 k
              else
                index1476Part47 k
      else
        if k < 48365 then
          if k < 47346 then
            if k < 47314 then
              if k < 47298 then
                index1476Part48 k
              else
                index1476Part49 k
            else
              if k < 47330 then
                index1476Part50 k
              else
                index1476Part51 k
          else
            if k < 48333 then
              if k < 47362 then
                index1476Part52 k
              else
                index1476Part53 k
            else
              if k < 48349 then
                index1476Part54 k
              else
                index1476Part55 k
        else
          if k < 49382 then
            if k < 49348 then
              if k < 48381 then
                index1476Part56 k
              else
                index1476Part57 k
            else
              if k < 49366 then
                index1476Part58 k
              else
                index1476Part59 k
          else
            if k < 49414 then
              if k < 49398 then
                index1476Part60 k
              else
                index1476Part61 k
            else
              if k < 50375 then
                index1476Part62 k
              else
                if k < 50399 then
                  index1476Part63 k
                else
                  index1476Part64 k
  else
    if k < 57660 then
      if k < 53532 then
        if k < 52449 then
          if k < 51434 then
            if k < 50453 then
              if k < 50437 then
                index1476Part65 k
              else
                index1476Part66 k
            else
              if k < 51418 then
                index1476Part67 k
              else
                index1476Part68 k
          else
            if k < 51466 then
              if k < 51450 then
                index1476Part69 k
              else
                index1476Part70 k
            else
              if k < 51482 then
                index1476Part71 k
              else
                index1476Part72 k
        else
          if k < 52513 then
            if k < 52481 then
              if k < 52465 then
                index1476Part73 k
              else
                index1476Part74 k
            else
              if k < 52497 then
                index1476Part75 k
              else
                index1476Part76 k
          else
            if k < 53500 then
              if k < 53484 then
                index1476Part77 k
              else
                index1476Part78 k
            else
              if k < 53516 then
                index1476Part79 k
              else
                index1476Part80 k
      else
        if k < 55576 then
          if k < 54553 then
            if k < 54521 then
              if k < 53548 then
                index1476Part81 k
              else
                index1476Part82 k
            else
              if k < 54537 then
                index1476Part83 k
              else
                index1476Part84 k
          else
            if k < 55544 then
              if k < 54569 then
                index1476Part85 k
              else
                index1476Part86 k
            else
              if k < 55560 then
                index1476Part87 k
              else
                index1476Part88 k
        else
          if k < 56605 then
            if k < 55610 then
              if k < 55592 then
                index1476Part89 k
              else
                index1476Part90 k
            else
              if k < 56585 then
                index1476Part91 k
              else
                index1476Part92 k
          else
            if k < 56637 then
              if k < 56621 then
                index1476Part93 k
              else
                index1476Part94 k
            else
              if k < 57626 then
                index1476Part95 k
              else
                if k < 57644 then
                  index1476Part96 k
                else
                  index1476Part97 k
    else
      if k < 62777 then
        if k < 59730 then
          if k < 58695 then
            if k < 58663 then
              if k < 58639 then
                index1476Part98 k
              else
                index1476Part99 k
            else
              if k < 58679 then
                index1476Part100 k
              else
                index1476Part101 k
          else
            if k < 59696 then
              if k < 59678 then
                index1476Part102 k
              else
                index1476Part103 k
            else
              if k < 59712 then
                index1476Part104 k
              else
                index1476Part105 k
        else
          if k < 61734 then
            if k < 60733 then
              if k < 60713 then
                index1476Part106 k
              else
                index1476Part107 k
            else
              if k < 60751 then
                index1476Part108 k
              else
                index1476Part109 k
          else
            if k < 61768 then
              if k < 61752 then
                index1476Part110 k
              else
                index1476Part111 k
            else
              if k < 61788 then
                index1476Part112 k
              else
                index1476Part113 k
      else
        if k < 65872 then
          if k < 63826 then
            if k < 62811 then
              if k < 62793 then
                index1476Part114 k
              else
                index1476Part115 k
            else
              if k < 63806 then
                index1476Part116 k
              else
                index1476Part117 k
          else
            if k < 64845 then
              if k < 63842 then
                index1476Part118 k
              else
                index1476Part119 k
            else
              if k < 64865 then
                index1476Part120 k
              else
                index1476Part121 k
        else
          if k < 67932 then
            if k < 66897 then
              if k < 65888 then
                index1476Part122 k
              else
                index1476Part123 k
            else
              if k < 66913 then
                index1476Part124 k
              else
                index1476Part125 k
          else
            if k < 68973 then
              if k < 67950 then
                index1476Part126 k
              else
                index1476Part127 k
            else
              if k < 70004 then
                index1476Part128 k
              else
                if k < 71039 then
                  index1476Part129 k
                else
                  index1476Part130 k

private theorem coverage :
    (rowList 14 7 6 0).all (fun r => (index1476 (200000 * weight 14 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1476 {r : Row} (h : OnRow 14 7 6 0 r) :
    r ∈ index1476 (200000 * weight 14 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
