module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 14, row 7 with 4 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1474Part0 (k : ℕ) : List Row :=
  if k < 22580 then
    if k < 21551 then
      if k < 20526 then
        if k = 19499 then [⟨4,4,3,3,0,0,0,0⟩] else []
      else
        if k = 20526 then [⟨4,3,4,3,0,0,0,0⟩] else []
    else
      if k < 21555 then
        if k = 21551 then [⟨3,4,4,3,0,0,0,0⟩] else []
      else
        if k = 21555 then [⟨4,3,3,4,0,0,0,0⟩] else []
  else
    if k < 23607 then
      if k < 22592 then
        if k = 22580 then [⟨3,4,3,4,0,0,0,0⟩] else []
      else
        if k = 22592 then [⟨4,4,3,0,3,0,0,0⟩] else []
    else
      if k < 23619 then
        if k = 23607 then [⟨3,3,4,4,0,0,0,0⟩] else []
      else
        if k = 23619 then [⟨4,3,4,0,3,0,0,0⟩] else []

def index1474Part1 (k : ℕ) : List Row :=
  if k < 26718 then
    if k < 25691 then
      if k < 25679 then
        if k = 24644 then [⟨3,4,4,0,3,0,0,0⟩] else []
      else
        if k = 25679 then [⟨4,3,3,0,4,0,0,0⟩,⟨4,4,0,3,3,0,0,0⟩] else []
    else
      if k < 26704 then
        if k = 25691 then [⟨4,4,3,0,0,3,0,0⟩] else []
      else
        if k = 26704 then [⟨3,4,3,0,4,0,0,0⟩] else []
  else
    if k < 27735 then
      if k < 27731 then
        if k = 26718 then [⟨4,3,4,0,0,3,0,0⟩] else []
      else
        if k = 27731 then [⟨3,3,4,0,4,0,0,0⟩] else []
    else
      if k < 27743 then
        if k = 27735 then [⟨4,3,0,4,3,0,0,0⟩] else []
      else
        if k = 27743 then [⟨3,4,4,0,0,3,0,0⟩] else []

def index1474Part2 (k : ℕ) : List Row :=
  if k < 29787 then
    if k < 28778 then
      if k < 28766 then
        if k = 28760 then [⟨3,4,0,4,3,0,0,0⟩] else []
      else
        if k = 28766 then [⟨4,3,0,3,4,0,0,0⟩] else []
    else
      if k < 28796 then
        if k = 28778 then [⟨4,4,0,3,0,3,0,0⟩] else []
      else
        if k = 28796 then [⟨4,4,3,0,0,0,3,0⟩] else []
  else
    if k < 29811 then
      if k < 29791 then
        if k = 29787 then [⟨4,0,4,3,3,0,0,0⟩] else []
      else
        if k = 29791 then [⟨3,4,0,3,4,0,0,0⟩] else []
    else
      if k < 29823 then
        if k = 29811 then [⟨4,3,3,0,0,4,0,0⟩] else []
      else
        if k = 29823 then [⟨4,3,4,0,0,0,3,0⟩] else []

def index1474Part3 (k : ℕ) : List Row :=
  if k < 31847 then
    if k < 30836 then
      if k < 30834 then
        if k = 30816 then [⟨4,0,3,4,3,0,0,0⟩] else []
      else
        if k = 30834 then [⟨4,3,0,4,0,3,0,0⟩] else []
    else
      if k < 30848 then
        if k = 30836 then [⟨3,4,3,0,0,4,0,0⟩] else []
      else
        if k = 30848 then [⟨3,4,4,0,0,0,3,0⟩] else []
  else
    if k < 31863 then
      if k < 31859 then
        if k = 31847 then [⟨3,3,0,4,4,0,0,0⟩,⟨4,0,3,3,4,0,0,0⟩] else []
      else
        if k = 31859 then [⟨3,4,0,4,0,3,0,0⟩] else []
    else
      if k < 31871 then
        if k = 31863 then [⟨3,3,4,0,0,4,0,0⟩] else []
      else
        if k = 31871 then [⟨4,4,0,0,3,3,0,0⟩] else []

def index1474Part4 (k : ℕ) : List Row :=
  if k < 32898 then
    if k < 32868 then
      if k < 31907 then
        if k = 31883 then [⟨4,4,0,3,0,0,3,0⟩] else []
      else
        if k = 31907 then [⟨4,4,3,0,0,0,0,3⟩] else []
    else
      if k < 32886 then
        if k = 32868 then [⟨3,0,4,4,3,0,0,0⟩] else []
      else
        if k = 32886 then [⟨4,0,4,3,0,3,0,0⟩] else []
  else
    if k < 33887 then
      if k < 32934 then
        if k = 32898 then [⟨4,3,0,3,0,4,0,0⟩] else []
      else
        if k = 32934 then [⟨4,3,4,0,0,0,0,3⟩] else []
    else
      if k < 33899 then
        if k = 33887 then [⟨0,4,4,3,3,0,0,0⟩] else []
      else
        if k = 33899 then [⟨3,0,4,3,4,0,0,0⟩] else []

def index1474Part5 (k : ℕ) : List Row :=
  if k < 33959 then
    if k < 33939 then
      if k < 33923 then
        if k = 33915 then [⟨4,0,3,4,0,3,0,0⟩] else []
      else
        if k = 33923 then [⟨3,4,0,3,0,4,0,0⟩] else []
    else
      if k < 33951 then
        if k = 33939 then [⟨4,3,0,4,0,0,3,0⟩] else []
      else
        if k = 33951 then [⟨4,3,3,0,0,0,4,0⟩] else []
  else
    if k < 34928 then
      if k < 34916 then
        if k = 33959 then [⟨3,4,4,0,0,0,0,3⟩] else []
      else
        if k = 34916 then [⟨0,4,3,4,3,0,0,0⟩] else []
    else
      if k < 34958 then
        if k = 34928 then [⟨3,0,3,4,4,0,0,0⟩] else []
      else
        if k = 34958 then [⟨4,3,0,0,4,3,0,0⟩] else []

def index1474Part6 (k : ℕ) : List Row :=
  if k < 35947 then
    if k < 34994 then
      if k < 34976 then
        if k = 34964 then [⟨3,4,0,4,0,0,3,0⟩] else []
      else
        if k = 34976 then [⟨3,4,3,0,0,0,4,0⟩,⟨4,4,0,0,3,0,3,0⟩] else []
    else
      if k < 35943 then
        if k = 34994 then [⟨4,4,0,3,0,0,0,3⟩] else []
      else
        if k = 35943 then [⟨0,3,4,4,3,0,0,0⟩] else []
  else
    if k < 35979 then
      if k < 35967 then
        if k = 35947 then [⟨0,4,3,3,4,0,0,0⟩] else []
      else
        if k = 35967 then [⟨3,0,4,4,0,3,0,0⟩] else []
    else
      if k < 35983 then
        if k = 35979 then [⟨3,3,0,4,0,4,0,0⟩,⟨4,0,3,3,0,4,0,0⟩,⟨4,0,4,0,3,3,0,0⟩] else []
      else
        if k = 35983 then [⟨3,4,0,0,4,3,0,0⟩] else []

def index1474Part7 (k : ℕ) : List Row :=
  if k < 37016 then
    if k < 36974 then
      if k < 36003 then
        if k = 35991 then [⟨4,0,4,3,0,0,3,0⟩,⟨4,3,0,0,3,4,0,0⟩] else []
      else
        if k = 36003 then [⟨3,3,4,0,0,0,4,0⟩] else []
    else
      if k < 36986 then
        if k = 36974 then [⟨0,3,4,3,4,0,0,0⟩] else []
      else
        if k = 36986 then [⟨0,4,4,3,0,3,0,0⟩] else []
  else
    if k < 37038 then
      if k < 37020 then
        if k = 37016 then [⟨3,4,0,0,3,4,0,0⟩] else []
      else
        if k = 37020 then [⟨4,0,3,4,0,0,3,0⟩] else []
    else
      if k < 37050 then
        if k = 37038 then [⟨4,3,0,3,0,0,4,0⟩] else []
      else
        if k = 37050 then [⟨4,3,0,4,0,0,0,3⟩] else []

def index1474Part8 (k : ℕ) : List Row :=
  if k < 38063 then
    if k < 38031 then
      if k < 38015 then
        if k = 38003 then [⟨0,3,3,4,4,0,0,0⟩] else []
      else
        if k = 38015 then [⟨0,4,3,4,0,3,0,0⟩] else []
    else
      if k < 38039 then
        if k = 38031 then [⟨3,0,4,3,0,4,0,0⟩] else []
      else
        if k = 38039 then [⟨4,0,3,0,4,3,0,0⟩] else []
  else
    if k < 38087 then
      if k < 38075 then
        if k = 38063 then [⟨3,4,0,3,0,0,4,0⟩,⟨4,3,0,0,4,0,3,0⟩] else []
      else
        if k = 38075 then [⟨3,4,0,4,0,0,0,3⟩,⟨4,4,0,0,0,3,3,0⟩] else []
    else
      if k < 38099 then
        if k = 38087 then [⟨4,4,0,0,3,0,0,3⟩] else []
      else
        if k = 38099 then [⟨4,3,3,0,0,0,0,4⟩] else []

def index1474Part9 (k : ℕ) : List Row :=
  if k < 39088 then
    if k < 39072 then
      if k < 39060 then
        if k = 39042 then [⟨0,3,4,4,0,3,0,0⟩] else []
      else
        if k = 39060 then [⟨3,0,3,4,0,4,0,0⟩] else []
    else
      if k < 39084 then
        if k = 39072 then [⟨3,0,4,4,0,0,3,0⟩,⟨4,0,3,0,3,4,0,0⟩] else []
      else
        if k = 39084 then [⟨4,0,4,0,3,0,3,0⟩] else []
  else
    if k < 39124 then
      if k < 39102 then
        if k = 39088 then [⟨3,4,0,0,4,0,3,0⟩] else []
      else
        if k = 39102 then [⟨4,0,4,3,0,0,0,3⟩] else []
    else
      if k < 40079 then
        if k = 39124 then [⟨3,4,3,0,0,0,0,4⟩] else []
      else
        if k = 40079 then [⟨0,4,3,3,0,4,0,0⟩,⟨0,4,4,0,3,3,0,0⟩] else []

def index1474Part10 (k : ℕ) : List Row :=
  if k < 40131 then
    if k < 40103 then
      if k < 40095 then
        if k = 40091 then [⟨0,4,4,3,0,0,3,0⟩,⟨3,0,4,0,4,3,0,0⟩] else []
      else
        if k = 40095 then [⟨4,0,0,4,3,3,0,0⟩] else []
    else
      if k < 40119 then
        if k = 40103 then [⟨3,3,0,0,4,4,0,0⟩] else []
      else
        if k = 40119 then [⟨3,3,0,4,0,0,4,0⟩,⟨4,0,3,3,0,0,4,0⟩] else []
  else
    if k < 41106 then
      if k < 40151 then
        if k = 40131 then [⟨4,0,3,4,0,0,0,3⟩,⟨4,3,0,0,3,0,4,0⟩] else []
      else
        if k = 40151 then [⟨3,3,4,0,0,0,0,4⟩] else []
    else
      if k < 41120 then
        if k = 41106 then [⟨0,3,4,3,0,4,0,0⟩] else []
      else
        if k = 41120 then [⟨0,4,3,4,0,0,3,0⟩] else []

def index1474Part11 (k : ℕ) : List Row :=
  if k < 41174 then
    if k < 41144 then
      if k < 41126 then
        if k = 41124 then [⟨3,0,4,0,3,4,0,0⟩] else []
      else
        if k = 41126 then [⟨4,0,0,3,4,3,0,0⟩] else []
    else
      if k < 41156 then
        if k = 41144 then [⟨4,0,3,0,4,0,3,0⟩] else []
      else
        if k = 41156 then [⟨3,4,0,0,3,0,4,0⟩] else []
  else
    if k < 42135 then
      if k < 41186 then
        if k = 41174 then [⟨4,3,0,0,4,0,0,3⟩] else []
      else
        if k = 41186 then [⟨4,3,0,3,0,0,0,4⟩,⟨4,4,0,0,0,3,0,3⟩] else []
    else
      if k < 42139 then
        if k = 42135 then [⟨0,3,3,4,0,4,0,0⟩] else []
      else
        if k = 42139 then [⟨0,4,3,0,4,3,0,0⟩] else []

def index1474Part12 (k : ℕ) : List Row :=
  if k < 42195 then
    if k < 42171 then
      if k < 42159 then
        if k = 42147 then [⟨0,3,4,4,0,0,3,0⟩] else []
      else
        if k = 42159 then [⟨4,0,0,3,3,4,0,0⟩] else []
    else
      if k < 42183 then
        if k = 42171 then [⟨3,0,4,3,0,0,4,0⟩] else []
      else
        if k = 42183 then [⟨3,0,4,4,0,0,0,3⟩,⟨4,0,4,0,0,3,3,0⟩] else []
  else
    if k < 42211 then
      if k < 42199 then
        if k = 42195 then [⟨4,0,4,0,3,0,0,3⟩,⟨4,3,0,0,0,4,3,0⟩] else []
      else
        if k = 42199 then [⟨3,4,0,0,4,0,0,3⟩] else []
    else
      if k < 43166 then
        if k = 42211 then [⟨3,4,0,3,0,0,0,4⟩] else []
      else
        if k = 43166 then [⟨0,3,4,0,4,3,0,0⟩] else []

def index1474Part13 (k : ℕ) : List Row :=
  if k < 43202 then
    if k < 43196 then
      if k < 43184 then
        if k = 43172 then [⟨0,4,3,0,3,4,0,0⟩] else []
      else
        if k = 43184 then [⟨0,4,4,0,3,0,3,0⟩,⟨3,0,3,0,4,4,0,0⟩] else []
    else
      if k < 43200 then
        if k = 43196 then [⟨3,0,4,0,4,0,3,0⟩] else []
      else
        if k = 43200 then [⟨3,0,3,4,0,0,4,0⟩,⟨4,0,0,4,3,0,3,0⟩] else []
  else
    if k < 43220 then
      if k < 43212 then
        if k = 43202 then [⟨0,4,4,3,0,0,0,3⟩] else []
      else
        if k = 43212 then [⟨4,0,3,0,3,0,4,0⟩] else []
    else
      if k < 43230 then
        if k = 43220 then [⟨3,4,0,0,0,4,3,0⟩] else []
      else
        if k = 43230 then [⟨4,3,0,0,0,3,4,0⟩] else []

def index1474Part14 (k : ℕ) : List Row :=
  if k < 44231 then
    if k < 44207 then
      if k < 44199 then
        if k = 44195 then [⟨0,4,0,4,3,3,0,0⟩] else []
      else
        if k = 44199 then [⟨0,3,4,0,3,4,0,0⟩] else []
    else
      if k < 44219 then
        if k = 44207 then [⟨3,0,0,4,4,3,0,0⟩] else []
      else
        if k = 44219 then [⟨0,4,3,3,0,0,4,0⟩] else []
  else
    if k < 44255 then
      if k < 44243 then
        if k = 44231 then [⟨0,4,3,4,0,0,0,3⟩,⟨4,0,0,3,4,0,3,0⟩] else []
      else
        if k = 44243 then [⟨3,3,0,0,4,0,4,0⟩] else []
    else
      if k < 44267 then
        if k = 44255 then [⟨3,4,0,0,0,3,4,0⟩,⟨4,0,3,0,4,0,0,3⟩] else []
      else
        if k = 44267 then [⟨3,3,0,4,0,0,0,4⟩,⟨4,0,3,3,0,0,0,4⟩] else []

def index1474Part15 (k : ℕ) : List Row :=
  if k < 45244 then
    if k < 45226 then
      if k < 44291 then
        if k = 44279 then [⟨4,3,0,0,3,0,0,4⟩] else []
      else
        if k = 44291 then [⟨4,4,0,0,0,0,3,3⟩] else []
    else
      if k < 45240 then
        if k = 45226 then [⟨0,4,0,3,4,3,0,0⟩] else []
      else
        if k = 45240 then [⟨3,0,0,4,3,4,0,0⟩] else []
  else
    if k < 45258 then
      if k < 45246 then
        if k = 45244 then [⟨0,4,3,0,4,0,3,0⟩] else []
      else
        if k = 45246 then [⟨0,3,4,3,0,0,4,0⟩] else []
    else
      if k < 45264 then
        if k = 45258 then [⟨0,3,4,4,0,0,0,3⟩] else []
      else
        if k = 45264 then [⟨3,0,4,0,3,0,4,0⟩] else []

def index1474Part16 (k : ℕ) : List Row :=
  if k < 46259 then
    if k < 45304 then
      if k < 45294 then
        if k = 45276 then [⟨4,0,3,0,0,4,3,0⟩] else []
      else
        if k = 45294 then [⟨4,0,4,0,0,3,0,3⟩] else []
    else
      if k < 45306 then
        if k = 45304 then [⟨3,4,0,0,3,0,0,4⟩] else []
      else
        if k = 45306 then [⟨4,3,0,0,0,4,0,3⟩] else []
  else
    if k < 46275 then
      if k < 46271 then
        if k = 46259 then [⟨0,3,3,0,4,4,0,0⟩,⟨0,4,0,3,3,4,0,0⟩] else []
      else
        if k = 46271 then [⟨0,3,4,0,4,0,3,0⟩,⟨3,0,0,3,4,4,0,0⟩] else []
    else
      if k < 46283 then
        if k = 46275 then [⟨0,3,3,4,0,0,4,0⟩] else []
      else
        if k = 46283 then [⟨0,4,4,0,0,3,3,0⟩] else []

def index1474Part17 (k : ℕ) : List Row :=
  if k < 46319 then
    if k < 46307 then
      if k < 46299 then
        if k = 46295 then [⟨0,4,4,0,3,0,0,3⟩] else []
      else
        if k = 46299 then [⟨4,0,0,3,3,0,4,0⟩,⟨4,0,0,4,0,3,3,0⟩] else []
    else
      if k < 46311 then
        if k = 46307 then [⟨3,0,4,0,4,0,0,3⟩] else []
      else
        if k = 46311 then [⟨4,0,0,4,3,0,0,3⟩,⟨4,0,3,0,0,3,4,0⟩] else []
  else
    if k < 47282 then
      if k < 46331 then
        if k = 46319 then [⟨3,0,4,3,0,0,0,4⟩] else []
      else
        if k = 46331 then [⟨3,4,0,0,0,4,0,3⟩] else []
    else
      if k < 47300 then
        if k = 47282 then [⟨0,3,0,4,4,3,0,0⟩] else []
      else
        if k = 47300 then [⟨0,4,0,4,3,0,3,0⟩] else []

def index1474Part18 (k : ℕ) : List Row :=
  if k < 47348 then
    if k < 47328 then
      if k < 47324 then
        if k = 47312 then [⟨0,4,3,0,3,0,4,0⟩,⟨3,0,0,4,4,0,3,0⟩] else []
      else
        if k = 47324 then [⟨3,0,3,0,4,0,4,0⟩] else []
    else
      if k < 47342 then
        if k = 47328 then [⟨3,0,4,0,0,4,3,0⟩] else []
      else
        if k = 47342 then [⟨4,0,0,3,4,0,0,3⟩] else []
  else
    if k < 47378 then
      if k < 47360 then
        if k = 47348 then [⟨3,0,3,4,0,0,0,4⟩] else []
      else
        if k = 47360 then [⟨4,0,3,0,3,0,0,4⟩] else []
    else
      if k < 48303 then
        if k = 47378 then [⟨4,3,0,0,0,3,0,4⟩] else []
      else
        if k = 48303 then [⟨0,0,4,4,3,3,0,0⟩] else []

def index1474Part19 (k : ℕ) : List Row :=
  if k < 48363 then
    if k < 48339 then
      if k < 48331 then
        if k = 48315 then [⟨0,3,0,4,3,4,0,0⟩] else []
      else
        if k = 48331 then [⟨0,4,0,3,4,0,3,0⟩] else []
    else
      if k < 48355 then
        if k = 48339 then [⟨0,3,4,0,3,0,4,0⟩] else []
      else
        if k = 48355 then [⟨0,4,3,0,4,0,0,3⟩] else []
  else
    if k < 48375 then
      if k < 48367 then
        if k = 48363 then [⟨3,0,4,0,0,3,4,0⟩,⟨4,0,0,3,0,4,3,0⟩] else []
      else
        if k = 48367 then [⟨0,4,3,3,0,0,0,4⟩] else []
    else
      if k < 48387 then
        if k = 48375 then [⟨3,3,0,0,0,4,4,0⟩] else []
      else
        if k = 48387 then [⟨4,0,3,0,0,4,0,3⟩] else []

def index1474Part20 (k : ℕ) : List Row :=
  if k < 49346 then
    if k < 48403 then
      if k < 48399 then
        if k = 48391 then [⟨3,3,0,0,4,0,0,4⟩] else []
      else
        if k = 48399 then [⟨4,0,4,0,0,0,3,3⟩] else []
    else
      if k < 49334 then
        if k = 48403 then [⟨3,4,0,0,0,3,0,4⟩] else []
      else
        if k = 49334 then [⟨0,0,4,3,4,3,0,0⟩] else []
  else
    if k < 49380 then
      if k < 49376 then
        if k = 49346 then [⟨0,3,0,3,4,4,0,0⟩] else []
      else
        if k = 49376 then [⟨0,4,3,0,0,4,3,0⟩] else []
    else
      if k < 49382 then
        if k = 49380 then [⟨3,0,0,4,3,0,4,0⟩] else []
      else
        if k = 49382 then [⟨0,3,4,0,4,0,0,3⟩] else []

def index1474Part21 (k : ℕ) : List Row :=
  if k < 49446 then
    if k < 49410 then
      if k < 49398 then
        if k = 49394 then [⟨0,3,4,3,0,0,0,4⟩,⟨0,4,4,0,0,3,0,3⟩] else []
      else
        if k = 49398 then [⟨4,0,0,3,0,3,4,0⟩] else []
    else
      if k < 49412 then
        if k = 49410 then [⟨4,0,0,4,0,3,0,3⟩] else []
      else
        if k = 49412 then [⟨3,0,4,0,3,0,0,4⟩] else []
  else
    if k < 50367 then
      if k < 50363 then
        if k = 49446 then [⟨4,3,0,0,0,0,4,3⟩] else []
      else
        if k = 50363 then [⟨0,0,3,4,4,3,0,0⟩] else []
    else
      if k < 50387 then
        if k = 50367 then [⟨0,0,4,3,3,4,0,0⟩] else []
      else
        if k = 50387 then [⟨0,3,0,4,4,0,3,0⟩] else []

def index1474Part22 (k : ℕ) : List Row :=
  if k < 50439 then
    if k < 50411 then
      if k < 50403 then
        if k = 50399 then [⟨0,3,3,0,4,0,4,0⟩,⟨0,4,0,3,3,0,4,0⟩,⟨0,4,0,4,0,3,3,0⟩] else []
      else
        if k = 50403 then [⟨0,3,4,0,0,4,3,0⟩] else []
    else
      if k < 50423 then
        if k = 50411 then [⟨0,4,0,4,3,0,0,3⟩,⟨0,4,3,0,0,3,4,0⟩,⟨3,0,0,3,4,0,4,0⟩] else []
      else
        if k = 50423 then [⟨0,3,3,4,0,0,0,4⟩,⟨3,0,0,4,4,0,0,3⟩,⟨4,0,0,0,4,3,3,0⟩] else []
  else
    if k < 50459 then
      if k < 50447 then
        if k = 50439 then [⟨3,0,4,0,0,4,0,3⟩] else []
      else
        if k = 50447 then [⟨4,0,0,3,3,0,0,4⟩] else []
    else
      if k < 50471 then
        if k = 50459 then [⟨4,0,3,0,0,3,0,4⟩] else []
      else
        if k = 50471 then [⟨3,4,0,0,0,0,4,3⟩] else []

def index1474Part23 (k : ℕ) : List Row :=
  if k < 51442 then
    if k < 51408 then
      if k < 51396 then
        if k = 50483 then [⟨4,3,0,0,0,0,3,4⟩] else []
      else
        if k = 51396 then [⟨0,0,3,4,3,4,0,0⟩] else []
    else
      if k < 51438 then
        if k = 51408 then [⟨0,0,4,4,3,0,3,0⟩] else []
      else
        if k = 51438 then [⟨0,3,4,0,0,3,4,0⟩] else []
  else
    if k < 51456 then
      if k < 51444 then
        if k = 51442 then [⟨0,4,0,3,4,0,0,3⟩] else []
      else
        if k = 51444 then [⟨3,0,0,4,0,4,3,0⟩] else []
    else
      if k < 51460 then
        if k = 51456 then [⟨3,0,3,0,0,4,4,0⟩,⟨4,0,0,0,3,4,3,0⟩] else []
      else
        if k = 51460 then [⟨0,4,3,0,3,0,0,4⟩] else []

def index1474Part24 (k : ℕ) : List Row :=
  if k < 52439 then
    if k < 51508 then
      if k < 51474 then
        if k = 51472 then [⟨3,0,3,0,4,0,0,4⟩] else []
      else
        if k = 51474 then [⟨4,0,0,3,0,4,0,3⟩] else []
    else
      if k < 52427 then
        if k = 51508 then [⟨3,4,0,0,0,0,3,4⟩] else []
      else
        if k = 52427 then [⟨0,0,3,3,4,4,0,0⟩] else []
  else
    if k < 52463 then
      if k < 52455 then
        if k = 52439 then [⟨0,0,4,3,4,0,3,0⟩] else []
      else
        if k = 52455 then [⟨0,3,0,4,3,0,4,0⟩] else []
    else
      if k < 52479 then
        if k = 52463 then [⟨0,4,0,3,0,4,3,0⟩] else []
      else
        if k = 52479 then [⟨3,0,0,4,0,3,4,0⟩] else []

def index1474Part25 (k : ℕ) : List Row :=
  if k < 52515 then
    if k < 52499 then
      if k < 52491 then
        if k = 52487 then [⟨0,3,4,0,3,0,0,4⟩,⟨0,4,3,0,0,4,0,3⟩] else []
      else
        if k = 52491 then [⟨4,0,0,0,3,3,4,0⟩] else []
    else
      if k < 52511 then
        if k = 52499 then [⟨0,4,4,0,0,0,3,3⟩] else []
      else
        if k = 52511 then [⟨3,0,4,0,0,3,0,4⟩] else []
  else
    if k < 52527 then
      if k < 52523 then
        if k = 52515 then [⟨4,0,0,4,0,0,3,3⟩] else []
      else
        if k = 52523 then [⟨3,3,0,0,0,4,0,4⟩] else []
    else
      if k < 53468 then
        if k = 52527 then [⟨4,0,3,0,0,0,4,3⟩] else []
      else
        if k = 53468 then [⟨0,0,3,4,4,0,3,0⟩] else []

def index1474Part26 (k : ℕ) : List Row :=
  if k < 53528 then
    if k < 53510 then
      if k < 53498 then
        if k = 53486 then [⟨0,3,0,3,4,0,4,0⟩] else []
      else
        if k = 53498 then [⟨0,3,0,4,4,0,0,3⟩,⟨0,4,0,3,0,3,4,0⟩] else []
    else
      if k < 53514 then
        if k = 53510 then [⟨0,4,0,4,0,3,0,3⟩] else []
      else
        if k = 53514 then [⟨0,3,4,0,0,4,0,3⟩] else []
  else
    if k < 53546 then
      if k < 53534 then
        if k = 53528 then [⟨3,0,0,4,3,0,0,4⟩] else []
      else
        if k = 53534 then [⟨4,0,0,0,4,3,0,3⟩] else []
    else
      if k < 53564 then
        if k = 53546 then [⟨4,0,0,3,0,3,0,4⟩] else []
      else
        if k = 53564 then [⟨4,0,3,0,0,0,3,4⟩] else []

def index1474Part27 (k : ℕ) : List Row :=
  if k < 54543 then
    if k < 54523 then
      if k < 54519 then
        if k = 54507 then [⟨0,0,4,3,3,0,4,0⟩,⟨0,0,4,4,0,3,3,0⟩] else []
      else
        if k = 54519 then [⟨0,0,4,4,3,0,0,3⟩,⟨0,3,0,4,0,4,3,0⟩] else []
    else
      if k < 54531 then
        if k = 54523 then [⟨0,4,0,0,4,3,3,0⟩] else []
      else
        if k = 54531 then [⟨0,3,3,0,0,4,4,0⟩] else []
  else
    if k < 54555 then
      if k < 54547 then
        if k = 54543 then [⟨3,0,0,3,0,4,4,0⟩] else []
      else
        if k = 54547 then [⟨0,3,3,0,4,0,0,4⟩,⟨0,4,0,3,3,0,0,4⟩] else []
    else
      if k < 54559 then
        if k = 54555 then [⟨3,0,0,4,0,4,0,3⟩] else []
      else
        if k = 54559 then [⟨0,4,3,0,0,3,0,4⟩,⟨3,0,0,3,4,0,0,4⟩] else []

def index1474Part28 (k : ℕ) : List Row :=
  if k < 55554 then
    if k < 55536 then
      if k < 54579 then
        if k = 54567 then [⟨4,0,0,0,3,4,0,3⟩] else []
      else
        if k = 54579 then [⟨3,0,4,0,0,0,4,3⟩] else []
    else
      if k < 55550 then
        if k = 55536 then [⟨0,0,3,4,3,0,4,0⟩] else []
      else
        if k = 55550 then [⟨0,0,4,3,4,0,0,3⟩] else []
  else
    if k < 55568 then
      if k < 55556 then
        if k = 55554 then [⟨0,3,0,4,0,3,4,0⟩] else []
      else
        if k = 55556 then [⟨0,4,0,0,3,4,3,0⟩] else []
    else
      if k < 55574 then
        if k = 55568 then [⟨3,0,0,0,4,4,3,0⟩] else []
      else
        if k = 55574 then [⟨0,4,0,3,0,4,0,3⟩] else []

def index1474Part29 (k : ℕ) : List Row :=
  if k < 56567 then
    if k < 55614 then
      if k < 55604 then
        if k = 55586 then [⟨0,3,4,0,0,3,0,4⟩] else []
      else
        if k = 55604 then [⟨3,0,3,0,0,4,0,4⟩] else []
    else
      if k < 55616 then
        if k = 55614 then [⟨4,0,0,3,0,0,4,3⟩] else []
      else
        if k = 55616 then [⟨3,0,4,0,0,0,3,4⟩] else []
  else
    if k < 56579 then
      if k < 56571 then
        if k = 56567 then [⟨0,0,3,3,4,0,4,0⟩] else []
      else
        if k = 56571 then [⟨0,0,4,3,0,4,3,0⟩] else []
    else
      if k < 56591 then
        if k = 56579 then [⟨0,0,3,4,4,0,0,3⟩] else []
      else
        if k = 56591 then [⟨0,4,0,0,3,3,4,0⟩] else []

def index1474Part30 (k : ℕ) : List Row :=
  if k < 56651 then
    if k < 56627 then
      if k < 56615 then
        if k = 56603 then [⟨0,3,0,4,3,0,0,4⟩,⟨3,0,0,0,4,3,4,0⟩] else []
      else
        if k = 56615 then [⟨0,4,0,4,0,0,3,3⟩] else []
    else
      if k < 56639 then
        if k = 56627 then [⟨0,4,3,0,0,0,4,3⟩,⟨3,0,0,4,0,3,0,4⟩] else []
      else
        if k = 56639 then [⟨4,0,0,0,3,3,0,4⟩,⟨4,0,0,0,4,0,3,3⟩] else []
  else
    if k < 57600 then
      if k < 56663 then
        if k = 56651 then [⟨4,0,0,3,0,0,3,4⟩] else []
      else
        if k = 56663 then [⟨3,3,0,0,0,0,4,4⟩] else []
    else
      if k < 57606 then
        if k = 57600 then [⟨0,0,3,4,0,4,3,0⟩] else []
      else
        if k = 57606 then [⟨0,0,4,3,0,3,4,0⟩] else []

def index1474Part31 (k : ℕ) : List Row :=
  if k < 57646 then
    if k < 57634 then
      if k < 57630 then
        if k = 57618 then [⟨0,0,4,4,0,3,0,3⟩,⟨0,3,0,3,0,4,4,0⟩] else []
      else
        if k = 57630 then [⟨0,3,0,4,0,4,0,3⟩] else []
    else
      if k < 57636 then
        if k = 57634 then [⟨0,3,0,3,4,0,0,4⟩,⟨0,4,0,0,4,3,0,3⟩] else []
      else
        if k = 57636 then [⟨3,0,0,0,3,4,4,0⟩] else []
  else
    if k < 57664 then
      if k < 57654 then
        if k = 57646 then [⟨0,4,0,3,0,3,0,4⟩] else []
      else
        if k = 57654 then [⟨0,3,4,0,0,0,4,3⟩] else []
    else
      if k < 58631 then
        if k = 57664 then [⟨0,4,3,0,0,0,3,4⟩] else []
      else
        if k = 58631 then [⟨0,0,4,0,4,3,3,0⟩] else []

def index1474Part32 (k : ℕ) : List Row :=
  if k < 58679 then
    if k < 58655 then
      if k < 58643 then
        if k = 58635 then [⟨0,0,3,4,0,3,4,0⟩] else []
      else
        if k = 58643 then [⟨0,3,0,0,4,4,3,0⟩] else []
    else
      if k < 58667 then
        if k = 58655 then [⟨0,0,4,3,3,0,0,4⟩] else []
      else
        if k = 58667 then [⟨0,4,0,0,3,4,0,3⟩] else []
  else
    if k < 58695 then
      if k < 58691 then
        if k = 58679 then [⟨0,3,3,0,0,4,0,4⟩,⟨3,0,0,0,4,4,0,3⟩] else []
      else
        if k = 58691 then [⟨0,3,4,0,0,0,3,4⟩,⟨3,0,0,3,0,4,0,4⟩] else []
    else
      if k < 58707 then
        if k = 58695 then [⟨3,0,0,4,0,0,4,3⟩] else []
      else
        if k = 58707 then [⟨4,0,0,0,3,0,4,3⟩] else []

def index1474Part33 (k : ℕ) : List Row :=
  if k < 59702 then
    if k < 59682 then
      if k < 59678 then
        if k = 59664 then [⟨0,0,4,0,3,4,3,0⟩] else []
      else
        if k = 59678 then [⟨0,3,0,0,4,3,4,0⟩] else []
    else
      if k < 59684 then
        if k = 59682 then [⟨0,0,4,3,0,4,0,3⟩] else []
      else
        if k = 59684 then [⟨0,0,3,4,3,0,0,4⟩] else []
  else
    if k < 59732 then
      if k < 59714 then
        if k = 59702 then [⟨0,3,0,4,0,3,0,4⟩] else []
      else
        if k = 59714 then [⟨0,4,0,3,0,0,4,3⟩] else []
    else
      if k < 59744 then
        if k = 59732 then [⟨3,0,0,4,0,0,3,4⟩] else []
      else
        if k = 59744 then [⟨3,0,3,0,0,0,4,4⟩,⟨4,0,0,0,3,0,3,4⟩] else []

def index1474Part34 (k : ℕ) : List Row :=
  if k < 60739 then
    if k < 60715 then
      if k < 60711 then
        if k = 60699 then [⟨0,0,3,3,0,4,4,0⟩,⟨0,0,4,0,3,3,4,0⟩] else []
      else
        if k = 60711 then [⟨0,0,3,4,0,4,0,3⟩,⟨0,3,0,0,3,4,4,0⟩] else []
    else
      if k < 60723 then
        if k = 60715 then [⟨0,0,3,3,4,0,0,4⟩] else []
      else
        if k = 60723 then [⟨0,0,4,4,0,0,3,3⟩] else []
  else
    if k < 60771 then
      if k < 60751 then
        if k = 60739 then [⟨0,4,0,0,3,3,0,4⟩,⟨0,4,0,0,4,0,3,3⟩] else []
      else
        if k = 60751 then [⟨0,4,0,3,0,0,3,4⟩,⟨3,0,0,0,4,3,0,4⟩] else []
    else
      if k < 61724 then
        if k = 60771 then [⟨4,0,0,0,0,4,3,3⟩] else []
      else
        if k = 61724 then [⟨0,0,3,0,4,4,3,0⟩] else []

def index1474Part35 (k : ℕ) : List Row :=
  if k < 61784 then
    if k < 61766 then
      if k < 61754 then
        if k = 61742 then [⟨0,0,4,0,4,3,0,3⟩] else []
      else
        if k = 61754 then [⟨0,0,4,3,0,3,0,4⟩,⟨0,3,0,0,4,4,0,3⟩] else []
    else
      if k < 61770 then
        if k = 61766 then [⟨0,3,0,3,0,4,0,4⟩] else []
      else
        if k = 61770 then [⟨0,3,0,4,0,0,4,3⟩] else []
  else
    if k < 62747 then
      if k < 61806 then
        if k = 61784 then [⟨3,0,0,0,3,4,0,4⟩] else []
      else
        if k = 61806 then [⟨4,0,0,0,0,3,4,3⟩] else []
    else
      if k < 62759 then
        if k = 62747 then [⟨0,0,0,4,4,3,3,0⟩] else []
      else
        if k = 62759 then [⟨0,0,3,0,4,3,4,0⟩] else []

def index1474Part36 (k : ℕ) : List Row :=
  if k < 62831 then
    if k < 62807 then
      if k < 62783 then
        if k = 62775 then [⟨0,0,4,0,3,4,0,3⟩] else []
      else
        if k = 62783 then [⟨0,0,3,4,0,3,0,4⟩] else []
    else
      if k < 62819 then
        if k = 62807 then [⟨0,3,0,4,0,0,3,4⟩,⟨0,4,0,0,3,0,4,3⟩] else []
      else
        if k = 62819 then [⟨0,3,3,0,0,0,4,4⟩,⟨3,0,0,0,4,0,4,3⟩] else []
  else
    if k < 63780 then
      if k < 62843 then
        if k = 62831 then [⟨3,0,0,3,0,0,4,4⟩] else []
      else
        if k = 62843 then [⟨4,0,0,0,0,3,3,4⟩] else []
    else
      if k < 63792 then
        if k = 63780 then [⟨0,0,0,4,3,4,3,0⟩] else []
      else
        if k = 63792 then [⟨0,0,3,0,3,4,4,0⟩] else []

def index1474Part37 (k : ℕ) : List Row :=
  if k < 64811 then
    if k < 63844 then
      if k < 63826 then
        if k = 63822 then [⟨0,0,4,3,0,0,4,3⟩] else []
      else
        if k = 63826 then [⟨0,3,0,0,4,3,0,4⟩] else []
    else
      if k < 63856 then
        if k = 63844 then [⟨0,4,0,0,3,0,3,4⟩] else []
      else
        if k = 63856 then [⟨3,0,0,0,4,0,3,4⟩] else []
  else
    if k < 64835 then
      if k < 64815 then
        if k = 64811 then [⟨0,0,0,3,4,4,3,0⟩] else []
      else
        if k = 64815 then [⟨0,0,0,4,3,3,4,0⟩] else []
    else
      if k < 64847 then
        if k = 64835 then [⟨0,0,3,0,4,4,0,3⟩] else []
      else
        if k = 64847 then [⟨0,0,3,3,0,4,0,4⟩,⟨0,0,4,0,3,3,0,4⟩,⟨0,0,4,0,4,0,3,3⟩] else []

def index1474Part38 (k : ℕ) : List Row :=
  if k < 65858 then
    if k < 64871 then
      if k < 64859 then
        if k = 64851 then [⟨0,0,3,4,0,0,4,3⟩] else []
      else
        if k = 64859 then [⟨0,0,4,3,0,0,3,4⟩,⟨0,3,0,0,3,4,0,4⟩] else []
    else
      if k < 65846 then
        if k = 64871 then [⟨0,4,0,0,0,4,3,3⟩] else []
      else
        if k = 65846 then [⟨0,0,0,3,4,3,4,0⟩] else []
  else
    if k < 65894 then
      if k < 65888 then
        if k = 65858 then [⟨0,0,0,4,4,3,0,3⟩] else []
      else
        if k = 65888 then [⟨0,0,3,4,0,0,3,4⟩] else []
    else
      if k < 65906 then
        if k = 65894 then [⟨0,3,0,0,4,0,4,3⟩] else []
      else
        if k = 65906 then [⟨0,3,0,3,0,0,4,4⟩,⟨0,4,0,0,0,3,4,3⟩] else []

def index1474Part39 (k : ℕ) : List Row :=
  if k < 66915 then
    if k < 66891 then
      if k < 66879 then
        if k = 65924 then [⟨3,0,0,0,3,0,4,4⟩] else []
      else
        if k = 66879 then [⟨0,0,0,3,3,4,4,0⟩] else []
    else
      if k < 66907 then
        if k = 66891 then [⟨0,0,0,4,3,4,0,3⟩] else []
      else
        if k = 66907 then [⟨0,0,3,0,4,3,0,4⟩] else []
  else
    if k < 66943 then
      if k < 66931 then
        if k = 66915 then [⟨0,0,4,0,3,0,4,3⟩] else []
      else
        if k = 66931 then [⟨0,3,0,0,4,0,3,4⟩] else []
    else
      if k < 66951 then
        if k = 66943 then [⟨0,4,0,0,0,3,3,4⟩] else []
      else
        if k = 66951 then [⟨3,0,0,0,0,4,4,3⟩] else []

def index1474Part40 (k : ℕ) : List Row :=
  if k < 68963 then
    if k < 67952 then
      if k < 67940 then
        if k = 67922 then [⟨0,0,0,3,4,4,0,3⟩] else []
      else
        if k = 67940 then [⟨0,0,3,0,3,4,0,4⟩] else []
    else
      if k < 67988 then
        if k = 67952 then [⟨0,0,4,0,3,0,3,4⟩] else []
      else
        if k = 67988 then [⟨3,0,0,0,0,4,3,4⟩] else []
  else
    if k < 68979 then
      if k < 68975 then
        if k = 68963 then [⟨0,0,0,4,3,3,0,4⟩,⟨0,0,0,4,4,0,3,3⟩] else []
      else
        if k = 68975 then [⟨0,0,3,0,4,0,4,3⟩] else []
    else
      if k < 68987 then
        if k = 68979 then [⟨0,0,4,0,0,4,3,3⟩] else []
      else
        if k = 68987 then [⟨0,0,3,3,0,0,4,4⟩] else []

def index1474Part41 (k : ℕ) : List Row :=
  if k < 70014 then
    if k < 69994 then
      if k < 69023 then
        if k = 68999 then [⟨0,3,0,0,3,0,4,4⟩] else []
      else
        if k = 69023 then [⟨3,0,0,0,0,3,4,4⟩] else []
    else
      if k < 70012 then
        if k = 69994 then [⟨0,0,0,3,4,3,0,4⟩] else []
      else
        if k = 70012 then [⟨0,0,3,0,4,0,3,4⟩] else []
  else
    if k < 71027 then
      if k < 70026 then
        if k = 70014 then [⟨0,0,4,0,0,3,4,3⟩] else []
      else
        if k = 70026 then [⟨0,3,0,0,0,4,4,3⟩] else []
    else
      if k < 71031 then
        if k = 71027 then [⟨0,0,0,3,3,4,0,4⟩] else []
      else
        if k = 71031 then [⟨0,0,0,4,3,0,4,3⟩] else []

def index1474Part42 (k : ℕ) : List Row :=
  if k < 72080 then
    if k < 72062 then
      if k < 71063 then
        if k = 71051 then [⟨0,0,4,0,0,3,3,4⟩] else []
      else
        if k = 71063 then [⟨0,3,0,0,0,4,3,4⟩] else []
    else
      if k < 72068 then
        if k = 72062 then [⟨0,0,0,3,4,0,4,3⟩] else []
      else
        if k = 72068 then [⟨0,0,0,4,3,0,3,4⟩] else []
  else
    if k < 73095 then
      if k < 72098 then
        if k = 72080 then [⟨0,0,3,0,3,0,4,4⟩] else []
      else
        if k = 72098 then [⟨0,3,0,0,0,3,4,4⟩] else []
    else
      if k < 73099 then
        if k = 73095 then [⟨0,0,0,4,0,4,3,3⟩] else []
      else
        if k = 73099 then [⟨0,0,0,3,4,0,3,4⟩] else []

def index1474Part43 (k : ℕ) : List Row :=
  if k < 75179 then
    if k < 74144 then
      if k < 74130 then
        if k = 73107 then [⟨0,0,3,0,0,4,4,3⟩] else []
      else
        if k = 74130 then [⟨0,0,0,4,0,3,4,3⟩] else []
    else
      if k < 75167 then
        if k = 74144 then [⟨0,0,3,0,0,4,3,4⟩] else []
      else
        if k = 75167 then [⟨0,0,0,3,3,0,4,4⟩,⟨0,0,0,4,0,3,3,4⟩] else []
  else
    if k < 77219 then
      if k < 76194 then
        if k = 75179 then [⟨0,0,3,0,0,3,4,4⟩] else []
      else
        if k = 76194 then [⟨0,0,0,3,0,4,4,3⟩] else []
    else
      if k < 77231 then
        if k = 77219 then [⟨0,0,0,0,4,4,3,3⟩] else []
      else
        if k = 77231 then [⟨0,0,0,3,0,4,3,4⟩] else []

def index1474Part44 (k : ℕ) : List Row :=
  if k < 80324 then
    if k < 79287 then
      if k < 78266 then
        if k = 78254 then [⟨0,0,0,0,4,3,4,3⟩] else []
      else
        if k = 78266 then [⟨0,0,0,3,0,3,4,4⟩] else []
    else
      if k < 79291 then
        if k = 79287 then [⟨0,0,0,0,3,4,4,3⟩] else []
      else
        if k = 79291 then [⟨0,0,0,0,4,3,3,4⟩] else []
  else
    if k < 218470 then
      if k < 81359 then
        if k = 80324 then [⟨0,0,0,0,3,4,3,4⟩] else []
      else
        if k = 81359 then [⟨0,0,0,0,3,3,4,4⟩] else []
    else
      if k < 218474 then
        if k = 218470 then [⟨4,4,4,2,0,0,0,0⟩] else []
      else
        if k = 218474 then [⟨5,3,3,3,0,0,0,0⟩] else []

def index1474Part45 (k : ℕ) : List Row :=
  if k < 222578 then
    if k < 220532 then
      if k < 220528 then
        if k = 220524 then [⟨3,5,3,3,0,0,0,0⟩] else []
      else
        if k = 220528 then [⟨4,4,2,4,0,0,0,0⟩] else []
    else
      if k < 221567 then
        if k = 220532 then [⟨4,4,4,0,2,0,0,0⟩] else []
      else
        if k = 221567 then [⟨5,3,3,0,3,0,0,0⟩] else []
  else
    if k < 222598 then
      if k < 222582 then
        if k = 222578 then [⟨3,3,5,3,0,0,0,0⟩] else []
      else
        if k = 222582 then [⟨4,2,4,4,0,0,0,0⟩] else []
    else
      if k < 223617 then
        if k = 222598 then [⟨4,4,4,0,0,2,0,0⟩] else []
      else
        if k = 223617 then [⟨3,5,3,0,3,0,0,0⟩] else []

def index1474Part46 (k : ℕ) : List Row :=
  if k < 224654 then
    if k < 224648 then
      if k < 224636 then
        if k = 224632 then [⟨2,4,4,4,0,0,0,0⟩] else []
      else
        if k = 224636 then [⟨3,3,3,5,0,0,0,0⟩] else []
    else
      if k < 224652 then
        if k = 224648 then [⟨4,4,0,4,2,0,0,0⟩] else []
      else
        if k = 224652 then [⟨4,4,2,0,4,0,0,0⟩] else []
  else
    if k < 224668 then
      if k < 224666 then
        if k = 224654 then [⟨5,3,0,3,3,0,0,0⟩] else []
      else
        if k = 224666 then [⟨5,3,3,0,0,3,0,0⟩] else []
    else
      if k < 225671 then
        if k = 224668 then [⟨4,4,4,0,0,0,2,0⟩] else []
      else
        if k = 225671 then [⟨3,3,5,0,3,0,0,0⟩] else []

def index1474Part47 (k : ℕ) : List Row :=
  if k < 226716 then
    if k < 226710 then
      if k < 226706 then
        if k = 226704 then [⟨3,5,0,3,3,0,0,0⟩] else []
      else
        if k = 226706 then [⟨4,2,4,0,4,0,0,0⟩] else []
    else
      if k < 226714 then
        if k = 226710 then [⟨4,4,0,2,4,0,0,0⟩] else []
      else
        if k = 226714 then [⟨4,4,0,4,0,2,0,0⟩] else []
  else
    if k < 227735 then
      if k < 226742 then
        if k = 226716 then [⟨3,5,3,0,0,3,0,0⟩] else []
      else
        if k = 226742 then [⟨4,4,4,0,0,0,0,2⟩] else []
    else
      if k < 227753 then
        if k = 227735 then [⟨5,0,3,3,3,0,0,0⟩] else []
      else
        if k = 227753 then [⟨5,3,0,3,0,3,0,0⟩] else []

def index1474Part48 (k : ℕ) : List Row :=
  if k < 229791 then
    if k < 228770 then
      if k < 228756 then
        if k = 227771 then [⟨5,3,3,0,0,0,3,0⟩] else []
      else
        if k = 228756 then [⟨2,4,4,0,4,0,0,0⟩,⟨4,0,4,4,2,0,0,0⟩] else []
    else
      if k < 228784 then
        if k = 228770 then [⟨3,3,5,0,0,3,0,0⟩] else []
      else
        if k = 228784 then [⟨4,4,0,4,0,0,2,0⟩,⟨4,4,2,0,0,4,0,0⟩] else []
  else
    if k < 229821 then
      if k < 229803 then
        if k = 229791 then [⟨3,3,3,0,5,0,0,0⟩] else []
      else
        if k = 229803 then [⟨3,5,0,3,0,3,0,0⟩] else []
    else
      if k < 230816 then
        if k = 229821 then [⟨3,5,3,0,0,0,3,0⟩] else []
      else
        if k = 230816 then [⟨3,3,0,5,3,0,0,0⟩] else []

def index1474Part49 (k : ℕ) : List Row :=
  if k < 230842 then
    if k < 230834 then
      if k < 230822 then
        if k = 230818 then [⟨4,0,4,2,4,0,0,0⟩] else []
      else
        if k = 230822 then [⟨4,0,4,4,0,2,0,0⟩,⟨4,2,0,4,4,0,0,0⟩] else []
    else
      if k < 230838 then
        if k = 230834 then [⟨5,0,3,3,0,3,0,0⟩] else []
      else
        if k = 230838 then [⟨4,2,4,0,0,4,0,0⟩,⟨4,4,0,0,4,2,0,0⟩] else []
  else
    if k < 230858 then
      if k < 230846 then
        if k = 230842 then [⟨4,4,0,2,0,4,0,0⟩] else []
      else
        if k = 230846 then [⟨5,3,0,0,3,3,0,0⟩] else []
    else
      if k < 230882 then
        if k = 230858 then [⟨4,4,0,4,0,0,0,2⟩,⟨5,3,0,3,0,0,3,0⟩] else []
      else
        if k = 230882 then [⟨5,3,3,0,0,0,0,3⟩] else []

def index1474Part50 (k : ℕ) : List Row :=
  if k < 232872 then
    if k < 232856 then
      if k < 231875 then
        if k = 231839 then [⟨3,0,5,3,3,0,0,0⟩] else []
      else
        if k = 231875 then [⟨3,3,5,0,0,0,3,0⟩] else []
    else
      if k < 232860 then
        if k = 232856 then [⟨0,4,4,4,2,0,0,0⟩] else []
      else
        if k = 232860 then [⟨0,5,3,3,3,0,0,0⟩] else []
  else
    if k < 232878 then
      if k < 232876 then
        if k = 232872 then [⟨2,4,0,4,4,0,0,0⟩] else []
      else
        if k = 232876 then [⟨4,0,2,4,4,0,0,0⟩] else []
    else
      if k < 232888 then
        if k = 232878 then [⟨3,3,0,3,5,0,0,0⟩] else []
      else
        if k = 232888 then [⟨2,4,4,0,0,4,0,0⟩] else []

def index1474Part51 (k : ℕ) : List Row :=
  if k < 232924 then
    if k < 232904 then
      if k < 232896 then
        if k = 232892 then [⟨4,0,4,4,0,0,2,0⟩] else []
      else
        if k = 232896 then [⟨3,5,0,0,3,3,0,0⟩] else []
    else
      if k < 232908 then
        if k = 232904 then [⟨4,4,0,0,2,4,0,0⟩] else []
      else
        if k = 232908 then [⟨3,5,0,3,0,0,3,0⟩,⟨4,4,0,0,4,0,2,0⟩] else []
  else
    if k < 233897 then
      if k < 232932 then
        if k = 232924 then [⟨4,4,2,0,0,0,4,0⟩] else []
      else
        if k = 232932 then [⟨3,5,3,0,0,0,0,3⟩] else []
    else
      if k < 233915 then
        if k = 233897 then [⟨3,0,3,5,3,0,0,0⟩] else []
      else
        if k = 233915 then [⟨3,3,0,5,0,3,0,0⟩] else []

def index1474Part52 (k : ℕ) : List Row :=
  if k < 234914 then
    if k < 233951 then
      if k < 233939 then
        if k = 233927 then [⟨5,0,3,0,3,3,0,0⟩] else []
      else
        if k = 233939 then [⟨5,0,3,3,0,0,3,0⟩] else []
    else
      if k < 233969 then
        if k = 233951 then [⟨5,3,0,0,3,0,3,0⟩] else []
      else
        if k = 233969 then [⟨5,3,0,3,0,0,0,3⟩] else []
  else
    if k < 234922 then
      if k < 234918 then
        if k = 234914 then [⟨0,3,5,3,3,0,0,0⟩] else []
      else
        if k = 234918 then [⟨0,4,4,2,4,0,0,0⟩] else []
    else
      if k < 234938 then
        if k = 234922 then [⟨0,4,4,4,0,2,0,0⟩] else []
      else
        if k = 234938 then [⟨3,0,5,3,0,3,0,0⟩] else []

def index1474Part53 (k : ℕ) : List Row :=
  if k < 234966 then
    if k < 234954 then
      if k < 234950 then
        if k = 234946 then [⟨4,0,4,0,4,2,0,0⟩] else []
      else
        if k = 234950 then [⟨4,0,4,2,0,4,0,0⟩] else []
    else
      if k < 234956 then
        if k = 234954 then [⟨4,2,0,4,0,4,0,0⟩] else []
      else
        if k = 234956 then [⟨3,3,3,0,0,5,0,0⟩] else []
  else
    if k < 234982 then
      if k < 234978 then
        if k = 234966 then [⟨4,0,4,4,0,0,0,2⟩] else []
      else
        if k = 234978 then [⟨4,2,4,0,0,0,4,0⟩] else []
    else
      if k < 234986 then
        if k = 234982 then [⟨4,4,0,0,4,0,0,2⟩,⟨4,4,0,2,0,0,4,0⟩] else []
      else
        if k = 234986 then [⟨3,3,5,0,0,0,0,3⟩] else []

def index1474Part54 (k : ℕ) : List Row :=
  if k < 236976 then
    if k < 236019 then
      if k < 236001 then
        if k = 235959 then [⟨0,5,3,3,0,3,0,0⟩,⟨3,0,3,3,5,0,0,0⟩] else []
      else
        if k = 236001 then [⟨3,5,0,0,3,0,3,0⟩] else []
    else
      if k < 236972 then
        if k = 236019 then [⟨3,5,0,3,0,0,0,3⟩] else []
      else
        if k = 236972 then [⟨0,3,3,5,3,0,0,0⟩] else []
  else
    if k < 236992 then
      if k < 236980 then
        if k = 236976 then [⟨0,4,2,4,4,0,0,0⟩] else []
      else
        if k = 236980 then [⟨2,0,4,4,4,0,0,0⟩] else []
    else
      if k < 236996 then
        if k = 236992 then [⟨0,4,4,4,0,0,2,0⟩] else []
      else
        if k = 236996 then [⟨3,0,3,5,0,3,0,0⟩] else []

def index1474Part55 (k : ℕ) : List Row :=
  if k < 237016 then
    if k < 237012 then
      if k < 237008 then
        if k = 237004 then [⟨2,4,0,4,0,4,0,0⟩] else []
      else
        if k = 237008 then [⟨4,0,2,4,0,4,0,0⟩] else []
    else
      if k < 237014 then
        if k = 237012 then [⟨4,0,4,0,2,4,0,0⟩] else []
      else
        if k = 237014 then [⟨5,0,0,3,3,3,0,0⟩] else []
  else
    if k < 237028 then
      if k < 237020 then
        if k = 237016 then [⟨4,0,4,0,4,0,2,0⟩] else []
      else
        if k = 237020 then [⟨3,3,0,5,0,0,3,0⟩] else []
    else
      if k < 237032 then
        if k = 237028 then [⟨2,4,4,0,0,0,4,0⟩] else []
      else
        if k = 237032 then [⟨5,0,3,0,3,0,3,0⟩] else []

def index1474Part56 (k : ℕ) : List Row :=
  if k < 237072 then
    if k < 237050 then
      if k < 237044 then
        if k = 237040 then [⟨4,4,0,0,0,4,2,0⟩] else []
      else
        if k = 237044 then [⟨4,4,0,0,2,0,4,0⟩] else []
    else
      if k < 237062 then
        if k = 237050 then [⟨5,0,3,3,0,0,0,3⟩,⟨5,3,0,0,0,3,3,0⟩] else []
      else
        if k = 237062 then [⟨5,3,0,0,3,0,0,3⟩] else []
  else
    if k < 238031 then
      if k < 238013 then
        if k = 237072 then [⟨4,4,2,0,0,0,0,4⟩] else []
      else
        if k = 238013 then [⟨0,3,5,3,0,3,0,0⟩] else []
    else
      if k < 238043 then
        if k = 238031 then [⟨3,0,5,0,3,3,0,0⟩] else []
      else
        if k = 238043 then [⟨3,0,5,3,0,0,3,0⟩,⟨3,3,0,3,0,5,0,0⟩] else []

def index1474Part57 (k : ℕ) : List Row :=
  if k < 239052 then
    if k < 239046 then
      if k < 239034 then
        if k = 239030 then [⟨0,2,4,4,4,0,0,0⟩] else []
      else
        if k = 239034 then [⟨0,3,3,3,5,0,0,0⟩] else []
    else
      if k < 239050 then
        if k = 239046 then [⟨0,4,4,0,4,2,0,0⟩] else []
      else
        if k = 239050 then [⟨0,4,4,2,0,4,0,0⟩] else []
  else
    if k < 239064 then
      if k < 239062 then
        if k = 239052 then [⟨0,5,3,0,3,3,0,0⟩] else []
      else
        if k = 239062 then [⟨4,0,0,4,4,2,0,0⟩] else []
    else
      if k < 239066 then
        if k = 239064 then [⟨0,5,3,3,0,0,3,0⟩] else []
      else
        if k = 239066 then [⟨0,4,4,4,0,0,0,2⟩] else []

def index1474Part58 (k : ℕ) : List Row :=
  if k < 239100 then
    if k < 239090 then
      if k < 239078 then
        if k = 239070 then [⟨3,3,0,0,5,3,0,0⟩] else []
      else
        if k = 239078 then [⟨4,2,0,0,4,4,0,0⟩] else []
    else
      if k < 239094 then
        if k = 239090 then [⟨4,0,4,0,4,0,0,2⟩,⟨4,0,4,2,0,0,4,0⟩] else []
      else
        if k = 239094 then [⟨4,2,0,4,0,0,4,0⟩] else []
  else
    if k < 239112 then
      if k < 239110 then
        if k = 239100 then [⟨3,5,0,0,0,3,3,0⟩] else []
      else
        if k = 239110 then [⟨4,4,0,0,0,2,4,0⟩] else []
    else
      if k < 239114 then
        if k = 239112 then [⟨3,5,0,0,3,0,0,3⟩] else []
      else
        if k = 239114 then [⟨4,4,0,0,0,4,0,2⟩] else []

def index1474Part59 (k : ℕ) : List Row :=
  if k < 240119 then
    if k < 240071 then
      if k < 239130 then
        if k = 239126 then [⟨4,2,4,0,0,0,0,4⟩] else []
      else
        if k = 239130 then [⟨4,4,0,2,0,0,0,4⟩] else []
    else
      if k < 240101 then
        if k = 240071 then [⟨0,3,3,5,0,3,0,0⟩] else []
      else
        if k = 240101 then [⟨3,0,3,5,0,0,3,0⟩] else []
  else
    if k < 240143 then
      if k < 240131 then
        if k = 240119 then [⟨5,0,0,3,3,0,3,0⟩] else []
      else
        if k = 240131 then [⟨3,3,0,5,0,0,0,3⟩,⟨3,3,3,0,0,0,5,0⟩,⟨5,0,3,0,0,3,3,0⟩] else []
    else
      if k < 240161 then
        if k = 240143 then [⟨5,0,3,0,3,0,0,3⟩] else []
      else
        if k = 240161 then [⟨5,3,0,0,0,3,0,3⟩] else []

def index1474Part60 (k : ℕ) : List Row :=
  if k < 241118 then
    if k < 241112 then
      if k < 241108 then
        if k = 241106 then [⟨0,3,5,0,3,3,0,0⟩] else []
      else
        if k = 241108 then [⟨0,4,2,4,0,4,0,0⟩] else []
    else
      if k < 241116 then
        if k = 241112 then [⟨0,4,4,0,2,4,0,0⟩,⟨2,0,4,4,0,4,0,0⟩] else []
      else
        if k = 241116 then [⟨0,4,4,0,4,0,2,0⟩] else []
  else
    if k < 241128 then
      if k < 241124 then
        if k = 241118 then [⟨0,3,5,3,0,0,3,0⟩] else []
      else
        if k = 241124 then [⟨3,0,3,3,0,5,0,0⟩] else []
    else
      if k < 241132 then
        if k = 241128 then [⟨2,4,0,0,4,4,0,0⟩,⟨4,0,0,4,2,4,0,0⟩] else []
      else
        if k = 241132 then [⟨4,0,0,4,4,0,2,0⟩,⟨4,0,2,0,4,4,0,0⟩] else []

def index1474Part61 (k : ℕ) : List Row :=
  if k < 241154 then
    if k < 241148 then
      if k < 241144 then
        if k = 241136 then [⟨3,0,5,0,3,0,3,0⟩,⟨3,3,0,0,3,5,0,0⟩] else []
      else
        if k = 241144 then [⟨2,4,0,4,0,0,4,0⟩] else []
    else
      if k < 241152 then
        if k = 241148 then [⟨4,0,2,4,0,0,4,0⟩,⟨4,0,4,0,0,4,2,0⟩] else []
      else
        if k = 241152 then [⟨4,0,4,0,2,0,4,0⟩] else []
  else
    if k < 241192 then
      if k < 241176 then
        if k = 241154 then [⟨3,0,5,3,0,0,0,3⟩] else []
      else
        if k = 241176 then [⟨2,4,4,0,0,0,0,4⟩] else []
    else
      if k < 242139 then
        if k = 241192 then [⟨4,4,0,0,2,0,0,4⟩] else []
      else
        if k = 242139 then [⟨0,5,0,3,3,3,0,0⟩] else []

def index1474Part62 (k : ℕ) : List Row :=
  if k < 243162 then
    if k < 242175 then
      if k < 242157 then
        if k = 242151 then [⟨3,0,3,0,5,3,0,0⟩] else []
      else
        if k = 242157 then [⟨0,5,3,0,3,0,3,0⟩] else []
    else
      if k < 242211 then
        if k = 242175 then [⟨0,5,3,3,0,0,0,3⟩,⟨3,3,0,0,5,0,3,0⟩] else []
      else
        if k = 242211 then [⟨3,5,0,0,0,3,0,3⟩] else []
  else
    if k < 243190 then
      if k < 243176 then
        if k = 243162 then [⟨0,2,4,4,0,4,0,0⟩,⟨0,4,0,4,4,2,0,0⟩] else []
      else
        if k = 243176 then [⟨0,3,3,5,0,0,3,0⟩,⟨3,0,0,5,3,3,0,0⟩] else []
    else
      if k < 243206 then
        if k = 243190 then [⟨0,4,4,0,4,0,0,2⟩,⟨0,4,4,2,0,0,4,0⟩,⟨4,0,0,2,4,4,0,0⟩] else []
      else
        if k = 243206 then [⟨4,0,0,4,4,0,0,2⟩] else []

def index1474Part63 (k : ℕ) : List Row :=
  if k < 243238 then
    if k < 243222 then
      if k < 243218 then
        if k = 243212 then [⟨3,0,3,5,0,0,0,3⟩] else []
      else
        if k = 243218 then [⟨3,3,0,3,0,0,5,0⟩,⟨4,0,4,0,0,2,4,0⟩,⟨4,2,0,0,4,0,4,0⟩,⟨5,0,0,3,0,3,3,0⟩] else []
    else
      if k < 243230 then
        if k = 243222 then [⟨4,0,4,0,0,4,0,2⟩] else []
      else
        if k = 243230 then [⟨5,0,0,3,3,0,0,3⟩] else []
  else
    if k < 243254 then
      if k < 243242 then
        if k = 243238 then [⟨4,0,4,2,0,0,0,4⟩] else []
      else
        if k = 243242 then [⟨4,2,0,4,0,0,0,4⟩,⟨5,0,3,0,0,3,0,3⟩] else []
    else
      if k < 243258 then
        if k = 243254 then [⟨4,4,0,0,0,0,4,2⟩] else []
      else
        if k = 243258 then [⟨4,4,0,0,0,2,0,4⟩] else []

def index1474Part64 (k : ℕ) : List Row :=
  if k < 244229 then
    if k < 244211 then
      if k < 244199 then
        if k = 243266 then [⟨5,3,0,0,0,0,3,3⟩] else []
      else
        if k = 244199 then [⟨0,3,3,3,0,5,0,0⟩] else []
    else
      if k < 244217 then
        if k = 244211 then [⟨0,3,5,0,3,0,3,0⟩] else []
      else
        if k = 244217 then [⟨3,0,3,0,3,5,0,0⟩] else []
  else
    if k < 244247 then
      if k < 244235 then
        if k = 244229 then [⟨0,3,5,3,0,0,0,3⟩] else []
      else
        if k = 244235 then [⟨3,0,5,0,0,3,3,0⟩] else []
    else
      if k < 245226 then
        if k = 244247 then [⟨3,0,5,0,3,0,0,3⟩] else []
      else
        if k = 245226 then [⟨0,3,3,0,5,3,0,0⟩] else []

def index1474Part65 (k : ℕ) : List Row :=
  if k < 245244 then
    if k < 245236 then
      if k < 245232 then
        if k = 245228 then [⟨0,4,0,4,2,4,0,0⟩] else []
      else
        if k = 245232 then [⟨0,4,0,4,4,0,2,0⟩,⟨0,4,2,0,4,4,0,0⟩] else []
    else
      if k < 245238 then
        if k = 245236 then [⟨2,0,4,0,4,4,0,0⟩] else []
      else
        if k = 245238 then [⟨3,0,0,3,5,3,0,0⟩] else []
  else
    if k < 245252 then
      if k < 245248 then
        if k = 245244 then [⟨0,5,0,3,3,0,3,0⟩] else []
      else
        if k = 245248 then [⟨0,4,2,4,0,0,4,0⟩,⟨0,4,4,0,0,4,2,0⟩] else []
    else
      if k < 245256 then
        if k = 245252 then [⟨0,4,4,0,2,0,4,0⟩,⟨2,0,4,4,0,0,4,0⟩] else []
      else
        if k = 245256 then [⟨0,5,3,0,0,3,3,0⟩,⟨3,0,3,0,5,0,3,0⟩] else []

def index1474Part66 (k : ℕ) : List Row :=
  if k < 245292 then
    if k < 245272 then
      if k < 245268 then
        if k = 245264 then [⟨4,0,0,4,0,4,2,0⟩] else []
      else
        if k = 245268 then [⟨0,5,3,0,3,0,0,3⟩,⟨2,4,0,0,4,0,4,0⟩,⟨4,0,0,4,2,0,4,0⟩] else []
    else
      if k < 245286 then
        if k = 245272 then [⟨4,0,2,0,4,0,4,0⟩] else []
      else
        if k = 245286 then [⟨3,3,0,0,5,0,0,3⟩] else []
  else
    if k < 245300 then
      if k < 245296 then
        if k = 245292 then [⟨2,4,0,4,0,0,0,4⟩] else []
      else
        if k = 245296 then [⟨4,0,2,4,0,0,0,4⟩] else []
    else
      if k < 245316 then
        if k = 245300 then [⟨4,0,4,0,2,0,0,4⟩] else []
      else
        if k = 245316 then [⟨3,3,3,0,0,0,0,5⟩,⟨3,5,0,0,0,0,3,3⟩] else []

def index1474Part67 (k : ℕ) : List Row :=
  if k < 246299 then
    if k < 246281 then
      if k < 246251 then
        if k = 245328 then [⟨4,4,0,0,0,0,2,4⟩] else []
      else
        if k = 246251 then [⟨0,3,0,5,3,3,0,0⟩] else []
    else
      if k < 246287 then
        if k = 246281 then [⟨3,0,0,5,3,0,3,0⟩] else []
      else
        if k = 246287 then [⟨0,3,3,5,0,0,0,3⟩] else []
  else
    if k < 246329 then
      if k < 246311 then
        if k = 246299 then [⟨3,0,3,3,0,0,5,0⟩] else []
      else
        if k = 246311 then [⟨3,3,0,0,3,0,5,0⟩,⟨5,0,0,0,3,3,3,0⟩] else []
    else
      if k < 246347 then
        if k = 246329 then [⟨5,0,0,3,0,3,0,3⟩] else []
      else
        if k = 246347 then [⟨5,0,3,0,0,0,3,3⟩] else []

def index1474Part68 (k : ℕ) : List Row :=
  if k < 247292 then
    if k < 247286 then
      if k < 247274 then
        if k = 247270 then [⟨0,0,4,4,4,2,0,0⟩] else []
      else
        if k = 247274 then [⟨0,0,5,3,3,3,0,0⟩] else []
    else
      if k < 247290 then
        if k = 247286 then [⟨0,2,4,0,4,4,0,0⟩] else []
      else
        if k = 247290 then [⟨0,4,0,2,4,4,0,0⟩] else []
  else
    if k < 247304 then
      if k < 247302 then
        if k = 247292 then [⟨0,3,3,0,3,5,0,0⟩] else []
      else
        if k = 247302 then [⟨0,2,4,4,0,0,4,0⟩] else []
    else
      if k < 247306 then
        if k = 247304 then [⟨3,0,0,3,3,5,0,0⟩] else []
      else
        if k = 247306 then [⟨0,4,0,4,4,0,0,2⟩] else []

def index1474Part69 (k : ℕ) : List Row :=
  if k < 247334 then
    if k < 247322 then
      if k < 247318 then
        if k = 247310 then [⟨0,3,5,0,0,3,3,0⟩] else []
      else
        if k = 247318 then [⟨0,4,4,0,0,2,4,0⟩] else []
    else
      if k < 247330 then
        if k = 247322 then [⟨0,3,5,0,3,0,0,3⟩,⟨0,4,4,0,0,4,0,2⟩] else []
      else
        if k = 247330 then [⟨4,0,0,2,4,0,4,0⟩] else []
  else
    if k < 247340 then
      if k < 247338 then
        if k = 247334 then [⟨4,0,0,4,0,2,4,0⟩] else []
      else
        if k = 247338 then [⟨0,4,4,2,0,0,0,4⟩,⟨4,0,0,4,0,4,0,2⟩] else []
    else
      if k < 247346 then
        if k = 247340 then [⟨3,3,0,0,0,5,3,0⟩] else []
      else
        if k = 247346 then [⟨3,0,5,0,0,3,0,3⟩] else []

def index1474Part70 (k : ℕ) : List Row :=
  if k < 248331 then
    if k < 247366 then
      if k < 247362 then
        if k = 247350 then [⟨4,2,0,0,0,4,4,0⟩] else []
      else
        if k = 247362 then [⟨4,0,4,0,0,0,4,2⟩] else []
    else
      if k < 248313 then
        if k = 247366 then [⟨4,0,4,0,0,2,0,4⟩,⟨4,2,0,0,4,0,0,4⟩] else []
      else
        if k = 248313 then [⟨0,3,0,3,5,3,0,0⟩] else []
  else
    if k < 248355 then
      if k < 248343 then
        if k = 248331 then [⟨0,3,3,0,5,0,3,0⟩] else []
      else
        if k = 248343 then [⟨0,5,0,3,0,3,3,0⟩,⟨3,0,0,3,5,0,3,0⟩] else []
    else
      if k < 248367 then
        if k = 248355 then [⟨0,5,0,3,3,0,0,3⟩] else []
      else
        if k = 248367 then [⟨0,5,3,0,0,3,0,3⟩,⟨3,0,3,0,5,0,0,3⟩] else []

def index1474Part71 (k : ℕ) : List Row :=
  if k < 249352 then
    if k < 249336 then
      if k < 249332 then
        if k = 248403 then [⟨3,3,0,3,0,0,0,5⟩] else []
      else
        if k = 249332 then [⟨0,0,3,5,3,3,0,0⟩] else []
    else
      if k < 249340 then
        if k = 249336 then [⟨0,0,4,4,2,4,0,0⟩] else []
      else
        if k = 249340 then [⟨0,0,4,4,4,0,2,0⟩] else []
  else
    if k < 249364 then
      if k < 249356 then
        if k = 249352 then [⟨2,0,0,4,4,4,0,0⟩] else []
      else
        if k = 249356 then [⟨0,3,0,5,3,0,3,0⟩] else []
    else
      if k < 249368 then
        if k = 249364 then [⟨0,4,0,4,0,4,2,0⟩] else []
      else
        if k = 249368 then [⟨0,4,0,4,2,0,4,0⟩] else []

def index1474Part72 (k : ℕ) : List Row :=
  if k < 249388 then
    if k < 249376 then
      if k < 249374 then
        if k = 249372 then [⟨0,4,2,0,4,0,4,0⟩] else []
      else
        if k = 249374 then [⟨0,3,3,3,0,0,5,0⟩] else []
    else
      if k < 249380 then
        if k = 249376 then [⟨2,0,4,0,4,0,4,0⟩] else []
      else
        if k = 249380 then [⟨3,0,0,5,0,3,3,0⟩] else []
  else
    if k < 249396 then
      if k < 249392 then
        if k = 249388 then [⟨4,0,0,0,4,4,2,0⟩] else []
      else
        if k = 249392 then [⟨3,0,0,5,3,0,0,3⟩,⟨3,0,3,0,3,0,5,0⟩] else []
    else
      if k < 249400 then
        if k = 249396 then [⟨0,4,2,4,0,0,0,4⟩] else []
      else
        if k = 249400 then [⟨0,4,4,0,2,0,0,4⟩,⟨2,0,4,4,0,0,0,4⟩,⟨2,4,0,0,0,4,4,0⟩] else []

def index1474Part73 (k : ℕ) : List Row :=
  if k < 249422 then
    if k < 249416 then
      if k < 249410 then
        if k = 249404 then [⟨4,0,2,0,0,4,4,0⟩] else []
      else
        if k = 249410 then [⟨3,3,0,0,0,3,5,0⟩] else []
    else
      if k < 249420 then
        if k = 249416 then [⟨2,4,0,0,4,0,0,4⟩,⟨4,0,0,4,2,0,0,4⟩] else []
      else
        if k = 249420 then [⟨4,0,2,0,4,0,0,4⟩] else []
  else
    if k < 249436 then
      if k < 249434 then
        if k = 249422 then [⟨5,0,0,0,3,3,0,3⟩] else []
      else
        if k = 249434 then [⟨5,0,0,3,0,0,3,3⟩] else []
    else
      if k < 250379 then
        if k = 249436 then [⟨4,0,4,0,0,0,2,4⟩] else []
      else
        if k = 250379 then [⟨0,0,5,3,3,0,3,0⟩,⟨0,3,0,3,3,5,0,0⟩] else []

def index1474Part74 (k : ℕ) : List Row :=
  if k < 251402 then
    if k < 251394 then
      if k < 250451 then
        if k = 250421 then [⟨0,3,5,0,0,3,0,3⟩,⟨3,0,3,0,0,5,3,0⟩] else []
      else
        if k = 250451 then [⟨3,0,5,0,0,0,3,3⟩,⟨3,3,0,0,0,5,0,3⟩] else []
    else
      if k < 251398 then
        if k = 251394 then [⟨0,0,3,3,5,3,0,0⟩] else []
      else
        if k = 251398 then [⟨0,0,4,2,4,4,0,0⟩] else []
  else
    if k < 251418 then
      if k < 251414 then
        if k = 251402 then [⟨0,2,0,4,4,4,0,0⟩] else []
      else
        if k = 251414 then [⟨0,0,4,4,4,0,0,2⟩] else []
    else
      if k < 251426 then
        if k = 251418 then [⟨0,3,0,3,5,0,3,0⟩] else []
      else
        if k = 251426 then [⟨0,2,4,0,4,0,4,0⟩] else []

def index1474Part75 (k : ℕ) : List Row :=
  if k < 251442 then
    if k < 251436 then
      if k < 251434 then
        if k = 251430 then [⟨0,4,0,2,4,0,4,0⟩] else []
      else
        if k = 251434 then [⟨0,4,0,4,0,2,4,0⟩] else []
    else
      if k < 251438 then
        if k = 251436 then [⟨0,5,0,0,3,3,3,0⟩] else []
      else
        if k = 251438 then [⟨0,4,0,4,0,4,0,2⟩] else []
  else
    if k < 251454 then
      if k < 251450 then
        if k = 251442 then [⟨0,3,3,0,5,0,0,3⟩] else []
      else
        if k = 251450 then [⟨0,2,4,4,0,0,0,4⟩] else []
    else
      if k < 251458 then
        if k = 251454 then [⟨0,5,0,3,0,3,0,3⟩,⟨3,0,0,3,5,0,0,3⟩] else []
      else
        if k = 251458 then [⟨4,0,0,0,4,2,4,0⟩] else []

def index1474Part76 (k : ℕ) : List Row :=
  if k < 251482 then
    if k < 251472 then
      if k < 251466 then
        if k = 251462 then [⟨0,4,4,0,0,0,4,2⟩,⟨4,0,0,0,4,4,0,2⟩,⟨4,0,0,2,0,4,4,0⟩] else []
      else
        if k = 251466 then [⟨0,4,4,0,0,2,0,4⟩] else []
    else
      if k < 251478 then
        if k = 251472 then [⟨0,5,3,0,0,0,3,3⟩] else []
      else
        if k = 251478 then [⟨4,0,0,2,4,0,0,4⟩,⟨4,0,0,4,0,0,4,2⟩] else []
  else
    if k < 251496 then
      if k < 251484 then
        if k = 251482 then [⟨4,0,0,4,0,2,0,4⟩] else []
      else
        if k = 251484 then [⟨3,0,3,3,0,0,0,5⟩] else []
    else
      if k < 251498 then
        if k = 251496 then [⟨3,3,0,0,3,0,0,5⟩] else []
      else
        if k = 251498 then [⟨4,2,0,0,0,4,0,4⟩] else []

def index1474Part77 (k : ℕ) : List Row :=
  if k < 252491 then
    if k < 252467 then
      if k < 252455 then
        if k = 252437 then [⟨0,0,3,5,3,0,3,0⟩] else []
      else
        if k = 252455 then [⟨0,3,0,5,0,3,3,0⟩] else []
    else
      if k < 252479 then
        if k = 252467 then [⟨0,3,0,5,3,0,0,3⟩,⟨0,3,3,0,3,0,5,0⟩] else []
      else
        if k = 252479 then [⟨3,0,0,3,3,0,5,0⟩] else []
  else
    if k < 253456 then
      if k < 252527 then
        if k = 252491 then [⟨3,0,0,5,0,3,0,3⟩,⟨3,0,3,0,0,3,5,0⟩] else []
      else
        if k = 252527 then [⟨5,0,0,0,3,0,3,3⟩] else []
    else
      if k < 253460 then
        if k = 253456 then [⟨0,0,2,4,4,4,0,0⟩] else []
      else
        if k = 253460 then [⟨0,0,3,3,3,5,0,0⟩] else []

def index1474Part78 (k : ℕ) : List Row :=
  if k < 253490 then
    if k < 253478 then
      if k < 253476 then
        if k = 253472 then [⟨0,0,4,4,0,4,2,0⟩] else []
      else
        if k = 253476 then [⟨0,0,4,4,2,0,4,0⟩] else []
    else
      if k < 253488 then
        if k = 253478 then [⟨0,0,5,3,0,3,3,0⟩] else []
      else
        if k = 253488 then [⟨0,4,0,0,4,4,2,0⟩] else []
  else
    if k < 253496 then
      if k < 253492 then
        if k = 253490 then [⟨0,0,5,3,3,0,0,3⟩] else []
      else
        if k = 253492 then [⟨2,0,0,4,4,0,4,0⟩] else []
    else
      if k < 253504 then
        if k = 253496 then [⟨0,3,3,0,0,5,3,0⟩] else []
      else
        if k = 253504 then [⟨0,4,2,0,0,4,4,0⟩] else []

def index1474Part79 (k : ℕ) : List Row :=
  if k < 253526 then
    if k < 253520 then
      if k < 253516 then
        if k = 253508 then [⟨2,0,4,0,0,4,4,0⟩,⟨3,0,0,3,0,5,3,0⟩] else []
      else
        if k = 253516 then [⟨0,4,0,4,2,0,0,4⟩] else []
    else
      if k < 253524 then
        if k = 253520 then [⟨0,4,2,0,4,0,0,4⟩] else []
      else
        if k = 253524 then [⟨2,0,4,0,4,0,0,4⟩,⟨4,0,0,0,2,4,4,0⟩] else []
  else
    if k < 253536 then
      if k < 253532 then
        if k = 253526 then [⟨0,3,5,0,0,0,3,3⟩] else []
      else
        if k = 253532 then [⟨3,0,3,0,0,5,0,3⟩] else []
    else
      if k < 253548 then
        if k = 253536 then [⟨0,4,4,0,0,0,2,4⟩] else []
      else
        if k = 253548 then [⟨2,4,0,0,0,4,0,4⟩] else []

def index1474Part80 (k : ℕ) : List Row :=
  if k < 254547 then
    if k < 254529 then
      if k < 254499 then
        if k = 253552 then [⟨4,0,0,4,0,0,2,4⟩,⟨4,0,2,0,0,4,0,4⟩] else []
      else
        if k = 254499 then [⟨0,0,3,3,5,0,3,0⟩] else []
    else
      if k < 254535 then
        if k = 254529 then [⟨0,3,0,3,5,0,0,3⟩] else []
      else
        if k = 254535 then [⟨3,0,0,0,5,3,3,0⟩] else []
  else
    if k < 254577 then
      if k < 254559 then
        if k = 254547 then [⟨0,5,0,0,3,3,0,3⟩] else []
      else
        if k = 254559 then [⟨0,3,3,3,0,0,0,5⟩,⟨0,5,0,3,0,0,3,3⟩] else []
    else
      if k < 254595 then
        if k = 254577 then [⟨3,0,3,0,3,0,0,5⟩] else []
      else
        if k = 254595 then [⟨3,3,0,0,0,3,0,5⟩] else []

def index1474Part81 (k : ℕ) : List Row :=
  if k < 255548 then
    if k < 255542 then
      if k < 255538 then
        if k = 255536 then [⟨0,0,3,5,0,3,3,0⟩] else []
      else
        if k = 255538 then [⟨0,0,4,2,4,0,4,0⟩] else []
    else
      if k < 255546 then
        if k = 255542 then [⟨0,0,4,4,0,2,4,0⟩,⟨0,2,0,4,4,0,4,0⟩] else []
      else
        if k = 255546 then [⟨0,0,4,4,0,4,0,2⟩] else []
  else
    if k < 255558 then
      if k < 255554 then
        if k = 255548 then [⟨0,0,3,5,3,0,0,3⟩] else []
      else
        if k = 255554 then [⟨0,3,0,3,3,0,5,0⟩] else []
    else
      if k < 255562 then
        if k = 255558 then [⟨0,2,4,0,0,4,4,0⟩,⟨0,4,0,0,4,2,4,0⟩] else []
      else
        if k = 255562 then [⟨0,4,0,0,4,4,0,2⟩,⟨0,4,0,2,0,4,4,0⟩] else []

def index1474Part82 (k : ℕ) : List Row :=
  if k < 255596 then
    if k < 255578 then
      if k < 255574 then
        if k = 255566 then [⟨0,3,0,5,0,3,0,3⟩,⟨0,3,3,0,0,3,5,0⟩] else []
      else
        if k = 255574 then [⟨0,2,4,0,4,0,0,4⟩] else []
    else
      if k < 255582 then
        if k = 255578 then [⟨0,4,0,2,4,0,0,4⟩,⟨0,4,0,4,0,0,4,2⟩,⟨3,0,0,3,0,3,5,0⟩] else []
      else
        if k = 255582 then [⟨0,4,0,4,0,2,0,4⟩] else []
  else
    if k < 255606 then
      if k < 255602 then
        if k = 255596 then [⟨3,0,0,5,0,0,3,3⟩] else []
      else
        if k = 255602 then [⟨4,0,0,0,4,0,4,2⟩] else []
    else
      if k < 255610 then
        if k = 255606 then [⟨4,0,0,0,4,2,0,4⟩] else []
      else
        if k = 255610 then [⟨4,0,0,2,0,4,0,4⟩] else []

def index1474Part83 (k : ℕ) : List Row :=
  if k < 256589 then
    if k < 256571 then
      if k < 255638 then
        if k = 255626 then [⟨3,3,0,0,0,0,5,3⟩,⟨5,0,0,0,0,3,3,3⟩] else []
      else
        if k = 255638 then [⟨4,2,0,0,0,0,4,4⟩] else []
    else
      if k < 256583 then
        if k = 256571 then [⟨0,0,5,0,3,3,3,0⟩] else []
      else
        if k = 256583 then [⟨0,3,0,3,0,5,3,0⟩] else []
  else
    if k < 256607 then
      if k < 256601 then
        if k = 256589 then [⟨0,0,5,3,0,3,0,3⟩] else []
      else
        if k = 256601 then [⟨3,0,0,0,3,5,3,0⟩] else []
    else
      if k < 256619 then
        if k = 256607 then [⟨0,3,3,0,0,5,0,3⟩] else []
      else
        if k = 256619 then [⟨3,0,0,3,0,5,0,3⟩] else []

def index1474Part84 (k : ℕ) : List Row :=
  if k < 257646 then
    if k < 257624 then
      if k < 257610 then
        if k = 257596 then [⟨0,0,2,4,4,0,4,0⟩,⟨0,0,4,0,4,4,2,0⟩] else []
      else
        if k = 257610 then [⟨0,0,3,3,5,0,0,3⟩,⟨0,3,0,0,5,3,3,0⟩] else []
    else
      if k < 257640 then
        if k = 257624 then [⟨0,0,4,4,2,0,0,4⟩,⟨0,4,0,0,2,4,4,0⟩,⟨2,0,0,4,0,4,4,0⟩] else []
      else
        if k = 257640 then [⟨2,0,0,4,4,0,0,4⟩] else []
  else
    if k < 257656 then
      if k < 257652 then
        if k = 257646 then [⟨3,0,0,0,5,3,0,3⟩] else []
      else
        if k = 257652 then [⟨0,3,3,0,3,0,0,5⟩,⟨0,4,0,4,0,0,2,4⟩,⟨0,4,2,0,0,4,0,4⟩,⟨0,5,0,0,3,0,3,3⟩] else []
    else
      if k < 257664 then
        if k = 257656 then [⟨2,0,4,0,0,4,0,4⟩] else []
      else
        if k = 257664 then [⟨3,0,0,3,3,0,0,5⟩] else []

def index1474Part85 (k : ℕ) : List Row :=
  if k < 257700 then
    if k < 257688 then
      if k < 257676 then
        if k = 257672 then [⟨4,0,0,0,2,4,0,4⟩] else []
      else
        if k = 257676 then [⟨3,0,3,0,0,3,0,5⟩,⟨4,0,0,0,4,0,2,4⟩] else []
    else
      if k < 257692 then
        if k = 257688 then [⟨2,4,0,0,0,0,4,4⟩] else []
      else
        if k = 257692 then [⟨4,0,2,0,0,0,4,4⟩] else []
  else
    if k < 258647 then
      if k < 258635 then
        if k = 257700 then [⟨3,3,0,0,0,0,3,5⟩] else []
      else
        if k = 258635 then [⟨0,0,3,3,3,0,5,0⟩] else []
    else
      if k < 258653 then
        if k = 258647 then [⟨0,0,3,5,0,3,0,3⟩] else []
      else
        if k = 258653 then [⟨0,3,0,3,0,3,5,0⟩] else []

def index1474Part86 (k : ℕ) : List Row :=
  if k < 259670 then
    if k < 259664 then
      if k < 258707 then
        if k = 258671 then [⟨0,3,0,5,0,0,3,3⟩,⟨3,0,0,0,3,3,5,0⟩] else []
      else
        if k = 258707 then [⟨3,0,3,0,0,0,5,3⟩] else []
    else
      if k < 259666 then
        if k = 259664 then [⟨0,0,3,3,0,5,3,0⟩] else []
      else
        if k = 259666 then [⟨0,0,4,0,4,2,4,0⟩] else []
  else
    if k < 259676 then
      if k < 259674 then
        if k = 259670 then [⟨0,0,4,0,4,4,0,2⟩,⟨0,0,4,2,0,4,4,0⟩] else []
      else
        if k = 259674 then [⟨0,2,0,4,0,4,4,0⟩] else []
    else
      if k < 259682 then
        if k = 259676 then [⟨0,3,0,0,3,5,3,0⟩] else []
      else
        if k = 259682 then [⟨0,0,5,0,3,3,0,3⟩] else []

def index1474Part87 (k : ℕ) : List Row :=
  if k < 259706 then
    if k < 259694 then
      if k < 259690 then
        if k = 259686 then [⟨0,0,4,2,4,0,0,4⟩,⟨0,0,4,4,0,0,4,2⟩] else []
      else
        if k = 259690 then [⟨0,0,4,4,0,2,0,4⟩,⟨0,2,0,4,4,0,0,4⟩] else []
    else
      if k < 259702 then
        if k = 259694 then [⟨0,0,5,3,0,0,3,3⟩,⟨0,3,0,3,0,5,0,3⟩] else []
      else
        if k = 259702 then [⟨0,4,0,0,4,0,4,2⟩] else []
  else
    if k < 259712 then
      if k < 259710 then
        if k = 259706 then [⟨0,2,4,0,0,4,0,4⟩,⟨0,4,0,0,4,2,0,4⟩] else []
      else
        if k = 259710 then [⟨0,4,0,2,0,4,0,4⟩] else []
    else
      if k < 259734 then
        if k = 259712 then [⟨3,0,0,0,3,5,0,3⟩] else []
      else
        if k = 259734 then [⟨4,0,0,0,0,4,4,2⟩] else []

def index1474Part88 (k : ℕ) : List Row :=
  if k < 260751 then
    if k < 260721 then
      if k < 260691 then
        if k = 259750 then [⟨4,0,0,2,0,0,4,4⟩] else []
      else
        if k = 260691 then [⟨0,0,3,0,5,3,3,0⟩] else []
    else
      if k < 260739 then
        if k = 260721 then [⟨0,3,0,0,5,3,0,3⟩] else []
      else
        if k = 260739 then [⟨0,3,0,3,3,0,0,5⟩] else []
  else
    if k < 260781 then
      if k < 260763 then
        if k = 260751 then [⟨0,3,3,0,0,3,0,5⟩,⟨0,5,0,0,0,3,3,3⟩,⟨3,0,0,0,5,0,3,3⟩] else []
      else
        if k = 260763 then [⟨3,0,0,3,0,3,0,5⟩] else []
    else
      if k < 261712 then
        if k = 260781 then [⟨3,0,3,0,0,0,3,5⟩] else []
      else
        if k = 261712 then [⟨0,0,0,4,4,4,2,0⟩] else []

def index1474Part89 (k : ℕ) : List Row :=
  if k < 261744 then
    if k < 261732 then
      if k < 261728 then
        if k = 261716 then [⟨0,0,0,5,3,3,3,0⟩] else []
      else
        if k = 261728 then [⟨0,0,2,4,0,4,4,0⟩] else []
    else
      if k < 261734 then
        if k = 261732 then [⟨0,0,4,0,2,4,4,0⟩] else []
      else
        if k = 261734 then [⟨0,0,3,3,0,3,5,0⟩] else []
  else
    if k < 261748 then
      if k < 261746 then
        if k = 261744 then [⟨0,0,2,4,4,0,0,4⟩] else []
      else
        if k = 261746 then [⟨0,3,0,0,3,3,5,0⟩] else []
    else
      if k < 261752 then
        if k = 261748 then [⟨2,0,0,0,4,4,4,0⟩] else []
      else
        if k = 261752 then [⟨0,0,3,5,0,0,3,3⟩] else []

def index1474Part90 (k : ℕ) : List Row :=
  if k < 261792 then
    if k < 261776 then
      if k < 261772 then
        if k = 261760 then [⟨0,0,4,4,0,0,2,4⟩] else []
      else
        if k = 261772 then [⟨0,4,0,0,2,4,0,4⟩,⟨2,0,0,4,0,4,0,4⟩] else []
    else
      if k < 261782 then
        if k = 261776 then [⟨0,4,0,0,4,0,2,4⟩] else []
      else
        if k = 261782 then [⟨0,3,3,0,0,0,5,3⟩] else []
  else
    if k < 261796 then
      if k < 261794 then
        if k = 261792 then [⟨0,4,2,0,0,0,4,4⟩] else []
      else
        if k = 261794 then [⟨3,0,0,3,0,0,5,3⟩] else []
    else
      if k < 261808 then
        if k = 261796 then [⟨2,0,4,0,0,0,4,4⟩] else []
      else
        if k = 261808 then [⟨4,0,0,0,0,4,2,4⟩] else []

def index1474Part91 (k : ℕ) : List Row :=
  if k < 263778 then
    if k < 262775 then
      if k < 262757 then
        if k = 261812 then [⟨4,0,0,0,2,0,4,4⟩] else []
      else
        if k = 262757 then [⟨0,0,3,0,3,5,3,0⟩] else []
    else
      if k < 262787 then
        if k = 262775 then [⟨0,0,3,3,0,5,0,3⟩] else []
      else
        if k = 262787 then [⟨0,0,5,0,3,0,3,3⟩,⟨0,3,0,0,3,5,0,3⟩] else []
  else
    if k < 263786 then
      if k < 263782 then
        if k = 263778 then [⟨0,0,0,3,5,3,3,0⟩] else []
      else
        if k = 263782 then [⟨0,0,0,4,4,2,4,0⟩] else []
    else
      if k < 263798 then
        if k = 263786 then [⟨0,0,0,4,4,4,0,2⟩] else []
      else
        if k = 263798 then [⟨0,2,0,0,4,4,4,0⟩] else []

def index1474Part92 (k : ℕ) : List Row :=
  if k < 263820 then
    if k < 263814 then
      if k < 263810 then
        if k = 263802 then [⟨0,0,3,0,5,3,0,3⟩] else []
      else
        if k = 263810 then [⟨0,0,4,0,4,0,4,2⟩] else []
    else
      if k < 263818 then
        if k = 263814 then [⟨0,0,4,0,4,2,0,4⟩] else []
      else
        if k = 263818 then [⟨0,0,4,2,0,4,0,4⟩] else []
  else
    if k < 263826 then
      if k < 263822 then
        if k = 263820 then [⟨0,0,3,3,3,0,0,5⟩] else []
      else
        if k = 263822 then [⟨0,2,0,4,0,4,0,4⟩] else []
    else
      if k < 263834 then
        if k = 263826 then [⟨0,3,0,0,5,0,3,3⟩] else []
      else
        if k = 263834 then [⟨0,4,0,0,0,4,4,2⟩] else []

def index1474Part93 (k : ℕ) : List Row :=
  if k < 263868 then
    if k < 263850 then
      if k < 263846 then
        if k = 263838 then [⟨0,3,0,3,0,3,0,5⟩] else []
      else
        if k = 263846 then [⟨0,2,4,0,0,0,4,4⟩] else []
    else
      if k < 263856 then
        if k = 263850 then [⟨0,4,0,2,0,0,4,4⟩] else []
      else
        if k = 263856 then [⟨0,3,3,0,0,0,3,5⟩,⟨3,0,0,0,3,3,0,5⟩] else []
  else
    if k < 264827 then
      if k < 263878 then
        if k = 263868 then [⟨3,0,0,3,0,0,3,5⟩] else []
      else
        if k = 263878 then [⟨4,0,0,0,0,2,4,4⟩] else []
    else
      if k < 264869 then
        if k = 264827 then [⟨0,0,0,5,3,3,0,3⟩,⟨0,0,3,0,3,3,5,0⟩] else []
      else
        if k = 264869 then [⟨0,3,0,3,0,0,5,3⟩] else []

def index1474Part94 (k : ℕ) : List Row :=
  if k < 265868 then
    if k < 265848 then
      if k < 265844 then
        if k = 264887 then [⟨3,0,0,0,3,0,5,3⟩] else []
      else
        if k = 265844 then [⟨0,0,0,3,3,5,3,0⟩] else []
    else
      if k < 265852 then
        if k = 265848 then [⟨0,0,0,4,2,4,4,0⟩] else []
      else
        if k = 265852 then [⟨0,0,2,0,4,4,4,0⟩] else []
  else
    if k < 265880 then
      if k < 265876 then
        if k = 265868 then [⟨0,0,3,0,3,5,0,3⟩] else []
      else
        if k = 265876 then [⟨0,0,2,4,0,4,0,4⟩] else []
    else
      if k < 265884 then
        if k = 265880 then [⟨0,0,4,0,2,4,0,4⟩] else []
      else
        if k = 265884 then [⟨0,0,4,0,4,0,2,4⟩] else []

def index1474Part95 (k : ℕ) : List Row :=
  if k < 265916 then
    if k < 265908 then
      if k < 265896 then
        if k = 265886 then [⟨0,0,5,0,0,3,3,3⟩] else []
      else
        if k = 265896 then [⟨2,0,0,0,4,4,0,4⟩] else []
    else
      if k < 265912 then
        if k = 265908 then [⟨0,4,0,0,0,4,2,4⟩] else []
      else
        if k = 265912 then [⟨0,4,0,0,2,0,4,4⟩,⟨2,0,0,4,0,0,4,4⟩] else []
  else
    if k < 266907 then
      if k < 266889 then
        if k = 265916 then [⟨3,0,0,0,0,5,3,3⟩] else []
      else
        if k = 266889 then [⟨0,0,0,3,5,3,0,3⟩] else []
    else
      if k < 266919 then
        if k = 266907 then [⟨0,0,3,0,5,0,3,3⟩] else []
      else
        if k = 266919 then [⟨0,0,3,3,0,3,0,5⟩] else []

def index1474Part96 (k : ℕ) : List Row :=
  if k < 267914 then
    if k < 266961 then
      if k < 266943 then
        if k = 266931 then [⟨0,3,0,0,3,3,0,5⟩] else []
      else
        if k = 266943 then [⟨0,3,0,3,0,0,3,5⟩] else []
    else
      if k < 267910 then
        if k = 266961 then [⟨3,0,0,0,3,0,3,5⟩] else []
      else
        if k = 267910 then [⟨0,0,0,2,4,4,4,0⟩] else []
  else
    if k < 267930 then
      if k < 267926 then
        if k = 267914 then [⟨0,0,0,3,3,3,5,0⟩] else []
      else
        if k = 267926 then [⟨0,0,0,4,4,0,4,2⟩] else []
    else
      if k < 267932 then
        if k = 267930 then [⟨0,0,0,4,4,2,0,4⟩] else []
      else
        if k = 267932 then [⟨0,0,0,5,3,0,3,3⟩] else []

def index1474Part97 (k : ℕ) : List Row :=
  if k < 267962 then
    if k < 267950 then
      if k < 267946 then
        if k = 267942 then [⟨0,0,4,0,0,4,4,2⟩] else []
      else
        if k = 267946 then [⟨0,2,0,0,4,4,0,4⟩] else []
    else
      if k < 267958 then
        if k = 267950 then [⟨0,0,3,3,0,0,5,3⟩] else []
      else
        if k = 267958 then [⟨0,0,4,2,0,0,4,4⟩] else []
  else
    if k < 267986 then
      if k < 267978 then
        if k = 267962 then [⟨0,2,0,4,0,0,4,4⟩,⟨0,3,0,0,3,0,5,3⟩] else []
      else
        if k = 267978 then [⟨0,4,0,0,0,2,4,4⟩] else []
    else
      if k < 268955 then
        if k = 267986 then [⟨3,0,0,0,0,3,5,3⟩] else []
      else
        if k = 268955 then [⟨0,0,0,3,3,5,0,3⟩] else []

def index1474Part98 (k : ℕ) : List Row :=
  if k < 270012 then
    if k < 269996 then
      if k < 269994 then
        if k = 268991 then [⟨0,3,0,0,0,5,3,3⟩] else []
      else
        if k = 269994 then [⟨0,0,0,3,5,0,3,3⟩] else []
    else
      if k < 270000 then
        if k = 269996 then [⟨0,0,0,4,2,4,0,4⟩] else []
      else
        if k = 270000 then [⟨0,0,0,4,4,0,2,4⟩,⟨0,0,2,0,4,4,0,4⟩] else []
  else
    if k < 270020 then
      if k < 270016 then
        if k = 270012 then [⟨0,0,3,0,3,3,0,5⟩] else []
      else
        if k = 270016 then [⟨0,0,2,4,0,0,4,4⟩,⟨0,0,4,0,0,4,2,4⟩] else []
    else
      if k < 270024 then
        if k = 270020 then [⟨0,0,4,0,2,0,4,4⟩] else []
      else
        if k = 270024 then [⟨0,0,3,3,0,0,3,5⟩] else []

def index1474Part99 (k : ℕ) : List Row :=
  if k < 271061 then
    if k < 271031 then
      if k < 270060 then
        if k = 270036 then [⟨0,3,0,0,3,0,3,5⟩,⟨2,0,0,0,4,0,4,4⟩] else []
      else
        if k = 270060 then [⟨3,0,0,0,0,3,3,5⟩] else []
    else
      if k < 271043 then
        if k = 271031 then [⟨0,0,0,5,0,3,3,3⟩] else []
      else
        if k = 271043 then [⟨0,0,3,0,3,0,5,3⟩] else []
  else
    if k < 272072 then
      if k < 272058 then
        if k = 271061 then [⟨0,3,0,0,0,3,5,3⟩] else []
      else
        if k = 272058 then [⟨0,0,0,2,4,4,0,4⟩,⟨0,0,0,4,0,4,4,2⟩] else []
    else
      if k < 272086 then
        if k = 272072 then [⟨0,0,3,0,0,5,3,3⟩] else []
      else
        if k = 272086 then [⟨0,0,4,0,0,2,4,4⟩,⟨0,2,0,0,4,0,4,4⟩] else []

def index1474Part100 (k : ℕ) : List Row :=
  if k < 274132 then
    if k < 273135 then
      if k < 273117 then
        if k = 273099 then [⟨0,0,0,3,3,3,0,5⟩] else []
      else
        if k = 273117 then [⟨0,0,3,0,3,0,3,5⟩] else []
    else
      if k < 274130 then
        if k = 273135 then [⟨0,3,0,0,0,3,3,5⟩] else []
      else
        if k = 274130 then [⟨0,0,0,3,3,0,5,3⟩] else []
  else
    if k < 274140 then
      if k < 274136 then
        if k = 274132 then [⟨0,0,0,4,0,4,2,4⟩] else []
      else
        if k = 274136 then [⟨0,0,0,4,2,0,4,4⟩] else []
    else
      if k < 274142 then
        if k = 274140 then [⟨0,0,2,0,4,0,4,4⟩] else []
      else
        if k = 274142 then [⟨0,0,3,0,0,3,5,3⟩] else []

def index1474Part101 (k : ℕ) : List Row :=
  if k < 276198 then
    if k < 276182 then
      if k < 275159 then
        if k = 274168 then [⟨2,0,0,0,0,4,4,4⟩] else []
      else
        if k = 275159 then [⟨0,0,0,3,0,5,3,3⟩] else []
    else
      if k < 276186 then
        if k = 276182 then [⟨0,0,0,0,4,4,4,2⟩] else []
      else
        if k = 276186 then [⟨0,0,0,0,5,3,3,3⟩] else []
  else
    if k < 276204 then
      if k < 276202 then
        if k = 276198 then [⟨0,0,0,2,4,0,4,4⟩] else []
      else
        if k = 276202 then [⟨0,0,0,4,0,2,4,4⟩] else []
    else
      if k < 276216 then
        if k = 276204 then [⟨0,0,0,3,3,0,3,5⟩] else []
      else
        if k = 276216 then [⟨0,0,3,0,0,3,3,5⟩] else []

def index1474Part102 (k : ℕ) : List Row :=
  if k < 278272 then
    if k < 278252 then
      if k < 277229 then
        if k = 276218 then [⟨0,2,0,0,0,4,4,4⟩] else []
      else
        if k = 277229 then [⟨0,0,0,3,0,3,5,3⟩] else []
    else
      if k < 278256 then
        if k = 278252 then [⟨0,0,0,0,3,5,3,3⟩] else []
      else
        if k = 278256 then [⟨0,0,0,0,4,4,2,4⟩] else []
  else
    if k < 280322 then
      if k < 279303 then
        if k = 278272 then [⟨0,0,2,0,0,4,4,4⟩] else []
      else
        if k = 279303 then [⟨0,0,0,3,0,3,3,5⟩] else []
    else
      if k < 280326 then
        if k = 280322 then [⟨0,0,0,0,3,3,5,3⟩] else []
      else
        if k = 280326 then [⟨0,0,0,0,4,2,4,4⟩] else []

def index1474Part103 (k : ℕ) : List Row :=
  if k < 282392 then
    if k = 280330 then [⟨0,0,0,2,0,4,4,4⟩] else []
  else
    if k < 282396 then
      if k = 282392 then [⟨0,0,0,0,2,4,4,4⟩] else []
    else
      if k = 282396 then [⟨0,0,0,0,3,3,3,5⟩] else []

def index1474 (k : ℕ) : List Row :=
  if k < 233927 then
    if k < 53486 then
      if k < 43172 then
        if k < 34964 then
          if k < 30816 then
            if k < 24644 then
              index1474Part0 k
            else
              if k < 28760 then
                index1474Part1 k
              else
                index1474Part2 k
          else
            if k < 31883 then
              index1474Part3 k
            else
              if k < 33915 then
                index1474Part4 k
              else
                index1474Part5 k
        else
          if k < 39042 then
            if k < 35991 then
              index1474Part6 k
            else
              if k < 38003 then
                index1474Part7 k
              else
                index1474Part8 k
          else
            if k < 41124 then
              if k < 40091 then
                index1474Part9 k
              else
                index1474Part10 k
            else
              if k < 42147 then
                index1474Part11 k
              else
                index1474Part12 k
      else
        if k < 48315 then
          if k < 45276 then
            if k < 44195 then
              index1474Part13 k
            else
              if k < 44279 then
                index1474Part14 k
              else
                index1474Part15 k
          else
            if k < 46295 then
              index1474Part16 k
            else
              if k < 47312 then
                index1474Part17 k
              else
                index1474Part18 k
        else
          if k < 50399 then
            if k < 48391 then
              index1474Part19 k
            else
              if k < 49394 then
                index1474Part20 k
              else
                index1474Part21 k
          else
            if k < 51472 then
              if k < 50483 then
                index1474Part22 k
              else
                index1474Part23 k
            else
              if k < 52487 then
                index1474Part24 k
              else
                index1474Part25 k
    else
      if k < 65924 then
        if k < 58635 then
          if k < 55586 then
            if k < 54507 then
              index1474Part26 k
            else
              if k < 54567 then
                index1474Part27 k
              else
                index1474Part28 k
          else
            if k < 56603 then
              index1474Part29 k
            else
              if k < 57618 then
                index1474Part30 k
              else
                index1474Part31 k
        else
          if k < 61742 then
            if k < 59664 then
              index1474Part32 k
            else
              if k < 60699 then
                index1474Part33 k
              else
                index1474Part34 k
          else
            if k < 63822 then
              if k < 62775 then
                index1474Part35 k
              else
                index1474Part36 k
            else
              if k < 64851 then
                index1474Part37 k
              else
                index1474Part38 k
      else
        if k < 220524 then
          if k < 71051 then
            if k < 67922 then
              index1474Part39 k
            else
              if k < 68999 then
                index1474Part40 k
              else
                index1474Part41 k
          else
            if k < 73107 then
              index1474Part42 k
            else
              if k < 78254 then
                index1474Part43 k
              else
                index1474Part44 k
        else
          if k < 227771 then
            if k < 224632 then
              index1474Part45 k
            else
              if k < 226704 then
                index1474Part46 k
              else
                index1474Part47 k
          else
            if k < 231839 then
              if k < 230818 then
                index1474Part48 k
              else
                index1474Part49 k
            else
              if k < 232892 then
                index1474Part50 k
              else
                index1474Part51 k
  else
    if k < 253472 then
      if k < 245228 then
        if k < 239070 then
          if k < 237004 then
            if k < 234946 then
              index1474Part52 k
            else
              if k < 235959 then
                index1474Part53 k
              else
                index1474Part54 k
          else
            if k < 237040 then
              index1474Part55 k
            else
              if k < 239030 then
                index1474Part56 k
              else
                index1474Part57 k
        else
          if k < 241136 then
            if k < 239126 then
              index1474Part58 k
            else
              if k < 241106 then
                index1474Part59 k
              else
                index1474Part60 k
          else
            if k < 243212 then
              if k < 242151 then
                index1474Part61 k
              else
                index1474Part62 k
            else
              if k < 243266 then
                index1474Part63 k
              else
                index1474Part64 k
      else
        if k < 248403 then
          if k < 247270 then
            if k < 245264 then
              index1474Part65 k
            else
              if k < 245328 then
                index1474Part66 k
              else
                index1474Part67 k
          else
            if k < 247310 then
              index1474Part68 k
            else
              if k < 247350 then
                index1474Part69 k
              else
                index1474Part70 k
        else
          if k < 250421 then
            if k < 249372 then
              index1474Part71 k
            else
              if k < 249404 then
                index1474Part72 k
              else
                index1474Part73 k
          else
            if k < 251462 then
              if k < 251430 then
                index1474Part74 k
              else
                index1474Part75 k
            else
              if k < 252437 then
                index1474Part76 k
              else
                index1474Part77 k
    else
      if k < 261812 then
        if k < 257596 then
          if k < 255536 then
            if k < 253508 then
              index1474Part78 k
            else
              if k < 253552 then
                index1474Part79 k
              else
                index1474Part80 k
          else
            if k < 255566 then
              index1474Part81 k
            else
              if k < 255626 then
                index1474Part82 k
              else
                index1474Part83 k
        else
          if k < 259686 then
            if k < 257672 then
              index1474Part84 k
            else
              if k < 258671 then
                index1474Part85 k
              else
                index1474Part86 k
          else
            if k < 261716 then
              if k < 259750 then
                index1474Part87 k
              else
                index1474Part88 k
            else
              if k < 261760 then
                index1474Part89 k
              else
                index1474Part90 k
      else
        if k < 267942 then
          if k < 264887 then
            if k < 263802 then
              index1474Part91 k
            else
              if k < 263838 then
                index1474Part92 k
              else
                index1474Part93 k
          else
            if k < 265886 then
              index1474Part94 k
            else
              if k < 266931 then
                index1474Part95 k
              else
                index1474Part96 k
        else
          if k < 273099 then
            if k < 268991 then
              index1474Part97 k
            else
              if k < 270036 then
                index1474Part98 k
              else
                index1474Part99 k
          else
            if k < 276218 then
              if k < 274168 then
                index1474Part100 k
              else
                index1474Part101 k
            else
              if k < 280330 then
                index1474Part102 k
              else
                index1474Part103 k

private theorem coverage :
    (rowList 14 7 4 1).all (fun r => (index1474 (200000 * weight 14 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1474 {r : Row} (h : OnRow 14 7 4 1 r) :
    r ∈ index1474 (200000 * weight 14 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
