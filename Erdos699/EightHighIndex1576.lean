module

public import Erdos699.EightHighRows

/-! # Moment lookup for degree 15, row 7 with 6 nonzero entries -/

@[expose] public section
namespace Erdos699.Peaks.Eight.Quint.Geo.High
open Wide Nine

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 100000000

def index1576Part0 (k : ℕ) : List Row :=
  if k < 33903 then
    if k < 32876 then
      if k < 32874 then
        if k = 31843 then [⟨3,3,3,3,2,1,0,0⟩] else []
      else
        if k = 32874 then [⟨3,3,3,2,3,1,0,0⟩] else []
    else
      if k < 32878 then
        if k = 32876 then [⟨3,3,3,3,1,2,0,0⟩] else []
      else
        if k = 32878 then [⟨3,3,3,3,2,0,1,0⟩] else []
  else
    if k < 33909 then
      if k < 33907 then
        if k = 33903 then [⟨3,3,2,3,3,1,0,0⟩] else []
      else
        if k = 33907 then [⟨3,3,3,2,2,2,0,0⟩] else []
    else
      if k < 33915 then
        if k = 33909 then [⟨3,3,3,2,3,0,1,0⟩] else []
      else
        if k = 33915 then [⟨3,3,3,3,2,0,0,1⟩] else []

def index1576Part1 (k : ℕ) : List Row :=
  if k < 34944 then
    if k < 34938 then
      if k < 34936 then
        if k = 34930 then [⟨3,2,3,3,3,1,0,0⟩] else []
      else
        if k = 34936 then [⟨3,3,2,3,2,2,0,0⟩] else []
    else
      if k < 34940 then
        if k = 34938 then [⟨3,3,2,3,3,0,1,0⟩,⟨3,3,3,1,3,2,0,0⟩] else []
      else
        if k = 34940 then [⟨3,3,3,2,1,3,0,0⟩] else []
  else
    if k < 35955 then
      if k < 34946 then
        if k = 34944 then [⟨3,3,3,3,0,2,1,0⟩] else []
      else
        if k = 34946 then [⟨3,3,3,2,3,0,0,1⟩,⟨3,3,3,3,1,0,2,0⟩] else []
    else
      if k < 35963 then
        if k = 35955 then [⟨2,3,3,3,3,1,0,0⟩] else []
      else
        if k = 35963 then [⟨3,2,3,3,2,2,0,0⟩] else []

def index1576Part2 (k : ℕ) : List Row :=
  if k < 35975 then
    if k < 35969 then
      if k < 35967 then
        if k = 35965 then [⟨3,2,3,3,3,0,1,0⟩] else []
      else
        if k = 35967 then [⟨3,3,2,2,3,2,0,0⟩] else []
    else
      if k < 35971 then
        if k = 35969 then [⟨3,3,2,3,1,3,0,0⟩] else []
      else
        if k = 35971 then [⟨3,3,3,1,2,3,0,0⟩] else []
  else
    if k < 35979 then
      if k < 35977 then
        if k = 35975 then [⟨3,3,2,3,3,0,0,1⟩] else []
      else
        if k = 35977 then [⟨3,3,3,2,2,0,2,0⟩] else []
    else
      if k < 35981 then
        if k = 35979 then [⟨3,3,3,3,0,1,2,0⟩] else []
      else
        if k = 35981 then [⟨3,3,3,3,0,2,0,1⟩] else []

def index1576Part3 (k : ℕ) : List Row :=
  if k < 37000 then
    if k < 36994 then
      if k < 36990 then
        if k = 36988 then [⟨2,3,3,3,2,2,0,0⟩] else []
      else
        if k = 36990 then [⟨2,3,3,3,3,0,1,0⟩] else []
    else
      if k < 36996 then
        if k = 36994 then [⟨3,2,3,2,3,2,0,0⟩] else []
      else
        if k = 36996 then [⟨3,2,3,3,1,3,0,0⟩,⟨3,3,1,3,3,2,0,0⟩] else []
  else
    if k < 37006 then
      if k < 37002 then
        if k = 37000 then [⟨3,3,2,2,2,3,0,0⟩] else []
      else
        if k = 37002 then [⟨3,2,3,3,3,0,0,1⟩] else []
    else
      if k < 37008 then
        if k = 37006 then [⟨3,3,2,3,2,0,2,0⟩] else []
      else
        if k = 37008 then [⟨3,3,3,1,3,0,2,0⟩,⟨3,3,3,2,0,3,1,0⟩] else []

def index1576Part4 (k : ℕ) : List Row :=
  if k < 38027 then
    if k < 38021 then
      if k < 38019 then
        if k = 37020 then [⟨3,3,3,3,1,0,0,2⟩] else []
      else
        if k = 38019 then [⟨2,3,3,2,3,2,0,0⟩] else []
    else
      if k < 38023 then
        if k = 38021 then [⟨2,3,3,3,1,3,0,0⟩] else []
      else
        if k = 38023 then [⟨3,2,2,3,3,2,0,0⟩] else []
  else
    if k < 38031 then
      if k < 38029 then
        if k = 38027 then [⟨2,3,3,3,3,0,0,1⟩,⟨3,2,3,2,2,3,0,0⟩] else []
      else
        if k = 38029 then [⟨3,3,1,3,2,3,0,0⟩] else []
    else
      if k < 38033 then
        if k = 38031 then [⟨3,3,2,1,3,3,0,0⟩] else []
      else
        if k = 38033 then [⟨3,2,3,3,2,0,2,0⟩] else []

def index1576Part5 (k : ℕ) : List Row :=
  if k < 38053 then
    if k < 38045 then
      if k < 38043 then
        if k = 38037 then [⟨3,3,2,2,3,0,2,0⟩,⟨3,3,2,3,0,3,1,0⟩,⟨3,3,3,0,3,2,1,0⟩] else []
      else
        if k = 38043 then [⟨3,3,3,2,0,2,2,0⟩] else []
    else
      if k < 38051 then
        if k = 38045 then [⟨3,3,3,2,0,3,0,1⟩,⟨3,3,3,2,1,0,3,0⟩] else []
      else
        if k = 38051 then [⟨3,3,3,2,2,0,0,2⟩,⟨3,3,3,3,0,0,2,1⟩] else []
  else
    if k < 39050 then
      if k < 39048 then
        if k = 38053 then [⟨3,3,3,3,0,1,0,2⟩] else []
      else
        if k = 39048 then [⟨2,3,2,3,3,2,0,0⟩] else []
    else
      if k < 39052 then
        if k = 39050 then [⟨3,1,3,3,3,2,0,0⟩] else []
      else
        if k = 39052 then [⟨2,3,3,2,2,3,0,0⟩] else []

def index1576Part6 (k : ℕ) : List Row :=
  if k < 39066 then
    if k < 39060 then
      if k < 39058 then
        if k = 39056 then [⟨3,2,2,3,2,3,0,0⟩] else []
      else
        if k = 39058 then [⟨2,3,3,3,2,0,2,0⟩,⟨3,2,3,1,3,3,0,0⟩] else []
    else
      if k < 39064 then
        if k = 39060 then [⟨3,3,1,2,3,3,0,0⟩] else []
      else
        if k = 39064 then [⟨3,2,3,2,3,0,2,0⟩,⟨3,2,3,3,0,3,1,0⟩] else []
  else
    if k < 39072 then
      if k < 39070 then
        if k = 39066 then [⟨3,3,1,3,3,0,2,0⟩] else []
      else
        if k = 39070 then [⟨3,3,3,0,2,3,1,0⟩] else []
    else
      if k < 39074 then
        if k = 39072 then [⟨3,3,2,3,0,2,2,0⟩,⟨3,3,3,0,3,1,2,0⟩] else []
      else
        if k = 39074 then [⟨3,3,2,3,0,3,0,1⟩,⟨3,3,2,3,1,0,3,0⟩,⟨3,3,3,0,3,2,0,1⟩] else []

def index1576Part7 (k : ℕ) : List Row :=
  if k < 39088 then
    if k < 39080 then
      if k < 39078 then
        if k = 39076 then [⟨3,3,3,1,2,0,3,0⟩] else []
      else
        if k = 39078 then [⟨3,3,3,2,0,1,3,0⟩] else []
    else
      if k < 39082 then
        if k = 39080 then [⟨3,3,2,3,2,0,0,2⟩] else []
      else
        if k = 39082 then [⟨3,3,3,1,3,0,0,2⟩] else []
  else
    if k < 40081 then
      if k < 40075 then
        if k = 39088 then [⟨3,3,3,3,0,0,1,2⟩] else []
      else
        if k = 40075 then [⟨2,2,3,3,3,2,0,0⟩] else []
    else
      if k < 40083 then
        if k = 40081 then [⟨2,3,2,3,2,3,0,0⟩] else []
      else
        if k = 40083 then [⟨2,3,3,1,3,3,0,0⟩,⟨3,1,3,3,2,3,0,0⟩] else []

def index1576Part8 (k : ℕ) : List Row :=
  if k < 40101 then
    if k < 40093 then
      if k < 40089 then
        if k = 40087 then [⟨3,2,2,2,3,3,0,0⟩] else []
      else
        if k = 40089 then [⟨2,3,3,2,3,0,2,0⟩,⟨2,3,3,3,0,3,1,0⟩] else []
    else
      if k < 40099 then
        if k = 40093 then [⟨3,2,2,3,3,0,2,0⟩] else []
      else
        if k = 40099 then [⟨3,2,3,3,0,2,2,0⟩] else []
  else
    if k < 40107 then
      if k < 40105 then
        if k = 40101 then [⟨3,2,3,3,0,3,0,1⟩,⟨3,2,3,3,1,0,3,0⟩] else []
      else
        if k = 40105 then [⟨3,3,2,2,2,0,3,0⟩,⟨3,3,3,0,2,2,2,0⟩] else []
    else
      if k < 40111 then
        if k = 40107 then [⟨3,2,3,3,2,0,0,2⟩,⟨3,3,2,3,0,1,3,0⟩,⟨3,3,3,0,2,3,0,1⟩,⟨3,3,3,1,0,3,2,0⟩] else []
      else
        if k = 40111 then [⟨3,3,2,2,3,0,0,2⟩] else []

def index1576Part9 (k : ℕ) : List Row :=
  if k < 41114 then
    if k < 41108 then
      if k < 41100 then
        if k = 40117 then [⟨3,3,3,2,0,2,0,2⟩] else []
      else
        if k = 41100 then [⟨1,3,3,3,3,2,0,0⟩] else []
    else
      if k < 41112 then
        if k = 41108 then [⟨2,2,3,3,2,3,0,0⟩] else []
      else
        if k = 41112 then [⟨2,3,2,2,3,3,0,0⟩] else []
  else
    if k < 41118 then
      if k < 41116 then
        if k = 41114 then [⟨3,1,3,2,3,3,0,0⟩] else []
      else
        if k = 41116 then [⟨3,2,1,3,3,3,0,0⟩] else []
    else
      if k < 41120 then
        if k = 41118 then [⟨2,3,2,3,3,0,2,0⟩] else []
      else
        if k = 41120 then [⟨3,1,3,3,3,0,2,0⟩] else []

def index1576Part10 (k : ℕ) : List Row :=
  if k < 41134 then
    if k < 41130 then
      if k < 41126 then
        if k = 41124 then [⟨2,3,3,3,0,2,2,0⟩,⟨3,3,0,3,3,2,1,0⟩] else []
      else
        if k = 41126 then [⟨2,3,3,3,0,3,0,1⟩,⟨2,3,3,3,1,0,3,0⟩] else []
    else
      if k < 41132 then
        if k = 41130 then [⟨3,3,2,0,3,3,1,0⟩] else []
      else
        if k = 41132 then [⟨2,3,3,3,2,0,0,2⟩,⟨3,2,3,2,2,0,3,0⟩] else []
  else
    if k < 41138 then
      if k < 41136 then
        if k = 41134 then [⟨3,2,3,3,0,1,3,0⟩,⟨3,3,1,3,2,0,3,0⟩] else []
      else
        if k = 41136 then [⟨3,3,2,1,3,0,3,0⟩,⟨3,3,2,2,0,3,2,0⟩] else []
    else
      if k < 41140 then
        if k = 41138 then [⟨3,2,3,2,3,0,0,2⟩,⟨3,3,3,0,1,3,2,0⟩] else []
      else
        if k = 41140 then [⟨3,3,1,3,3,0,0,2⟩,⟨3,3,3,0,2,1,3,0⟩] else []

def index1576Part11 (k : ℕ) : List Row :=
  if k < 41156 then
    if k < 41146 then
      if k < 41144 then
        if k = 41142 then [⟨3,3,3,1,0,2,3,0⟩] else []
      else
        if k = 41144 then [⟨3,3,3,0,3,0,2,1⟩] else []
    else
      if k < 41150 then
        if k = 41146 then [⟨3,3,2,3,0,2,0,2⟩,⟨3,3,3,0,3,1,0,2⟩] else []
      else
        if k = 41150 then [⟨3,3,3,2,0,0,3,1⟩] else []
  else
    if k < 42139 then
      if k < 42133 then
        if k = 41156 then [⟨3,3,3,2,1,0,0,3⟩] else []
      else
        if k = 42133 then [⟨1,3,3,3,2,3,0,0⟩] else []
    else
      if k < 42141 then
        if k = 42139 then [⟨2,2,3,2,3,3,0,0⟩] else []
      else
        if k = 42141 then [⟨2,3,1,3,3,3,0,0⟩] else []

def index1576Part12 (k : ℕ) : List Row :=
  if k < 42161 then
    if k < 42157 then
      if k < 42145 then
        if k = 42143 then [⟨3,1,2,3,3,3,0,0⟩] else []
      else
        if k = 42145 then [⟨2,2,3,3,3,0,2,0⟩] else []
    else
      if k < 42159 then
        if k = 42157 then [⟨2,3,3,2,2,0,3,0⟩,⟨3,2,3,0,3,3,1,0⟩,⟨3,3,0,3,2,3,1,0⟩] else []
      else
        if k = 42159 then [⟨2,3,3,3,0,1,3,0⟩,⟨3,3,0,3,3,1,2,0⟩] else []
  else
    if k < 42165 then
      if k < 42163 then
        if k = 42161 then [⟨3,2,2,3,2,0,3,0⟩,⟨3,3,0,3,3,2,0,1⟩] else []
      else
        if k = 42163 then [⟨2,3,3,2,3,0,0,2⟩,⟨3,2,3,1,3,0,3,0⟩,⟨3,2,3,2,0,3,2,0⟩] else []
    else
      if k < 42167 then
        if k = 42165 then [⟨3,3,1,2,3,0,3,0⟩,⟨3,3,1,3,0,3,2,0⟩,⟨3,3,2,0,3,2,2,0⟩] else []
      else
        if k = 42167 then [⟨3,2,2,3,3,0,0,2⟩,⟨3,3,2,0,3,3,0,1⟩] else []

def index1576Part13 (k : ℕ) : List Row :=
  if k < 42185 then
    if k < 42179 then
      if k < 42173 then
        if k = 42171 then [⟨3,3,2,2,0,2,3,0⟩] else []
      else
        if k = 42173 then [⟨3,2,3,3,0,2,0,2⟩,⟨3,3,3,0,1,2,3,0⟩] else []
    else
      if k < 42181 then
        if k = 42179 then [⟨3,3,2,3,0,0,3,1⟩,⟨3,3,3,0,2,2,0,2⟩] else []
      else
        if k = 42181 then [⟨3,3,3,0,3,0,1,2⟩,⟨3,3,3,1,0,3,0,2⟩] else []
  else
    if k < 42189 then
      if k < 42187 then
        if k = 42185 then [⟨3,3,2,3,1,0,0,3⟩] else []
      else
        if k = 42187 then [⟨3,3,3,1,2,0,0,3⟩,⟨3,3,3,2,0,0,2,2⟩] else []
    else
      if k < 43164 then
        if k = 42189 then [⟨3,3,3,2,0,1,0,3⟩] else []
      else
        if k = 43164 then [⟨1,3,3,2,3,3,0,0⟩] else []

def index1576Part14 (k : ℕ) : List Row :=
  if k < 43188 then
    if k < 43182 then
      if k < 43170 then
        if k = 43168 then [⟨2,2,2,3,3,3,0,0⟩] else []
      else
        if k = 43170 then [⟨1,3,3,3,3,0,2,0⟩] else []
    else
      if k < 43186 then
        if k = 43182 then [⟨2,3,3,0,3,3,1,0⟩] else []
      else
        if k = 43186 then [⟨2,3,2,3,2,0,3,0⟩] else []
  else
    if k < 43194 then
      if k < 43192 then
        if k = 43188 then [⟨2,3,3,1,3,0,3,0⟩,⟨2,3,3,2,0,3,2,0⟩,⟨3,1,3,3,2,0,3,0⟩,⟨3,3,0,2,3,3,1,0⟩] else []
      else
        if k = 43192 then [⟨2,3,2,3,3,0,0,2⟩,⟨3,2,2,2,3,0,3,0⟩,⟨3,2,2,3,0,3,2,0⟩,⟨3,2,3,0,3,2,2,0⟩,⟨3,3,0,3,2,2,2,0⟩] else []
    else
      if k < 43198 then
        if k = 43194 then [⟨3,1,3,3,3,0,0,2⟩,⟨3,2,3,0,3,3,0,1⟩,⟨3,3,0,3,2,3,0,1⟩] else []
      else
        if k = 43198 then [⟨2,3,3,3,0,2,0,2⟩,⟨3,2,3,2,0,2,3,0⟩,⟨3,3,2,0,2,3,2,0⟩] else []

def index1576Part15 (k : ℕ) : List Row :=
  if k < 43216 then
    if k < 43210 then
      if k < 43206 then
        if k = 43200 then [⟨3,3,1,3,0,2,3,0⟩,⟨3,3,2,0,3,1,3,0⟩] else []
      else
        if k = 43206 then [⟨3,2,3,3,0,0,3,1⟩] else []
    else
      if k < 43212 then
        if k = 43210 then [⟨3,3,2,2,0,3,0,2⟩] else []
      else
        if k = 43212 then [⟨3,2,3,3,1,0,0,3⟩,⟨3,3,3,0,1,3,0,2⟩,⟨3,3,3,0,2,0,3,1⟩] else []
  else
    if k < 43224 then
      if k < 43218 then
        if k = 43216 then [⟨3,3,2,2,2,0,0,3⟩,⟨3,3,2,3,0,0,2,2⟩] else []
      else
        if k = 43218 then [⟨3,3,2,3,0,1,0,3⟩] else []
    else
      if k < 44193 then
        if k = 43224 then [⟨3,3,3,2,0,0,1,3⟩] else []
      else
        if k = 44193 then [⟨1,3,2,3,3,3,0,0⟩] else []

def index1576Part16 (k : ℕ) : List Row :=
  if k < 44219 then
    if k < 44213 then
      if k < 44205 then
        if k = 44195 then [⟨2,1,3,3,3,3,0,0⟩] else []
      else
        if k = 44205 then [⟨3,0,3,3,3,2,1,0⟩] else []
    else
      if k < 44217 then
        if k = 44213 then [⟨2,2,3,3,2,0,3,0⟩] else []
      else
        if k = 44217 then [⟨2,3,2,2,3,0,3,0⟩,⟨2,3,2,3,0,3,2,0⟩,⟨2,3,3,0,3,2,2,0⟩] else []
  else
    if k < 44223 then
      if k < 44221 then
        if k = 44219 then [⟨2,2,3,3,3,0,0,2⟩,⟨2,3,3,0,3,3,0,1⟩,⟨3,1,3,2,3,0,3,0⟩,⟨3,1,3,3,0,3,2,0⟩] else []
      else
        if k = 44221 then [⟨3,2,1,3,3,0,3,0⟩] else []
    else
      if k < 44225 then
        if k = 44223 then [⟨2,3,3,2,0,2,3,0⟩,⟨3,3,0,2,3,2,2,0⟩] else []
      else
        if k = 44225 then [⟨3,2,3,0,2,3,2,0⟩,⟨3,3,0,2,3,3,0,1⟩,⟨3,3,0,3,1,3,2,0⟩] else []

def index1576Part17 (k : ℕ) : List Row :=
  if k < 44237 then
    if k < 44233 then
      if k < 44231 then
        if k = 44227 then [⟨3,2,2,3,0,2,3,0⟩,⟨3,2,3,0,3,1,3,0⟩,⟨3,3,0,3,2,1,3,0⟩] else []
      else
        if k = 44231 then [⟨2,3,3,3,0,0,3,1⟩,⟨3,3,0,3,3,0,2,1⟩] else []
    else
      if k < 44235 then
        if k = 44233 then [⟨3,3,0,3,3,1,0,2⟩,⟨3,3,2,0,2,2,3,0⟩] else []
      else
        if k = 44235 then [⟨3,3,2,1,0,3,3,0⟩] else []
  else
    if k < 44243 then
      if k < 44239 then
        if k = 44237 then [⟨2,3,3,3,1,0,0,3⟩,⟨3,2,3,2,0,3,0,2⟩] else []
      else
        if k = 44239 then [⟨3,3,1,3,0,3,0,2⟩,⟨3,3,2,0,3,2,0,2⟩] else []
    else
      if k < 44245 then
        if k = 44243 then [⟨3,2,3,2,2,0,0,3⟩,⟨3,2,3,3,0,0,2,2⟩,⟨3,3,3,0,0,3,2,1⟩] else []
      else
        if k = 44245 then [⟨3,2,3,3,0,1,0,3⟩,⟨3,3,1,3,2,0,0,3⟩] else []

def index1576Part18 (k : ℕ) : List Row :=
  if k < 45220 then
    if k < 44251 then
      if k < 44249 then
        if k = 44247 then [⟨3,3,2,1,3,0,0,3⟩] else []
      else
        if k = 44249 then [⟨3,3,3,0,2,0,2,2⟩] else []
    else
      if k < 44253 then
        if k = 44251 then [⟨3,3,3,0,2,1,0,3⟩] else []
      else
        if k = 44253 then [⟨3,3,2,3,0,0,1,3⟩,⟨3,3,3,1,0,2,0,3⟩] else []
  else
    if k < 45240 then
      if k < 45238 then
        if k = 45220 then [⟨1,2,3,3,3,3,0,0⟩] else []
      else
        if k = 45238 then [⟨1,3,3,3,2,0,3,0⟩,⟨3,0,3,3,2,3,1,0⟩] else []
    else
      if k < 45242 then
        if k = 45240 then [⟨3,0,3,3,3,1,2,0⟩] else []
      else
        if k = 45242 then [⟨3,0,3,3,3,2,0,1⟩] else []

def index1576Part19 (k : ℕ) : List Row :=
  if k < 45252 then
    if k < 45248 then
      if k < 45246 then
        if k = 45244 then [⟨1,3,3,3,3,0,0,2⟩,⟨2,2,3,2,3,0,3,0⟩,⟨2,2,3,3,0,3,2,0⟩,⟨3,2,0,3,3,3,1,0⟩] else []
      else
        if k = 45246 then [⟨2,3,1,3,3,0,3,0⟩] else []
    else
      if k < 45250 then
        if k = 45248 then [⟨3,1,2,3,3,0,3,0⟩] else []
      else
        if k = 45250 then [⟨2,3,3,0,2,3,2,0⟩] else []
  else
    if k < 45256 then
      if k < 45254 then
        if k = 45252 then [⟨2,3,2,3,0,2,3,0⟩,⟨2,3,3,0,3,1,3,0⟩] else []
      else
        if k = 45254 then [⟨3,1,3,3,0,2,3,0⟩] else []
    else
      if k < 45258 then
        if k = 45256 then [⟨3,3,0,2,2,3,2,0⟩] else []
      else
        if k = 45258 then [⟨3,3,0,2,3,1,3,0⟩,⟨3,3,1,0,3,3,2,0⟩] else []

def index1576Part20 (k : ℕ) : List Row :=
  if k < 45268 then
    if k < 45264 then
      if k < 45262 then
        if k = 45260 then [⟨3,2,3,0,2,2,3,0⟩,⟨3,3,0,3,1,2,3,0⟩] else []
      else
        if k = 45262 then [⟨2,3,3,2,0,3,0,2⟩,⟨3,2,3,1,0,3,3,0⟩] else []
    else
      if k < 45266 then
        if k = 45264 then [⟨3,3,1,2,0,3,3,0⟩] else []
      else
        if k = 45266 then [⟨3,2,2,3,0,3,0,2⟩,⟨3,2,3,0,3,2,0,2⟩,⟨3,3,0,3,2,2,0,2⟩,⟨3,3,2,0,1,3,3,0⟩] else []
  else
    if k < 45272 then
      if k < 45270 then
        if k = 45268 then [⟨2,3,3,2,2,0,0,3⟩,⟨2,3,3,3,0,0,2,2⟩,⟨3,3,0,3,3,0,1,2⟩] else []
      else
        if k = 45270 then [⟨2,3,3,3,0,1,0,3⟩] else []
    else
      if k < 45274 then
        if k = 45272 then [⟨3,2,2,3,2,0,0,3⟩,⟨3,3,2,0,2,3,0,2⟩,⟨3,3,2,0,3,0,3,1⟩] else []
      else
        if k = 45274 then [⟨3,2,3,1,3,0,0,3⟩] else []

def index1576Part21 (k : ℕ) : List Row :=
  if k < 45284 then
    if k < 45280 then
      if k < 45278 then
        if k = 45276 then [⟨3,3,1,2,3,0,0,3⟩] else []
      else
        if k = 45278 then [⟨3,3,3,0,0,2,3,1⟩] else []
    else
      if k < 45282 then
        if k = 45280 then [⟨3,2,3,3,0,0,1,3⟩,⟨3,3,3,0,0,3,1,2⟩] else []
      else
        if k = 45282 then [⟨3,3,2,2,0,2,0,3⟩] else []
  else
    if k < 46269 then
      if k < 45286 then
        if k = 45284 then [⟨3,3,3,0,1,2,0,3⟩] else []
      else
        if k = 45286 then [⟨3,3,3,0,2,0,1,3⟩,⟨3,3,3,1,0,0,3,2⟩] else []
    else
      if k < 46273 then
        if k = 46269 then [⟨1,3,3,2,3,0,3,0⟩,⟨1,3,3,3,0,3,2,0⟩,⟨2,3,0,3,3,3,1,0⟩,⟨3,0,3,2,3,3,1,0⟩] else []
      else
        if k = 46273 then [⟨2,2,2,3,3,0,3,0⟩,⟨3,0,3,3,2,2,2,0⟩] else []

def index1576Part22 (k : ℕ) : List Row :=
  if k < 46287 then
    if k < 46281 then
      if k < 46279 then
        if k = 46275 then [⟨3,0,3,3,2,3,0,1⟩] else []
      else
        if k = 46279 then [⟨2,2,3,3,0,2,3,0⟩,⟨3,2,0,3,3,2,2,0⟩] else []
    else
      if k < 46285 then
        if k = 46281 then [⟨3,2,0,3,3,3,0,1⟩] else []
      else
        if k = 46285 then [⟨2,3,3,0,2,2,3,0⟩,⟨3,2,2,0,3,3,2,0⟩] else []
  else
    if k < 46293 then
      if k < 46291 then
        if k = 46287 then [⟨2,3,3,1,0,3,3,0⟩,⟨3,3,0,1,3,3,2,0⟩] else []
      else
        if k = 46291 then [⟨2,3,2,3,0,3,0,2⟩,⟨2,3,3,0,3,2,0,2⟩,⟨3,2,2,2,0,3,3,0⟩,⟨3,3,0,2,2,2,3,0⟩] else []
    else
      if k < 46297 then
        if k = 46293 then [⟨3,1,3,3,0,3,0,2⟩,⟨3,2,3,0,1,3,3,0⟩,⟨3,3,1,0,3,2,3,0⟩] else []
      else
        if k = 46297 then [⟨2,3,2,3,2,0,0,3⟩,⟨3,3,0,2,3,2,0,2⟩] else []

def index1576Part23 (k : ℕ) : List Row :=
  if k < 46311 then
    if k < 46305 then
      if k < 46303 then
        if k = 46299 then [⟨2,3,3,1,3,0,0,3⟩,⟨3,1,3,3,2,0,0,3⟩,⟨3,2,3,0,2,3,0,2⟩,⟨3,2,3,0,3,0,3,1⟩,⟨3,3,0,3,1,3,0,2⟩,⟨3,3,0,3,2,0,3,1⟩] else []
      else
        if k = 46303 then [⟨3,2,2,2,3,0,0,3⟩] else []
    else
      if k < 46309 then
        if k = 46305 then [⟨2,3,3,3,0,0,1,3⟩] else []
      else
        if k = 46309 then [⟨3,2,3,2,0,2,0,3⟩,⟨3,3,2,0,3,0,2,2⟩] else []
  else
    if k < 46317 then
      if k < 46315 then
        if k = 46311 then [⟨3,3,1,3,0,2,0,3⟩,⟨3,3,2,0,3,1,0,3⟩] else []
      else
        if k = 46315 then [⟨3,3,2,2,0,0,3,2⟩,⟨3,3,3,0,0,2,2,2⟩] else []
    else
      if k < 46323 then
        if k = 46317 then [⟨3,3,3,0,1,0,3,2⟩] else []
      else
        if k = 46323 then [⟨3,3,3,1,0,0,2,3⟩] else []

def index1576Part24 (k : ℕ) : List Row :=
  if k < 47306 then
    if k < 47300 then
      if k < 47298 then
        if k = 47280 then [⟨0,3,3,3,3,2,1,0⟩] else []
      else
        if k = 47298 then [⟨1,3,2,3,3,0,3,0⟩,⟨3,0,2,3,3,3,1,0⟩] else []
    else
      if k < 47304 then
        if k = 47300 then [⟨2,1,3,3,3,0,3,0⟩] else []
      else
        if k = 47304 then [⟨1,3,3,3,0,2,3,0⟩,⟨2,3,0,3,3,2,2,0⟩,⟨3,0,3,2,3,2,2,0⟩] else []
  else
    if k < 47310 then
      if k < 47308 then
        if k = 47306 then [⟨2,3,0,3,3,3,0,1⟩,⟨3,0,3,2,3,3,0,1⟩,⟨3,0,3,3,1,3,2,0⟩] else []
      else
        if k = 47308 then [⟨3,0,3,3,2,1,3,0⟩] else []
    else
      if k < 47312 then
        if k = 47310 then [⟨2,3,2,0,3,3,2,0⟩] else []
      else
        if k = 47312 then [⟨3,0,3,3,3,0,2,1⟩,⟨3,1,3,0,3,3,2,0⟩,⟨3,2,0,3,2,3,2,0⟩] else []

def index1576Part25 (k : ℕ) : List Row :=
  if k < 47322 then
    if k < 47318 then
      if k < 47316 then
        if k = 47314 then [⟨3,0,3,3,3,1,0,2⟩,⟨3,2,0,3,3,1,3,0⟩] else []
      else
        if k = 47316 then [⟨2,3,2,2,0,3,3,0⟩] else []
    else
      if k < 47320 then
        if k = 47318 then [⟨2,2,3,3,0,3,0,2⟩,⟨2,3,3,0,1,3,3,0⟩,⟨3,1,3,2,0,3,3,0⟩] else []
      else
        if k = 47320 then [⟨3,2,1,3,0,3,3,0⟩,⟨3,2,2,0,3,2,3,0⟩] else []
  else
    if k < 47326 then
      if k < 47324 then
        if k = 47322 then [⟨3,3,0,1,3,2,3,0⟩] else []
      else
        if k = 47324 then [⟨2,2,3,3,2,0,0,3⟩,⟨2,3,3,0,2,3,0,2⟩,⟨2,3,3,0,3,0,3,1⟩,⟨3,3,0,2,1,3,3,0⟩] else []
    else
      if k < 47328 then
        if k = 47326 then [⟨3,3,1,0,2,3,3,0⟩] else []
      else
        if k = 47328 then [⟨2,3,2,2,3,0,0,3⟩] else []

def index1576Part26 (k : ℕ) : List Row :=
  if k < 47338 then
    if k < 47334 then
      if k < 47332 then
        if k = 47330 then [⟨3,1,3,2,3,0,0,3⟩,⟨3,3,0,2,2,3,0,2⟩,⟨3,3,0,2,3,0,3,1⟩,⟨3,3,0,3,0,3,2,1⟩] else []
      else
        if k = 47332 then [⟨3,2,1,3,3,0,0,3⟩,⟨3,3,1,0,3,3,0,2⟩] else []
    else
      if k < 47336 then
        if k = 47334 then [⟨2,3,3,2,0,2,0,3⟩] else []
      else
        if k = 47336 then [⟨3,2,3,0,3,0,2,2⟩,⟨3,3,0,3,2,0,2,2⟩] else []
  else
    if k < 47344 then
      if k < 47342 then
        if k = 47338 then [⟨3,2,2,3,0,2,0,3⟩,⟨3,2,3,0,3,1,0,3⟩,⟨3,3,0,3,2,1,0,3⟩] else []
      else
        if k = 47342 then [⟨3,2,3,2,0,0,3,2⟩] else []
    else
      if k < 47346 then
        if k = 47344 then [⟨3,3,1,3,0,0,3,2⟩,⟨3,3,2,0,2,2,0,3⟩] else []
      else
        if k = 47346 then [⟨3,3,2,0,3,0,1,3⟩,⟨3,3,2,1,0,3,0,3⟩] else []

def index1576Part27 (k : ℕ) : List Row :=
  if k < 48315 then
    if k < 47354 then
      if k < 47352 then
        if k = 47350 then [⟨3,3,3,0,0,1,3,2⟩] else []
      else
        if k = 47352 then [⟨3,3,2,2,0,0,2,3⟩,⟨3,3,3,0,0,2,1,3⟩] else []
    else
      if k < 48313 then
        if k = 47354 then [⟨3,3,3,0,1,0,2,3⟩] else []
      else
        if k = 48313 then [⟨0,3,3,3,2,3,1,0⟩] else []
  else
    if k < 48325 then
      if k < 48317 then
        if k = 48315 then [⟨0,3,3,3,3,1,2,0⟩] else []
      else
        if k = 48317 then [⟨0,3,3,3,3,2,0,1⟩] else []
    else
      if k < 48333 then
        if k = 48325 then [⟨1,2,3,3,3,0,3,0⟩] else []
      else
        if k = 48333 then [⟨3,0,2,3,3,2,2,0⟩] else []

def index1576Part28 (k : ℕ) : List Row :=
  if k < 48343 then
    if k < 48339 then
      if k < 48337 then
        if k = 48335 then [⟨3,0,2,3,3,3,0,1⟩] else []
      else
        if k = 48337 then [⟨2,2,3,0,3,3,2,0⟩,⟨2,3,0,3,2,3,2,0⟩,⟨3,0,3,2,2,3,2,0⟩] else []
    else
      if k < 48341 then
        if k = 48339 then [⟨2,3,0,3,3,1,3,0⟩,⟨3,0,3,2,3,1,3,0⟩] else []
      else
        if k = 48341 then [⟨3,0,3,3,1,2,3,0⟩] else []
  else
    if k < 48347 then
      if k < 48345 then
        if k = 48343 then [⟨1,3,3,3,0,3,0,2⟩,⟨2,2,3,2,0,3,3,0⟩,⟨3,2,0,2,3,3,2,0⟩] else []
      else
        if k = 48345 then [⟨2,3,1,3,0,3,3,0⟩,⟨2,3,2,0,3,2,3,0⟩] else []
    else
      if k < 48349 then
        if k = 48347 then [⟨3,0,3,3,2,2,0,2⟩,⟨3,1,2,3,0,3,3,0⟩,⟨3,1,3,0,3,2,3,0⟩,⟨3,2,0,3,2,2,3,0⟩] else []
      else
        if k = 48349 then [⟨1,3,3,3,2,0,0,3⟩,⟨3,0,3,3,3,0,1,2⟩] else []

def index1576Part29 (k : ℕ) : List Row :=
  if k < 48361 then
    if k < 48357 then
      if k < 48355 then
        if k = 48353 then [⟨3,2,0,3,3,2,0,2⟩,⟨3,2,2,0,2,3,3,0⟩] else []
      else
        if k = 48355 then [⟨2,2,3,2,3,0,0,3⟩,⟨3,3,0,1,2,3,3,0⟩] else []
    else
      if k < 48359 then
        if k = 48357 then [⟨2,3,1,3,3,0,0,3⟩] else []
      else
        if k = 48359 then [⟨3,1,2,3,3,0,0,3⟩,⟨3,2,2,0,3,3,0,2⟩] else []
  else
    if k < 48365 then
      if k < 48363 then
        if k = 48361 then [⟨2,3,3,0,3,0,2,2⟩,⟨3,3,0,1,3,3,0,2⟩] else []
      else
        if k = 48363 then [⟨2,3,2,3,0,2,0,3⟩,⟨2,3,3,0,3,1,0,3⟩] else []
    else
      if k < 48367 then
        if k = 48365 then [⟨3,1,3,3,0,2,0,3⟩,⟨3,3,0,3,0,2,3,1⟩] else []
      else
        if k = 48367 then [⟨2,3,3,2,0,0,3,2⟩,⟨3,3,0,2,3,0,2,2⟩,⟨3,3,0,3,0,3,1,2⟩] else []

def index1576Part30 (k : ℕ) : List Row :=
  if k < 48377 then
    if k < 48373 then
      if k < 48371 then
        if k = 48369 then [⟨3,3,0,2,3,1,0,3⟩] else []
      else
        if k = 48371 then [⟨3,2,2,3,0,0,3,2⟩,⟨3,2,3,0,2,2,0,3⟩,⟨3,3,0,3,1,2,0,3⟩,⟨3,3,2,0,0,3,3,1⟩] else []
    else
      if k < 48375 then
        if k = 48373 then [⟨3,2,3,0,3,0,1,3⟩,⟨3,2,3,1,0,3,0,3⟩,⟨3,3,0,3,2,0,1,3⟩] else []
      else
        if k = 48375 then [⟨3,3,1,2,0,3,0,3⟩] else []
  else
    if k < 48381 then
      if k < 48379 then
        if k = 48377 then [⟨3,3,2,0,1,3,0,3⟩,⟨3,3,2,0,2,0,3,2⟩] else []
      else
        if k = 48379 then [⟨3,2,3,2,0,0,2,3⟩] else []
    else
      if k < 48387 then
        if k = 48381 then [⟨3,3,1,3,0,0,2,3⟩] else []
      else
        if k = 48387 then [⟨3,3,3,0,0,1,2,3⟩] else []

def index1576Part31 (k : ℕ) : List Row :=
  if k < 49366 then
    if k < 49350 then
      if k < 49348 then
        if k = 49344 then [⟨0,3,3,2,3,3,1,0⟩] else []
      else
        if k = 49348 then [⟨0,3,3,3,2,2,2,0⟩] else []
    else
      if k < 49362 then
        if k = 49350 then [⟨0,3,3,3,2,3,0,1⟩,⟨2,0,3,3,3,3,1,0⟩] else []
      else
        if k = 49362 then [⟨1,3,3,0,3,3,2,0⟩] else []
  else
    if k < 49372 then
      if k < 49368 then
        if k = 49366 then [⟨3,0,2,3,2,3,2,0⟩] else []
      else
        if k = 49368 then [⟨1,3,3,2,0,3,3,0⟩,⟨2,3,0,2,3,3,2,0⟩,⟨3,0,2,3,3,1,3,0⟩,⟨3,0,3,1,3,3,2,0⟩] else []
    else
      if k < 49378 then
        if k = 49372 then [⟨2,2,2,3,0,3,3,0⟩,⟨2,2,3,0,3,2,3,0⟩,⟨2,3,0,3,2,2,3,0⟩,⟨3,0,3,2,2,2,3,0⟩] else []
      else
        if k = 49378 then [⟨2,3,0,3,3,2,0,2⟩,⟨2,3,2,0,2,3,3,0⟩,⟨3,0,3,2,3,2,0,2⟩,⟨3,2,0,2,3,2,3,0⟩] else []

def index1576Part32 (k : ℕ) : List Row :=
  if k < 49396 then
    if k < 49386 then
      if k < 49384 then
        if k = 49380 then [⟨1,3,3,2,3,0,0,3⟩,⟨3,0,3,3,1,3,0,2⟩,⟨3,0,3,3,2,0,3,1⟩,⟨3,1,3,0,2,3,3,0⟩,⟨3,2,0,3,1,3,3,0⟩] else []
      else
        if k = 49384 then [⟨2,2,2,3,3,0,0,3⟩,⟨2,3,2,0,3,3,0,2⟩] else []
    else
      if k < 49390 then
        if k = 49386 then [⟨3,1,3,0,3,3,0,2⟩,⟨3,2,0,3,2,3,0,2⟩,⟨3,2,0,3,3,0,3,1⟩] else []
      else
        if k = 49390 then [⟨2,2,3,3,0,2,0,3⟩] else []
  else
    if k < 49402 then
      if k < 49398 then
        if k = 49396 then [⟨2,3,2,3,0,0,3,2⟩,⟨2,3,3,0,2,2,0,3⟩] else []
      else
        if k = 49398 then [⟨2,3,3,0,3,0,1,3⟩,⟨2,3,3,1,0,3,0,3⟩,⟨3,1,3,3,0,0,3,2⟩,⟨3,2,3,0,0,3,3,1⟩] else []
    else
      if k < 49404 then
        if k = 49402 then [⟨3,2,2,2,0,3,0,3⟩,⟨3,3,0,2,2,2,0,3⟩,⟨3,3,0,3,0,2,2,2⟩] else []
      else
        if k = 49404 then [⟨2,3,3,2,0,0,2,3⟩,⟨3,2,3,0,1,3,0,3⟩,⟨3,2,3,0,2,0,3,2⟩,⟨3,3,0,2,3,0,1,3⟩,⟨3,3,0,3,1,0,3,2⟩,⟨3,3,1,0,3,2,0,3⟩] else []

def index1576Part33 (k : ℕ) : List Row :=
  if k < 50381 then
    if k < 50373 then
      if k < 49414 then
        if k = 49408 then [⟨3,2,2,3,0,0,2,3⟩,⟨3,3,2,0,0,3,2,2⟩] else []
      else
        if k = 49414 then [⟨3,3,2,0,2,0,2,3⟩] else []
    else
      if k < 50379 then
        if k = 50373 then [⟨0,3,2,3,3,3,1,0⟩] else []
      else
        if k = 50379 then [⟨0,3,3,2,3,2,2,0⟩] else []
  else
    if k < 50385 then
      if k < 50383 then
        if k = 50381 then [⟨0,3,3,2,3,3,0,1⟩,⟨0,3,3,3,1,3,2,0⟩] else []
      else
        if k = 50383 then [⟨0,3,3,3,2,1,3,0⟩] else []
    else
      if k < 50387 then
        if k = 50385 then [⟨2,0,3,3,3,2,2,0⟩] else []
      else
        if k = 50387 then [⟨0,3,3,3,3,0,2,1⟩,⟨2,0,3,3,3,3,0,1⟩] else []

def index1576Part34 (k : ℕ) : List Row :=
  if k < 50403 then
    if k < 50399 then
      if k < 50397 then
        if k = 50389 then [⟨0,3,3,3,3,1,0,2⟩] else []
      else
        if k = 50397 then [⟨1,3,2,3,0,3,3,0⟩,⟨1,3,3,0,3,2,3,0⟩,⟨3,0,2,2,3,3,2,0⟩] else []
    else
      if k < 50401 then
        if k = 50399 then [⟨2,1,3,3,0,3,3,0⟩,⟨3,1,0,3,3,3,2,0⟩] else []
      else
        if k = 50401 then [⟨3,0,2,3,2,2,3,0⟩] else []
  else
    if k < 50407 then
      if k < 50405 then
        if k = 50403 then [⟨2,3,0,2,3,2,3,0⟩,⟨3,0,3,1,3,2,3,0⟩] else []
      else
        if k = 50405 then [⟨2,2,3,0,2,3,3,0⟩,⟨2,3,0,3,1,3,3,0⟩,⟨3,0,3,2,1,3,3,0⟩] else []
    else
      if k < 50409 then
        if k = 50407 then [⟨3,0,2,3,3,2,0,2⟩] else []
      else
        if k = 50409 then [⟨1,3,2,3,3,0,0,3⟩] else []

def index1576Part35 (k : ℕ) : List Row :=
  if k < 50419 then
    if k < 50415 then
      if k < 50413 then
        if k = 50411 then [⟨2,1,3,3,3,0,0,3⟩,⟨2,2,3,0,3,3,0,2⟩,⟨2,3,0,3,2,3,0,2⟩,⟨2,3,0,3,3,0,3,1⟩,⟨3,0,3,2,2,3,0,2⟩,⟨3,0,3,2,3,0,3,1⟩,⟨3,0,3,3,0,3,2,1⟩,⟨3,2,0,2,2,3,3,0⟩] else []
      else
        if k = 50413 then [⟨3,2,1,0,3,3,3,0⟩] else []
    else
      if k < 50417 then
        if k = 50415 then [⟨1,3,3,3,0,2,0,3⟩] else []
      else
        if k = 50417 then [⟨3,0,3,3,2,0,2,2⟩,⟨3,2,0,2,3,3,0,2⟩] else []
  else
    if k < 50425 then
      if k < 50423 then
        if k = 50419 then [⟨3,0,3,3,2,1,0,3⟩] else []
      else
        if k = 50423 then [⟨2,2,3,3,0,0,3,2⟩,⟨2,3,3,0,0,3,3,1⟩,⟨3,2,0,3,3,0,2,2⟩,⟨3,3,0,0,3,3,2,1⟩] else []
    else
      if k < 50427 then
        if k = 50425 then [⟨3,2,0,3,3,1,0,3⟩] else []
      else
        if k = 50427 then [⟨2,3,2,2,0,3,0,3⟩] else []

def index1576Part36 (k : ℕ) : List Row :=
  if k < 50437 then
    if k < 50433 then
      if k < 50431 then
        if k = 50429 then [⟨2,3,3,0,1,3,0,3⟩,⟨2,3,3,0,2,0,3,2⟩,⟨3,1,3,2,0,3,0,3⟩,⟨3,3,0,2,0,3,3,1⟩] else []
      else
        if k = 50431 then [⟨3,2,1,3,0,3,0,3⟩,⟨3,2,2,0,3,2,0,3⟩] else []
    else
      if k < 50435 then
        if k = 50433 then [⟨2,3,2,3,0,0,2,3⟩,⟨3,3,0,1,3,2,0,3⟩] else []
      else
        if k = 50435 then [⟨3,1,3,3,0,0,2,3⟩,⟨3,2,3,0,0,3,2,2⟩,⟨3,3,0,2,1,3,0,3⟩,⟨3,3,0,2,2,0,3,2⟩] else []
  else
    if k < 50441 then
      if k < 50439 then
        if k = 50437 then [⟨3,3,0,3,0,1,3,2⟩,⟨3,3,1,0,2,3,0,3⟩,⟨3,3,1,0,3,0,3,2⟩] else []
      else
        if k = 50439 then [⟨3,3,0,3,0,2,1,3⟩] else []
    else
      if k < 50443 then
        if k = 50441 then [⟨3,2,3,0,2,0,2,3⟩,⟨3,3,0,3,1,0,2,3⟩] else []
      else
        if k = 50443 then [⟨3,3,2,0,0,2,3,2⟩] else []

def index1576Part37 (k : ℕ) : List Row :=
  if k < 51410 then
    if k < 51400 then
      if k < 50451 then
        if k = 50445 then [⟨3,3,2,0,0,3,1,3⟩] else []
      else
        if k = 50451 then [⟨3,3,2,1,0,0,3,3⟩] else []
    else
      if k < 51408 then
        if k = 51400 then [⟨0,2,3,3,3,3,1,0⟩] else []
      else
        if k = 51408 then [⟨0,3,2,3,3,2,2,0⟩] else []
  else
    if k < 51414 then
      if k < 51412 then
        if k = 51410 then [⟨0,3,2,3,3,3,0,1⟩] else []
      else
        if k = 51412 then [⟨0,3,3,2,2,3,2,0⟩] else []
    else
      if k < 51416 then
        if k = 51414 then [⟨0,3,3,2,3,1,3,0⟩] else []
      else
        if k = 51416 then [⟨0,3,3,3,1,2,3,0⟩] else []

def index1576Part38 (k : ℕ) : List Row :=
  if k < 51426 then
    if k < 51422 then
      if k < 51420 then
        if k = 51418 then [⟨2,0,3,3,2,3,2,0⟩] else []
      else
        if k = 51420 then [⟨2,0,3,3,3,1,3,0⟩] else []
    else
      if k < 51424 then
        if k = 51422 then [⟨0,3,3,3,2,2,0,2⟩] else []
      else
        if k = 51424 then [⟨0,3,3,3,3,0,1,2⟩,⟨1,2,3,3,0,3,3,0⟩,⟨2,2,0,3,3,3,2,0⟩] else []
  else
    if k < 51432 then
      if k < 51430 then
        if k = 51426 then [⟨3,0,1,3,3,3,2,0⟩] else []
      else
        if k = 51430 then [⟨1,3,3,0,2,3,3,0⟩] else []
    else
      if k < 51434 then
        if k = 51432 then [⟨3,0,2,2,3,2,3,0⟩] else []
      else
        if k = 51434 then [⟨3,0,2,3,1,3,3,0⟩,⟨3,1,0,3,3,2,3,0⟩] else []

def index1576Part39 (k : ℕ) : List Row :=
  if k < 51446 then
    if k < 51440 then
      if k < 51438 then
        if k = 51436 then [⟨1,2,3,3,3,0,0,3⟩,⟨1,3,3,0,3,3,0,2⟩,⟨2,3,0,2,2,3,3,0⟩,⟨3,0,3,1,2,3,3,0⟩] else []
      else
        if k = 51438 then [⟨2,3,1,0,3,3,3,0⟩] else []
    else
      if k < 51442 then
        if k = 51440 then [⟨3,0,2,3,2,3,0,2⟩,⟨3,0,2,3,3,0,3,1⟩,⟨3,1,2,0,3,3,3,0⟩] else []
      else
        if k = 51442 then [⟨2,3,0,2,3,3,0,2⟩,⟨3,0,3,1,3,3,0,2⟩,⟨3,2,0,1,3,3,3,0⟩] else []
  else
    if k < 51450 then
      if k < 51448 then
        if k = 51446 then [⟨3,0,3,3,0,2,3,1⟩] else []
      else
        if k = 51448 then [⟨1,3,3,3,0,0,3,2⟩,⟨2,3,0,3,3,0,2,2⟩,⟨3,0,3,2,3,0,2,2⟩,⟨3,0,3,3,0,3,1,2⟩] else []
    else
      if k < 51452 then
        if k = 51450 then [⟨2,3,0,3,3,1,0,3⟩,⟨3,0,3,2,3,1,0,3⟩] else []
      else
        if k = 51452 then [⟨3,0,3,3,1,2,0,3⟩] else []

def index1576Part40 (k : ℕ) : List Row :=
  if k < 51464 then
    if k < 51458 then
      if k < 51456 then
        if k = 51454 then [⟨2,2,3,2,0,3,0,3⟩,⟨3,0,3,3,2,0,1,3⟩] else []
      else
        if k = 51456 then [⟨2,3,1,3,0,3,0,3⟩,⟨2,3,2,0,3,2,0,3⟩] else []
    else
      if k < 51460 then
        if k = 51458 then [⟨3,1,2,3,0,3,0,3⟩,⟨3,1,3,0,3,2,0,3⟩,⟨3,2,0,3,2,2,0,3⟩,⟨3,3,0,0,3,2,3,1⟩] else []
      else
        if k = 51460 then [⟨2,2,3,3,0,0,2,3⟩,⟨2,3,3,0,0,3,2,2⟩,⟨3,2,0,3,3,0,1,3⟩,⟨3,3,0,0,3,3,1,2⟩] else []
  else
    if k < 51470 then
      if k < 51466 then
        if k = 51464 then [⟨3,2,2,0,2,3,0,3⟩,⟨3,2,2,0,3,0,3,2⟩] else []
      else
        if k = 51466 then [⟨2,3,3,0,2,0,2,3⟩,⟨3,3,0,1,2,3,0,3⟩,⟨3,3,0,1,3,0,3,2⟩,⟨3,3,0,2,0,3,2,2⟩] else []
    else
      if k < 51472 then
        if k = 51470 then [⟨3,2,3,0,0,2,3,2⟩] else []
      else
        if k = 51472 then [⟨3,2,3,0,0,3,1,3⟩,⟨3,3,0,2,2,0,2,3⟩] else []

def index1576Part41 (k : ℕ) : List Row :=
  if k < 52435 then
    if k < 51480 then
      if k < 51478 then
        if k = 51474 then [⟨3,3,0,3,0,1,2,3⟩,⟨3,3,1,0,3,0,2,3⟩] else []
      else
        if k = 51478 then [⟨3,2,3,1,0,0,3,3⟩] else []
    else
      if k < 51482 then
        if k = 51480 then [⟨3,3,1,2,0,0,3,3⟩,⟨3,3,2,0,0,2,2,3⟩] else []
      else
        if k = 51482 then [⟨3,3,2,0,1,0,3,3⟩] else []
  else
    if k < 52441 then
      if k < 52437 then
        if k = 52435 then [⟨0,2,3,3,3,2,2,0⟩] else []
      else
        if k = 52437 then [⟨0,2,3,3,3,3,0,1⟩] else []
    else
      if k < 52443 then
        if k = 52441 then [⟨0,3,2,3,2,3,2,0⟩] else []
      else
        if k = 52443 then [⟨0,3,2,3,3,1,3,0⟩,⟨0,3,3,1,3,3,2,0⟩] else []

def index1576Part42 (k : ℕ) : List Row :=
  if k < 52459 then
    if k < 52453 then
      if k < 52449 then
        if k = 52447 then [⟨0,3,3,2,2,2,3,0⟩] else []
      else
        if k = 52449 then [⟨1,3,0,3,3,3,2,0⟩,⟨2,0,3,2,3,3,2,0⟩] else []
    else
      if k < 52455 then
        if k = 52453 then [⟨0,3,3,2,3,2,0,2⟩,⟨2,0,3,3,2,2,3,0⟩] else []
      else
        if k = 52455 then [⟨0,3,3,3,1,3,0,2⟩,⟨0,3,3,3,2,0,3,1⟩] else []
  else
    if k < 52465 then
      if k < 52461 then
        if k = 52459 then [⟨2,0,3,3,3,2,0,2⟩,⟨2,2,0,3,3,2,3,0⟩] else []
      else
        if k = 52461 then [⟨3,0,1,3,3,2,3,0⟩] else []
    else
      if k < 52467 then
        if k = 52465 then [⟨2,2,2,0,3,3,3,0⟩,⟨3,0,2,2,2,3,3,0⟩] else []
      else
        if k = 52467 then [⟨2,3,0,1,3,3,3,0⟩,⟨3,1,0,3,2,3,3,0⟩] else []

def index1576Part43 (k : ℕ) : List Row :=
  if k < 52483 then
    if k < 52477 then
      if k < 52473 then
        if k = 52471 then [⟨3,0,2,2,3,3,0,2⟩] else []
      else
        if k = 52473 then [⟨3,1,0,3,3,3,0,2⟩] else []
    else
      if k < 52479 then
        if k = 52477 then [⟨3,0,2,3,3,0,2,2⟩] else []
      else
        if k = 52479 then [⟨1,3,3,2,0,3,0,3⟩,⟨3,0,2,3,3,1,0,3⟩] else []
  else
    if k < 52489 then
      if k < 52485 then
        if k = 52483 then [⟨2,2,2,3,0,3,0,3⟩,⟨2,2,3,0,3,2,0,3⟩,⟨2,3,0,3,2,2,0,3⟩,⟨3,0,3,2,2,2,0,3⟩,⟨3,0,3,3,0,2,2,2⟩] else []
      else
        if k = 52485 then [⟨1,3,3,3,0,0,2,3⟩,⟨2,3,0,3,3,0,1,3⟩,⟨3,0,3,2,3,0,1,3⟩,⟨3,0,3,3,1,0,3,2⟩,⟨3,2,0,3,0,3,3,1⟩] else []
    else
      if k < 52491 then
        if k = 52489 then [⟨2,3,2,0,2,3,0,3⟩,⟨2,3,2,0,3,0,3,2⟩,⟨3,2,0,2,3,2,0,3⟩] else []
      else
        if k = 52491 then [⟨3,1,3,0,2,3,0,3⟩,⟨3,1,3,0,3,0,3,2⟩,⟨3,2,0,3,1,3,0,3⟩,⟨3,2,0,3,2,0,3,2⟩,⟨3,3,0,0,2,3,3,1⟩] else []

def index1576Part44 (k : ℕ) : List Row :=
  if k < 52507 then
    if k < 52501 then
      if k < 52497 then
        if k = 52495 then [⟨2,3,3,0,0,2,3,2⟩,⟨3,3,0,0,3,2,2,2⟩] else []
      else
        if k = 52497 then [⟨2,3,3,0,0,3,1,3⟩] else []
    else
      if k < 52503 then
        if k = 52501 then [⟨3,2,2,0,3,0,2,3⟩,⟨3,3,0,2,0,2,3,2⟩] else []
      else
        if k = 52503 then [⟨2,3,3,1,0,0,3,3⟩,⟨3,3,0,1,3,0,2,3⟩,⟨3,3,0,2,0,3,1,3⟩] else []
  else
    if k < 52515 then
      if k < 52509 then
        if k = 52507 then [⟨3,2,2,2,0,0,3,3⟩,⟨3,2,3,0,0,2,2,3⟩] else []
      else
        if k = 52509 then [⟨3,2,3,0,1,0,3,3⟩] else []
    else
      if k < 53468 then
        if k = 52515 then [⟨3,3,2,0,0,1,3,3⟩] else []
      else
        if k = 53468 then [⟨0,2,3,3,2,3,2,0⟩] else []

def index1576Part45 (k : ℕ) : List Row :=
  if k < 53480 then
    if k < 53476 then
      if k < 53472 then
        if k = 53470 then [⟨0,2,3,3,3,1,3,0⟩] else []
      else
        if k = 53472 then [⟨0,3,2,2,3,3,2,0⟩] else []
    else
      if k < 53478 then
        if k = 53476 then [⟨0,3,2,3,2,2,3,0⟩] else []
      else
        if k = 53478 then [⟨0,3,3,1,3,2,3,0⟩,⟨2,0,2,3,3,3,2,0⟩] else []
  else
    if k < 53484 then
      if k < 53482 then
        if k = 53480 then [⟨0,3,3,2,1,3,3,0⟩] else []
      else
        if k = 53482 then [⟨0,3,2,3,3,2,0,2⟩] else []
    else
      if k < 53486 then
        if k = 53484 then [⟨1,3,0,3,3,2,3,0⟩,⟨2,0,3,2,3,2,3,0⟩] else []
      else
        if k = 53486 then [⟨0,3,3,2,2,3,0,2⟩,⟨0,3,3,2,3,0,3,1⟩,⟨0,3,3,3,0,3,2,1⟩,⟨2,0,3,3,1,3,3,0⟩] else []

def index1576Part46 (k : ℕ) : List Row :=
  if k < 53498 then
    if k < 53494 then
      if k < 53492 then
        if k = 53490 then [⟨1,3,2,0,3,3,3,0⟩] else []
      else
        if k = 53492 then [⟨0,3,3,3,2,0,2,2⟩,⟨2,0,3,3,2,3,0,2⟩,⟨2,0,3,3,3,0,3,1⟩,⟨2,1,3,0,3,3,3,0⟩,⟨2,2,0,3,2,3,3,0⟩] else []
    else
      if k < 53496 then
        if k = 53494 then [⟨0,3,3,3,2,1,0,3⟩,⟨3,0,1,3,2,3,3,0⟩] else []
      else
        if k = 53496 then [⟨3,0,2,1,3,3,3,0⟩] else []
  else
    if k < 53504 then
      if k < 53500 then
        if k = 53498 then [⟨2,2,0,3,3,3,0,2⟩,⟨3,1,0,2,3,3,3,0⟩] else []
      else
        if k = 53500 then [⟨3,0,1,3,3,3,0,2⟩] else []
    else
      if k < 53508 then
        if k = 53504 then [⟨3,0,3,0,3,3,2,1⟩] else []
      else
        if k = 53508 then [⟨1,3,2,3,0,3,0,3⟩,⟨1,3,3,0,3,2,0,3⟩] else []

def index1576Part47 (k : ℕ) : List Row :=
  if k < 53518 then
    if k < 53514 then
      if k < 53512 then
        if k = 53510 then [⟨2,1,3,3,0,3,0,3⟩,⟨2,3,0,3,0,3,3,1⟩,⟨3,0,3,2,0,3,3,1⟩] else []
      else
        if k = 53512 then [⟨3,0,2,3,2,2,0,3⟩] else []
    else
      if k < 53516 then
        if k = 53514 then [⟨2,3,0,2,3,2,0,3⟩,⟨3,0,2,3,3,0,1,3⟩,⟨3,0,3,1,3,2,0,3⟩] else []
      else
        if k = 53516 then [⟨2,2,3,0,2,3,0,3⟩,⟨2,2,3,0,3,0,3,2⟩,⟨2,3,0,3,1,3,0,3⟩,⟨2,3,0,3,2,0,3,2⟩,⟨3,0,3,2,1,3,0,3⟩,⟨3,0,3,2,2,0,3,2⟩] else []
  else
    if k < 53522 then
      if k < 53520 then
        if k = 53518 then [⟨3,0,3,3,0,1,3,2⟩] else []
      else
        if k = 53520 then [⟨3,0,3,3,0,2,1,3⟩] else []
    else
      if k < 53524 then
        if k = 53522 then [⟨3,0,3,3,1,0,2,3⟩,⟨3,2,0,2,2,3,0,3⟩,⟨3,2,0,2,3,0,3,2⟩,⟨3,2,0,3,0,3,2,2⟩] else []
      else
        if k = 53524 then [⟨3,2,1,0,3,3,0,3⟩] else []

def index1576Part48 (k : ℕ) : List Row :=
  if k < 53534 then
    if k < 53530 then
      if k < 53528 then
        if k = 53526 then [⟨2,3,2,0,3,0,2,3⟩] else []
      else
        if k = 53528 then [⟨3,1,3,0,3,0,2,3⟩,⟨3,2,0,3,2,0,2,3⟩,⟨3,3,0,0,2,3,2,2⟩] else []
    else
      if k < 53532 then
        if k = 53530 then [⟨3,3,0,0,3,1,3,2⟩] else []
      else
        if k = 53532 then [⟨2,3,2,2,0,0,3,3⟩,⟨2,3,3,0,0,2,2,3⟩,⟨3,3,0,0,3,2,1,3⟩] else []
  else
    if k < 53538 then
      if k < 53536 then
        if k = 53534 then [⟨2,3,3,0,1,0,3,3⟩,⟨3,1,3,2,0,0,3,3⟩] else []
      else
        if k = 53536 then [⟨3,2,1,3,0,0,3,3⟩,⟨3,3,1,0,0,3,3,2⟩] else []
    else
      if k < 53540 then
        if k = 53538 then [⟨3,3,0,2,0,2,2,3⟩] else []
      else
        if k = 53540 then [⟨3,3,0,2,1,0,3,3⟩] else []

def index1576Part49 (k : ℕ) : List Row :=
  if k < 54507 then
    if k < 54501 then
      if k < 54499 then
        if k = 53542 then [⟨3,2,3,0,0,1,3,3⟩,⟨3,3,1,0,2,0,3,3⟩] else []
      else
        if k = 54499 then [⟨0,2,3,2,3,3,2,0⟩] else []
    else
      if k < 54503 then
        if k = 54501 then [⟨0,3,1,3,3,3,2,0⟩] else []
      else
        if k = 54503 then [⟨0,2,3,3,2,2,3,0⟩] else []
  else
    if k < 54511 then
      if k < 54509 then
        if k = 54507 then [⟨0,3,2,2,3,2,3,0⟩] else []
      else
        if k = 54509 then [⟨0,2,3,3,3,2,0,2⟩,⟨0,3,2,3,1,3,3,0⟩] else []
    else
      if k < 54513 then
        if k = 54511 then [⟨0,3,3,1,2,3,3,0⟩] else []
      else
        if k = 54513 then [⟨2,0,2,3,3,2,3,0⟩] else []

def index1576Part50 (k : ℕ) : List Row :=
  if k < 54525 then
    if k < 54521 then
      if k < 54517 then
        if k = 54515 then [⟨0,3,2,3,2,3,0,2⟩,⟨0,3,2,3,3,0,3,1⟩] else []
      else
        if k = 54517 then [⟨0,3,3,1,3,3,0,2⟩,⟨1,2,3,0,3,3,3,0⟩,⟨1,3,0,3,2,3,3,0⟩,⟨2,0,3,2,2,3,3,0⟩] else []
    else
      if k < 54523 then
        if k = 54521 then [⟨0,3,3,3,0,2,3,1⟩] else []
      else
        if k = 54523 then [⟨0,3,3,2,3,0,2,2⟩,⟨0,3,3,3,0,3,1,2⟩,⟨1,3,0,3,3,3,0,2⟩,⟨2,0,3,2,3,3,0,2⟩,⟨2,2,0,2,3,3,3,0⟩] else []
  else
    if k < 54529 then
      if k < 54527 then
        if k = 54525 then [⟨0,3,3,2,3,1,0,3⟩,⟨3,0,1,2,3,3,3,0⟩] else []
      else
        if k = 54527 then [⟨0,3,3,3,1,2,0,3⟩] else []
    else
      if k < 54531 then
        if k = 54529 then [⟨0,3,3,3,2,0,1,3⟩,⟨2,0,3,3,3,0,2,2⟩] else []
      else
        if k = 54531 then [⟨2,0,3,3,3,1,0,3⟩] else []

def index1576Part51 (k : ℕ) : List Row :=
  if k < 54545 then
    if k < 54541 then
      if k < 54539 then
        if k = 54535 then [⟨1,2,3,3,0,3,0,3⟩] else []
      else
        if k = 54539 then [⟨3,0,2,3,0,3,3,1⟩,⟨3,0,3,0,3,2,3,1⟩] else []
    else
      if k < 54543 then
        if k = 54541 then [⟨1,3,3,0,2,3,0,3⟩,⟨1,3,3,0,3,0,3,2⟩,⟨3,0,3,0,3,3,1,2⟩] else []
      else
        if k = 54543 then [⟨3,0,2,2,3,2,0,3⟩] else []
  else
    if k < 54549 then
      if k < 54547 then
        if k = 54545 then [⟨3,0,2,3,1,3,0,3⟩,⟨3,0,2,3,2,0,3,2⟩,⟨3,1,0,3,3,2,0,3⟩] else []
      else
        if k = 54547 then [⟨2,3,0,2,2,3,0,3⟩,⟨2,3,0,2,3,0,3,2⟩,⟨2,3,0,3,0,3,2,2⟩,⟨3,0,3,1,2,3,0,3⟩,⟨3,0,3,1,3,0,3,2⟩,⟨3,0,3,2,0,3,2,2⟩] else []
    else
      if k < 54551 then
        if k = 54549 then [⟨2,3,1,0,3,3,0,3⟩] else []
      else
        if k = 54551 then [⟨3,1,2,0,3,3,0,3⟩] else []

def index1576Part52 (k : ℕ) : List Row :=
  if k < 54561 then
    if k < 54557 then
      if k < 54555 then
        if k = 54553 then [⟨2,2,3,0,3,0,2,3⟩,⟨2,3,0,3,2,0,2,3⟩,⟨3,0,3,2,2,0,2,3⟩,⟨3,2,0,1,3,3,0,3⟩] else []
      else
        if k = 54555 then [⟨3,0,3,3,0,1,2,3⟩] else []
    else
      if k < 54559 then
        if k = 54557 then [⟨3,2,0,3,0,2,3,2⟩] else []
      else
        if k = 54559 then [⟨2,2,3,2,0,0,3,3⟩,⟨3,2,0,2,3,0,2,3⟩,⟨3,2,0,3,0,3,1,3⟩] else []
  else
    if k < 54565 then
      if k < 54563 then
        if k = 54561 then [⟨2,3,1,3,0,0,3,3⟩] else []
      else
        if k = 54563 then [⟨3,1,2,3,0,0,3,3⟩,⟨3,2,2,0,0,3,3,2⟩,⟨3,3,0,0,2,2,3,2⟩] else []
    else
      if k < 54567 then
        if k = 54565 then [⟨3,3,0,0,2,3,1,3⟩,⟨3,3,0,1,0,3,3,2⟩] else []
      else
        if k = 54567 then [⟨2,3,3,0,0,1,3,3⟩,⟨3,3,0,0,3,1,2,3⟩] else []

def index1576Part53 (k : ℕ) : List Row :=
  if k < 55530 then
    if k < 54573 then
      if k < 54571 then
        if k = 54569 then [⟨3,2,2,0,2,0,3,3⟩] else []
      else
        if k = 54571 then [⟨3,3,0,1,2,0,3,3⟩] else []
    else
      if k < 55528 then
        if k = 54573 then [⟨3,3,0,2,0,1,3,3⟩,⟨3,3,1,0,0,3,2,3⟩] else []
      else
        if k = 55528 then [⟨0,2,2,3,3,3,2,0⟩] else []
  else
    if k < 55536 then
      if k < 55534 then
        if k = 55530 then [⟨1,0,3,3,3,3,2,0⟩] else []
      else
        if k = 55534 then [⟨0,2,3,2,3,2,3,0⟩] else []
    else
      if k < 55540 then
        if k = 55536 then [⟨0,2,3,3,1,3,3,0⟩,⟨0,3,1,3,3,2,3,0⟩] else []
      else
        if k = 55540 then [⟨0,3,2,2,2,3,3,0⟩] else []

def index1576Part54 (k : ℕ) : List Row :=
  if k < 55554 then
    if k < 55548 then
      if k < 55546 then
        if k = 55542 then [⟨0,2,3,3,2,3,0,2⟩,⟨0,2,3,3,3,0,3,1⟩] else []
      else
        if k = 55546 then [⟨0,3,2,2,3,3,0,2⟩,⟨2,0,2,3,2,3,3,0⟩] else []
    else
      if k < 55552 then
        if k = 55548 then [⟨1,3,0,2,3,3,3,0⟩,⟨2,0,3,1,3,3,3,0⟩] else []
      else
        if k = 55552 then [⟨0,3,2,3,3,0,2,2⟩,⟨2,0,2,3,3,3,0,2⟩] else []
  else
    if k < 55560 then
      if k < 55558 then
        if k = 55554 then [⟨0,3,2,3,3,1,0,3⟩] else []
      else
        if k = 55558 then [⟨0,3,3,2,2,2,0,3⟩,⟨0,3,3,3,0,2,2,2⟩] else []
    else
      if k < 55564 then
        if k = 55560 then [⟨0,3,3,2,3,0,1,3⟩,⟨0,3,3,3,1,0,3,2⟩] else []
      else
        if k = 55564 then [⟨2,0,3,3,2,2,0,3⟩] else []

def index1576Part55 (k : ℕ) : List Row :=
  if k < 55578 then
    if k < 55572 then
      if k < 55570 then
        if k = 55566 then [⟨2,0,3,3,3,0,1,3⟩] else []
      else
        if k = 55570 then [⟨2,2,0,3,3,2,0,3⟩] else []
    else
      if k < 55576 then
        if k = 55572 then [⟨3,0,1,3,3,2,0,3⟩,⟨3,0,3,0,2,3,3,1⟩] else []
      else
        if k = 55576 then [⟨2,2,2,0,3,3,0,3⟩,⟨3,0,2,2,2,3,0,3⟩,⟨3,0,2,2,3,0,3,2⟩,⟨3,0,2,3,0,3,2,2⟩,⟨3,0,3,0,3,2,2,2⟩] else []
  else
    if k < 55584 then
      if k < 55582 then
        if k = 55578 then [⟨1,3,3,0,3,0,2,3⟩,⟨2,3,0,1,3,3,0,3⟩,⟨3,1,0,3,2,3,0,3⟩,⟨3,1,0,3,3,0,3,2⟩,⟨3,2,0,0,3,3,3,1⟩] else []
      else
        if k = 55582 then [⟨2,3,0,3,0,2,3,2⟩,⟨3,0,2,3,2,0,2,3⟩,⟨3,0,3,2,0,2,3,2⟩] else []
    else
      if k < 55588 then
        if k = 55584 then [⟨1,3,3,2,0,0,3,3⟩,⟨2,3,0,2,3,0,2,3⟩,⟨2,3,0,3,0,3,1,3⟩,⟨3,0,3,1,3,0,2,3⟩,⟨3,0,3,2,0,3,1,3⟩] else []
      else
        if k = 55588 then [⟨2,2,2,3,0,0,3,3⟩,⟨2,3,2,0,0,3,3,2⟩] else []

def index1576Part56 (k : ℕ) : List Row :=
  if k < 55602 then
    if k < 55596 then
      if k < 55594 then
        if k = 55590 then [⟨3,1,3,0,0,3,3,2⟩] else []
      else
        if k = 55594 then [⟨2,3,2,0,2,0,3,3⟩,⟨3,2,0,3,0,2,2,3⟩] else []
    else
      if k < 55600 then
        if k = 55596 then [⟨3,1,3,0,2,0,3,3⟩,⟨3,2,0,3,1,0,3,3⟩,⟨3,3,0,0,1,3,3,2⟩] else []
      else
        if k = 55600 then [⟨3,2,2,0,0,3,2,3⟩,⟨3,3,0,0,2,2,2,3⟩] else []
  else
    if k < 56555 then
      if k < 55608 then
        if k = 55602 then [⟨3,3,0,1,0,3,2,3⟩] else []
      else
        if k = 55608 then [⟨3,3,1,0,0,2,3,3⟩] else []
    else
      if k < 56563 then
        if k = 56555 then [⟨0,1,3,3,3,3,2,0⟩] else []
      else
        if k = 56563 then [⟨0,2,2,3,3,2,3,0⟩] else []

def index1576Part57 (k : ℕ) : List Row :=
  if k < 56573 then
    if k < 56569 then
      if k < 56567 then
        if k = 56565 then [⟨1,0,3,3,3,2,3,0⟩] else []
      else
        if k = 56567 then [⟨0,2,3,2,2,3,3,0⟩] else []
    else
      if k < 56571 then
        if k = 56569 then [⟨0,3,1,3,2,3,3,0⟩] else []
      else
        if k = 56571 then [⟨0,3,2,1,3,3,3,0⟩] else []
  else
    if k < 56577 then
      if k < 56575 then
        if k = 56573 then [⟨0,2,3,2,3,3,0,2⟩] else []
      else
        if k = 56575 then [⟨0,3,1,3,3,3,0,2⟩] else []
    else
      if k < 56579 then
        if k = 56577 then [⟨2,0,2,2,3,3,3,0⟩] else []
      else
        if k = 56579 then [⟨0,2,3,3,3,0,2,2⟩,⟨0,3,3,0,3,3,2,1⟩,⟨2,1,0,3,3,3,3,0⟩] else []

def index1576Part58 (k : ℕ) : List Row :=
  if k < 56591 then
    if k < 56587 then
      if k < 56585 then
        if k = 56581 then [⟨0,2,3,3,3,1,0,3⟩] else []
      else
        if k = 56585 then [⟨0,3,3,2,0,3,3,1⟩] else []
    else
      if k < 56589 then
        if k = 56587 then [⟨0,3,2,3,2,2,0,3⟩] else []
      else
        if k = 56589 then [⟨0,3,2,3,3,0,1,3⟩,⟨0,3,3,1,3,2,0,3⟩] else []
  else
    if k < 56595 then
      if k < 56593 then
        if k = 56591 then [⟨0,3,3,2,1,3,0,3⟩,⟨0,3,3,2,2,0,3,2⟩,⟨2,0,3,3,0,3,3,1⟩,⟨3,0,0,3,3,3,2,1⟩] else []
      else
        if k = 56593 then [⟨0,3,3,3,0,1,3,2⟩] else []
    else
      if k < 56597 then
        if k = 56595 then [⟨0,3,3,3,0,2,1,3⟩,⟨1,3,0,3,3,2,0,3⟩,⟨2,0,3,2,3,2,0,3⟩] else []
      else
        if k = 56597 then [⟨0,3,3,3,1,0,2,3⟩,⟨2,0,3,3,1,3,0,3⟩,⟨2,0,3,3,2,0,3,2⟩] else []

def index1576Part59 (k : ℕ) : List Row :=
  if k < 56609 then
    if k < 56605 then
      if k < 56603 then
        if k = 56601 then [⟨1,3,2,0,3,3,0,3⟩] else []
      else
        if k = 56603 then [⟨2,1,3,0,3,3,0,3⟩,⟨2,2,0,3,2,3,0,3⟩,⟨2,2,0,3,3,0,3,2⟩,⟨2,3,0,0,3,3,3,1⟩] else []
    else
      if k < 56607 then
        if k = 56605 then [⟨3,0,1,3,2,3,0,3⟩,⟨3,0,1,3,3,0,3,2⟩] else []
      else
        if k = 56607 then [⟨3,0,2,1,3,3,0,3⟩] else []
  else
    if k < 56613 then
      if k < 56611 then
        if k = 56609 then [⟨3,0,3,0,2,3,2,2⟩,⟨3,1,0,2,3,3,0,3⟩] else []
      else
        if k = 56611 then [⟨3,0,2,3,0,2,3,2⟩,⟨3,0,3,0,3,1,3,2⟩] else []
    else
      if k < 56615 then
        if k = 56613 then [⟨1,3,2,3,0,0,3,3⟩,⟨3,0,2,2,3,0,2,3⟩,⟨3,0,2,3,0,3,1,3⟩,⟨3,0,3,0,3,2,1,3⟩] else []
      else
        if k = 56615 then [⟨2,1,3,3,0,0,3,3⟩,⟨2,2,3,0,0,3,3,2⟩,⟨3,1,0,3,3,0,2,3⟩,⟨3,2,0,0,3,3,2,2⟩] else []

def index1576Part60 (k : ℕ) : List Row :=
  if k < 56629 then
    if k < 56625 then
      if k < 56621 then
        if k = 56619 then [⟨2,3,0,3,0,2,2,3⟩,⟨3,0,3,2,0,2,2,3⟩] else []
      else
        if k = 56621 then [⟨2,2,3,0,2,0,3,3⟩,⟨2,3,0,3,1,0,3,3⟩,⟨3,0,3,2,1,0,3,3⟩,⟨3,2,0,2,0,3,3,2⟩] else []
    else
      if k < 56627 then
        if k = 56625 then [⟨2,3,2,0,0,3,2,3⟩] else []
      else
        if k = 56627 then [⟨3,1,3,0,0,3,2,3⟩,⟨3,2,0,2,2,0,3,3⟩] else []
  else
    if k < 56635 then
      if k < 56633 then
        if k = 56629 then [⟨3,2,0,3,0,1,3,3⟩,⟨3,2,1,0,3,0,3,3⟩] else []
      else
        if k = 56633 then [⟨3,3,0,0,1,3,2,3⟩] else []
    else
      if k < 56637 then
        if k = 56635 then [⟨3,2,2,0,0,2,3,3⟩,⟨3,3,0,0,2,1,3,3⟩] else []
      else
        if k = 56637 then [⟨3,3,0,1,0,2,3,3⟩] else []

def index1576Part61 (k : ℕ) : List Row :=
  if k < 57602 then
    if k < 57598 then
      if k < 57596 then
        if k = 57590 then [⟨0,1,3,3,3,2,3,0⟩] else []
      else
        if k = 57596 then [⟨0,2,2,3,2,3,3,0⟩] else []
    else
      if k < 57600 then
        if k = 57598 then [⟨0,2,3,1,3,3,3,0⟩,⟨1,0,3,3,2,3,3,0⟩] else []
      else
        if k = 57600 then [⟨0,3,1,2,3,3,3,0⟩] else []
  else
    if k < 57606 then
      if k < 57604 then
        if k = 57602 then [⟨0,2,2,3,3,3,0,2⟩] else []
      else
        if k = 57604 then [⟨1,0,3,3,3,3,0,2⟩,⟨1,2,0,3,3,3,3,0⟩] else []
    else
      if k < 57614 then
        if k = 57606 then [⟨2,0,1,3,3,3,3,0⟩] else []
      else
        if k = 57614 then [⟨0,2,3,3,2,2,0,3⟩,⟨0,3,2,3,0,3,3,1⟩,⟨0,3,3,0,3,2,3,1⟩] else []

def index1576Part62 (k : ℕ) : List Row :=
  if k < 57624 then
    if k < 57620 then
      if k < 57618 then
        if k = 57616 then [⟨0,2,3,3,3,0,1,3⟩,⟨0,3,3,0,3,3,1,2⟩] else []
      else
        if k = 57618 then [⟨0,3,2,2,3,2,0,3⟩] else []
    else
      if k < 57622 then
        if k = 57620 then [⟨0,3,2,3,1,3,0,3⟩,⟨0,3,2,3,2,0,3,2⟩] else []
      else
        if k = 57622 then [⟨0,3,3,1,2,3,0,3⟩,⟨0,3,3,1,3,0,3,2⟩,⟨0,3,3,2,0,3,2,2⟩] else []
  else
    if k < 57628 then
      if k < 57626 then
        if k = 57624 then [⟨2,0,2,3,3,2,0,3⟩] else []
      else
        if k = 57626 then [⟨3,0,0,3,3,2,3,1⟩] else []
    else
      if k < 57630 then
        if k = 57628 then [⟨0,3,3,2,2,0,2,3⟩,⟨1,2,3,0,3,3,0,3⟩,⟨1,3,0,3,2,3,0,3⟩,⟨1,3,0,3,3,0,3,2⟩,⟨2,0,3,2,2,3,0,3⟩,⟨2,0,3,2,3,0,3,2⟩,⟨2,0,3,3,0,3,2,2⟩,⟨3,0,0,3,3,3,1,2⟩] else []
      else
        if k = 57630 then [⟨0,3,3,3,0,1,2,3⟩] else []

def index1576Part63 (k : ℕ) : List Row :=
  if k < 57642 then
    if k < 57636 then
      if k < 57634 then
        if k = 57632 then [⟨3,0,2,0,3,3,3,1⟩] else []
      else
        if k = 57634 then [⟨2,0,3,3,2,0,2,3⟩,⟨2,2,0,2,3,3,0,3⟩] else []
    else
      if k < 57640 then
        if k = 57636 then [⟨3,0,1,2,3,3,0,3⟩] else []
      else
        if k = 57640 then [⟨1,2,3,3,0,0,3,3⟩,⟨1,3,3,0,0,3,3,2⟩,⟨2,2,0,3,3,0,2,3⟩,⟨2,3,0,0,3,3,2,2⟩] else []
  else
    if k < 57646 then
      if k < 57644 then
        if k = 57642 then [⟨3,0,1,3,3,0,2,3⟩] else []
      else
        if k = 57644 then [⟨3,0,3,0,2,2,3,2⟩] else []
    else
      if k < 57648 then
        if k = 57646 then [⟨1,3,3,0,2,0,3,3⟩,⟨2,3,0,2,0,3,3,2⟩,⟨3,0,3,0,2,3,1,3⟩,⟨3,0,3,1,0,3,3,2⟩] else []
      else
        if k = 57648 then [⟨3,0,2,3,0,2,2,3⟩,⟨3,0,3,0,3,1,2,3⟩] else []

def index1576Part64 (k : ℕ) : List Row :=
  if k < 57658 then
    if k < 57654 then
      if k < 57652 then
        if k = 57650 then [⟨3,0,2,3,1,0,3,3⟩,⟨3,2,0,0,3,2,3,2⟩] else []
      else
        if k = 57652 then [⟨2,2,3,0,0,3,2,3⟩,⟨2,3,0,2,2,0,3,3⟩,⟨3,0,3,1,2,0,3,3⟩,⟨3,2,0,0,3,3,1,3⟩] else []
    else
      if k < 57656 then
        if k = 57654 then [⟨2,3,0,3,0,1,3,3⟩,⟨2,3,1,0,3,0,3,3⟩,⟨3,0,3,2,0,1,3,3⟩] else []
      else
        if k = 57656 then [⟨3,1,2,0,3,0,3,3⟩] else []
  else
    if k < 57662 then
      if k < 57660 then
        if k = 57658 then [⟨3,2,0,1,3,0,3,3⟩,⟨3,2,0,2,0,3,2,3⟩] else []
      else
        if k = 57660 then [⟨2,3,2,0,0,2,3,3⟩] else []
    else
      if k < 57668 then
        if k = 57662 then [⟨3,1,3,0,0,2,3,3⟩] else []
      else
        if k = 57668 then [⟨3,3,0,0,1,2,3,3⟩] else []

def index1576Part65 (k : ℕ) : List Row :=
  if k < 58645 then
    if k < 58629 then
      if k < 58627 then
        if k = 58623 then [⟨0,1,3,3,2,3,3,0⟩] else []
      else
        if k = 58627 then [⟨0,2,2,2,3,3,3,0⟩] else []
    else
      if k < 58641 then
        if k = 58629 then [⟨0,1,3,3,3,3,0,2⟩,⟨1,0,3,2,3,3,3,0⟩] else []
      else
        if k = 58641 then [⟨0,2,3,3,0,3,3,1⟩] else []
  else
    if k < 58651 then
      if k < 58647 then
        if k = 58645 then [⟨0,2,3,2,3,2,0,3⟩] else []
      else
        if k = 58647 then [⟨0,2,3,3,1,3,0,3⟩,⟨0,2,3,3,2,0,3,2⟩,⟨0,3,1,3,3,2,0,3⟩,⟨0,3,3,0,2,3,3,1⟩] else []
    else
      if k < 58657 then
        if k = 58651 then [⟨0,3,2,2,2,3,0,3⟩,⟨0,3,2,2,3,0,3,2⟩,⟨0,3,2,3,0,3,2,2⟩,⟨0,3,3,0,3,2,2,2⟩] else []
      else
        if k = 58657 then [⟨0,3,2,3,2,0,2,3⟩,⟨0,3,3,2,0,2,3,2⟩,⟨2,0,2,3,2,3,0,3⟩,⟨2,0,2,3,3,0,3,2⟩] else []

def index1576Part66 (k : ℕ) : List Row :=
  if k < 58675 then
    if k < 58665 then
      if k < 58663 then
        if k = 58659 then [⟨0,3,3,1,3,0,2,3⟩,⟨0,3,3,2,0,3,1,3⟩,⟨1,3,0,2,3,3,0,3⟩,⟨2,0,3,1,3,3,0,3⟩,⟨3,0,0,3,2,3,3,1⟩] else []
      else
        if k = 58663 then [⟨2,0,3,3,0,2,3,2⟩,⟨3,0,0,3,3,2,2,2⟩] else []
    else
      if k < 58669 then
        if k = 58665 then [⟨1,3,0,3,3,0,2,3⟩,⟨2,0,3,2,3,0,2,3⟩,⟨2,0,3,3,0,3,1,3⟩] else []
      else
        if k = 58669 then [⟨3,0,2,0,3,3,2,2⟩] else []
  else
    if k < 58681 then
      if k < 58677 then
        if k = 58675 then [⟨2,3,0,0,3,2,3,2⟩,⟨3,0,2,2,0,3,3,2⟩] else []
      else
        if k = 58677 then [⟨1,3,3,0,0,3,2,3⟩,⟨2,3,0,0,3,3,1,3⟩,⟨3,0,3,0,1,3,3,2⟩,⟨3,1,0,3,0,3,3,2⟩] else []
    else
      if k < 58683 then
        if k = 58681 then [⟨2,2,2,0,3,0,3,3⟩,⟨3,0,2,2,2,0,3,3⟩,⟨3,0,3,0,2,2,2,3⟩] else []
      else
        if k = 58683 then [⟨2,3,0,1,3,0,3,3⟩,⟨2,3,0,2,0,3,2,3⟩,⟨3,0,2,3,0,1,3,3⟩,⟨3,0,3,1,0,3,2,3⟩,⟨3,1,0,3,2,0,3,3⟩,⟨3,2,0,0,2,3,3,2⟩] else []

def index1576Part67 (k : ℕ) : List Row :=
  if k < 59658 then
    if k < 59654 then
      if k < 58693 then
        if k = 58687 then [⟨2,2,3,0,0,2,3,3⟩,⟨3,2,0,0,3,2,2,3⟩] else []
      else
        if k = 58693 then [⟨3,2,0,2,0,2,3,3⟩] else []
    else
      if k < 59656 then
        if k = 59654 then [⟨0,1,3,2,3,3,3,0⟩] else []
      else
        if k = 59656 then [⟨0,2,1,3,3,3,3,0⟩] else []
  else
    if k < 59674 then
      if k < 59666 then
        if k = 59658 then [⟨1,0,2,3,3,3,3,0⟩] else []
      else
        if k = 59666 then [⟨0,3,0,3,3,3,2,1⟩] else []
    else
      if k < 59676 then
        if k = 59674 then [⟨0,2,2,3,3,2,0,3⟩] else []
      else
        if k = 59676 then [⟨1,0,3,3,3,2,0,3⟩] else []

def index1576Part68 (k : ℕ) : List Row :=
  if k < 59686 then
    if k < 59682 then
      if k < 59680 then
        if k = 59678 then [⟨0,2,3,2,2,3,0,3⟩,⟨0,2,3,2,3,0,3,2⟩,⟨0,2,3,3,0,3,2,2⟩] else []
      else
        if k = 59680 then [⟨0,3,1,3,2,3,0,3⟩,⟨0,3,1,3,3,0,3,2⟩] else []
    else
      if k < 59684 then
        if k = 59682 then [⟨0,3,2,1,3,3,0,3⟩] else []
      else
        if k = 59684 then [⟨0,2,3,3,2,0,2,3⟩,⟨0,3,3,0,2,3,2,2⟩,⟨2,0,3,0,3,3,3,1⟩] else []
  else
    if k < 59690 then
      if k < 59688 then
        if k = 59686 then [⟨0,3,2,3,0,2,3,2⟩,⟨0,3,3,0,3,1,3,2⟩] else []
      else
        if k = 59688 then [⟨0,3,2,2,3,0,2,3⟩,⟨0,3,2,3,0,3,1,3⟩,⟨0,3,3,0,3,2,1,3⟩,⟨2,0,2,2,3,3,0,3⟩] else []
    else
      if k < 59694 then
        if k = 59690 then [⟨2,1,0,3,3,3,0,3⟩,⟨3,0,0,2,3,3,3,1⟩] else []
      else
        if k = 59694 then [⟨0,3,3,2,0,2,2,3⟩,⟨2,0,2,3,3,0,2,3⟩] else []

def index1576Part69 (k : ℕ) : List Row :=
  if k < 59704 then
    if k < 59700 then
      if k < 59698 then
        if k = 59696 then [⟨0,3,3,2,1,0,3,3⟩,⟨3,0,0,3,2,3,2,2⟩] else []
      else
        if k = 59698 then [⟨3,0,0,3,3,1,3,2⟩] else []
    else
      if k < 59702 then
        if k = 59700 then [⟨2,0,3,3,0,2,2,3⟩,⟨3,0,0,3,3,2,1,3⟩] else []
      else
        if k = 59702 then [⟨2,0,3,3,1,0,3,3⟩,⟨2,2,0,3,0,3,3,2⟩] else []
  else
    if k < 59708 then
      if k < 59706 then
        if k = 59704 then [⟨3,0,1,3,0,3,3,2⟩,⟨3,0,2,0,3,2,3,2⟩] else []
      else
        if k = 59706 then [⟨1,3,2,0,3,0,3,3⟩,⟨3,0,2,0,3,3,1,3⟩] else []
    else
      if k < 59710 then
        if k = 59708 then [⟨2,1,3,0,3,0,3,3⟩,⟨2,2,0,3,2,0,3,3⟩,⟨2,3,0,0,2,3,3,2⟩] else []
      else
        if k = 59710 then [⟨3,0,1,3,2,0,3,3⟩] else []

def index1576Part70 (k : ℕ) : List Row :=
  if k < 59720 then
    if k < 59716 then
      if k < 59714 then
        if k = 59712 then [⟨1,3,3,0,0,2,3,3⟩,⟨2,3,0,0,3,2,2,3⟩,⟨3,0,2,1,3,0,3,3⟩,⟨3,0,2,2,0,3,2,3⟩] else []
      else
        if k = 59714 then [⟨3,0,3,0,1,3,2,3⟩,⟨3,1,0,2,3,0,3,3⟩,⟨3,1,0,3,0,3,2,3⟩] else []
    else
      if k < 59718 then
        if k = 59716 then [⟨3,0,3,0,2,1,3,3⟩] else []
      else
        if k = 59718 then [⟨2,3,0,2,0,2,3,3⟩,⟨3,0,3,1,0,2,3,3⟩] else []
  else
    if k < 59728 then
      if k < 59722 then
        if k = 59720 then [⟨3,2,0,0,2,3,2,3⟩] else []
      else
        if k = 59722 then [⟨3,2,0,0,3,1,3,3⟩] else []
    else
      if k < 60683 then
        if k = 59728 then [⟨3,2,1,0,0,3,3,3⟩] else []
      else
        if k = 60683 then [⟨0,1,2,3,3,3,3,0⟩] else []

def index1576Part71 (k : ℕ) : List Row :=
  if k < 60711 then
    if k < 60707 then
      if k < 60703 then
        if k = 60701 then [⟨0,1,3,3,3,2,0,3⟩,⟨0,3,0,3,3,2,3,1⟩] else []
      else
        if k = 60703 then [⟨0,3,0,3,3,3,1,2⟩] else []
    else
      if k < 60709 then
        if k = 60707 then [⟨0,2,2,3,2,3,0,3⟩,⟨0,2,2,3,3,0,3,2⟩,⟨0,3,2,0,3,3,3,1⟩] else []
      else
        if k = 60709 then [⟨0,2,3,1,3,3,0,3⟩,⟨1,0,3,3,2,3,0,3⟩,⟨1,0,3,3,3,0,3,2⟩] else []
  else
    if k < 60715 then
      if k < 60713 then
        if k = 60711 then [⟨0,3,1,2,3,3,0,3⟩] else []
      else
        if k = 60713 then [⟨0,2,3,3,0,2,3,2⟩] else []
    else
      if k < 60717 then
        if k = 60715 then [⟨0,2,3,2,3,0,2,3⟩,⟨0,2,3,3,0,3,1,3⟩,⟨1,2,0,3,3,3,0,3⟩] else []
      else
        if k = 60717 then [⟨0,3,1,3,3,0,2,3⟩,⟨2,0,1,3,3,3,0,3⟩] else []

def index1576Part72 (k : ℕ) : List Row :=
  if k < 60727 then
    if k < 60723 then
      if k < 60721 then
        if k = 60719 then [⟨0,3,3,0,2,2,3,2⟩] else []
      else
        if k = 60721 then [⟨0,3,3,0,2,3,1,3⟩,⟨0,3,3,1,0,3,3,2⟩,⟨2,0,3,0,3,3,2,2⟩] else []
    else
      if k < 60725 then
        if k = 60723 then [⟨0,3,2,3,0,2,2,3⟩,⟨0,3,3,0,3,1,2,3⟩] else []
      else
        if k = 60725 then [⟨0,3,2,3,1,0,3,3⟩] else []
  else
    if k < 60731 then
      if k < 60729 then
        if k = 60727 then [⟨0,3,3,1,2,0,3,3⟩,⟨1,3,0,3,0,3,3,2⟩,⟨2,0,3,2,0,3,3,2⟩,⟨3,0,0,2,3,3,2,2⟩] else []
      else
        if k = 60729 then [⟨0,3,3,2,0,1,3,3⟩] else []
    else
      if k < 60733 then
        if k = 60731 then [⟨3,0,0,3,2,2,3,2⟩] else []
      else
        if k = 60733 then [⟨1,2,3,0,3,0,3,3⟩,⟨1,3,0,3,2,0,3,3⟩,⟨2,0,3,2,2,0,3,3⟩,⟨3,0,0,3,2,3,1,3⟩] else []

def index1576Part73 (k : ℕ) : List Row :=
  if k < 60745 then
    if k < 60739 then
      if k < 60737 then
        if k = 60735 then [⟨2,0,3,3,0,1,3,3⟩,⟨3,0,0,3,3,1,2,3⟩] else []
      else
        if k = 60737 then [⟨3,0,2,0,2,3,3,2⟩] else []
    else
      if k < 60741 then
        if k = 60739 then [⟨2,2,0,2,3,0,3,3⟩,⟨2,2,0,3,0,3,2,3⟩] else []
      else
        if k = 60741 then [⟨3,0,1,2,3,0,3,3⟩,⟨3,0,1,3,0,3,2,3⟩,⟨3,0,2,0,3,2,2,3⟩] else []
  else
    if k < 60749 then
      if k < 60747 then
        if k = 60745 then [⟨2,3,0,0,2,3,2,3⟩] else []
      else
        if k = 60747 then [⟨2,3,0,0,3,1,3,3⟩,⟨3,0,2,2,0,2,3,3⟩] else []
    else
      if k < 60753 then
        if k = 60749 then [⟨3,0,3,0,1,2,3,3⟩,⟨3,1,0,3,0,2,3,3⟩] else []
      else
        if k = 60753 then [⟨2,3,1,0,0,3,3,3⟩] else []

def index1576Part74 (k : ℕ) : List Row :=
  if k < 61740 then
    if k < 61734 then
      if k < 60757 then
        if k = 60755 then [⟨3,1,2,0,0,3,3,3⟩,⟨3,2,0,0,2,2,3,3⟩] else []
      else
        if k = 60757 then [⟨3,2,0,1,0,3,3,3⟩] else []
    else
      if k < 61738 then
        if k = 61734 then [⟨0,1,3,3,2,3,0,3⟩,⟨0,1,3,3,3,0,3,2⟩,⟨0,2,3,0,3,3,3,1⟩,⟨0,3,0,3,2,3,3,1⟩] else []
      else
        if k = 61738 then [⟨0,2,2,2,3,3,0,3⟩,⟨0,3,0,3,3,2,2,2⟩] else []
  else
    if k < 61746 then
      if k < 61744 then
        if k = 61740 then [⟨1,0,3,2,3,3,0,3⟩] else []
      else
        if k = 61744 then [⟨0,2,2,3,3,0,2,3⟩,⟨0,3,2,0,3,3,2,2⟩] else []
    else
      if k < 61750 then
        if k = 61746 then [⟨1,0,3,3,3,0,2,3⟩] else []
      else
        if k = 61750 then [⟨0,2,3,3,0,2,2,3⟩,⟨0,3,2,2,0,3,3,2⟩] else []

def index1576Part75 (k : ℕ) : List Row :=
  if k < 61764 then
    if k < 61758 then
      if k < 61756 then
        if k = 61752 then [⟨0,2,3,3,1,0,3,3⟩,⟨0,3,3,0,1,3,3,2⟩] else []
      else
        if k = 61756 then [⟨0,3,2,2,2,0,3,3⟩,⟨0,3,3,0,2,2,2,3⟩,⟨2,0,2,3,0,3,3,2⟩,⟨2,0,3,0,3,2,3,2⟩] else []
    else
      if k < 61762 then
        if k = 61758 then [⟨0,3,2,3,0,1,3,3⟩,⟨0,3,3,1,0,3,2,3⟩,⟨2,0,3,0,3,3,1,3⟩] else []
      else
        if k = 61762 then [⟨2,0,2,3,2,0,3,3⟩,⟨3,0,0,2,3,2,3,2⟩] else []
  else
    if k < 61770 then
      if k < 61768 then
        if k = 61764 then [⟨1,3,0,2,3,0,3,3⟩,⟨1,3,0,3,0,3,2,3⟩,⟨2,0,3,1,3,0,3,3⟩,⟨2,0,3,2,0,3,2,3⟩,⟨3,0,0,2,3,3,1,3⟩,⟨3,0,0,3,1,3,3,2⟩] else []
      else
        if k = 61768 then [⟨3,0,0,3,2,2,2,3⟩] else []
    else
      if k < 61774 then
        if k = 61770 then [⟨3,1,0,0,3,3,3,2⟩] else []
      else
        if k = 61774 then [⟨2,2,0,3,0,2,3,3⟩,⟨3,0,2,0,2,3,2,3⟩] else []

def index1576Part76 (k : ℕ) : List Row :=
  if k < 62747 then
    if k < 61782 then
      if k < 61780 then
        if k = 61776 then [⟨3,0,1,3,0,2,3,3⟩,⟨3,0,2,0,3,1,3,3⟩] else []
      else
        if k = 61780 then [⟨2,2,2,0,0,3,3,3⟩,⟨2,3,0,0,2,2,3,3⟩] else []
    else
      if k < 61788 then
        if k = 61782 then [⟨2,3,0,1,0,3,3,3⟩] else []
      else
        if k = 61788 then [⟨3,2,0,0,1,3,3,3⟩] else []
  else
    if k < 62767 then
      if k < 62765 then
        if k = 62747 then [⟨0,0,3,3,3,3,2,1⟩] else []
      else
        if k = 62765 then [⟨0,1,3,2,3,3,0,3⟩,⟨0,3,0,2,3,3,3,1⟩] else []
    else
      if k < 62769 then
        if k = 62767 then [⟨0,2,1,3,3,3,0,3⟩] else []
      else
        if k = 62769 then [⟨1,0,2,3,3,3,0,3⟩] else []

def index1576Part77 (k : ℕ) : List Row :=
  if k < 62779 then
    if k < 62775 then
      if k < 62773 then
        if k = 62771 then [⟨0,1,3,3,3,0,2,3⟩,⟨0,2,3,0,3,3,2,2⟩,⟨0,3,0,3,2,3,2,2⟩,⟨2,0,0,3,3,3,3,1⟩] else []
      else
        if k = 62773 then [⟨0,3,0,3,3,1,3,2⟩] else []
    else
      if k < 62777 then
        if k = 62775 then [⟨0,3,0,3,3,2,1,3⟩] else []
      else
        if k = 62777 then [⟨0,2,3,2,0,3,3,2⟩] else []
  else
    if k < 62783 then
      if k < 62781 then
        if k = 62779 then [⟨0,3,1,3,0,3,3,2⟩,⟨0,3,2,0,3,2,3,2⟩] else []
      else
        if k = 62781 then [⟨0,3,2,0,3,3,1,3⟩] else []
    else
      if k < 62785 then
        if k = 62783 then [⟨0,2,3,2,2,0,3,3⟩] else []
      else
        if k = 62785 then [⟨0,2,3,3,0,1,3,3⟩,⟨0,3,1,3,2,0,3,3⟩] else []

def index1576Part78 (k : ℕ) : List Row :=
  if k < 62795 then
    if k < 62791 then
      if k < 62789 then
        if k = 62787 then [⟨0,3,2,1,3,0,3,3⟩,⟨0,3,2,2,0,3,2,3⟩] else []
      else
        if k = 62789 then [⟨0,3,3,0,1,3,2,3⟩,⟨2,0,3,0,2,3,3,2⟩] else []
    else
      if k < 62793 then
        if k = 62791 then [⟨0,3,3,0,2,1,3,3⟩] else []
      else
        if k = 62793 then [⟨0,3,3,1,0,2,3,3⟩,⟨2,0,2,2,3,0,3,3⟩,⟨2,0,2,3,0,3,2,3⟩,⟨2,0,3,0,3,2,2,3⟩] else []
  else
    if k < 62799 then
      if k < 62797 then
        if k = 62795 then [⟨2,1,0,3,3,0,3,3⟩,⟨2,2,0,0,3,3,3,2⟩,⟨3,0,0,2,2,3,3,2⟩] else []
      else
        if k = 62797 then [⟨3,0,1,0,3,3,3,2⟩] else []
    else
      if k < 62801 then
        if k = 62799 then [⟨1,3,0,3,0,2,3,3⟩,⟨2,0,3,2,0,2,3,3⟩,⟨3,0,0,2,3,2,2,3⟩] else []
      else
        if k = 62801 then [⟨3,0,0,3,1,3,2,3⟩] else []

def index1576Part79 (k : ℕ) : List Row :=
  if k < 62811 then
    if k < 62807 then
      if k < 62805 then
        if k = 62803 then [⟨3,0,0,3,2,1,3,3⟩] else []
      else
        if k = 62805 then [⟨1,3,2,0,0,3,3,3⟩] else []
    else
      if k < 62809 then
        if k = 62807 then [⟨2,1,3,0,0,3,3,3⟩,⟨3,1,0,0,3,3,2,3⟩] else []
      else
        if k = 62809 then [⟨3,0,2,0,2,2,3,3⟩] else []
  else
    if k < 63782 then
      if k < 62813 then
        if k = 62811 then [⟨3,0,2,1,0,3,3,3⟩] else []
      else
        if k = 62813 then [⟨2,3,0,0,1,3,3,3⟩,⟨3,1,0,2,0,3,3,3⟩] else []
    else
      if k < 63784 then
        if k = 63782 then [⟨0,0,3,3,3,2,3,1⟩] else []
      else
        if k = 63784 then [⟨0,0,3,3,3,3,1,2⟩] else []

def index1576Part80 (k : ℕ) : List Row :=
  if k < 63810 then
    if k < 63806 then
      if k < 63802 then
        if k = 63794 then [⟨0,1,2,3,3,3,0,3⟩] else []
      else
        if k = 63802 then [⟨0,3,0,2,3,3,2,2⟩] else []
    else
      if k < 63808 then
        if k = 63806 then [⟨0,2,2,3,0,3,3,2⟩,⟨0,2,3,0,3,2,3,2⟩,⟨0,3,0,3,2,2,3,2⟩] else []
      else
        if k = 63808 then [⟨0,2,3,0,3,3,1,3⟩,⟨0,3,0,3,2,3,1,3⟩,⟨1,0,3,3,0,3,3,2⟩,⟨2,0,0,3,3,3,2,2⟩] else []
  else
    if k < 63814 then
      if k < 63812 then
        if k = 63810 then [⟨0,3,0,3,3,1,2,3⟩] else []
      else
        if k = 63812 then [⟨0,2,2,3,2,0,3,3⟩,⟨0,3,2,0,2,3,3,2⟩] else []
    else
      if k < 63816 then
        if k = 63814 then [⟨0,2,3,1,3,0,3,3⟩,⟨0,2,3,2,0,3,2,3⟩,⟨1,0,3,3,2,0,3,3⟩] else []
      else
        if k = 63816 then [⟨0,3,1,2,3,0,3,3⟩,⟨0,3,1,3,0,3,2,3⟩,⟨0,3,2,0,3,2,2,3⟩] else []

def index1576Part81 (k : ℕ) : List Row :=
  if k < 63828 then
    if k < 63824 then
      if k < 63822 then
        if k = 63820 then [⟨1,2,0,3,3,0,3,3⟩,⟨1,3,0,0,3,3,3,2⟩] else []
      else
        if k = 63822 then [⟨0,3,2,2,0,2,3,3⟩,⟨2,0,1,3,3,0,3,3⟩] else []
    else
      if k < 63826 then
        if k = 63824 then [⟨0,3,3,0,1,2,3,3⟩] else []
      else
        if k = 63826 then [⟨2,0,3,0,2,3,2,3⟩,⟨3,0,0,1,3,3,3,2⟩] else []
  else
    if k < 63834 then
      if k < 63832 then
        if k = 63828 then [⟨2,0,2,3,0,2,3,3⟩,⟨2,0,3,0,3,1,3,3⟩] else []
      else
        if k = 63832 then [⟨1,2,3,0,0,3,3,3⟩,⟨2,2,0,0,3,3,2,3⟩,⟨3,0,0,2,2,3,2,3⟩] else []
    else
      if k < 63836 then
        if k = 63834 then [⟨3,0,0,2,3,1,3,3⟩,⟨3,0,1,0,3,3,2,3⟩] else []
      else
        if k = 63836 then [⟨3,0,0,3,1,2,3,3⟩] else []

def index1576Part82 (k : ℕ) : List Row :=
  if k < 64819 then
    if k < 63842 then
      if k < 63840 then
        if k = 63838 then [⟨2,2,0,2,0,3,3,3⟩] else []
      else
        if k = 63840 then [⟨3,0,1,2,0,3,3,3⟩] else []
    else
      if k < 64815 then
        if k = 63842 then [⟨3,0,2,0,1,3,3,3⟩,⟨3,1,0,0,3,2,3,3⟩] else []
      else
        if k = 64815 then [⟨0,0,3,3,2,3,3,1⟩] else []
  else
    if k < 64833 then
      if k < 64821 then
        if k = 64819 then [⟨0,0,3,3,3,2,2,2⟩] else []
      else
        if k = 64821 then [⟨0,2,0,3,3,3,3,1⟩] else []
    else
      if k < 64837 then
        if k = 64833 then [⟨0,1,3,3,0,3,3,2⟩] else []
      else
        if k = 64837 then [⟨0,3,0,2,3,2,3,2⟩] else []

def index1576Part83 (k : ℕ) : List Row :=
  if k < 64851 then
    if k < 64845 then
      if k < 64843 then
        if k = 64839 then [⟨0,1,3,3,2,0,3,3⟩,⟨0,2,3,0,2,3,3,2⟩,⟨0,3,0,2,3,3,1,3⟩,⟨0,3,0,3,1,3,3,2⟩] else []
      else
        if k = 64843 then [⟨0,2,2,2,3,0,3,3⟩,⟨0,2,2,3,0,3,2,3⟩,⟨0,2,3,0,3,2,2,3⟩,⟨0,3,0,3,2,2,2,3⟩,⟨2,0,0,3,3,2,3,2⟩] else []
    else
      if k < 64849 then
        if k = 64845 then [⟨1,0,3,2,3,0,3,3⟩,⟨1,0,3,3,0,3,2,3⟩,⟨2,0,0,3,3,3,1,3⟩] else []
      else
        if k = 64849 then [⟨0,2,3,2,0,2,3,3⟩,⟨0,3,2,0,2,3,2,3⟩,⟨2,0,2,0,3,3,3,2⟩] else []
  else
    if k < 64861 then
      if k < 64857 then
        if k = 64851 then [⟨0,3,1,3,0,2,3,3⟩,⟨0,3,2,0,3,1,3,3⟩] else []
      else
        if k = 64857 then [⟨1,3,0,0,3,3,2,3⟩] else []
    else
      if k < 64863 then
        if k = 64861 then [⟨2,0,3,0,2,2,3,3⟩] else []
      else
        if k = 64863 then [⟨1,3,0,2,0,3,3,3⟩,⟨2,0,3,1,0,3,3,3⟩,⟨3,0,0,1,3,3,2,3⟩] else []

def index1576Part84 (k : ℕ) : List Row :=
  if k < 65852 then
    if k < 64875 then
      if k < 64869 then
        if k = 64867 then [⟨2,2,0,0,3,2,3,3⟩,⟨3,0,0,2,2,2,3,3⟩] else []
      else
        if k = 64869 then [⟨3,0,1,0,3,2,3,3⟩] else []
    else
      if k < 65846 then
        if k = 64875 then [⟨3,1,0,0,2,3,3,3⟩] else []
      else
        if k = 65846 then [⟨0,0,3,2,3,3,3,1⟩] else []
  else
    if k < 65856 then
      if k < 65854 then
        if k = 65852 then [⟨0,0,3,3,2,3,2,2⟩] else []
      else
        if k = 65854 then [⟨0,0,3,3,3,1,3,2⟩] else []
    else
      if k < 65858 then
        if k = 65856 then [⟨0,0,3,3,3,2,1,3⟩] else []
      else
        if k = 65858 then [⟨0,2,0,3,3,3,2,2⟩] else []

def index1576Part85 (k : ℕ) : List Row :=
  if k < 65878 then
    if k < 65874 then
      if k < 65872 then
        if k = 65870 then [⟨0,1,3,2,3,0,3,3⟩,⟨0,1,3,3,0,3,2,3⟩,⟨0,3,0,2,2,3,3,2⟩] else []
      else
        if k = 65872 then [⟨0,2,1,3,3,0,3,3⟩,⟨0,3,1,0,3,3,3,2⟩] else []
    else
      if k < 65876 then
        if k = 65874 then [⟨0,3,0,2,3,2,2,3⟩,⟨1,0,2,3,3,0,3,3⟩] else []
      else
        if k = 65876 then [⟨0,2,3,0,2,3,2,3⟩,⟨0,3,0,3,1,3,2,3⟩,⟨2,0,0,3,2,3,3,2⟩] else []
  else
    if k < 65884 then
      if k < 65880 then
        if k = 65878 then [⟨0,2,2,3,0,2,3,3⟩,⟨0,2,3,0,3,1,3,3⟩,⟨0,3,0,3,2,1,3,3⟩] else []
      else
        if k = 65880 then [⟨1,0,3,3,0,2,3,3⟩,⟨2,0,0,3,3,2,2,3⟩] else []
    else
      if k < 65886 then
        if k = 65884 then [⟨0,3,2,0,2,2,3,3⟩] else []
      else
        if k = 65886 then [⟨0,3,2,1,0,3,3,3⟩,⟨2,0,2,0,3,3,2,3⟩] else []

def index1576Part86 (k : ℕ) : List Row :=
  if k < 65902 then
    if k < 65898 then
      if k < 65894 then
        if k = 65892 then [⟨1,3,0,0,3,2,3,3⟩,⟨2,0,2,2,0,3,3,3⟩] else []
      else
        if k = 65894 then [⟨2,0,3,0,1,3,3,3⟩,⟨2,1,0,3,0,3,3,3⟩] else []
    else
      if k < 65900 then
        if k = 65898 then [⟨3,0,0,1,3,2,3,3⟩] else []
      else
        if k = 65900 then [⟨2,2,0,0,2,3,3,3⟩,⟨3,0,0,2,1,3,3,3⟩] else []
  else
    if k < 66883 then
      if k < 66875 then
        if k = 65902 then [⟨3,0,1,0,2,3,3,3⟩] else []
      else
        if k = 66875 then [⟨0,0,2,3,3,3,3,1⟩] else []
    else
      if k < 66887 then
        if k = 66883 then [⟨0,0,3,2,3,3,2,2⟩] else []
      else
        if k = 66887 then [⟨0,0,3,3,2,2,3,2⟩] else []

def index1576Part87 (k : ℕ) : List Row :=
  if k < 66899 then
    if k < 66893 then
      if k < 66891 then
        if k = 66889 then [⟨0,0,3,3,2,3,1,3⟩] else []
      else
        if k = 66891 then [⟨0,0,3,3,3,1,2,3⟩] else []
    else
      if k < 66895 then
        if k = 66893 then [⟨0,2,0,3,3,2,3,2⟩] else []
      else
        if k = 66895 then [⟨0,2,0,3,3,3,1,3⟩] else []
  else
    if k < 66905 then
      if k < 66901 then
        if k = 66899 then [⟨0,1,2,3,3,0,3,3⟩,⟨0,2,2,0,3,3,3,2⟩] else []
      else
        if k = 66901 then [⟨0,3,0,1,3,3,3,2⟩,⟨1,0,3,0,3,3,3,2⟩] else []
    else
      if k < 66907 then
        if k = 66905 then [⟨0,1,3,3,0,2,3,3⟩] else []
      else
        if k = 66907 then [⟨0,3,0,2,2,3,2,3⟩,⟨2,0,0,2,3,3,3,2⟩] else []

def index1576Part88 (k : ℕ) : List Row :=
  if k < 66917 then
    if k < 66913 then
      if k < 66911 then
        if k = 66909 then [⟨0,3,0,2,3,1,3,3⟩,⟨0,3,1,0,3,3,2,3⟩] else []
      else
        if k = 66911 then [⟨0,2,3,0,2,2,3,3⟩,⟨0,3,0,3,1,2,3,3⟩] else []
    else
      if k < 66915 then
        if k = 66913 then [⟨0,2,3,1,0,3,3,3⟩,⟨2,0,0,3,2,3,2,3⟩] else []
      else
        if k = 66915 then [⟨0,3,1,2,0,3,3,3⟩,⟨2,0,0,3,3,1,3,3⟩] else []
  else
    if k < 66921 then
      if k < 66919 then
        if k = 66917 then [⟨0,3,2,0,1,3,3,3⟩] else []
      else
        if k = 66919 then [⟨1,2,0,3,0,3,3,3⟩] else []
    else
      if k < 66925 then
        if k = 66921 then [⟨2,0,1,3,0,3,3,3⟩,⟨2,0,2,0,3,2,3,3⟩] else []
      else
        if k = 66925 then [⟨1,3,0,0,2,3,3,3⟩] else []

def index1576Part89 (k : ℕ) : List Row :=
  if k < 67924 then
    if k < 67918 then
      if k < 67912 then
        if k = 66931 then [⟨3,0,0,1,2,3,3,3⟩] else []
      else
        if k = 67912 then [⟨0,0,2,3,3,3,2,2⟩] else []
    else
      if k < 67920 then
        if k = 67918 then [⟨0,0,3,2,3,2,3,2⟩] else []
      else
        if k = 67920 then [⟨0,0,3,2,3,3,1,3⟩,⟨0,0,3,3,1,3,3,2⟩] else []
  else
    if k < 67930 then
      if k < 67926 then
        if k = 67924 then [⟨0,0,3,3,2,2,2,3⟩] else []
      else
        if k = 67926 then [⟨0,1,3,0,3,3,3,2⟩,⟨0,2,0,3,2,3,3,2⟩] else []
    else
      if k < 67936 then
        if k = 67930 then [⟨0,2,0,3,3,2,2,3⟩] else []
      else
        if k = 67936 then [⟨0,2,2,0,3,3,2,3⟩] else []

def index1576Part90 (k : ℕ) : List Row :=
  if k < 67954 then
    if k < 67944 then
      if k < 67942 then
        if k = 67938 then [⟨0,3,0,1,3,3,2,3⟩,⟨1,0,3,0,3,3,2,3⟩] else []
      else
        if k = 67942 then [⟨0,2,2,2,0,3,3,3⟩,⟨0,3,0,2,2,2,3,3⟩] else []
    else
      if k < 67948 then
        if k = 67944 then [⟨0,2,3,0,1,3,3,3⟩,⟨0,3,1,0,3,2,3,3⟩,⟨1,0,3,2,0,3,3,3⟩,⟨2,0,0,2,3,3,2,3⟩] else []
      else
        if k = 67948 then [⟨2,0,0,3,2,2,3,3⟩] else []
  else
    if k < 68949 then
      if k < 68947 then
        if k = 67954 then [⟨2,0,2,0,2,3,3,3⟩] else []
      else
        if k = 68947 then [⟨0,0,2,3,3,2,3,2⟩] else []
    else
      if k < 68951 then
        if k = 68949 then [⟨0,0,2,3,3,3,1,3⟩] else []
      else
        if k = 68951 then [⟨0,0,3,2,2,3,3,2⟩] else []

def index1576Part91 (k : ℕ) : List Row :=
  if k < 68965 then
    if k < 68959 then
      if k < 68957 then
        if k = 68955 then [⟨0,0,3,2,3,2,2,3⟩] else []
      else
        if k = 68957 then [⟨0,0,3,3,1,3,2,3⟩,⟨0,2,0,2,3,3,3,2⟩] else []
    else
      if k < 68963 then
        if k = 68959 then [⟨0,0,3,3,2,1,3,3⟩] else []
      else
        if k = 68963 then [⟨0,1,3,0,3,3,2,3⟩,⟨0,2,0,3,2,3,2,3⟩] else []
  else
    if k < 68971 then
      if k < 68969 then
        if k = 68965 then [⟨0,2,0,3,3,1,3,3⟩] else []
      else
        if k = 68969 then [⟨0,1,3,2,0,3,3,3⟩] else []
    else
      if k < 68973 then
        if k = 68971 then [⟨0,2,1,3,0,3,3,3⟩,⟨0,2,2,0,3,2,3,3⟩] else []
      else
        if k = 68973 then [⟨0,3,0,1,3,2,3,3⟩,⟨1,0,2,3,0,3,3,3⟩,⟨1,0,3,0,3,2,3,3⟩] else []

def index1576Part92 (k : ℕ) : List Row :=
  if k < 68987 then
    if k < 68979 then
      if k < 68977 then
        if k = 68975 then [⟨0,3,0,2,1,3,3,3⟩] else []
      else
        if k = 68977 then [⟨0,3,1,0,2,3,3,3⟩] else []
    else
      if k < 68981 then
        if k = 68979 then [⟨2,0,0,2,3,2,3,3⟩] else []
      else
        if k = 68981 then [⟨2,0,0,3,1,3,3,3⟩] else []
  else
    if k < 69982 then
      if k < 69980 then
        if k = 68987 then [⟨2,1,0,0,3,3,3,3⟩] else []
      else
        if k = 69980 then [⟨0,0,2,3,2,3,3,2⟩] else []
    else
      if k < 69984 then
        if k = 69982 then [⟨0,0,3,1,3,3,3,2⟩] else []
      else
        if k = 69984 then [⟨0,0,2,3,3,2,2,3⟩] else []

def index1576Part93 (k : ℕ) : List Row :=
  if k < 69998 then
    if k < 69992 then
      if k < 69990 then
        if k = 69988 then [⟨0,0,3,2,2,3,2,3⟩,⟨1,0,0,3,3,3,3,2⟩] else []
      else
        if k = 69990 then [⟨0,0,3,2,3,1,3,3⟩] else []
    else
      if k < 69994 then
        if k = 69992 then [⟨0,0,3,3,1,2,3,3⟩] else []
      else
        if k = 69994 then [⟨0,2,0,2,3,3,2,3⟩] else []
  else
    if k < 70006 then
      if k < 70004 then
        if k = 69998 then [⟨0,1,2,3,0,3,3,3⟩,⟨0,1,3,0,3,2,3,3⟩,⟨0,2,0,3,2,2,3,3⟩] else []
      else
        if k = 70004 then [⟨0,2,2,0,2,3,3,3⟩] else []
    else
      if k < 70012 then
        if k = 70006 then [⟨0,3,0,1,2,3,3,3⟩,⟨1,0,3,0,2,3,3,3⟩] else []
      else
        if k = 70012 then [⟨1,2,0,0,3,3,3,3⟩,⟨2,0,0,2,2,3,3,3⟩] else []

def index1576Part94 (k : ℕ) : List Row :=
  if k < 71019 then
    if k < 71013 then
      if k < 71011 then
        if k = 70014 then [⟨2,0,1,0,3,3,3,3⟩] else []
      else
        if k = 71011 then [⟨0,0,2,2,3,3,3,2⟩] else []
    else
      if k < 71017 then
        if k = 71013 then [⟨0,1,0,3,3,3,3,2⟩] else []
      else
        if k = 71017 then [⟨0,0,2,3,2,3,2,3⟩] else []
  else
    if k < 71025 then
      if k < 71023 then
        if k = 71019 then [⟨0,0,2,3,3,1,3,3⟩,⟨0,0,3,1,3,3,2,3⟩] else []
      else
        if k = 71023 then [⟨0,0,3,2,2,2,3,3⟩] else []
    else
      if k < 71029 then
        if k = 71025 then [⟨1,0,0,3,3,3,2,3⟩] else []
      else
        if k = 71029 then [⟨0,2,0,2,3,2,3,3⟩] else []

def index1576Part95 (k : ℕ) : List Row :=
  if k < 72050 then
    if k < 72040 then
      if k < 71043 then
        if k = 71031 then [⟨0,1,3,0,2,3,3,3⟩,⟨0,2,0,3,1,3,3,3⟩] else []
      else
        if k = 71043 then [⟨2,0,0,1,3,3,3,3⟩] else []
    else
      if k < 72048 then
        if k = 72040 then [⟨0,0,1,3,3,3,3,2⟩] else []
      else
        if k = 72048 then [⟨0,0,2,2,3,3,2,3⟩] else []
  else
    if k < 72054 then
      if k < 72052 then
        if k = 72050 then [⟨0,1,0,3,3,3,2,3⟩] else []
      else
        if k = 72052 then [⟨0,0,2,3,2,2,3,3⟩] else []
    else
      if k < 72056 then
        if k = 72054 then [⟨0,0,3,1,3,2,3,3⟩] else []
      else
        if k = 72056 then [⟨0,0,3,2,1,3,3,3⟩] else []

def index1576Part96 (k : ℕ) : List Row :=
  if k < 73077 then
    if k < 72064 then
      if k < 72062 then
        if k = 72060 then [⟨1,0,0,3,3,2,3,3⟩] else []
      else
        if k = 72062 then [⟨0,2,0,2,2,3,3,3⟩] else []
    else
      if k < 72066 then
        if k = 72064 then [⟨0,2,1,0,3,3,3,3⟩] else []
      else
        if k = 72066 then [⟨1,0,2,0,3,3,3,3⟩] else []
  else
    if k < 73085 then
      if k < 73083 then
        if k = 73077 then [⟨0,0,1,3,3,3,2,3⟩] else []
      else
        if k = 73083 then [⟨0,0,2,2,3,2,3,3⟩] else []
    else
      if k < 73087 then
        if k = 73085 then [⟨0,0,2,3,1,3,3,3⟩,⟨0,1,0,3,3,2,3,3⟩] else []
      else
        if k = 73087 then [⟨0,0,3,1,2,3,3,3⟩] else []

def index1576Part97 (k : ℕ) : List Row :=
  if k < 74118 then
    if k < 74112 then
      if k < 73093 then
        if k = 73091 then [⟨0,1,2,0,3,3,3,3⟩] else []
      else
        if k = 73093 then [⟨0,2,0,1,3,3,3,3⟩,⟨1,0,0,3,2,3,3,3⟩] else []
    else
      if k < 74116 then
        if k = 74112 then [⟨0,0,1,3,3,2,3,3⟩] else []
      else
        if k = 74116 then [⟨0,0,2,2,2,3,3,3⟩] else []
  else
    if k < 75145 then
      if k < 74124 then
        if k = 74118 then [⟨0,1,0,3,2,3,3,3⟩] else []
      else
        if k = 74124 then [⟨1,0,0,2,3,3,3,3⟩] else []
    else
      if k < 75147 then
        if k = 75145 then [⟨0,0,1,3,2,3,3,3⟩] else []
      else
        if k = 75147 then [⟨0,0,2,1,3,3,3,3⟩] else []

def index1576Part98 (k : ℕ) : List Row :=
  if k < 76176 then
    if k = 75149 then [⟨0,1,0,2,3,3,3,3⟩] else []
  else
    if k = 76176 then [⟨0,0,1,2,3,3,3,3⟩] else []

def index1576 (k : ℕ) : List Row :=
  if k < 53542 then
    if k < 47280 then
      if k < 42143 then
        if k < 39056 then
          if k < 36988 then
            if k < 34930 then
              index1576Part0 k
            else
              if k < 35965 then
                index1576Part1 k
              else
                index1576Part2 k
          else
            if k < 37020 then
              index1576Part3 k
            else
              if k < 38037 then
                index1576Part4 k
              else
                index1576Part5 k
        else
          if k < 40117 then
            if k < 39076 then
              index1576Part6 k
            else
              if k < 40087 then
                index1576Part7 k
              else
                index1576Part8 k
          else
            if k < 41124 then
              index1576Part9 k
            else
              if k < 41142 then
                index1576Part10 k
              else
                index1576Part11 k
      else
        if k < 44247 then
          if k < 43200 then
            if k < 42171 then
              index1576Part12 k
            else
              if k < 43168 then
                index1576Part13 k
              else
                index1576Part14 k
          else
            if k < 44195 then
              index1576Part15 k
            else
              if k < 44227 then
                index1576Part16 k
              else
                index1576Part17 k
        else
          if k < 45276 then
            if k < 45244 then
              index1576Part18 k
            else
              if k < 45260 then
                index1576Part19 k
              else
                index1576Part20 k
          else
            if k < 46275 then
              index1576Part21 k
            else
              if k < 46299 then
                index1576Part22 k
              else
                index1576Part23 k
    else
      if k < 50429 then
        if k < 48369 then
          if k < 47350 then
            if k < 47314 then
              index1576Part24 k
            else
              if k < 47330 then
                index1576Part25 k
              else
                index1576Part26 k
          else
            if k < 48335 then
              index1576Part27 k
            else
              if k < 48353 then
                index1576Part28 k
              else
                index1576Part29 k
        else
          if k < 49408 then
            if k < 49344 then
              index1576Part30 k
            else
              if k < 49380 then
                index1576Part31 k
              else
                index1576Part32 k
          else
            if k < 50389 then
              index1576Part33 k
            else
              if k < 50411 then
                index1576Part34 k
              else
                index1576Part35 k
      else
        if k < 52447 then
          if k < 51436 then
            if k < 50445 then
              index1576Part36 k
            else
              if k < 51418 then
                index1576Part37 k
              else
                index1576Part38 k
          else
            if k < 51454 then
              index1576Part39 k
            else
              if k < 51474 then
                index1576Part40 k
              else
                index1576Part41 k
        else
          if k < 53470 then
            if k < 52471 then
              index1576Part42 k
            else
              if k < 52495 then
                index1576Part43 k
              else
                index1576Part44 k
          else
            if k < 53510 then
              if k < 53490 then
                index1576Part45 k
              else
                index1576Part46 k
            else
              if k < 53526 then
                index1576Part47 k
              else
                index1576Part48 k
  else
    if k < 60755 then
      if k < 57590 then
        if k < 55566 then
          if k < 54553 then
            if k < 54515 then
              index1576Part49 k
            else
              if k < 54535 then
                index1576Part50 k
              else
                index1576Part51 k
          else
            if k < 54569 then
              index1576Part52 k
            else
              if k < 55542 then
                index1576Part53 k
              else
                index1576Part54 k
        else
          if k < 56581 then
            if k < 55590 then
              index1576Part55 k
            else
              if k < 56565 then
                index1576Part56 k
              else
                index1576Part57 k
          else
            if k < 56601 then
              index1576Part58 k
            else
              if k < 56619 then
                index1576Part59 k
              else
                index1576Part60 k
      else
        if k < 58687 then
          if k < 57650 then
            if k < 57616 then
              index1576Part61 k
            else
              if k < 57632 then
                index1576Part62 k
              else
                index1576Part63 k
          else
            if k < 58623 then
              index1576Part64 k
            else
              if k < 58659 then
                index1576Part65 k
              else
                index1576Part66 k
        else
          if k < 59712 then
            if k < 59678 then
              index1576Part67 k
            else
              if k < 59696 then
                index1576Part68 k
              else
                index1576Part69 k
          else
            if k < 60719 then
              if k < 60701 then
                index1576Part70 k
              else
                index1576Part71 k
            else
              if k < 60735 then
                index1576Part72 k
              else
                index1576Part73 k
    else
      if k < 65892 then
        if k < 63794 then
          if k < 62771 then
            if k < 61752 then
              index1576Part74 k
            else
              if k < 61776 then
                index1576Part75 k
              else
                index1576Part76 k
          else
            if k < 62787 then
              index1576Part77 k
            else
              if k < 62803 then
                index1576Part78 k
              else
                index1576Part79 k
        else
          if k < 64839 then
            if k < 63820 then
              index1576Part80 k
            else
              if k < 63838 then
                index1576Part81 k
              else
                index1576Part82 k
          else
            if k < 64867 then
              index1576Part83 k
            else
              if k < 65870 then
                index1576Part84 k
              else
                index1576Part85 k
      else
        if k < 68975 then
          if k < 66931 then
            if k < 66889 then
              index1576Part86 k
            else
              if k < 66909 then
                index1576Part87 k
              else
                index1576Part88 k
          else
            if k < 67938 then
              index1576Part89 k
            else
              if k < 68955 then
                index1576Part90 k
              else
                index1576Part91 k
        else
          if k < 71031 then
            if k < 69988 then
              index1576Part92 k
            else
              if k < 70014 then
                index1576Part93 k
              else
                index1576Part94 k
          else
            if k < 73091 then
              if k < 72060 then
                index1576Part95 k
              else
                index1576Part96 k
            else
              if k < 75149 then
                index1576Part97 k
              else
                index1576Part98 k

private theorem coverage :
    (rowList 15 7 6 0).all (fun r => (index1576 (200000 * weight 15 r + (1024*r.first+r.second))).contains r) = true := by
  decide +kernel

theorem mem_index1576 {r : Row} (h : OnRow 15 7 6 0 r) :
    r ∈ index1576 (200000 * weight 15 r + (1024*r.first+r.second)) :=
  List.contains_iff_mem.mp (List.all_eq_true.mp coverage _ (mem_row (by decide) h))

end Erdos699.Peaks.Eight.Quint.Geo.High
