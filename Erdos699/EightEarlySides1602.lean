module

public import Erdos699.EightFirst
public import Erdos699.EightEarlyInterleave
public import Erdos699.EightEarlySides1602UpperPairs
public import Erdos699.EightEarlySides1602Rows
public import Erdos699.EightEarlySides1602Pairs
public import Erdos699.EightEarlySides1602Poly136

/-!
# Exclusions from estimates for distinct positions
-/

@[expose] public section
namespace Erdos699.Peaks.Eight.Sides1602
open Slots Nine Fourteen Grid
open LastFive (Branch)
open Interleave (test test_le inspect sound)

set_option exponentiation.threshold 1000000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 95000000

def excluded : List Quad := [⟨1,6,0,2⟩]

private def accept (U : Quad) (o : Interleave.Order) (r : Cut) : Bool :=
  excluded.all fun v => test (v.map P136.m) U o r 324999000

private def base := Grid.edges ++ pairs

private theorem base_hold {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n base :=
  holds_append (Grid.edges_hold hn hn14) (pairs_verified hn hn14)

private def extra := base ++ TailPairs.edges ++ FinalPairs.edges ++ Sides1602Upper.pairs

private theorem lower_height {h H n : ℕ} (hH : h ≤ H) (hn : 2^H ≤ n) : 2^h ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans hn

private theorem extra_holds {n : ℕ} (hn : 2^475000000 ≤ n) (hn14 : 14 ≤ n) :
    Fourteen.Holds n extra :=
  holds_append (holds_append (holds_append (base_hold
    (lower_height (by decide : 100000000 ≤ 475000000) hn)
    hn14) (TailPairs.verified hn hn14)) (FinalPairs.verified hn hn14)) (Sides1602Upper.pairs_verified hn hn14)

private def left : Branch :=
  (.pair 40 (.pair 68 (.tip 2) (.tip 45)) (.pair 61 (.pair 81 (.tip 0) (.pair
  4 (.pair 183 (.tip 0) (.pair 82 (.pair 8 (.tip 0) (.tip 0)) (.tip 0)))
  (.pair 8 (.pair 164 (.pair 184 (.tip 0) (.pair 174 (.tip 0) (.tip 0))) (.pair
  184 (.tip 0) (.tip 0))) (.tip 0)))) (.pair 12 (.tip 0) (.tip 18))))

private def right : Branch :=
  (.pair 40 (.pair 21 (.pair 68 (.tip 29) (.tip 29)) (.pair 103 (.tip 29) (.pair
  30 (.tip 0) (.pair 97 (.tip 0) (.tip 47))))) (.pair 80 (.pair 35 (.pair 182
  (.pair 21 (.tip 29) (.tip 29)) (.pair 169 (.pair 197 (.tip 29) (.pair 191 (.tip
  0) (.tip 0))) (.tip 29))) (.pair 91 (.pair 4 (.pair 183 (.tip 0) (.pair 165
  (.pair 174 (.tip 0) (.tip 0)) (.pair 174 (.tip 0) (.tip 0)))) (.pair 164 (.pair
  184 (.tip 0) (.pair 174 (.tip 0) (.tip 0))) (.pair 165 (.pair 174 (.pair 184
  (.tip 0) (.tip 0)) (.tip 0)) (.tip 0)))) (.pair 83 (.pair 183 (.pair 163 (.pair
  189 (.tip 0) (.pair 188 (.pair 196 (.tip 0) (.pair 190 (.tip 0) (.tip 0)))
  (.tip 0))) (.pair 190 (.pair 198 (.pair 199 (.tip 0) (.tip 0)) (.tip 0)) (.tip
  0))) (.pair 114 (.pair 167 (.pair 166 (.tip 0) (.tip 0)) (.pair 168 (.tip 0)
  (.tip 0))) (.pair 190 (.pair 198 (.tip 0) (.tip 0)) (.tip 0)))) (.pair 169 (.pair
  191 (.pair 192 (.tip 0) (.tip 0)) (.tip 0)) (.tip 29))))) (.pair 34 (.pair 21
  (.pair 3 (.tip 29) (.tip 29)) (.pair 58 (.pair 50 (.pair 170 (.tip 29) (.tip
  29)) (.tip 29)) (.pair 54 (.pair 52 (.tip 29) (.tip 29)) (.pair 172 (.pair 158
  (.tip 29) (.pair 185 (.tip 0) (.tip 0))) (.pair 158 (.tip 29) (.tip 0)))))) (.pair
  21 (.tip 29) (.pair 30 (.pair 101 (.tip 29) (.pair 100 (.tip 0) (.tip 24)))
  (.pair 103 (.tip 29) (.pair 97 (.tip 0) (.tip 47))))))))

private def upperTree : Branch :=
  (.pair 40 (.pair 21 (.pair 68 (.tip 2) (.pair 12 (.pair 93 (.tip 38) (.pair
  99 (.tip 0) (.tip 1))) (.tip 45))) (.pair 229 (.tip 1) (.pair 211 (.tip 29)
  (.pair 97 (.pair 218 (.tip 15) (.tip 15)) (.pair 30 (.tip 0) (.tip 47)))))) (.pair
  80 (.pair 43 (.pair 35 (.pair 61 (.pair 254 (.tip 29) (.pair 182 (.pair 21
  (.pair 180 (.tip 29) (.pair 269 (.pair 304 (.pair 181 (.tip 29) (.tip 29)) (.tip
  0)) (.tip 0))) (.tip 29)) (.pair 169 (.pair 79 (.pair 288 (.pair 278 (.tip 29)
  (.pair 177 (.pair 162 (.pair 304 (.pair 161 (.tip 0) (.tip 0)) (.pair 269 (.pair
  161 (.tip 0) (.tip 0)) (.tip 0))) (.pair 275 (.pair 276 (.pair 262 (.tip 0)
  (.tip 0)) (.tip 0)) (.pair 195 (.tip 0) (.tip 0)))) (.tip 0))) (.pair 276 (.pair
  268 (.pair 273 (.pair 281 (.tip 0) (.pair 191 (.pair 192 (.tip 0) (.tip 0))
  (.pair 266 (.tip 0) (.tip 0)))) (.pair 282 (.pair 197 (.tip 0) (.pair 274 (.tip
  0) (.tip 0))) (.pair 270 (.pair 176 (.pair 267 (.pair 281 (.tip 0) (.tip 0))
  (.tip 0)) (.pair 267 (.tip 0) (.tip 0))) (.tip 0)))) (.pair 194 (.pair 197 (.pair
  274 (.pair 193 (.tip 0) (.tip 0)) (.tip 0)) (.pair 274 (.tip 0) (.tip 0)))
  (.pair 262 (.tip 0) (.tip 0)))) (.pair 177 (.tip 0) (.tip 0)))) (.pair 41 (.pair
  178 (.pair 278 (.tip 29) (.pair 177 (.pair 304 (.pair 161 (.tip 0) (.tip 0))
  (.pair 269 (.pair 161 (.tip 0) (.tip 0)) (.tip 0))) (.tip 0))) (.pair 272 (.pair
  304 (.pair 278 (.tip 29) (.tip 0)) (.tip 0)) (.tip 29))) (.tip 29))) (.pair 269
  (.pair 41 (.pair 272 (.pair 278 (.pair 304 (.tip 29) (.tip 0)) (.pair 178 (.tip
  0) (.tip 0))) (.tip 29)) (.tip 29)) (.pair 41 (.pair 272 (.pair 178 (.pair 157
  (.tip 29) (.tip 29)) (.pair 157 (.tip 29) (.tip 29))) (.tip 29)) (.tip 29)))))) (.pair
  229 (.pair 254 (.tip 1) (.tip 1)) (.pair 254 (.tip 29) (.pair 21 (.pair 304
  (.tip 29) (.tip 0)) (.tip 29))))) (.pair 91 (.pair 88 (.pair 4 (.pair 183 (.pair
  163 (.tip 0) (.tip 0)) (.pair 8 (.pair 165 (.pair 184 (.tip 0) (.tip 0))
  (.tip 0)) (.pair 271 (.tip 0) (.tip 0)))) (.pair 8 (.pair 164 (.pair 184 (.tip
  0) (.pair 174 (.tip 0) (.tip 0))) (.pair 165 (.pair 184 (.tip 0) (.pair 174
  (.tip 0) (.tip 0))) (.tip 0))) (.tip 0))) (.tip 0)) (.pair 41 (.pair 83 (.pair
  38 (.pair 183 (.pair 273 (.pair 163 (.pair 189 (.pair 192 (.tip 0) (.pair 244
  (.pair 286 (.tip 0) (.pair 243 (.pair 277 (.tip 0) (.tip 0)) (.tip 0))) (.pair
  287 (.tip 0) (.pair 286 (.tip 0) (.pair 277 (.tip 0) (.tip 0)))))) (.pair 295
  (.pair 271 (.pair 280 (.pair 259 (.tip 0) (.pair 294 (.pair 306 (.tip 0) (.tip
  0)) (.tip 0))) (.pair 301 (.pair 289 (.pair 285 (.pair 196 (.pair 284 (.tip 0)
  (.tip 0)) (.pair 242 (.pair 283 (.tip 0) (.tip 0)) (.tip 0))) (.pair 261 (.tip
  0) (.tip 0))) (.pair 261 (.tip 0) (.tip 0))) (.pair 294 (.pair 300 (.tip 0)
  (.pair 260 (.pair 284 (.tip 0) (.pair 299 (.tip 0) (.tip 0))) (.pair 279 (.tip
  0) (.tip 0)))) (.tip 0)))) (.tip 0)) (.pair 243 (.pair 271 (.tip 0) (.tip 0))
  (.tip 0)))) (.pair 261 (.pair 271 (.pair 240 (.pair 199 (.tip 0) (.pair 175 (.tip
  0) (.tip 0))) (.pair 241 (.tip 0) (.tip 0))) (.tip 0)) (.pair 295 (.tip 0)
  (.tip 0)))) (.pair 276 (.tip 0) (.tip 0))) (.pair 114 (.pair 89 (.pair 239 (.pair
  175 (.pair 166 (.tip 0) (.tip 0)) (.tip 0)) (.pair 175 (.pair 168 (.pair 167
  (.tip 0) (.tip 0)) (.tip 0)) (.tip 0))) (.tip 0)) (.pair 271 (.pair 240 (.tip
  0) (.tip 0)) (.tip 0)))) (.pair 79 (.pair 276 (.tip 0) (.tip 0)) (.tip 0)))
  (.pair 169 (.pair 79 (.pair 276 (.pair 191 (.pair 273 (.pair 192 (.tip 0) (.pair
  243 (.pair 286 (.tip 0) (.pair 189 (.pair 277 (.tip 0) (.tip 0)) (.pair 271
  (.tip 0) (.tip 0)))) (.pair 287 (.tip 0) (.pair 244 (.tip 0) (.pair 286 (.tip
  0) (.pair 277 (.tip 0) (.tip 0))))))) (.tip 0)) (.pair 268 (.pair 176 (.pair 266
  (.pair 273 (.tip 0) (.tip 0)) (.pair 267 (.tip 0) (.tip 0))) (.pair 270 (.tip
  0) (.tip 0))) (.pair 194 (.tip 0) (.tip 0)))) (.tip 0)) (.pair 178 (.tip 0)
  (.tip 0))) (.pair 272 (.pair 178 (.pair 157 (.tip 29) (.tip 29)) (.pair 157 (.tip
  29) (.tip 29))) (.tip 29)))) (.tip 1)))) (.tip 1)) (.pair 229 (.pair 37 (.pair 111
  (.pair 254 (.tip 1) (.pair 60 (.pair 181 (.tip 0) (.tip 0)) (.tip 1))) (.tip
  1)) (.tip 1)) (.pair 217 (.pair 254 (.tip 29) (.pair 21 (.pair 181 (.pair 180
  (.tip 29) (.pair 269 (.pair 179 (.tip 29) (.tip 29)) (.tip 0))) (.tip 29)) (.pair
  269 (.tip 0) (.tip 29)))) (.pair 34 (.pair 208 (.pair 222 (.pair 170 (.pair 41
  (.pair 87 (.tip 0) (.tip 0)) (.tip 0)) (.pair 186 (.pair 171 (.pair 179 (.pair
  303 (.tip 0) (.tip 0)) (.tip 0)) (.pair 303 (.tip 0) (.pair 187 (.pair 179
  (.tip 0) (.tip 0)) (.tip 0)))) (.pair 303 (.tip 0) (.pair 265 (.pair 187 (.tip
  0) (.tip 0)) (.pair 219 (.tip 0) (.tip 0)))))) (.pair 227 (.pair 219 (.tip 0)
  (.pair 303 (.tip 0) (.pair 263 (.pair 202 (.tip 0) (.pair 264 (.pair 245 (.tip
  0) (.tip 0)) (.tip 0))) (.pair 202 (.tip 0) (.pair 246 (.tip 0) (.tip 0))))))
  (.pair 202 (.tip 0) (.pair 303 (.tip 0) (.pair 305 (.pair 247 (.tip 0) (.pair
  235 (.tip 0) (.pair 302 (.pair 236 (.tip 0) (.tip 0)) (.pair 236 (.tip 0)
  (.tip 0))))) (.pair 236 (.tip 0) (.tip 0))))))) (.pair 230 (.pair 220 (.pair 202 (.tip
  0) (.pair 226 (.pair 303 (.tip 0) (.pair 291 (.pair 236 (.tip 0) (.tip 0))
  (.pair 236 (.tip 0) (.pair 293 (.tip 0) (.pair 231 (.pair 292 (.tip 0) (.tip
  0)) (.pair 292 (.tip 0) (.tip 0))))))) (.pair 303 (.tip 0) (.pair 204 (.pair 221
  (.pair 236 (.tip 0) (.pair 231 (.tip 0) (.tip 0))) (.pair 297 (.pair 290 (.tip
  0) (.pair 298 (.tip 0) (.tip 0))) (.pair 290 (.tip 0) (.pair 296 (.tip 0)
  (.tip 0))))) (.pair 258 (.pair 297 (.tip 0) (.tip 0)) (.pair 248 (.pair 255 (.tip
  0) (.tip 0)) (.pair 249 (.tip 0) (.tip 0)))))))) (.pair 228 (.pair 204 (.tip 0)
  (.pair 303 (.tip 0) (.pair 156 (.pair 237 (.tip 0) (.pair 238 (.tip 0) (.tip
  15))) (.tip 15)))) (.pair 303 (.tip 0) (.pair 256 (.pair 257 (.tip 0) (.tip 0))
  (.pair 210 (.pair 201 (.tip 15) (.pair 158 (.tip 0) (.tip 15))) (.pair 250 (.pair
  185 (.pair 158 (.tip 0) (.tip 15)) (.pair 159 (.pair 158 (.tip 0) (.tip 15))
  (.tip 15))) (.pair 224 (.pair 160 (.tip 15) (.pair 251 (.tip 15) (.tip 15))) (.pair
  252 (.pair 251 (.tip 15) (.tip 15)) (.tip 15))))))))) (.pair 228 (.tip 15) (.pair 232
  (.pair 224 (.tip 15) (.pair 210 (.tip 15) (.pair 172 (.pair 253 (.pair 207 (.tip
  15) (.tip 15)) (.pair 206 (.tip 15) (.tip 15))) (.tip 15)))) (.pair 224 (.tip 15)
  (.pair 173 (.tip 15) (.pair 211 (.tip 15) (.tip 15)))))))) (.pair 97 (.pair 33 (.pair
  228 (.tip 15) (.tip 15)) (.pair 211 (.tip 0) (.tip 0))) (.pair 30 (.tip 24)
  (.pair 211 (.tip 0) (.tip 47)))))))))

private theorem left_ok : inspect rows base accept (tighten (fun _ => 1000000) 2 610000) left = true :=
  by decide +kernel

private theorem right_ok : inspect rows base accept (tighten (fun _ => 1000000) 3 610000) right = true :=
  by decide +kernel

private theorem upper_ok : inspect rows extra accept (fun _ => 1000000) upperTree = true :=
  by decide +kernel

private theorem cap {n : ℕ} (hn14 : 14 ≤ n) (p : ℕ) (_ : 0 < p) :
    low 9 1000000 n p ≤ 1000000 :=
  (Nat.sub_le _ _).trans (Nine.level_max ((show 9 ≤ 14 by decide).trans hn14) 1000000 p)

private theorem cap_one {n p : ℕ} (hn14 : 14 ≤ n) (hp : low 9 1000000 n p ≤ 610000)
    (q : ℕ) (hq : 0 < q) :
    low 9 1000000 n q ≤ tighten (fun _ => 1000000) p 610000 q := by
  unfold tighten
  split
  · rename_i heq
    subst q
    exact le_min (cap hn14 p hq) hp
  · exact cap hn14 q hq

private theorem info : ∀ v ∈ excluded,
    (v.map P136.m).sum ≤ 783 := by decide +kernel

private theorem upper {n : ℕ} (hn : 2^100000000 ≤ n) (hn14 : 14 ≤ n) {v : Quad}
    (hv : v ∈ excluded)
    (hr : ∀ i, Interleave.Condition (rows i).1 (rows i).2 (levels n)) :
    (v.map P136.m).dot (levels n) ≤ 324999000 := by
  have finish : ∀ {A o r}, (levels n).LE A →
      Interleave.Condition o r (levels n) → accept A o r = true →
      (v.map P136.m).dot (levels n) ≤ 324999000 := by
    intro A o r hx ht h
    unfold accept at h
    exact test_le hx ht (List.all_eq_true.mp h v hv)
  have he := base_hold hn hn14
  by_cases h2 : (levels n).a ≤ 610000
  · exact sound hr he finish (cap_one (p:=2) hn14 h2) left_ok
  by_cases h3 : (levels n).b ≤ 610000
  · exact sound hr he finish (cap_one (p:=3) hn14 h3) right_ok
  have hh := SumSharp.height_of_two_three hn hn14 (lt_of_not_ge h2) (lt_of_not_ge h3)
  exact sound hr (extra_holds hh hn14) finish (cap hn14) upper_ok

theorem impossible {n j : ℕ} (hij : 8 < j) (hj : j ≤ n/2)
    (hbad : ¬∃ p : ℕ, p.Prime ∧ 8 ≤ p ∧ p ∣ Nat.gcd (n.choose 8) (n.choose j))
    {pos : ℕ → ℕ} (ht : ∀ p, pos p < 8) (hd : ∀ p, top n 8 p ∣ n-pos p)
    (h : Quad.pack pos ∈ excluded) : False := by
  have hsmall := info _ h
  have hr := rows_hold (large hij hj hbad) (by omega)
  have hu := upper (large hij hj hbad) (by omega) h hr
  obtain ⟨F,hF,hb,hv⟩ := P136.witness hij hj (large hij hj hbad)
  have hl := numerical (M:=783) (E:=325) (C:=13484) hij hj hbad ht hd hF hb hv
    (by decide +kernel) (by decide) (by decide +kernel)
  omega

end Erdos699.Peaks.Eight.Sides1602
