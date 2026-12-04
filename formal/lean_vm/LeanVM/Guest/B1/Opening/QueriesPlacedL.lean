/-
  LeanVM.Guest.B1.Opening.QueriesPlacedL

  `opening_queries`' own words as layouts: its chain buffer; an honest query from the memory
  holding its windows, challenges, final coefficients, cap leaf and flag.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPlaced5
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Facts.MerkleLeaf

/-!
## The honest valuation of `opening_queries`' own body, its chain buffer given.
-/

/-!
## What an iteration of `opening_queries`' loop needs.
-/

/-!
# An iteration's data

`OqIt1Ok`, `OqIt0Ok`: what iteration `j` of the loop needs: its queries' `QD.Ok` (their windows,
cap leaves and flags), their points and window pointers, the chain's words, the region it reads.
`gen_pow_guard`: the loop's guard `g^(j+1) + g^N` is in `K`, nonzero exactly before the last
iteration.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **What a level-0 iteration at `g^j` needs**: its two queries honest with their windows, their
points and window pointers, the chain's step (non-final levels), and where it reads the caller's
words. -/
structure OqIt1Ok (rd : Reader) (R : ℕ → Prop) (s : Oq) (cd j : ℕ)
    (positions qptrs cap flags coefs hsp ch mu : E) (rounds : List FoldRound) (hsv : List E)
    (w1 w2 : QW) (bp1 bp2 v : E) : Prop where
  ok1 : (oqQD s cd 15 true 0 bp1 cap flags rounds hsv w1).Ok rd coefs hsp
  ok2 : (oqQD s cd (oqE1 s + 2) false (oqK1 s 15) bp2 cap flags rounds hsv w2).Ok rd coefs hsp
  x1 : LoadHolds rd positions (2 * j) (eOfNat w1.1)
  x2 : LoadHolds rd positions (2 * j + 1) (eOfNat w2.1)
  b1 : LoadHolds rd qptrs (2 * j) bp1
  b2 : LoadHolds rd qptrs (2 * j + 1) bp2
  chv : s.final ≠ 1 → LoadHolds rd ch j v ∧
    LoadHolds rd ch (j + 1) (((v + oqResV s rounds w1) * mu + oqResV s rounds w2) * mu)
  rp : ∀ e < 2, OqIn R ((positions * gen ^ (2 * j)).limb 0 * Parameters.addressOfIndex e)
  rq : ∀ e < 2, OqIn R ((qptrs * gen ^ (2 * j)).limb 0 * Parameters.addressOfIndex e)
  reg1 : OqQReg R s cap flags coefs hsp bp1 w1.1
  reg2 : OqQReg R s cap flags coefs hsp bp2 w2.1
  rc : s.final ≠ 1 → ∀ e < 2, OqIn R ((ch * gen ^ j).limb 0 * Parameters.addressOfIndex e)

/-- **What a deeper iteration at `g^j` needs.** -/
structure OqIt0Ok (rd : Reader) (R : ℕ → Prop) (s : Oq) (cd j : ℕ)
    (positions qptrs cap flags coefs hsp ch mu : E) (rounds : List FoldRound) (hsv : List E)
    (w : QW) (bp v : E) : Prop where
  ok : (oqQD s cd 14 true 0 bp cap flags rounds hsv w).Ok rd coefs hsp
  x : LoadHolds rd positions j (eOfNat w.1)
  b : LoadHolds rd qptrs j bp
  chv : s.final ≠ 1 → LoadHolds rd ch j v ∧ LoadHolds rd ch (j + 1) ((v + oqResV s rounds w) * mu)
  rp : OqIn R ((positions * gen ^ j).limb 0 * Parameters.addressOfIndex 0)
  rq : OqIn R ((qptrs * gen ^ j).limb 0 * Parameters.addressOfIndex 0)
  reg : OqQReg R s cap flags coefs hsp bp w.1
  rc : s.final ≠ 1 → ∀ e < 2, OqIn R ((ch * gen ^ j).limb 0 * Parameters.addressOfIndex e)

theorem gen_pow_guard {j N : ℕ} (hN : N < ordG) (hj : j + 1 ≤ N) :
    IsInK (gen ^ j * gen + gen ^ N) ∧ (gen ^ j * gen + gen ^ N ≠ 0 ↔ j + 1 < N) := by
  rw [← pow_succ]
  refine ⟨isInK_add (by rw [gen_pow_eq_ofK]; exact ofK_isInK _)
    (by rw [gen_pow_eq_ofK]; exact ofK_isInK _), ⟨fun h ↦ ?_, fun h he ↦ ?_⟩⟩
  · rcases Nat.lt_or_ge (j + 1) N with h' | h'
    · exact h'
    · exact absurd (by rw [show j + 1 = N by omega]; exact e_add_self _) h
  · have := gen_pow_inj (lt_of_lt_of_le (by omega) (le_of_lt hN)) hN (e_add_eq_zero_iff.mp he)
    omega

end
end LeanVM.Guest.B1

/-!
# The function's honest valuation

`oqMainF`: the honest values of `oqMainT`'s body: its parameters, `g`, `nG·g`, the chain's
pointer `ch` (the placement's `HeapBuf`); at level 0 the branch's word `odd_g + 1`, the even
start's `0`, the odd first query (its point, its window pointer, the query `D`, its result times
`λ⁻¹`) and the loop's moved positions and windows; deeper the chain's first word `0`; then `1,
1 + nG, 1` and the tail's values `rest`. `oqMain_at`: its start holds at these values
(`OqStartOk`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The function's values from `oqMK`: `1, 1 + nG, 1`, then `rest`. -/
def oqMainTl (nG : E) (rest : List E) : List E := [word 1 0, word 1 0 + nG, word 1 0] ++ rest

/-- **The function's honest values**, from its arguments, the chain's pointer `ch`, the odd first
query `D` (its window pointer `D.bpv`), and its values `rest` after `1, 1 + nG, 1`. -/
def oqMainF (s : Oq) (args : List E) (ch : E) (D : QD) (rest : List E) (i : ℕ) : E :=
  let lamInv := args.getD 2 0
  let nG := args.getD 7 0
  let oddG := args.getD 8 0
  let e := oqEnd s 17 true
  if i < 9 then args.getD i 0
  else if i = 9 then word 2 0 else if i = 10 then nG * word 2 0 else if i = 11 then ch
  else if s.base = 1 then
    (if i = 12 then word 1 0 else if i = 13 then oddG + word 1 0 else if i = 14 then word 0 0
      else if i = 15 then D.x else if i = 16 then D.bpv else if i < e then D.val i
      else if i = e then oqResV s D.rounds (D.q, D.row, D.sibs) * lamInv
      else if i = e + 1 then args.getD 5 0 * oddG else if i = e + 2 then args.getD 6 0 * oddG
      else (oqMainTl nG rest).getD (i - oqMK s) 0)
  else (if i = 12 then word 0 0 else (oqMainTl nG rest).getD (i - oqMK s) 0)

/-- The branch's word `g^odd + 1` is `0` exactly at `odd = 0`. -/
theorem gen_pow_add_one {odd : ℕ} (h : odd ≤ 1) : gen ^ odd + 1 = 0 ↔ odd = 0 := by
  constructor
  · intro h0
    by_contra hne
    obtain rfl : odd = 1 := by omega
    have h1 : gen ^ 1 = gen ^ 0 := by rw [pow_zero]; exact e_add_eq_zero_iff.mp h0
    exact absurd (gen_pow_inj (by norm_num) (by norm_num) h1) (by decide)
  · rintro rfl; rw [pow_zero]; exact e_add_self 1

variable {rd : Reader}

/-- **The function's start at its honest values**: it holds (`OqStartOk`), its parameters are its
arguments, and its chain's size and pointer, the loop's guard and start, at level 0 the branch's
word and the loop's moved positions and windows, and the odd query's values. -/
theorem oqMain_at {s : Oq} (hs : s.RowShape) (hfin : s.FinOk) {odd cd : ℕ} (hodd : odd ≤ s.base)
    {cap flags lamInv coefs hsp positions qptrs nG ch bp : E}
    {rounds : List FoldRound} {hsv : List E} {w : QW}
    (h1 : odd = 1 → LoadHolds rd positions 0 (eOfNat w.1) ∧ LoadHolds rd qptrs 0 bp ∧
      (oqQD s cd 17 true 0 bp cap flags rounds hsv w).Ok rd coefs hsp ∧
      LoadHolds rd ch 0 (oqResV s rounds w * lamInv))
    (h0 : odd ≠ 1 → LoadHolds rd ch 0 0) (rest : List E) {σ : Val}
    (hσ : ∀ i, σ (.n i) = oqMainF s [cap, flags, lamInv, coefs, hsp, positions, qptrs, nG, gen ^ odd]
      ch (oqQD s cd 17 true 0 bp cap flags rounds hsv w) rest i) :
    oqMainParams.map σ = [cap, flags, lamInv, coefs, hsp, positions, qptrs, nG, gen ^ odd] ∧
      σ (.n 10) = nG * gen ∧ σ (.n 11) = ch ∧
      (∀ o, σ (.n (oqMK s + o)) = (oqMainTl nG rest).getD o 0) ∧
      (s.base = 1 → σ (.n 13) = gen ^ odd + 1 ∧ σ (.n (oqMK s - 2)) = positions * gen ^ odd ∧
        σ (.n (oqMK s - 1)) = qptrs * gen ^ odd) ∧
      (odd = 1 → σ (.n 16) = bp ∧ (oqQD s cd 17 true 0 bp cap flags rounds hsv w).Hv σ) ∧
      OqStartOk anyCall rd σ s := by
  set tl := oqMainTl nG rest with htl
  set args : List E := [cap, flags, lamInv, coefs, hsp, positions, qptrs, nG, gen ^ odd] with hargs
  set D := oqQD s cd 17 true 0 bp cap flags rounds hsv w with hD
  have eP : ∀ i < 9, σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; simp only [oqMainF, hi, ↓reduceIte]
  have e9 : σ (.n 9) = word 2 0 := by rw [hσ]; simp [oqMainF]
  have e10 : σ (.n 10) = nG * word 2 0 := by rw [hσ]; simp [oqMainF, hargs]
  have e11 : σ (.n 11) = ch := by rw [hσ]; simp [oqMainF]
  have hpar : oqMainParams.map σ = args := by
    simp only [oqMainParams, List.map_cons, List.map_nil, eP 0 (by omega), eP 1 (by omega),
      eP 2 (by omega), eP 3 (by omega), eP 4 (by omega), eP 5 (by omega), eP 6 (by omega),
      eP 7 (by omega), eP 8 (by omega)]
    rfl
  have hb01 : s.base = 0 ∨ s.base = 1 := by rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  by_cases hb : s.base = 1
  · have hk : oqMK s = oqEnd s 17 true + 3 := by simp [oqMK, hb]
    set e := oqEnd s 17 true with he
    have i1 := D.b_le_ch
    have i2 := D.ch_lt_e
    have hDb : D.b = 17 := rfl
    have hDe : D.e = e := rfl
    have eT : ∀ o, σ (.n (oqMK s + o)) = tl.getD o 0 := fun o => by
      rw [hσ]
      simp only [oqMainF, hb, ← he, show ¬ oqMK s + o < 9 by omega, show oqMK s + o ≠ 9 by omega,
        show oqMK s + o ≠ 10 by omega, show oqMK s + o ≠ 11 by omega, show oqMK s + o ≠ 12 by omega,
        show oqMK s + o ≠ 13 by omega, show oqMK s + o ≠ 14 by omega, show oqMK s + o ≠ 15 by omega,
        show oqMK s + o ≠ 16 by omega, show ¬ oqMK s + o < e by omega, show oqMK s + o ≠ e by omega,
        show oqMK s + o ≠ e + 1 by omega, show oqMK s + o ≠ e + 2 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      rfl
    have e12 : σ (.n 12) = word 1 0 := by rw [hσ]; simp [oqMainF, hb]
    have e13 : σ (.n 13) = gen ^ odd + word 1 0 := by rw [hσ]; simp [oqMainF, hb, hargs]
    have e14 : σ (.n 14) = word 0 0 := by rw [hσ]; simp [oqMainF, hb]
    have e15 : σ (.n 15) = D.x := by rw [hσ]; simp [oqMainF, hb]
    have e16 : σ (.n 16) = bp := by rw [hσ]; simp [oqMainF, hb, hD, oqQD]
    have eQ : D.Hv σ := fun i h1 h2 => by
      rw [hσ]
      simp only [oqMainF, hb, ← he, show ¬ i < 9 by omega, show i ≠ 9 by omega, show i ≠ 10 by omega,
        show i ≠ 11 by omega, show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega,
        show i ≠ 15 by omega, show i ≠ 16 by omega, show i < e by omega, ↓reduceIte]
    have eE : σ (.n e) = oqResV s rounds w * lamInv := by
      rw [hσ]
      simp only [oqMainF, hb, ← he, show ¬ e < 9 by omega, show e ≠ 9 by omega, show e ≠ 10 by omega,
        show e ≠ 11 by omega, show e ≠ 12 by omega, show e ≠ 13 by omega, show e ≠ 14 by omega,
        show e ≠ 15 by omega, show e ≠ 16 by omega, lt_irrefl, ↓reduceIte]
      rfl
    have eE1 : σ (.n (oqMK s - 2)) = positions * gen ^ odd := by
      rw [hσ, hk, show e + 3 - 2 = e + 1 by omega]
      simp only [oqMainF, hb, ← he, show ¬ e + 1 < 9 by omega, show e + 1 ≠ 9 by omega,
        show e + 1 ≠ 10 by omega, show e + 1 ≠ 11 by omega, show e + 1 ≠ 12 by omega,
        show e + 1 ≠ 13 by omega, show e + 1 ≠ 14 by omega, show e + 1 ≠ 15 by omega,
        show e + 1 ≠ 16 by omega, show ¬ e + 1 < e by omega, show e + 1 ≠ e by omega, ↓reduceIte]
      rfl
    have eE2 : σ (.n (oqMK s - 1)) = qptrs * gen ^ odd := by
      rw [hσ, hk, show e + 3 - 1 = e + 2 by omega]
      simp only [oqMainF, hb, ← he, show ¬ e + 2 < 9 by omega, show e + 2 ≠ 9 by omega,
        show e + 2 ≠ 10 by omega, show e + 2 ≠ 11 by omega, show e + 2 ≠ 12 by omega,
        show e + 2 ≠ 13 by omega, show e + 2 ≠ 14 by omega, show e + 2 ≠ 15 by omega,
        show e + 2 ≠ 16 by omega, show ¬ e + 2 < e by omega, show e + 2 ≠ e by omega, show e + 2 ≠ e + 1 by omega, ↓reduceIte]
      rfl
    have t0 : σ (.n (oqMK s)) = word 1 0 := by simpa [htl, oqMainTl] using eT 0
    have t1 : σ (.n (oqMK s + 1)) = word 1 0 + nG := by simpa [htl, oqMainTl] using eT 1
    have t2 : σ (.n (oqMK s + 2)) = word 1 0 := by simpa [htl, oqMainTl] using eT 2
    have e13' : σ (.n 13) = gen ^ odd + 1 := by rw [e13, word_one]
    have hodd1 : odd ≤ 1 := by omega
    refine ⟨hpar, by rw [e10, word_gen], e11, eT, fun _ ↦ ⟨e13', eE1, eE2⟩,
      fun _ ↦ ⟨e16, eQ⟩, ?_⟩
    unfold OqStartOk
    simp only [hb, ↓reduceIte]
    refine ⟨fun a ha => ?_, ?_, fun h13 => ?_, fun h13 => ?_⟩
    · simp only [oqMainPre, oqMainPost, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
      · exact e9
      · show σ (.n 10) = σ (.n oqMN) * σ (.n 9)
        rw [e10, e9, eP 7 (by omega)]; rfl
      · trivial
      · exact e12
      · show σ (.n 13) = σ (.n oqMOdd) + σ (.n 12)
        rw [e13, e12, eP 8 (by omega)]; rfl
      · show σ (.n (oqMK s - 2)) = σ (.n oqMPos) * σ (.n oqMOdd)
        rw [eE1, eP 5 (by omega), eP 8 (by omega)]; rfl
      · show σ (.n (oqMK s - 1)) = σ (.n oqMQp) * σ (.n oqMOdd)
        rw [eE2, eP 6 (by omega), eP 8 (by omega)]; rfl
      · exact t0
      · show σ (.n (oqMK s + 1)) = σ (.n (oqMK s)) + σ (.n oqMN)
        rw [t1, t0, eP 7 (by omega)]; rfl
      · exact t2
    · rw [e13', gen_pow_eq_ofK, ← ofK_one, ← ofK_add]; exact ofK_isInK _
    · have ho : odd ≠ 1 := fun h => by
        rw [e13'] at h13
        have := (gen_pow_add_one hodd1).mp h13
        omega
      intro a ha
      simp only [oqEvenT, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact e14
      · show LoadHolds rd (σ (.n 11)) 0 (σ (.n 14))
        rw [e11, e14, word_zero]; exact h0 ho
    · have ho : odd = 1 := by
        by_contra hne
        exact h13 (by rw [e13']; exact (gen_pow_add_one hodd1).mpr (by omega))
      obtain ⟨hx, hbp, hok, hc0⟩ := h1 ho
      have hp := D.pad_of_emit rfl eQ
      obtain ⟨hA, hres, -⟩ := D.query_complete (σ := σ) (x := .n 15) (bp := .n 16) (cap := .n oqMCap)
        (flags := .n oqMFlags) (coefs := .n oqMCoefs) (hsp := .n oqMHs) (C := anyCall) hs hfin
        (by rw [eP 3 (by omega), eP 4 (by omega)]; exact hok) eQ e15 hp.1 hp.2 e16
        (eP 0 (by omega)) (eP 1 (by omega))
      intro a ha
      simp only [oqOddT, List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · show LoadHolds rd (σ (.n oqMPos)) 0 (σ (.n 15))
          rw [e15, eP 5 (by omega)]; exact hx
        · show LoadHolds rd (σ (.n oqMQp)) 0 (σ (.n 16))
          rw [e16, eP 6 (by omega)]; exact hbp
      · exact hA a ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · show σ (.n e) = σ (.n (oqRes s 17 true)) * σ (.n oqMLamInv)
          by_cases hf : s.final = 1
          · have h' : oqRes s 17 true = e := by rw [he]; unfold oqEnd; simp [hf]
            rw [h', eE, eP 2 (by omega)]
            simp [oqResV, hf]
          · have hres' : σ (.n (oqRes s 17 true)) = oqResV s rounds w := by
              simp only [oqResV, hf, ↓reduceIte]; exact hres hf
            rw [eE, hres', eP 2 (by omega)]; rfl
        · show LoadHolds rd (σ (.n 11)) 0 (σ (.n e))
          rw [eE, e11]; exact hc0
  · have hb0 : s.base = 0 := by omega
    have hk : oqMK s = 13 := by simp [oqMK, hb]
    have eT : ∀ o, σ (.n (oqMK s + o)) = tl.getD o 0 := fun o => by
      rw [hσ]
      simp only [oqMainF, hb, hk, show ¬ 13 + o < 9 by omega, show 13 + o ≠ 9 by omega,
        show 13 + o ≠ 10 by omega, show 13 + o ≠ 11 by omega, show 13 + o ≠ 12 by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
      rfl
    have e12 : σ (.n 12) = word 0 0 := by rw [hσ]; simp [oqMainF, hb]
    have t0 : σ (.n (oqMK s)) = word 1 0 := by simpa [htl, oqMainTl] using eT 0
    have t1 : σ (.n (oqMK s + 1)) = word 1 0 + nG := by simpa [htl, oqMainTl] using eT 1
    have t2 : σ (.n (oqMK s + 2)) = word 1 0 := by simpa [htl, oqMainTl] using eT 2
    refine ⟨hpar, by rw [e10, word_gen], e11, eT, fun h ↦ absurd h hb,
      fun h ↦ absurd h (by omega), ?_⟩
    unfold OqStartOk
    simp only [hb, ↓reduceIte]
    intro a ha
    simp only [oqMainA, hb, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at ha
    rcases ha with ((rfl | rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl)
    · exact e9
    · show σ (.n 10) = σ (.n oqMN) * σ (.n 9)
      rw [e10, e9, eP 7 (by omega)]; rfl
    · trivial
    · exact e12
    · show LoadHolds rd (σ (.n 11)) 0 (σ (.n 12))
      rw [e11, e12, word_zero]; exact h0 (by omega)
    · exact t0
    · show σ (.n (oqMK s + 1)) = σ (.n (oqMK s)) + σ (.n oqMN)
      rw [t1, t0, eP 7 (by omega)]; rfl
    · exact t2

end
end LeanVM.Guest.B1

/-!
## `opening_queries`' start by kind: its chain buffer its own data, no `frameAddr`, no call.
-/

/-!
# The function's start by kind

`oqStartFlat s even`: the start's statements with level 0's branch taken (`oqEvenT` when `even`,
`oqOddT` otherwise), a flat list. `oqStart_ok`: its atoms by kind: its chain buffer
(`HeapBuf(g^(N+1))`, `allocDyn`), its loads (its odd first query's, its point and window pointer,
the chain's first word), no `frameAddr`; `oqStart_allocSz`, `oqStart_callS`: its one `HeapBuf`, no
call.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The function's start, level 0's branch taken: the even start when `even`, the odd query
otherwise. -/
def oqStartFlat (s : Oq) (even : Bool) : List Stmt :=
  if s.base = 1 then oqMainPre ⧺ (if even then oqEvenT else oqOddT s) ⧺ oqMainPost s else oqMainA s

/-- The loads of the function's own body: its odd first query's, its point `positions[0]`, its
window pointer `qptrs[0]`, the chain's first word. -/
def OqMainL (s : Oq) (even : Bool) (p : V) (off : ℕ) : Prop :=
  (s.base = 1 ∧ even = false ∧ OqQLoad s (.n oqMCoefs) (.n oqMHs) (.n 16) (oqCh s 17 true) p off) ∨
    (s.base = 1 ∧ even = false ∧ p = .n oqMPos ∧ off = 0) ∨
    (s.base = 1 ∧ even = false ∧ p = .n oqMQp ∧ off = 0) ∨ (p = .n 11 ∧ off = 0)

/-- The chain's `HeapBuf`. -/
def oqAlloc : Atom := .hint (.allocDyn (.n 11) (.n 10))

theorem oqStart_ok (s : Oq) (even : Bool) :
    AtomsOk (fun a ↦ AtomKind (OqMainL s even) (fun _ _ ↦ False) a ∨ a = oqAlloc) (oqStartFlat s even) := by
  unfold oqStartFlat
  split
  · rename_i hb
    refine atomsOk_append (atomsOk_append ?_ ?_) ?_
    · exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inr rfl)
        (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) atomsOk_nil))))
    · split
      · exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          atomsOk_nil)
      · rename_i he
        have he' : even = false := by simpa using he
        refine atomsOk_append (atomsOk_append (atomsOk_cons (Or.inl (Or.inr (Or.inl ⟨hb, he', rfl, rfl⟩)))
          (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inl ⟨hb, he', rfl, rfl⟩)))) atomsOk_nil)) ?_)
          (atomsOk_cons (Or.inl trivial)
          (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) atomsOk_nil))
        exact (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _).mono fun a ha ↦
          Or.inl (AtomKind.mono (fun p off h ↦ Or.inl ⟨hb, he', h⟩) (fun p run h ↦ h) ha)
    · exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial)
        (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) atomsOk_nil))))
  · rename_i hb
    simp only [oqMainA, hb, ↓reduceIte]
    exact atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inr rfl)
      (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial) (atomsOk_cons (Or.inl trivial)
      atomsOk_nil)))))))

theorem AtomsOk.load' {L : V → ℕ → Prop} {F : V → List V → Prop} {b : Atom}
    (hb : ∀ d p off, b ≠ .load d p off) {ss : List Stmt}
    (h : AtomsOk (fun a ↦ AtomKind L F a ∨ a = b) ss) {q : V × ℕ}
    (hq : q ∈ ss.filterMap stmtLoad?) : L q.1 q.2 := by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hq
  rcases h x hx with ⟨a, rfl, ha | rfl⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | load d p off =>
      simp only [stmtLoad?, Option.some.injEq] at he
      subst he; exact ha
    | _ => simp [stmtLoad?] at he
  · cases a with
    | load d p off => exact absurd rfl (hb d p off)
    | _ => simp [stmtLoad?] at he
  · simp [stmtLoad?] at he
  · simp [stmtLoad?] at he

theorem AtomsOk.addrS' {L : V → ℕ → Prop} {b : Atom} (hb : ∀ p run, b ≠ .frameAddr p run)
    {ss : List Stmt} (h : AtomsOk (fun a ↦ AtomKind L (fun _ _ ↦ False) a ∨ a = b) ss) :
    ss.filterMap Stmt.addrS = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases h x hx with ⟨a, rfl, ha | rfl⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | frameAddr p run => exact ha.elim
    | _ => rfl
  · cases a with
    | frameAddr p run => exact absurd rfl (hb p run)
    | _ => rfl
  · rfl
  · rfl

theorem oqStart_allocSz (s : Oq) (even : Bool) :
    (oqStartFlat s even).filterMap Stmt.allocSz = [(.n 11, .inr (.n 10))] := by
  unfold oqStartFlat
  split
  · have h2 : (if even then oqEvenT else oqOddT s).filterMap Stmt.allocSz = [] := by
      split
      · rfl
      · unfold oqOddT
        rw [List.filterMap_append, List.filterMap_append,
          AtomsOk.allocSz (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _)]
        rfl
    rw [List.filterMap_append, List.filterMap_append, h2]
    rfl
  · rename_i hb
    simp only [oqMainA, hb, ↓reduceIte]
    rfl

/-- The function's start calls nothing. -/
theorem oqStart_callS (s : Oq) (even : Bool) : (oqStartFlat s even).filterMap Stmt.callS = [] := by
  unfold oqStartFlat
  split
  · rename_i hb
    refine callS_flat (flat_append (flat_append (flat_of_atoms oqMainPre_atoms) ?_)
      (flat_of_atoms (oqMainPost_atoms s)))
    split
    · exact flat_of_atoms oqEvenT_atoms
    · exact oqOddT_flat s
  · rename_i hb
    exact callS_flat (oqMainA_flat hb)

end
end LeanVM.Guest.B1

/-!
## `opening_queries`' body in pieces: its start, its loop's call, its end.
-/

/-!
# The function's body in pieces

`oqMainT_eq`: the body is its start (`oqMainA`), the loop's call (`oqCallArgs`), its end
(`oqMainEnd`: the chain's end read, or `0` at the final level) and its return (`oqMainRet`).
`oqMainRest`: the end's honest values. `fn_loop_main`: the function is no loop.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem fn_loop_main {P : Program} {s : Oq} {name loop : FnId} {fm : Fn}
    (hfm : P.find? name = some fm) (hbm : fm.body = oqMainT s loop) :
    P.loop name = false := by
  rw [Program.loop_of_find? hfm, Fn.loop, hbm]
  unfold oqMainT
  by_cases hf : s.final = 1 <;> simp [hf]

/-- The loop's call's arguments: its start and guard, the positions and windows (at level 0
moved past the odd query), the caller's pointers, the chain, `λ⁻¹`. -/
def oqCallArgs (s : Oq) : List V :=
  [.n (oqMK s + 2), .n oqMN, .n (if s.base = 1 then oqMK s - 2 else oqMPos),
    .n (if s.base = 1 then oqMK s - 1 else oqMQp), .n oqMCap, .n oqMFlags, .n oqMCoefs, .n oqMHs, .n 11,
    .n oqMLamInv]

/-- The function's tail after its loop: the chain's end read and returned, or (final level) `0`. -/
def oqMainEnd (s : Oq) (k : ℕ) : List Stmt :=
  if s.final = 1 then [.atom (.const (.n (k + 3)) (word 0 0))]
  else [.atom (.mul (.n (k + 3)) (.n 11) (.n oqMN)), .atom (.load (.n (k + 4)) (.n (k + 3)) 0),
    .atom (.copy (.n (k + 5)) (.n (k + 4)))]

/-- The function's returned value. -/
def oqMainRet (s : Oq) (k : ℕ) : ℕ := if s.final = 1 then k + 3 else k + 5

/-- The function's values after `1, 1 + nG, 1`: `0`, or the chain's end's pointer and value. -/
def oqMainRest (s : Oq) (ch nG hN : E) : List E :=
  if s.final = 1 then [word 0 0] else [ch * nG, hN, hN]

theorem oqMainT_eq (s : Oq) (loop : FnId) :
    oqMainT s loop = oqMainA s ++ (.callIf (.n (oqMK s + 1)) loop (oqCallArgs s) ::
      (oqMainEnd s (oqMK s) ⧺ [.ret [.n (oqMainRet s (oqMK s))]])) := by
  unfold oqMainT oqMainEnd oqMainRet oqCallArgs
  by_cases hf : s.final = 1 <;> simp [hf]

theorem oqMainEnd_atoms (s : Oq) (k : ℕ) : AllAtoms (oqMainEnd s k) := by
  unfold oqMainEnd
  split
  · exact allAtoms_cons allAtoms_nil
  · exact allAtoms_cons (allAtoms_cons (allAtoms_cons allAtoms_nil))

theorem oqMainEnd_flatM (s : Oq) (k : ℕ) : (oqMainEnd s k).all Stmt.flatM = true := by
  unfold oqMainEnd; split <;> rfl

theorem oqMainEnd_allocSz (s : Oq) (k : ℕ) : (oqMainEnd s k).filterMap Stmt.allocSz = [] := by
  unfold oqMainEnd; split <;> rfl

theorem oqMainEnd_addrS (s : Oq) (k : ℕ) : (oqMainEnd s k).filterMap Stmt.addrS = [] := by
  unfold oqMainEnd; split <;> rfl

end
end LeanVM.Guest.B1

/-!
## The region `opening_queries`' loop reads, and when it is entered.
-/

/-!
# The loop's region

`oqLoopR`: the loop reads the caller's region and the chain buffer. `one_add_gen_pow`: the loop is
entered (`1 + g^N ≠ 0`) exactly when `N ≠ 0`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The region of the loop: the caller's and the chain buffer. -/
def oqLoopR (R : ℕ → Prop) (b n : ℕ) (i : ℕ) : Prop := R i ∨ (b ≤ i ∧ i < b + n)

theorem one_add_gen_pow {N : ℕ} (hN : N + 1 < ordG) : (1 + gen ^ N ≠ 0 ↔ N ≠ 0) := by
  constructor
  · intro h hN0
    subst hN0
    exact h (by rw [pow_zero]; exact e_add_self 1)
  · intro hN0 h
    have h' : gen ^ 0 = gen ^ N := by rw [pow_zero]; exact e_add_eq_zero_iff.mp h
    have := gen_pow_inj (a := 0) (b := N) (by decide) (lt_trans (Nat.lt_succ_self N) hN) h'
    omega

end
end LeanVM.Guest.B1

/-!
# The function's own words, as layouts

`oqChainVals`: the chain buffer's `N + 1` words `oqChain … i`, the function's only own words
(its queries' siblings are hinted into its frame cells). `qdOk_of_mem`: a memory
holding a query's windows, challenges, final coefficients, cap leaf and flag, with the opening's
static facts, gives the honest query `QD.Ok`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The chain buffer's words. -/
def oqChainVals (odd base : ℕ) (lamInv : E) (ds : ℕ → E) (N : ℕ) : List E :=
  (List.range (N + 1)).map (oqChain odd base lamInv ds)

/-- **An honest query from the memory holding its windows**, challenges, final coefficients, cap
leaf and flag (the cap and the flags offset to the cap's leaves). -/
theorem qdOk_of_mem {rd : Reader} {s : Oq} {cd b : ℕ} {emit : Bool} {pr : ℕ} {w : QW}
    {cap flags coefs hsp bpv : E} {rounds : List FoldRound} {hsv : List E} (hcd : 1 ≤ cd)
    (hrow : w.2.1.length = rowLen s.base s.folds) (hsl : w.2.2.length = s.pd)
    (hq : w.1 < 2 ^ (s.pd + cd))
    (hwin : ∀ i < qwN (s.pd + cd) cd, LoadHolds rd bpv i (gen ^ qwVal (s.pd + cd) cd w.1 i))
    (hc0 : LoadHolds rd cap (2 * (w.1 / 2 ^ s.pd))
      (digestHalves (climbD (merkleLeafDigest w.2.1) w.1 w.2.2)).1)
    (hc1 : LoadHolds rd cap (2 * (w.1 / 2 ^ s.pd) + 1)
      (digestHalves (climbD (merkleLeafDigest w.2.1) w.1 w.2.2)).2)
    (hfl : LoadHolds rd flags (w.1 / 2 ^ (s.pd + 1)) 1)
    (hR : RoundsAt rd coefs rounds) (hrl : rounds.length = s.folds)
    (hfin : s.final = 1 → WordsAt rd hsp hsv ∧ hsv.length = s.nHs ∧
      foldRow (lanesOf s.base w.2.1) (K.ofBits w.1) rounds =
        novelSum hsv (wsChain (s.vs.map K.ofBits) (eOfNat w.1)) s.nHs s.hsBits) :
    (oqQD s cd b emit pr bpv cap flags rounds hsv w).Ok rd coefs hsp :=
  ⟨hsl, hrow, ⟨hwin, hc0, hc1, hfl⟩, hcd, hq, hR, hrl, hfin⟩

end
end LeanVM.Guest.B1
