/-
  Rv64mc.Proof.Layout.AddScaledFreshT

  `Form::add_scaled`'s total contract with a stronger postcondition than `AddScaledT.SpecT`'s: besides
  `AddScaledT.PostT` (`self` a `Form`, its terms' buffer the entry's or fresh), every term's monomial's buffer, by
  its capacity, lies in one of `self`'s monomials' buffers at the entry or was allocated by the call (`Ghost`).
  `verify_bus_balance` adds into one `Form` of many whose heaps it keeps pairwise apart: after the call the `Form`'s
  heap (`MonoFoot` and its terms' buffer) is its heap at the entry and fresh blocks (`foot_of_post`), so the others'
  stay apart from it.

  The proof is `AddScaledT`'s, restated over the stronger postcondition: its parts that change memory or end in the
  return (`term_mem`, `move_mem`, `move`, `after_cm`, `after_grow`, `ins`, `exit`, `store`, `at116`, `at108`, `outer`,
  `total`) carry `Ghost` of `self` (with a gap at the insertion, `GapF`) and `MonoAt` of the clone at `top - 128`;
  `AddScaledT`'s other lemmas are used as they are. A new term's monomial is a clone, whose capacity is its length
  (`CloneCap`): empty, or fresh. A moved or regrown term keeps its monomial's header words.

  ## Main definitions

  * `MonoFoot`, `MonoW`, `MonoAt`, `TermsF`, `GapF`, `Ghost`, `PostT`, `SpecT`

  ## Main results

  * `total`, `SpecT.weaken`, `foot_of_post`
-/

import Rv64mc.Proof.Layout.AddScaledT
import Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap

namespace Rv64mc.Proof.Layout.AddScaledFreshT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.MemcmpT (MemcmpSpecT)
open Rv64mc.Proof.Runtime.MemmoveT (MemmoveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.PairT (Apart KeptOrFresh)
open Rv64mc.Proof.Layout.AddScaledFreshT.CloneCap (CloneCapSpecT)
open Rv64mc.Proof.Layout.AddScaledSearchT (SKeep search inWin_word sh40 sh40' termT)
open Rv64mc.Proof.Layout.AddScaledT (PreT OutT MemOk Args GapT slots_keep buf_store hdr_store call_keep buf_foot
  hdr_apart oth_kept oth_terms saved saved_ok)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.Form.AddScaled (Link tmpl)

/-- **A byte of one of the monomials' buffers** of the `Form` at `a` in `m`, each by its capacity. -/
def MonoFoot (m : MachineState) (a b : Word) : Prop :=
  ∃ t, t < (vecLen m a).toNat ∧ InRange (vecPtr m (vecPtr m a + BitVec.ofNat 64 (40 * t)))
    (8 * (vecCap m (vecPtr m a + BitVec.ofNat 64 (40 * t))).toNat) b

/-- A monomial's header words, capacity `c` and pointer `p`: its buffer in the monomials' buffers of the `Form` at
    `a` at the entry `m`, or at or above `NEXT` there. -/
def MonoW (env : Env) (m : MachineState) (a c p : Word) : Prop :=
  ∀ b, InRange p (8 * c.toNat) b → MonoFoot m a b ∨ (env.next m).toNat ≤ b.toNat

/-- `MonoW` of the monomial whose header is at `h` in `M`. -/
def MonoAt (env : Env) (m : MachineState) (a : Word) (M : MachineState) (h : Word) : Prop :=
  MonoW env m a (M.getMem h) (M.getMem (h + 8#64))

/-- `MonoAt` of the `n` terms from `q` in `M`. -/
def TermsF (env : Env) (m : MachineState) (a : Word) (M : MachineState) (q : Word) (n : Nat) : Prop :=
  ∀ t, t < n → MonoAt env m a M (q + BitVec.ofNat 64 (40 * t))

/-- `MonoAt` of `n` terms from `q` with a gap at `j` (as `AddScaledT.GapT`). -/
def GapF (env : Env) (m : MachineState) (a : Word) (M : MachineState) (q : Word) (n j : Nat) : Prop :=
  ∀ t, t ≤ n → t ≠ j → MonoAt env m a M (q + BitVec.ofNat 64 (40 * t))

/-- **`self`'s monomials** in `M`: each one's buffer an entry monomial's or fresh since `m`. -/
def Ghost (env : Env) (m : MachineState) (a : Word) (M : MachineState) : Prop :=
  TermsF env m a M (vecPtr M a) (vecLen M a).toNat

/-- The total postcondition: `AddScaledT.PostT`, and `Ghost` of `self`. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  AddScaledT.PostT env regs m r' m' ∧ Ghost env m (regs .x10) m'

/-- **The total contract of `Form::add_scaled`** with `self`'s monomials' buffers tracked, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The stronger contract gives `AddScaledT.SpecT`. -/
theorem SpecT.weaken {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecT env p i need) :
    AddScaledT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hp⟩, hc⟩ => ⟨⟨ha, hf, hs, hp.1⟩, hc⟩) fun _ _ _ _ _ _ _ hst => hst

variable {env : Env}

/-! ## The monomials' headers -/

theorem MonoAt.copy {m M M' : MachineState} {a h h' : Word} (hg : MonoAt env m a M h)
    (h0 : M'.getMem h' = M.getMem h) (h8 : M'.getMem (h' + 8#64) = M.getMem (h + 8#64)) : MonoAt env m a M' h' := by
  unfold MonoAt; rw [h0, h8]; exact hg

theorem MonoAt.keep {m M M' : MachineState} {a h : Word} (hg : MonoAt env m a M h)
    (h0 : M'.getMem h = M.getMem h) (h8 : M'.getMem (h + 8#64) = M.getMem (h + 8#64)) : MonoAt env m a M' h :=
  hg.copy h0 h8

/-- A monomial's buffer fresh since `m`, or empty. -/
theorem MonoW.fresh {m : MachineState} {a c p : Word} (h : c.toNat = 0 ∨ (env.next m).toNat ≤ p.toNat) :
    MonoW env m a c p := fun b hb => .inr (by unfold InRange at hb; omega)

/-- An entry term's monomial. -/
theorem monoAt_entry {m : MachineState} {a : Word} {t : Nat} (ht : t < (vecLen m a).toNat) :
    MonoAt env m a m (vecPtr m a + BitVec.ofNat 64 (40 * t)) := fun b hb =>
  .inl ⟨t, ht, by rw [vecPtr_eq, vecCap_eq]; exact hb⟩

/-- `TermsF` kept by a memory agreeing on the monomials' header words. -/
theorem TermsF.keep {m M M' : MachineState} {a q : Word} {n : Nat} (h : TermsF env m a M q n)
    (hq : q.toNat + 40 * n < 2 ^ 64)
    (hk : ∀ b : Word, q.toNat ≤ b.toNat → b.toNat < q.toNat + 40 * n → M'.getMem b = M.getMem b) :
    TermsF env m a M' q n := fun t ht => by
  have et : (q + BitVec.ofNat 64 (40 * t)).toNat = q.toNat + 40 * t := toNat_add_ofNat (by omega)
  have e8 : (q + BitVec.ofNat 64 (40 * t) + 8#64).toNat = q.toNat + 40 * t + 8 := by
    rw [toNat_add_ofNat (by omega), et]
  exact (h t ht).keep (hk _ (by omega) (by omega)) (hk _ (by omega) (by omega))

/-- **`self`'s monomials after the call**: each byte of their buffers in one of them at the entry, or between `NEXT`
    at the entry and at the return. -/
theorem foot_of_post {m m' : MachineState} {a : Word} (hF : FormT env m' a) (hg : Ghost env m a m') :
    ∀ b, MonoFoot m' a b → MonoFoot m a b ∨ ((env.next m).toNat ≤ b.toNat ∧ b.toNat < (env.next m').toNat) := by
  intro b ⟨t, ht, hb⟩
  have hV := hF.2 t ht
  rcases hg t ht b (by rw [vecPtr_eq, vecCap_eq] at hb; exact hb) with h | h
  · exact .inl h
  · right
    refine ⟨h, ?_⟩
    have hbuf := (vecT_buf hV).2
    obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hV
    rw [rvCapAt_eq, rvPtrAt_eq] at h3
    rw [vecPtr_eq, vecCap_eq] at hb
    unfold InRange at hb
    rcases h3 with h3 | ⟨-, h3, -⟩
    · omega
    · unfold Env.Live at h3; omega

/-! ## The new term -/

/-- **The new term's six stores**: the coefficient's two words and the clone `S`'s header at `T = P + 40 j` in
    `self`'s current buffer with room, then the length `n + 1`: `MemOk`, `NEXT`, the buffer kept, `self` a `Form`
    of `n + 1` terms. -/
theorem term_mem {m M : MachineState} {top ret P n T S v3 v4 : Word} {regs : Reg → Word} {j : Nat}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hA : Args env m top regs) (hM : MemOk env m top ret regs M)
    (hkf : KeptOrFresh env m M (regs .x10)) (hV : VecT env M (regs .x10) 40)
    (hP : M.getMem (regs .x10 + 8#64) = P) (hcap : n.toNat < (M.getMem (regs .x10)).toNat)
    (hT : T.toNat = P.toNat + 40 * j) (hj : j ≤ n.toNat) (hgap : GapT env M P n.toNat j) (hC : VecT env M S 8)
    (hgg : GapF env m (regs .x10) M P n.toNat j) (hCg : MonoAt env m (regs .x10) M S) :
    let M6 := (((((M.setMem (T + 32#64) v4).setMem T (M.getMem S)).setMem (T + 8#64) (M.getMem (S + 8#64))).setMem
      (T + 16#64) (M.getMem (S + 16#64))).setMem (T + 24#64) v3).setMem (regs .x10 + 16#64) (n + 1#64)
    MemOk env m top ret regs M6 ∧ env.next M6 = env.next M ∧ M6.getMem (regs .x10 + 8#64) = P ∧
      FormT env M6 (regs .x10) ∧ KeptOrFresh env m M6 (regs .x10) ∧ Ghost env m (regs .x10) M6 := by
  intro M6
  have hlay := env.layout
  obtain ⟨-, hW, -, hx2, -, hown, -, -, -, -⟩ := id hA
  rw [hx2] at hown
  have hha := hdr_apart hA hM hkf hV
  have hnM := hM.2.1.2.1
  have hlt := vecT_lt hV
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hV).resolve_left (by omega)
  rw [hP] at hP1 hP2 hP8
  replace hha : Apart (regs .x10) 24 P (40 * (M.getMem (regs .x10)).toNat) := by
    rcases hha with h | h
    · omega
    · rw [← hP]; exact h
  unfold Apart at hha
  have hkf' : (P = vecPtr m (regs .x10) ∧ M.getMem (regs .x10) = vecCap m (regs .x10)) ∨
      (env.next m).toNat ≤ P.toNat := by
    rw [← hP, ← vecPtr_eq, ← vecCap_eq]; exact hkf
  have e8 : (T + 8#64).toNat = T.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (T + 16#64).toNat = T.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (T + 32#64).toNat = T.toNat + 32 := toNat_add_ofNat (by omega)
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hb : ∀ x : Word, T.toNat ≤ x.toNat → x.toNat < T.toNat + 40 → P.toNat ≤ x.toNat ∧
      x.toNat < P.toNat + 40 * (M.getMem (regs .x10)).toNat := fun x h1 h2 => ⟨by omega, by omega⟩
  obtain ⟨m1, n1, k1⟩ := buf_store (b := T + 32#64) (v := v4) hlim hM hkf' (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 hP2
  obtain ⟨m2, n2, k2⟩ := buf_store (b := T) (v := M.getMem S) hlim m1 hkf' (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 (by rw [n1]; exact hP2)
  obtain ⟨m3, n3, k3⟩ := buf_store (b := T + 8#64) (v := M.getMem (S + 8#64)) hlim m2 hkf'
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 (by rw [n2, n1]; exact hP2)
  obtain ⟨m4, n4, k4⟩ := buf_store (b := T + 16#64) (v := M.getMem (S + 16#64)) hlim m3 hkf'
    (hb _ (by omega) (by omega)).1 (hb _ (by omega) (by omega)).2 (by rw [n3, n2, n1]; exact hP2)
  obtain ⟨m5, n5, k5⟩ := buf_store (b := T + 24#64) (v := v3) hlim m4 hkf' (hb _ (by omega) (by omega)).1
    (hb _ (by omega) (by omega)).2 (by rw [n4, n3, n2, n1]; exact hP2)
  obtain ⟨m6, n6, k6⟩ := hdr_store (b := regs .x10 + 16#64) (v := n + 1#64) hlim m5 hown hV.1 ⟨by omega, by omega⟩
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hN : env.next M6 = env.next M := by rw [n6, n5, n4, n3, n2, n1]
  have hk : ∀ x : Word, (x.toNat < T.toNat ∨ T.toNat + 40 ≤ x.toNat) →
      (x.toNat < (regs .x10).toNat + 16 ∨ (regs .x10).toNat + 24 ≤ x.toNat) → M6.getMem x = M.getMem x :=
    fun x h1 h2 => by
      rw [k6 x (ne _ _ (by omega)), k5 x (ne _ _ (by omega)), k4 x (ne _ _ (by omega)), k3 x (ne _ _ (by omega)),
        k2 x (ne _ _ (by omega)), k1 x (ne _ _ (by omega))]
  have g0 : M6.getMem (regs .x10) = M.getMem (regs .x10) := hk _ (by omega) (by omega)
  have g8 : M6.getMem (regs .x10 + 8#64) = P := (hk _ (by omega) (by omega)).trans hP
  have g16 : M6.getMem (regs .x10 + 16#64) = n + 1#64 := MachineState.getMem_setMem_eq
  have gT : M6.getMem T = M.getMem S := by
    rw [k6 _ (ne _ _ (by omega)), k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq]
  have gT8 : M6.getMem (T + 8#64) = M.getMem (S + 8#64) := by
    rw [k6 _ (ne _ _ (by omega)), k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  have gT16 : M6.getMem (T + 16#64) = M.getMem (S + 16#64) := by
    rw [k6 _ (ne _ _ (by omega)), k5 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  have en1 : (n + 1#64).toNat = n.toNat + 1 := toNat_add_ofNat (by omega)
  have hV6 : VecT env M6 (regs .x10) 40 := by
    obtain ⟨w1, w2, w3⟩ := hV
    refine ⟨w1, w2.keep (by rw [rvCapAt_eq]; exact g0) (by rw [rvPtrAt_eq]; exact g8.trans hP.symm)
      (by rw [hN]), ?_⟩
    rw [vecLen_eq, vecCap_eq, g16, g0, en1]; omega
  refine ⟨m6, hN, g8, ⟨hV6, ?_⟩, ?_, ?_⟩
  · rw [vecPtr_eq, vecLen_eq, g8, g16, en1]
    intro t ht
    have et : (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t := toNat_add_ofNat (by omega)
    rcases Nat.lt_or_ge t j with htj | htj
    · refine vecT_keep (hgap t (by omega) (by omega)) (by rw [hN]) fun x h1 h2 => hk x ?_ ?_
      · rw [et] at h1 h2; omega
      · rw [et] at h1 h2; omega
    rcases Nat.lt_or_ge j t with htj' | htj'
    · refine vecT_keep (hgap t (by omega) (by omega)) (by rw [hN]) fun x h1 h2 => hk x ?_ ?_
      · rw [et] at h1 h2; omega
      · rw [et] at h1 h2; omega
    · have hTt : P + BitVec.ofNat 64 (40 * t) = T := BitVec.eq_of_toNat_eq (by rw [et]; omega)
      rw [hTt]
      exact CloneFormsT.vecT_copy hC (Runtime.MemsetT.InWin.sub (Or.inl ⟨hP1, by have := hW.heapEnd_le; omega⟩)
        (x := T) (n := 40 * (M.getMem (regs .x10)).toNat) (by omega) (by omega)) (by omega) (by rw [hN]) gT gT8 gT16
  · have ep : vecPtr M6 (regs .x10) = vecPtr M (regs .x10) := g8.trans hP.symm
    have ec : vecCap M6 (regs .x10) = vecCap M (regs .x10) := by rw [vecCap_eq, vecCap_eq]; exact g0
    unfold KeptOrFresh
    rw [ep, ec]
    exact hkf
  · unfold Ghost
    rw [vecPtr_eq, vecLen_eq, g8, g16, en1]
    intro t ht
    have et : (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t := toNat_add_ofNat (by omega)
    have et8 : (P + BitVec.ofNat 64 (40 * t) + 8#64).toNat = P.toNat + 40 * t + 8 := by
      rw [toNat_add_ofNat (by omega), et]
    rcases Nat.lt_or_ge t j with htj | htj
    · exact (hgg t (by omega) (by omega)).keep (hk _ (by omega) (by omega)) (hk _ (by omega) (by omega))
    rcases Nat.lt_or_ge j t with htj' | htj'
    · exact (hgg t (by omega) (by omega)).keep (hk _ (by omega) (by omega)) (hk _ (by omega) (by omega))
    · have hTt : P + BitVec.ofNat 64 (40 * t) = T := BitVec.eq_of_toNat_eq (by rw [et]; omega)
      rw [hTt]
      exact hCg.copy gT gT8

/-! ## The later terms moved -/

/-- **After the later terms moved**: `memmove` of the `n - j` terms from `Src = P + 40 j` one term up, writing at
    most the doublewords of its destination (`out'`): `MemOk`, `self`'s header and the clone's kept, the terms but
    `j` monomials' vectors (`GapT`). -/
theorem move_mem {m M m1 : MachineState} {top ret P Src S : Word} {regs : Reg → Word} {out' : Word → Prop}
    {n j : Nat} (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hA : Args env m top regs)
    (hM : MemOk env m top ret regs M) (hkf : KeptOrFresh env m M (regs .x10)) (hF : FormT env M (regs .x10))
    (hP : M.getMem (regs .x10 + 8#64) = P) (hn : (M.getMem (regs .x10 + 16#64)).toNat = n)
    (hcap : n < (M.getMem (regs .x10)).toNat) (hj : j < n) (hSrc : Src.toNat = P.toNat + 40 * j)
    (hS : top.toNat - 144 ≤ S.toNat) (hC : VecT env M S 8)
    (hF1 : env.Frame (top + 18446744073709551472#64) out' M m1)
    (hout : ∀ b, out' b → DwordsOf (Src + 40#64) (40 * (n - j)) b) (hSt : env.Static m1) (hc : m1.code = M.code)
    (hcopy : ∀ k < 40 * (n - j), m1.getByte (Src + 40#64 + BitVec.ofNat 64 k) = M.getByte (Src + BitVec.ofNat 64 k))
    (hFg : Ghost env m (regs .x10) M) (hCg : MonoAt env m (regs .x10) M S) :
    MemOk env m top ret regs m1 ∧ (env.next M).toNat ≤ (env.next m1).toNat ∧
      m1.getMem (regs .x10) = M.getMem (regs .x10) ∧ m1.getMem (regs .x10 + 8#64) = P ∧
      m1.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) ∧ GapT env m1 P n j ∧ VecT env m1 S 8 ∧
      GapF env m (regs .x10) m1 P n j ∧ MonoAt env m (regs .x10) m1 S := by
  have hlay := env.layout
  obtain ⟨-, hW, -, hx2, -, hown, -, -, -, -⟩ := id hA
  rw [hx2] at hown
  have hW1 := hW.heapEnd_le
  have hha := hdr_apart hA hM hkf hF.1
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hlt := vecT_lt hF.1
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hF.1).resolve_left (by omega)
  rw [hP] at hP1 hP2 hP8
  replace hha : Apart (regs .x10) 24 P (40 * (M.getMem (regs .x10)).toNat) := by
    rcases hha with h | h
    · omega
    · rw [← hP]; exact h
  unfold Apart at hha
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have eD : (Src + 40#64).toNat = P.toNat + 40 * j + 40 := by rw [toNat_add_ofNat (by omega), hSrc]
  have hD8 : (Src + 40#64).toNat % 8 = 0 := by omega
  have hin : ∀ b, out' b → (Src + 40#64).toNat ≤ b.toNat ∧ b.toNat < (Src + 40#64).toNat + 40 * (n - j) :=
    fun b hb => by
      have h := hout b hb
      unfold DwordsOf InRange at h
      rw [toNat_alignToDword] at h
      omega
  have hkf' : (P = vecPtr m (regs .x10) ∧ M.getMem (regs .x10) = vecCap m (regs .x10)) ∨
      (env.next m).toNat ≤ P.toNat := by
    rw [← hP, ← vecPtr_eq, ← vecCap_eq]; exact hkf
  obtain ⟨m1', n1, k1⟩ := call_keep hlim hM hF1 hSt hc (fun b hb => by
    have h := hin b hb
    refine ⟨?_, .inl (by omega)⟩
    rcases hkf' with ⟨hp, hcp⟩ | hfr
    · exact Or.inr (Or.inr (Or.inr (.inr ⟨by rw [← hp]; omega, by rw [← hp, ← hcp]; omega⟩)))
    · exact Or.inr (Or.inl ⟨by omega, by have := hF1.1; omega⟩)) (fun a h1 h2 => by
      rcases h1 with h1 | h1
      · exact hF1.getMem_below_next (by omega) h1 h2
      · exact hF1.getMem_above (by omega) h1 h2)
  have kp : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ b.toNat) →
      (b.toNat < (Src + 40#64).toNat ∨ (Src + 40#64).toNat + 40 * (n - j) ≤ b.toNat) → m1.getMem b = M.getMem b :=
    fun b h1 h2 => k1 b h1 fun ho => by have := hin b ho; omega
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hhdr : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 → m1.getMem b = M.getMem b :=
    fun b h1 h2 => kp b (by rcases hown.1 with h | h <;> omega) (by omega)
  have hw : ∀ u o, j ≤ u → u < n → o ≤ 16 → o % 8 = 0 →
      m1.getMem (P + BitVec.ofNat 64 (40 * (u + 1)) + BitVec.ofNat 64 o) =
        M.getMem (P + BitVec.ofNat 64 (40 * u) + BitVec.ofNat 64 o) := fun u o hju hun ho ho8 => by
    have et : (P + BitVec.ofNat 64 (40 * (u + 1))).toNat = P.toNat + 40 * (u + 1) := toNat_add_ofNat (by omega)
    have eu : (P + BitVec.ofNat 64 (40 * u)).toNat = P.toNat + 40 * u := toNat_add_ofNat (by omega)
    refine Transcript.getMem_of_bytes ?_ ?_ fun k hk => ?_
    · rw [toNat_add_ofNat (by omega), et]; omega
    · rw [toNat_add_ofNat (by omega), eu]; omega
    · have e1 : P + BitVec.ofNat 64 (40 * (u + 1)) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
          Src + 40#64 + BitVec.ofNat 64 (40 * (u - j) + o + k) := BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), et]; omega), toNat_add_ofNat (by omega), et,
          toNat_add_ofNat (by omega), eD]; omega)
      have e2 : P + BitVec.ofNat 64 (40 * u) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
          Src + BitVec.ofNat 64 (40 * (u - j) + o + k) := BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), eu]; omega), toNat_add_ofNat (by omega), eu,
          toNat_add_ofNat (by omega), hSrc]; omega)
      rw [e1, e2]
      exact hcopy _ (by omega)
  refine ⟨m1', n1, hhdr _ (by omega) (by omega), (hhdr _ (by omega) (by omega)).trans hP,
    hhdr _ (by omega) (by omega), fun t ht htj => ?_, ?_, fun t ht htj => ?_, ?_⟩
  · have hT := hF.2
    rw [vecPtr_eq, vecLen_eq, hP, hn] at hT
    have et : (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t := toNat_add_ofNat (by omega)
    rcases Nat.lt_or_ge t j with htj' | htj'
    · refine vecT_keep (hT t (by omega)) n1 fun b h1 h2 => kp b (.inl ?_) (.inl ?_)
      · rw [et] at h2; omega
      · rw [et] at h2; omega
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have hV := hT u (by omega)
      have eu : (P + BitVec.ofNat 64 (40 * u)).toNat = P.toNat + 40 * u := toNat_add_ofNat (by omega)
      have hw : ∀ o, o ≤ 16 → o % 8 = 0 →
          m1.getMem (P + BitVec.ofNat 64 (40 * (u + 1)) + BitVec.ofNat 64 o) =
            M.getMem (P + BitVec.ofNat 64 (40 * u) + BitVec.ofNat 64 o) := fun o ho ho8 => by
        refine Transcript.getMem_of_bytes ?_ ?_ fun k hk => ?_
        · rw [toNat_add_ofNat (by omega), et]; omega
        · rw [toNat_add_ofNat (by omega), eu]; omega
        · have e1 : P + BitVec.ofNat 64 (40 * (u + 1)) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
              Src + 40#64 + BitVec.ofNat 64 (40 * (u - j) + o + k) := BitVec.eq_of_toNat_eq (by
            rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), et]; omega), toNat_add_ofNat (by omega), et,
              toNat_add_ofNat (by omega), eD]; omega)
          have e2 : P + BitVec.ofNat 64 (40 * u) + BitVec.ofNat 64 o + BitVec.ofNat 64 k =
              Src + BitVec.ofNat 64 (40 * (u - j) + o + k) := BitVec.eq_of_toNat_eq (by
            rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), eu]; omega), toNat_add_ofNat (by omega), eu,
              toNat_add_ofNat (by omega), hSrc]; omega)
          rw [e1, e2]
          exact hcopy _ (by omega)
      refine CloneFormsT.vecT_copy hV (Runtime.MemsetT.InWin.sub (Or.inl ⟨hP1, by omega⟩)
        (x := P + BitVec.ofNat 64 (40 * (u + 1))) (n := 40 * (M.getMem (regs .x10)).toNat) (by omega)
        (by omega)) (by omega) n1 ?_ ?_ ?_
      · simpa using hw 0 (by omega) (by omega)
      · exact hw 8 (by omega) (by omega)
      · exact hw 16 (by omega) (by omega)
  · have hlS := vecT_lt hC
    exact vecT_keep hC n1 fun b h1 h2 => kp b (.inr (by omega)) (.inr (by omega))
  · have hT := hFg
    unfold Ghost at hT
    rw [vecPtr_eq, vecLen_eq, hP, hn] at hT
    have et : (P + BitVec.ofNat 64 (40 * t)).toNat = P.toNat + 40 * t := toNat_add_ofNat (by omega)
    have et8 : (P + BitVec.ofNat 64 (40 * t) + 8#64).toNat = P.toNat + 40 * t + 8 := by
      rw [toNat_add_ofNat (by omega), et]
    rcases Nat.lt_or_ge t j with htj' | htj'
    · exact (hT t (by omega)).keep (kp _ (.inl (by omega)) (.inl (by omega))) (kp _ (.inl (by omega)) (.inl (by omega)))
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      exact (hT u (by omega)).copy (by simpa using hw u 0 (by omega) (by omega) (by omega) (by omega))
        (hw u 8 (by omega) (by omega) (by omega) (by omega))
  · have hlS := vecT_lt hC
    have e8 : (S + 8#64).toNat = S.toNat + 8 := toNat_add_ofNat (by omega)
    exact hCg.keep (kp _ (.inr (by omega)) (.inr (by omega))) (kp _ (.inr (by omega)) (.inr (by omega)))

set_option rv_sym.heap true in
/-- **The later terms moved one place up**, from instruction 104 (pc 208), the buffer with room: `memmove` of the
    terms from `j` to the length `n` one term up, then the new term's stores. -/
theorem move {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 144 + needM ≤ need) (hmv : MemmoveSpecT env p L.memmove.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {X22 X26 : Word}
    (h232 : ∀ (R : Reg → Word) (M : MachineState) (P n T : Word) (j : Nat),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x24 = P → R .x25 = n →
      R .x21 = T → R .x22 = X22 → R .x26 = X26 →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → VecT env M (regs .x10) 40 →
      M.getMem (regs .x10 + 8#64) = P → M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      GapT env M P n.toNat j → VecT env M (top + 18446744073709551488#64) 8 →
      GapF env m (regs .x10) M P n.toNat j → MonoAt env m (regs .x10) M (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩) :
    ∀ (R : Reg → Word) (M : MachineState) (n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → w.toNat ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      VecT env M (top + 18446744073709551488#64) 8 → Ghost env m (regs .x10) M →
      MonoAt env m (regs .x10) M (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩ := by
  intro R M n w k2 k18 k23 k25 k27 k21 k8 k22 k26 hw hM hkf hF hn hcap hC hFg hCg
  have hR := And.intro k2 (And.intro k18 (And.intro k23 (And.intro k25 (And.intro k27 (And.intro k21
    (And.intro k8 (And.intro k22 k26)))))))
  clear k2 k18 k23 k25 k27 k21 k8 k22 k26
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hlt := vecT_lt hF.1
  have hnl := hF.2
  rw [vecPtr_eq, vecLen_eq, hn] at hnl
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hF.1).resolve_left (by omega)
  have hcap63 := hF.1.2.1.2.2.2
  rw [rvCapAt_eq] at hcap63
  have e40 : (w <<< 5 + w <<< 3).toNat = 40 * w.toNat := sh40' (by omega)
  have eT : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)).toNat =
      (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat := by rw [BitVec.toNat_add, e40]; omega
  have eD : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 40#64).toNat =
      (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat + 40 := by rw [toNat_add_ofNat (by omega), eT]
  have eN : ((n - w) <<< 5 + (n - w) <<< 3).toNat = 40 * (n.toNat - w.toNat) := by
    rw [sh40' (by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hw)]; omega),
      BitVec.toNat_sub_of_le (BitVec.le_def.2 hw)]
  have hC' : True → VecT env M (top + 18446744073709551488#64) 8 := fun _ => hC
  have hFg' : True → Ghost env m (regs .x10) M := fun _ => hFg
  have hCg' : True → MonoAt env m (regs .x10) M (top + 18446744073709551488#64) := fun _ => hCg
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hnl' : True → TermsT env M (M.getMem (regs .x10 + 8#64)) n.toNat := fun _ => hnl
  have hA' : True → Args env m top regs := fun _ => hA
  have wa8 : inWindow (regs .x10 + 8#64) 8 = true := inWin_word hF.1.1 (by decide) hW1 this
  have ha8 : (regs .x10).toNat % 8 = 0 := hF.1.2.1.2.1
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  clear hC hF hM hkf hnl hA hFg hCg
  rv_introT hR
  rv_symT hp stop [232] with [hL] using [hmv]
  · exact wa8
  · -- no later terms: `j = n`
    rw [BitVec.le_def] at hc
    exact h232 _ _ _ n _ w.toNat rfl rfl rfl rfl rfl rfl rfl rfl eT hw (hM' trivial) (hkf' trivial) (hF' trivial).1 rfl
      hn hcap (fun t ht htj => hnl' trivial t (by omega)) (hC' trivial)
      (fun t ht htj => hFg' trivial t (by rw [vecLen_eq, hn]; omega)) (hCg' trivial)
  · exact fun h => absurd h (by decide)
  · rw [BitVec.lt_def] at hc
    right
    unfold OffStack
    rw [inWindow_iff, eD, eN, eT]
    omega
  · -- after the move
    rw [BitVec.lt_def] at hc
    have hwn : w.toNat < n.toNat := by omega
    obtain ⟨hm1, n1, g0, g8, g16, hgap, hC1, hgg, hCg1⟩ :=
      move_mem (Src := M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3))
      (j := w.toNat) (n := n.toNat) hstk (hA' trivial) (hM' trivial) (hkf' trivial) (hF' trivial) rfl (by rw [hn])
      hcap hwn eT (by rw [e128]; omega) (hC' trivial) hret1_14
      (fun b hb => by
        have h : DwordsOf (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3) + 40#64)
          ((n - w) <<< 5 + (n - w) <<< 3).toNat b := hb
        rwa [eN] at h) hret1_15 hret1_19 (by rw [← eN]; exact hret1_17)
      (hFg' trivial) (hCg' trivial)
    have hkf1 : KeptOrFresh env m m1 (regs .x10) := by
      have ep : vecPtr m1 (regs .x10) = vecPtr M (regs .x10) := g8
      have ec : vecCap m1 (regs .x10) = vecCap M (regs .x10) := by rw [vecCap_eq, vecCap_eq]; exact g0
      unfold KeptOrFresh; rw [ep, ec]; exact hkf' trivial
    have hV1 : VecT env m1 (regs .x10) 40 := by
      obtain ⟨w1, w2, w3⟩ := (hF' trivial).1
      refine ⟨w1, w2.keep (by rw [rvCapAt_eq]; exact g0) (by rw [rvPtrAt_eq]; exact g8) n1, ?_⟩
      rw [vecLen_eq, vecCap_eq, g16, g0]; rwa [vecLen_eq, vecCap_eq] at w3
    exact h232 _ _ _ n _ w.toNat rfl rfl rfl rfl rfl rfl rfl rfl eT hw hm1 hkf1 hV1 g8 (g16.trans hn)
      (by rw [g0]; exact hcap) hgap hC1 hgg hCg1

/-- **After the clone and the product**: `clone` writing at most its header at `S = top - 128`, `E::mul` nothing:
    `MemOk`, `self` (its header and terms) and the clone kept. -/
theorem after_cm {m M m1 m2 : MachineState} {top ret : Word} {regs : Reg → Word} {out1 : Word → Prop}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hA : Args env m top regs) (hM : MemOk env m top ret regs M)
    (hkf : KeptOrFresh env m M (regs .x10)) (hF : FormT env M (regs .x10))
    (hF1 : env.Frame (top + 18446744073709551472#64) out1 M m1)
    (hout1 : ∀ b, out1 b → InRange (top + 18446744073709551488#64) 24 b) (hS1 : env.Static m1)
    (hc1 : m1.code = M.code) (hC : VecT env m1 (top + 18446744073709551488#64) 8)
    (hF2 : env.Frame (top + 18446744073709551472#64) (fun _ => False) m1 m2) (hS2 : env.Static m2)
    (hc2 : m2.code = m1.code) (hFg : Ghost env m (regs .x10) M)
    (hCc : (m1.getMem (top + 18446744073709551488#64)).toNat = 0 ∨
      (env.next M).toNat ≤ (m1.getMem (top + 18446744073709551488#64 + 8#64)).toNat) :
    MemOk env m top ret regs m2 ∧ (env.next M).toNat ≤ (env.next m2).toNat ∧ KeptOrFresh env m m2 (regs .x10) ∧
      FormT env m2 (regs .x10) ∧ m2.getMem (regs .x10) = M.getMem (regs .x10) ∧
      m2.getMem (regs .x10 + 8#64) = M.getMem (regs .x10 + 8#64) ∧
      m2.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) ∧ VecT env m2 (top + 18446744073709551488#64) 8 ∧
      Ghost env m (regs .x10) m2 ∧ MonoAt env m (regs .x10) m2 (top + 18446744073709551488#64) := by
  have hlay := env.layout
  obtain ⟨-, hW, -, hx2, -, hown, -, -, -, -⟩ := id hA
  rw [hx2] at hown
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have hin1 : ∀ b, out1 b → top.toNat - 128 ≤ b.toNat ∧ b.toNat < top.toNat - 104 := fun b hb => by
    have h := hout1 b hb; unfold InRange at h; omega
  obtain ⟨m1', n1, k1⟩ := call_keep hlim hM hF1 hS1 hc1 (fun b hb => by
      have := hin1 b hb; exact ⟨.inl ⟨by omega, by omega⟩, .inl (by omega)⟩) (fun a h1 h2 => by
      rcases h1 with h1 | h1
      · exact hF1.getMem_below_next hnM h1 h2
      · exact hF1.getMem_above (by omega) h1 h2)
  obtain ⟨m2', n2, k2⟩ := call_keep hlim m1' hF2 hS2 hc2 (fun b hb => hb.elim) (fun a h1 h2 => by
      rcases h1 with h1 | h1
      · exact hF2.getMem_below_next hF1.2.1 h1 h2
      · exact hF2.getMem_above (by omega) h1 h2)
  have kp : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat) → m2.getMem b = M.getMem b :=
    fun b h => by
      rw [k2 b (by omega) id, k1 b (by omega) fun ho => by have := hin1 b ho; omega]
  have hlt := vecT_lt hF.1
  have hhdr : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 → m2.getMem b = M.getMem b :=
    fun b h1 h2 => kp b (by rcases hown.1 with h | h <;> omega)
  have hF2' : FormT env m2 (regs .x10) := hF.keep (by omega) hhdr fun b h1 h2 => kp b (.inl (by
    rcases hF.foot with h | ⟨-, h3, -⟩
    · omega
    · omega))
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have g0 := hhdr (regs .x10) (by omega) (by omega)
  have g8 := hhdr (regs .x10 + 8#64) (by omega) (by omega)
  have g16 := hhdr (regs .x10 + 16#64) (by omega) (by omega)
  refine ⟨m2', by omega, ?_, hF2', g0, g8, g16, ?_, ?_, ?_⟩
  · have ep : vecPtr m2 (regs .x10) = vecPtr M (regs .x10) := g8
    have ec : vecCap m2 (regs .x10) = vecCap M (regs .x10) := by rw [vecCap_eq, vecCap_eq]; exact g0
    unfold KeptOrFresh; rw [ep, ec]; exact hkf
  · exact vecT_keep hC n2 fun b h1 _ => k2 b (.inr (by omega)) id
  · unfold Ghost
    rw [vecPtr_eq, vecLen_eq, g8, g16]
    have hg := hFg
    unfold Ghost at hg
    rw [vecPtr_eq, vecLen_eq] at hg
    have := (env.next M).isLt
    rcases hF.foot with h0 | ⟨-, h3, -⟩
    · intro t ht; rw [vecLen_eq] at h0; omega
    · rw [vecPtr_eq, vecLen_eq] at h3
      exact hg.keep (by omega) fun b h1 h2 => kp b (.inl (by omega))
  · have hlS := vecT_lt hC
    have e8 : (top + 18446744073709551488#64 + 8#64).toNat = top.toNat - 128 + 8 := by
      rw [toNat_add_ofNat (by omega), e128]
    refine MonoAt.keep (M := m1) (MonoW.fresh ?_) (k2 _ (.inr (by omega)) id) (k2 _ (.inr (by omega)) id)
    rcases hCc with h | h
    · exact .inl h
    · exact .inr (by omega)

/-- **After `grow_one`**, `self`'s buffer full: the header's two words written, a fresh buffer with the terms'
    bytes: `MemOk`, `self` a `Form` with room, the clone kept. -/
theorem after_grow {m M m3 : MachineState} {top ret n : Word} {regs : Reg → Word} {out3 : Word → Prop}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hA : Args env m top regs) (hM : MemOk env m top ret regs M)
    (hF : FormT env M (regs .x10)) (hn : M.getMem (regs .x10 + 16#64) = n) (hcap : n = M.getMem (regs .x10))
    (hC : VecT env M (top + 18446744073709551488#64) 8)
    (hF3 : env.Frame (top + 18446744073709551472#64) out3 M m3)
    (hout3 : ∀ b, out3 b → b = regs .x10 ∨ b = regs .x10 + 8#64) (hS3 : env.Static m3) (hc3 : m3.code = M.code)
    (hg1 : (M.getMem (regs .x10)).toNat + 1 ≤ (m3.getMem (regs .x10)).toNat)
    (hg2 : env.Fresh M m3 (m3.getMem (regs .x10 + 8#64)) ((m3.getMem (regs .x10)).toNat * 40))
    (hg3 : ∀ k < (M.getMem (regs .x10)).toNat * 40, m3.getByte (m3.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 k) =
      M.getByte (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 k))
    (hRV : RawVecT env m3 (regs .x10) 40) (hFg : Ghost env m (regs .x10) M)
    (hCg : MonoAt env m (regs .x10) M (top + 18446744073709551488#64)) :
    MemOk env m top ret regs m3 ∧ KeptOrFresh env m m3 (regs .x10) ∧ FormT env m3 (regs .x10) ∧
      m3.getMem (regs .x10 + 16#64) = n ∧ n.toNat < (m3.getMem (regs .x10)).toNat ∧
      VecT env m3 (top + 18446744073709551488#64) 8 ∧ Ghost env m (regs .x10) m3 ∧
      MonoAt env m (regs .x10) m3 (top + 18446744073709551488#64) := by
  have hlay := env.layout
  obtain ⟨-, hW, -, hx2, -, hown, -, -, -, -⟩ := id hA
  rw [hx2] at hown
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hge := hW.next_ge
  have hlt := vecT_lt hF.1
  have e128 := CloneFormsT.es (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have hcn : n.toNat = (M.getMem (regs .x10)).toNat := by rw [hcap]
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hin3 : ∀ b, out3 b → (regs .x10).toNat ≤ b.toNat ∧ b.toNat < (regs .x10).toNat + 16 := fun b hb => by
    rcases hout3 b hb with h | h <;> rw [h] <;> omega
  obtain ⟨m3', n3, k3⟩ := call_keep hlim hM hF3 hS3 hc3 (fun b hb => by
      have := hin3 b hb
      exact ⟨Or.inr (Or.inr (Or.inr (.inl ⟨by omega, by omega⟩))), by rcases hown.1 with h | h <;> omega⟩)
    (fun a h1 h2 => by
      rcases h1 with h1 | h1
      · exact hF3.getMem_below_next (by omega) h1 h2
      · exact hF3.getMem_above (by omega) h1 h2)
  have g16 : m3.getMem (regs .x10 + 16#64) = n :=
    (k3 _ (by rcases hown.1 with h | h <;> omega) fun ho => by have := hin3 _ ho; omega).trans hn
  have hl := hF.1.2.2
  rw [vecLen_eq, vecCap_eq, hn, ← hcap] at hl
  have hterms := hF.2
  rw [vecPtr_eq, vecLen_eq, hn] at hterms
  obtain ⟨hf1, hf2⟩ := hg2
  have hnm3 := hM.2.1.1.trans (hF3.1)
  have hP3 : (m3.getMem (regs .x10 + 8#64)).toNat % 8 = 0 := by
    have h := hRV.2.2.1
    rw [rvCapAt_eq, rvPtrAt_eq] at h
    rcases h with h | ⟨-, -, h⟩
    · omega
    · exact h
  have hnx3 := m3'.2.1.2.1
  refine ⟨m3', .inr (by rw [vecPtr_eq]; omega), ⟨⟨hF.1.1, hRV, by rw [vecLen_eq, vecCap_eq, g16]; omega⟩, ?_⟩,
    g16, by omega, ?_, ?_, ?_⟩
  · rw [vecPtr_eq, vecLen_eq, g16]
    intro t ht
    have hV := hterms t ht
    have hP := hF.foot
    rw [vecLen_eq, vecPtr_eq, hn] at hP
    obtain ⟨hP1, hP2, hP8⟩ := hP.resolve_left (by omega)
    have et : (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
        (M.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by omega)
    have et3 : (m3.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
        (m3.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by omega)
    have hw : ∀ o, o ≤ 16 → o % 8 = 0 →
        m3.getMem (m3.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) =
          M.getMem (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := fun o ho ho8 => by
      refine Transcript.getMem_of_bytes ?_ ?_ fun k hk => ?_
      · rw [toNat_add_ofNat (by omega), et3]; omega
      · rw [toNat_add_ofNat (by omega), et]; omega
      · rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
          ← BitVec.ofNat_add]
        exact hg3 _ (by omega)
    refine CloneFormsT.vecT_copy hV (Or.inl ⟨by omega, by omega⟩) (by omega) (by omega) ?_ ?_ ?_
    · simpa using hw 0 (by omega) (by omega)
    · exact hw 8 (by omega) (by omega)
    · exact hw 16 (by omega) (by omega)
  · have hlS := vecT_lt hC
    exact vecT_keep hC (by omega) fun b h1 _ => k3 b (.inr (by omega)) fun ho => by
      have := hin3 b ho; rcases hown.1 with h | h <;> omega
  · unfold Ghost
    rw [vecPtr_eq, vecLen_eq, g16]
    intro t ht
    have hg := hFg
    unfold Ghost at hg
    rw [vecPtr_eq, vecLen_eq, hn] at hg
    have hP := hF.foot
    rw [vecLen_eq, vecPtr_eq, hn] at hP
    obtain ⟨hP1, hP2, hP8⟩ := hP.resolve_left (by omega)
    have et : (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
        (M.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by omega)
    have et3 : (m3.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
        (m3.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by omega)
    have hw : ∀ o, o ≤ 16 → o % 8 = 0 →
        m3.getMem (m3.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) =
          M.getMem (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 o) := fun o ho ho8 => by
      refine Transcript.getMem_of_bytes ?_ ?_ fun k hk => ?_
      · rw [toNat_add_ofNat (by omega), et3]; omega
      · rw [toNat_add_ofNat (by omega), et]; omega
      · rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
          ← BitVec.ofNat_add]
        exact hg3 _ (by omega)
    exact (hg t ht).copy (by simpa using hw 0 (by omega) (by omega)) (hw 8 (by omega) (by omega))
  · have hlS := vecT_lt hC
    have e8 : (top + 18446744073709551488#64 + 8#64).toNat = top.toNat - 128 + 8 := by
      rw [toNat_add_ofNat (by omega), e128]
    have kS : ∀ b : Word, top.toNat - 128 ≤ b.toNat → b.toNat < top.toNat - 104 → m3.getMem b = M.getMem b :=
      fun b h1 h2 => k3 b (.inr (by omega)) fun ho => by have := hin3 b ho; rcases hown.1 with h | h <;> omega
    exact hCg.keep (kS _ (by omega) (by omega)) (kS _ (by omega) (by omega))

/-! ## The insertion: the monomial cloned, the coefficient weighted, the buffer grown -/

set_option rv_sym.heap true in
/-- **The insertion**, from instruction 87 (pc 174), `other`'s term `o`'s monomial's length in `x12`: its clone at
    `top - 128`, the weighted coefficient, the buffer grown when full, then the move. -/
theorem ins {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needE needG : Nat} (hnC : 144 + needC ≤ need) (hnE : 144 + needE ≤ need)
    (hnG : 144 + needG ≤ need) (hcl : CloneCapSpecT env 8 p L.clone.idx needC)
    (hmul : Field.EMulT.specT env p L.mul.idx needE) (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {X22 X26 : Word}
    (h208 : ∀ (R : Reg → Word) (M : MachineState) (n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → w.toNat ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      VecT env M (top + 18446744073709551488#64) 8 → Ghost env m (regs .x10) M →
      MonoAt env m (regs .x10) M (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩) :
    ∀ (R : Reg → Word) (M : MachineState) (o n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = X22 → R .x26 = X26 → R .x12 = M.getMem (o + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o 8 → InWin env o 40 → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M o n w k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12 hw hM hkf hF hn ho hoW hFg
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k23 (And.intro k25 (And.intro k27 (And.intro k21
    (And.intro k8 (And.intro k22 (And.intro k26 k12)))))))))
  clear k2 k18 k19 k23 k25 k27 k21 k8 k22 k26 k12
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hbo := (vecT_buf ho).1
  rw [vecLen_eq, vecPtr_eq] at hbo
  have hlo := vecT_lt ho
  have hlt := vecT_lt hF.1
  have wo8 : inWindow (o + 8#64) 8 = true := inWin_word ho.1 (by decide) hW1 this
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word ho.1 (by decide) hW1 this
  have wo24 : inWindow (o + 24#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wo32 : inWindow (o + 32#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wa0 : inWindow (regs .x10) 8 = true := by simpa using inWin_word (k := 0) hF.1.1 (by decide) hW1 this
  have hao := ho.2.1.2.1
  have haa := hF.1.2.1.2.1
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have ho' : True → VecT env M o 8 := fun _ => ho
  have hA' : True → Args env m top regs := fun _ => hA
  have hFg' : True → Ghost env m (regs .x10) M := fun _ => hFg
  clear hM hkf hF ho hA hFg
  rv_introT hR
  rv_symT hp stop [208] with [hL] using [hcl, hmul, hgo]
  · exact wa0
  all_goals
    obtain ⟨hm2, n2, hkf2, hF2, g0, g8, g16, hC2, hg2, hCg2⟩ := after_cm hstk (hA' trivial) (hM' trivial) (hkf' trivial)
      (hF' trivial) hret1_14 (fun b hb => hb) hret1_15 hret1_25
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ hret2_14 hret2_15 hret2_18 (hFg' trivial) (by
        rw [vecCap_eq] at hret1_24
        rw [hret1_24]
        rcases hret1_23 with h | h
        · exact .inl h
        · exact .inr h.1)
    have hRV2 := hF2.1.2.1
    have hl2 := hF2.1.2.2
    rw [vecLen_eq, vecCap_eq, g16, hn, g0] at hl2
  · -- room: no growth
    have hne : n.toNat ≠ (M.getMem (regs .x10)).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h, g0]))
    exact h208 _ _ n w rfl rfl rfl rfl rfl rfl rfl rfl rfl hw hm2 hkf2 hF2 (g16.trans hn) (by rw [g0]; omega) hC2
      hg2 hCg2
  · obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA' trivial
    rw [hx2] at hown
    have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    simp only [Layouts.RawVecInner.byteSize]
    rcases hown.1 with h | h <;> omega
  · exact hRV2.2.2.1.live
  · exact hRV2.2.2.2
  · exact hRV2.1
  · exact hRV2.2.2.1
  · exact hRV2.2.2.2
  · -- full: after `grow_one`
    rw [rvCapAt_eq] at hret3_16 hret3_17 hret3_18
    obtain ⟨hm3, hkf3, hF3, g16', hlt3, hC3, hg3, hCg3⟩ := after_grow hstk (hA' trivial) hm2 hF2 (g16.trans hn)
      hc hC2 hret3_14 (fun b hb => by
        rcases hb with h | h
        · exact .inl (by rw [h, rvCapAt_eq]; rfl)
        · exact .inr h) hret3_15 hret3_23 hret3_16 hret3_17 hret3_18
      ⟨hret3_19, hret3_20, hret3_21, hret3_22⟩ hg2 hCg2
    exact h208 _ _ n w rfl rfl rfl rfl rfl rfl rfl rfl rfl hw hm3 hkf3 hF3 g16' hlt3 hC3 hg3 hCg3

/-! ## After the search: the term there equal, or the insertion -/

/-- **A call writing nothing** from the frame's bottom: `MemOk` and `self` kept, every word below `NEXT` or at or
    above `top - 144` kept. -/
theorem call0 {m M m1 : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hA : Args env m top regs) (hM : MemOk env m top ret regs M)
    (hkf : KeptOrFresh env m M (regs .x10)) (hF : FormT env M (regs .x10))
    (hF1 : env.Frame (top + 18446744073709551472#64) (fun _ => False) M m1) (hS1 : env.Static m1)
    (hc1 : m1.code = M.code) (hFg : Ghost env m (regs .x10) M) :
    MemOk env m top ret regs m1 ∧ (env.next M).toNat ≤ (env.next m1).toNat ∧ KeptOrFresh env m m1 (regs .x10) ∧
      FormT env m1 (regs .x10) ∧
      (∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ b.toNat) → m1.getMem b = M.getMem b) ∧
      Ghost env m (regs .x10) m1 := by
  have hlay := env.layout
  obtain ⟨-, hW, -, hx2, -, hown, -, -, -, -⟩ := id hA
  rw [hx2] at hown
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have e144 := CloneFormsT.es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  obtain ⟨m1', n1, k1⟩ := call_keep hlim hM hF1 hS1 hc1 (fun b hb => hb.elim) (fun a h1 h2 => by
      rcases h1 with h1 | h1
      · exact hF1.getMem_below_next hnM h1 h2
      · exact hF1.getMem_above (by omega) h1 h2)
  have kp : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ b.toNat) → m1.getMem b = M.getMem b :=
    fun b h => k1 b h id
  have hlt := vecT_lt hF.1
  have hhdr : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 → m1.getMem b = M.getMem b :=
    fun b h1 h2 => kp b (by rcases hown.1 with h | h <;> omega)
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hg1 : Ghost env m (regs .x10) m1 := by
    have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have g8 := hhdr (regs .x10 + 8#64) (by omega) (by omega)
    have g16 := hhdr (regs .x10 + 16#64) (by omega) (by omega)
    unfold Ghost
    rw [vecPtr_eq, vecLen_eq, g8, g16]
    have hg := hFg
    unfold Ghost at hg
    rw [vecPtr_eq, vecLen_eq] at hg
    have := (env.next M).isLt
    rcases hF.foot with h0 | ⟨-, h3, -⟩
    · intro t ht; rw [vecLen_eq] at h0; omega
    · rw [vecPtr_eq, vecLen_eq] at h3
      exact hg.keep (by omega) fun b h1 h2 => kp b (.inl (by omega))
  refine ⟨m1', n1, ?_, hF.keep n1 hhdr fun b h1 h2 => kp b (.inl (by
    rcases hF.foot with h | ⟨-, h3, -⟩
    · omega
    · omega)), kp, hg1⟩
  have ep : vecPtr m1 (regs .x10) = vecPtr M (regs .x10) := hhdr (regs .x10 + 8#64) (by omega) (by omega)
  have ec : vecCap m1 (regs .x10) = vecCap M (regs .x10) := by
    rw [vecCap_eq, vecCap_eq]; exact hhdr (regs .x10) (by omega) (by omega)
  unfold KeptOrFresh; rw [ep, ec]; exact hkf

/-- **The weighted coefficient added** to term `j` at `T = P + 40 j`, below the length: `MemOk`, `NEXT`, `self` a
    `Form`, its buffer kept. -/
theorem coef_mem {m M : MachineState} {top ret T v1 v2 : Word} {regs : Reg → Word} {j : Nat}
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hA : Args env m top regs) (hM : MemOk env m top ret regs M)
    (hkf : KeptOrFresh env m M (regs .x10)) (hF : FormT env M (regs .x10))
    (hT : T.toNat = (M.getMem (regs .x10 + 8#64)).toNat + 40 * j) (hj : j < (M.getMem (regs .x10 + 16#64)).toNat)
    (hFg : Ghost env m (regs .x10) M) :
    let M2 := (M.setMem (T + 24#64) v1).setMem (T + 32#64) v2
    MemOk env m top ret regs M2 ∧ env.next M2 = env.next M ∧ FormT env M2 (regs .x10) ∧
      KeptOrFresh env m M2 (regs .x10) ∧ M2.getMem (regs .x10 + 8#64) = M.getMem (regs .x10 + 8#64) ∧
      Ghost env m (regs .x10) M2 := by
  intro M2
  have hlay := env.layout
  have hha := hdr_apart hA hM hkf hF.1
  have hnM := hM.2.1.2.1
  have hlt := vecT_lt hF.1
  have hl := hF.1.2.2
  rw [vecLen_eq, vecCap_eq] at hl
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hF.1).resolve_left (by omega)
  replace hha : Apart (regs .x10) 24 (M.getMem (regs .x10 + 8#64)) (40 * (M.getMem (regs .x10)).toNat) := by
    rcases hha with h | h
    · omega
    · exact h
  unfold Apart at hha
  have hkf' : (M.getMem (regs .x10 + 8#64) = vecPtr m (regs .x10) ∧ M.getMem (regs .x10) = vecCap m (regs .x10)) ∨
      (env.next m).toNat ≤ (M.getMem (regs .x10 + 8#64)).toNat := by
    rw [← vecPtr_eq, ← vecCap_eq]; exact hkf
  have e24 : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (T + 32#64).toNat = T.toNat + 32 := toNat_add_ofNat (by omega)
  obtain ⟨m1, n1, k1⟩ := buf_store (b := T + 24#64) (v := v1) hlim hM hkf' (by omega) (by omega) hP2
  obtain ⟨m2, n2, k2⟩ := buf_store (b := T + 32#64) (v := v2) hlim m1 hkf' (by omega) (by omega)
    (by rw [n1]; exact hP2)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hN : env.next M2 = env.next M := by rw [n2, n1]
  have hk : ∀ x : Word, (x.toNat < T.toNat + 24 ∨ T.toNat + 40 ≤ x.toNat) → M2.getMem x = M.getMem x :=
    fun x h => by rw [k2 x (ne _ _ (by omega)), k1 x (ne _ _ (by omega))]
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hhdr : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat < (regs .x10).toNat + 24 → M2.getMem b = M.getMem b :=
    fun b h1 h2 => hk b (by omega)
  have g8 := hhdr (regs .x10 + 8#64) (by omega) (by omega)
  have g0 := hhdr (regs .x10) (by omega) (by omega)
  refine ⟨m2, hN, ⟨vecT_keep hF.1 (by rw [hN]) hhdr, ?_⟩, ?_, g8, ?_⟩
  · have hterms := hF.2
    rw [vecPtr_eq, vecLen_eq] at hterms ⊢
    rw [g8, hhdr _ (by omega) (by omega)]
    intro t ht
    have et : (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
        (M.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by omega)
    refine vecT_keep (hterms t ht) (by rw [hN]) fun x h1 h2 => hk x ?_
    rw [et] at h1 h2
    rcases Nat.lt_or_ge t j with h | h
    · omega
    · rcases Nat.lt_or_ge j t with h' | h'
      · omega
      · omega
  · have ep : vecPtr M2 (regs .x10) = vecPtr M (regs .x10) := g8
    have ec : vecCap M2 (regs .x10) = vecCap M (regs .x10) := by rw [vecCap_eq, vecCap_eq]; exact g0
    unfold KeptOrFresh; rw [ep, ec]; exact hkf
  · unfold Ghost
    have g16 := hhdr (regs .x10 + 16#64) (by omega) (by omega)
    rw [vecPtr_eq, vecLen_eq, g8, g16]
    have hg := hFg
    unfold Ghost at hg
    rw [vecPtr_eq, vecLen_eq] at hg
    intro t ht
    have et : (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
        (M.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by omega)
    have et8 : (M.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t) + 8#64).toNat =
        (M.getMem (regs .x10 + 8#64)).toNat + 40 * t + 8 := by rw [toNat_add_ofNat (by omega), et]
    exact (hg t ht).keep (hk _ (by omega)) (hk _ (by omega))

/-! ## The return -/

set_option rv_sym.heap true in
/-- **The return**, from instruction 162 (pc 324): the saved registers reloaded. -/
theorem exit {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) :
    ∀ R M, R .x2 = top + 18446744073709551472#64 → MemOk env m top ret regs M → FormT env M (regs .x10) →
      KeptOrFresh env m M (regs .x10) → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hM hF hkf hFg
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -⟩ := hA
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩, hF0, hS0, hc0⟩ := hM
  have := hW.nextAddr_ge
  rv_introT hR
  rv_symT hp
  · have h := hF.1.2.2
    rwa [vecLen_eq, vecCap_eq] at h
  · exact hF.2
  · rw [← vecPtr_eq, ← vecPtr_eq, ← vecCap_eq, ← vecCap_eq]; exact hkf
  · exact hFg

/-! ## The new term's stores -/

/-- **The outer loop's head** (25, pc 50) with `k + 1` of `other`'s terms left, from term `t` (`x19`). -/
def OInv (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x18 = regs .x10 ∧ R .x23 = 1#64 ∧ R .x24 = M.getMem (regs .x10 + 8#64) ∧
    (R .x22).toNat = (regs .x11).toNat + 40 * (regs .x12).toNat ∧
    ∃ t, t + k + 1 = (regs .x12).toNat ∧ (R .x19).toNat = (regs .x11).toNat + 40 * t ∧
      MemOk env m top ret regs M ∧ FormT env M (regs .x10) ∧ KeptOrFresh env m M (regs .x10) ∧
      Ghost env m (regs .x10) M

set_option rv_sym.heap true in
/-- **The new term's stores**, from instruction 116 (pc 232): the clone's header and the weighted coefficient at
    `T = P + 40 j`, the length one more, then the next of `other`'s terms (25) or the return. -/
theorem store {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {k t : Nat}
    (h50 : 0 < k → ∀ R M, OInv env m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩) :
    ∀ (R : Reg → Word) (M : MachineState) (P n T : Word) (j : Nat),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x23 = 1#64 → R .x24 = P → R .x25 = n →
      R .x21 = T → (R .x22).toNat = (regs .x11).toNat + 40 * (regs .x12).toNat →
      (R .x26).toNat = (regs .x11).toNat + 40 * (t + 1) → t + k + 1 = (regs .x12).toNat →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → VecT env M (regs .x10) 40 →
      M.getMem (regs .x10 + 8#64) = P → M.getMem (regs .x10 + 16#64) = n → n.toNat < (M.getMem (regs .x10)).toNat →
      GapT env M P n.toNat j → VecT env M (top + 18446744073709551488#64) 8 →
      GapF env m (regs .x10) M P n.toNat j → MonoAt env m (regs .x10) M (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R, M⟩ := by
  intro R M P n T j k2 k18 k23 k24 k25 k21 h22 h26 htk hT hj hM hkf hV hP hn hcap hgap hC hgg hCg
  have hR := And.intro k2 (And.intro k18 (And.intro k23 (And.intro k24 (And.intro k25 k21))))
  clear k2 k18 k23 k24 k25 k21
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hpre⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  obtain ⟨-, -, hbuf, hcap63⟩ := hV.2.1
  rw [rvCapAt_eq, rvPtrAt_eq, hP] at hbuf
  rw [rvCapAt_eq] at hcap63
  obtain ⟨hP1, hP2, hP8⟩ : 0x10000000 ≤ P.toNat ∧ P.toNat + 40 * (M.getMem (regs .x10)).toNat ≤ (env.next M).toNat ∧
      P.toNat % 8 = 0 := by
    rcases hbuf with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have e8 : (T + 8#64).toNat = T.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (T + 16#64).toNat = T.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have e32 : (T + 32#64).toNat = T.toNat + 32 := toNat_add_ofNat (by omega)
  have wa16 : inWindow (regs .x10 + 16#64) 8 = true := inWin_word hV.1 (by decide) hW1 this
  have ha8 : (regs .x10).toNat % 8 = 0 := hV.2.1.2.1
  have hlt := vecT_lt hV
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have s8 : top + 18446744073709551488#64 + 8#64 = top + 18446744073709551496#64 := by rw [BitVec.add_assoc]; rfl
  have s16 : top + 18446744073709551488#64 + 16#64 = top + 18446744073709551504#64 := by rw [BitVec.add_assoc]; rfl
  have htm := term_mem (S := top + 18446744073709551488#64) (v3 := R .x19) (v4 := R .x20) hstk hA hM hkf hV hP
    hcap hT hj hgap hC hgg hCg
  rw [s8, s16] at htm
  obtain ⟨m6, n6, g8, hF6, hkf6, hg6⟩ := htm
  have hex := exit hp hk hA
  have e1 : (n + 1#64).toNat = n.toNat + 1 := toNat_add_ofNat (by omega)
  clear hV hgap hC hM hkf hbuf hpre hA hk hgg hCg
  rv_introT hR
  rv_symT hp stop [50, 324]
  · have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h26, h22]; omega)) hc
      · exact h
    clear hc
    exact h50 hk0 _ _ ⟨rfl, rfl, rfl, g8.symm, h22, t + 1, by omega, h26, m6, hF6, hkf6, hg6⟩
  · exact hex _ _ rfl m6 hF6 hkf6 hg6

/-! ## After the search -/

set_option rv_sym.heap true in
/-- **A term at the index**, from instruction 58 (pc 116), the index `w` below the length: an equal monomial
    (`memcmp`) gets the weighted coefficient (`E::mul`), then the next of `other`'s terms (25) or the return; else
    the insertion (87). -/
theorem at116 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {k t : Nat} {o e : Word}
    (h50 : 0 < k → ∀ R M, OInv env m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩)
    (h174 : ∀ (R : Reg → Word) (M : MachineState) (o' n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o' → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = e → R .x26 = o + 40#64 →
      R .x12 = M.getMem (o' + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o' 8 → InWin env o' 40 → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M (w : Word), SKeep (top + 18446744073709551472#64) (regs .x10) o e (M.getMem (regs .x10 + 8#64))
        (M.getMem (regs .x10 + 16#64)) R → R .x27 = w → R .x26 = o + 40#64 → R .x21 = w <<< 3 → R .x8 = w <<< 5 →
      w.toNat < (M.getMem (regs .x10 + 16#64)).toNat →
      o.toNat = (regs .x11).toNat + 40 * t → t + k + 1 = (regs .x12).toNat →
      e.toNat = (regs .x11).toNat + 40 * (regs .x12).toNat → MemOk env m top ret regs M →
      FormT env M (regs .x10) → KeptOrFresh env m M (regs .x10) → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩ := by
  intro R M w ⟨k2, k18, k19, k22, k23, k24, k25⟩ k27 k26 k21 k8 hw ho htk he hM hF hkf hFg
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 (And.intro k25
    (And.intro k27 (And.intro k26 (And.intro k21 k8)))))))))
  clear k2 k18 k19 k22 k23 k24 k25 k27 k26 k21 k8
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, hsrc, -, -, -⟩ := id hA
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hcM : M.code = m.code := hM.2.2.2
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hS : env.Static M := hM.2.2.1
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hoe : o = regs .x11 + BitVec.ofNat 64 (40 * t) := BitVec.eq_of_toNat_eq (by rw [ho, toNat_add_ofNat (by omega)])
  have hVo : VecT env M o 8 := hoe ▸ oth_terms hA hM t (by omega)
  have hoW : InWin env o 40 := .inl ⟨by omega, by omega⟩
  have hlo := vecT_lt hVo
  have wo8 : inWindow (o + 8#64) 8 = true := inWin_word hVo.1 (by decide) hW1 this
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word hVo.1 (by decide) hW1 this
  have wo24 : inWindow (o + 24#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have wo32 : inWindow (o + 32#64) 8 = true := inWin_word hoW (by decide) hW1 this
  have hao := hVo.2.1.2.1
  have hlt := vecT_lt hF.1
  have hl := hF.1.2.2
  rw [vecLen_eq, vecCap_eq] at hl
  have hn40 : 40 * (M.getMem (regs .x10 + 16#64)).toNat < 2 ^ 64 := by
    have := hF.1.2.1.2.2.2; rw [rvCapAt_eq] at this; omega
  have hterms := hF.2
  rw [vecPtr_eq, vecLen_eq] at hterms
  have hT := termT hterms hw hn40
  have e40 := sh40' (x := w) (by omega)
  obtain ⟨hP1, hP2, hP8⟩ := (buf_foot hF.1).resolve_left (by omega)
  have eT : (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)).toNat =
      (M.getMem (regs .x10 + 8#64)).toNat + 40 * w.toNat := by rw [BitVec.toNat_add, e40]; omega
  have hTW : InWin env (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) 40 := .inl ⟨by omega, by omega⟩
  have hTl := vecT_lt hT
  have wT8 := inWin_word (k := 8) hT.1 (by decide) hW1 this
  have wT16 := inWin_word (k := 16) hT.1 (by decide) hW1 this
  have wT24 := inWin_word (k := 24) hTW (by decide) hW1 this
  have wT32 := inWin_word (k := 32) hTW (by decide) hW1 this
  have hTa := hT.2.1.2.1
  obtain ⟨hb1, -, -⟩ := vecT_buf hT
  rw [vecLen_eq, vecPtr_eq] at hb1
  obtain ⟨hb2, -, -⟩ := vecT_buf hVo
  rw [vecLen_eq, vecPtr_eq] at hb2
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have hVo' : True → VecT env M o 8 := fun _ => hVo
  have hA' : True → Args env m top regs := fun _ => hA
  have hFg' : True → Ghost env m (regs .x10) M := fun _ => hFg
  have hT' : True → VecT env M (M.getMem (regs .x10 + 8#64) + (w <<< 5 + w <<< 3)) 8 := fun _ => hT
  have hlo8 : (M.getMem (o + 16#64)).toNat * 8 < 2 ^ 63 := by
    have h1 := (vecT_buf hVo).2
    rw [vecLen_eq, vecCap_eq] at h1
    have h2 := hVo.2.1.2.2.2
    rw [rvCapAt_eq] at h2
    omega
  have hoN : o.toNat + 40 ≤ (env.next M).toNat := by omega
  have haN : (regs .x10 + 16#64).toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ (regs .x10 + 16#64).toNat := by
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA
    rw [hx2] at hown
    rw [toNat_add_ofNat (by omega)]
    rcases hown.1 with h | h <;> omega
  have haN8 : (regs .x10 + 8#64).toNat < (env.next M).toNat ∨ top.toNat - 144 ≤ (regs .x10 + 8#64).toNat := by
    obtain ⟨-, -, -, hx2, -, hown, -⟩ := hA
    rw [hx2] at hown
    rw [toNat_add_ofNat (by omega)]
    rcases hown.1 with h | h <;> omega
  have e40o : (o + 40#64).toNat = (regs .x11).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have hb1' := fun (_ : True) => hb1
  have hb2' := fun (_ : True) => hb2
  have hoW' := fun (_ : True) => hoW
  have hTW' := fun (_ : True) => hTW
  clear hM hkf hF hVo hA hsrc hterms hT hb1 hb2 hoW hTW hsrc' hFg
  rv_introT hR
  rv_symT hp stop [174, 50, 324] with [hL] using [hcmp, hmul]
  · exact wo16
  · -- lengths differ: the insertion
    exact h174 _ _ o (M.getMem (regs .x10 + 16#64)) w rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
      (hM' trivial) (hkf' trivial) (hF' trivial) rfl (hVo' trivial) (hoW' trivial) (hFg' trivial)
  · exact wo8
  · -- `memcmp`'s two strings, each in its buffer
    rw [hc]
    have h8 : (M.getMem (o + 16#64) <<< 3).toNat = (M.getMem (o + 16#64)).toNat * 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [h8]
    have hb1 := hb1' trivial
    rw [hc] at hb1
    have hb2 := hb2' trivial
    rcases Nat.eq_zero_or_pos (M.getMem (o + 16#64)).toNat with h0 | h0
    · left; omega
    · right
      rcases hb1 with h | ⟨h1, h2, -⟩
      · omega
      rcases hb2 with h | ⟨h3, h4, -⟩
      · omega
      unfold Env.Live at h2 h4
      exact ⟨.inl ⟨h1, by omega⟩, .inl ⟨h3, by omega⟩⟩
  · -- the monomials differ: the insertion
    obtain ⟨hm1, n1, hkf1, hF1, k1, hg1⟩ := call0 hstk (hA' trivial) (hM' trivial) (hkf' trivial) (hF' trivial)
      hret1_14 hret1_15 hret1_17 (hFg' trivial)
    have go := k1 (o + 16#64) (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
    exact h174 _ _ o (M.getMem (regs .x10 + 16#64)) w rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by rw [go]; exact hc_1) (by omega) hm1 hkf1 hF1 (k1 _ haN)
      (vecT_keep (hVo' trivial) n1 fun b _ h2 => k1 b (.inl (by omega))) (hoW' trivial) hg1
  · exact wo24
  · exact wo32
  all_goals
    obtain ⟨hm1, n1, hkf1, hF1, k1, hg1⟩ := call0 hstk (hA' trivial) (hM' trivial) (hkf' trivial) (hF' trivial)
      hret1_14 hret1_15 hret1_17 (hFg' trivial)
    obtain ⟨hm2, n2, hkf2, hF2, k2, hg2⟩ := call0 hstk (hA' trivial) hm1 hkf1 hF1 hret2_14 hret2_15 hret2_18 hg1
    have g8 : m2.getMem (regs .x10 + 8#64) = M.getMem (regs .x10 + 8#64) :=
      (k2 _ (haN8.imp (fun h => by omega) id)).trans (k1 _ haN8)
    have g16 : m2.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) :=
      (k2 _ (haN.imp (fun h => by omega) id)).trans (k1 _ haN)
    obtain ⟨hm3, -, hF3, hkf3, g8', hg3⟩ := coef_mem (j := w.toNat) hstk (hA' trivial) hm2 hkf2 hF2
      (by rw [g8]; exact eT) (by rw [g16]; exact hw) hg2
  · -- equal: the coefficient added, then the next of `other`'s terms
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e40o, he]; omega)) hc
      · exact h
    exact h50 hk0 _ _ ⟨rfl, rfl, rfl, (g8'.trans g8).symm, he, t + 1, by omega, e40o, hm3, hF3, hkf3, hg3⟩
  · -- the last of `other`'s terms: the return
    exact exit hp hk (hA' trivial) _ _ rfl hm3 hF3 hkf3 hg3

set_option rv_sym.heap true in
/-- **After the search**, from instruction 54 (pc 108), the index `x27` at most the length: a term there (58), or
    the insertion (87). -/
theorem at108 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hA : Args env m top regs) {k t : Nat} {o e : Word}
    (h116 : ∀ R M (w : Word), SKeep (top + 18446744073709551472#64) (regs .x10) o e (M.getMem (regs .x10 + 8#64))
        (M.getMem (regs .x10 + 16#64)) R → R .x27 = w → R .x26 = o + 40#64 → R .x21 = w <<< 3 → R .x8 = w <<< 5 →
      w.toNat < (M.getMem (regs .x10 + 16#64)).toNat →
      o.toNat = (regs .x11).toNat + 40 * t → t + k + 1 = (regs .x12).toNat →
      e.toNat = (regs .x11).toNat + 40 * (regs .x12).toNat → MemOk env m top ret regs M →
      FormT env M (regs .x10) → KeptOrFresh env m M (regs .x10) → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, M⟩)
    (h174 : ∀ (R : Reg → Word) (M : MachineState) (o' n w : Word),
      R .x2 = top + 18446744073709551472#64 → R .x18 = regs .x10 → R .x19 = o' → R .x23 = 1#64 → R .x25 = n →
      R .x27 = w → R .x21 = w <<< 3 → R .x8 = w <<< 5 → R .x22 = e → R .x26 = o + 40#64 →
      R .x12 = M.getMem (o' + 16#64) →
      w.toNat ≤ n.toNat → MemOk env m top ret regs M → KeptOrFresh env m M (regs .x10) → FormT env M (regs .x10) →
      M.getMem (regs .x10 + 16#64) = n → VecT env M o' 8 → InWin env o' 40 → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SKeep (top + 18446744073709551472#64) (regs .x10) o e (M.getMem (regs .x10 + 8#64))
        (M.getMem (regs .x10 + 16#64)) R → (R .x27).toNat ≤ (M.getMem (regs .x10 + 16#64)).toNat →
      o.toNat = (regs .x11).toNat + 40 * t → t + k + 1 = (regs .x12).toNat →
      e.toNat = (regs .x11).toNat + 40 * (regs .x12).toNat → MemOk env m top ret regs M →
      FormT env M (regs .x10) → KeptOrFresh env m M (regs .x10) → Ghost env m (regs .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hK h27 ho htk he hM hF hkf hFg
  obtain ⟨k2, k18, k19, k22, k23, k24, k25⟩ := hK
  have hR := And.intro k2 (And.intro k18 (And.intro k19 (And.intro k22 (And.intro k23 (And.intro k24 k25)))))
  clear k2 k18 k19 k22 k23 k24 k25
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, -, -, -, hsrc, -, -, -⟩ := id hA
  have hlt := vecT_lt hF.1
  have hl := hF.1.2.2
  rw [vecLen_eq, vecCap_eq] at hl
  obtain ⟨hl', -⟩ := And.intro hl hl
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hW1 := hW.heapEnd_le
  have hna := hW.nextAddr_ge
  have hoe : o = regs .x11 + BitVec.ofNat 64 (40 * t) := BitVec.eq_of_toNat_eq (by rw [ho, toNat_add_ofNat (by omega)])
  have hVo : VecT env M o 8 := hoe ▸ oth_terms hA hM t (by omega)
  have hoW : InWin env o 40 := .inl ⟨by omega, by have := hM.2.1.1; have := hM.2.1.2.1; omega⟩
  have hlo := vecT_lt hVo
  have wo16 : inWindow (o + 16#64) 8 = true := inWin_word hVo.1 (by decide) hW1 hna
  have hao := hVo.2.1.2.1
  have hM' : True → MemOk env m top ret regs M := fun _ => hM
  have hkf' : True → KeptOrFresh env m M (regs .x10) := fun _ => hkf
  have hF' : True → FormT env M (regs .x10) := fun _ => hF
  have hVo' : True → VecT env M o 8 := fun _ => hVo
  have hA' : True → Args env m top regs := fun _ => hA
  have hFg' : True → Ghost env m (regs .x10) M := fun _ => hFg
  clear hM hkf hF hVo hA hsrc hFg
  rv_introT hR
  rv_symT hp stop [116, 174]
  · -- the index at the length: the insertion
    rw [BitVec.le_def] at hc
    exact h174 _ _ o (M.getMem (regs .x10 + 16#64)) (R .x27) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (hM' trivial) (hkf' trivial) (hF' trivial) rfl (hVo' trivial) hoW (hFg' trivial)
  · rw [BitVec.lt_def] at hc
    exact h116 _ _ (R .x27) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl hc ho htk he (hM' trivial)
      (hF' trivial) (hkf' trivial) (hFg' trivial)

/-! ## The outer loop: one of `other`'s terms -/

set_option rv_sym.heap true in
/-- **The outer loop**, from its head (25, pc 50) to the return. -/
theorem outer {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    (hcl : CloneCapSpecT env 8 p L.clone.idx needC) (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hmv : MemmoveSpecT env p L.memmove.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) :
    ∀ k R M, OInv env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInv env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have h50 : 0 < k → ∀ R M, OInv env m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := fun hk0 R' M' h => ih (k - 1) R' M'
    (by omega) h
  obtain ⟨h2, h18, h23, h24, h22, t, htk, h19, hM, hF, hkf, hFg⟩ := hI
  obtain ⟨hstk, hW, -, -, -, -, hsrc, -, -, -⟩ := id hA
  have hsrc' : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨h1, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have hnm := hM.2.1.1
  have hnx := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hoe : R .x19 = regs .x11 + BitVec.ofNat 64 (40 * t) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have hVo : VecT env M (R .x19) 8 := hoe ▸ oth_terms hA hM t (by omega)
  have e40o : (R .x19 + 40#64).toNat = (regs .x11).toNat + 40 * (t + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  have hstore := store hp hk hA (k := k) (t := t) h50
  have h232 : ∀ (R' : Reg → Word) (M' : MachineState) (P n T : Word) (j : Nat),
      R' .x2 = top + 18446744073709551472#64 → R' .x18 = regs .x10 → R' .x23 = 1#64 → R' .x24 = P → R' .x25 = n →
      R' .x21 = T → R' .x22 = R .x22 → R' .x26 = R .x19 + 40#64 →
      T.toNat = P.toNat + 40 * j → j ≤ n.toNat →
      MemOk env m top ret regs M' → KeptOrFresh env m M' (regs .x10) → VecT env M' (regs .x10) 40 →
      M'.getMem (regs .x10 + 8#64) = P → M'.getMem (regs .x10 + 16#64) = n → n.toNat < (M'.getMem (regs .x10)).toNat →
      GapT env M' P n.toNat j → VecT env M' (top + 18446744073709551488#64) 8 →
      GapF env m (regs .x10) M' P n.toNat j → MonoAt env m (regs .x10) M' (top + 18446744073709551488#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, R', M'⟩ :=
    fun R' M' P n T j k2 k18 k23 k24 k25 k21 k22 k26 hT hj hM' hkf' hV hP hn hcap hgap hC hgg hCg =>
      hstore R' M' P n T j k2 k18 k23 k24 k25 k21 (by rw [k22]; exact h22) (by rw [k26]; exact e40o) htk hT hj hM'
        hkf' hV hP hn hcap hgap hC hgg hCg
  have h208 := move hp hL hnV hmv hneed hA h232
  have h174 := ins hp hL hnC hnE hnG hcl hmul hgo hstop hneed hA h208
  have h116 := at116 hp hL hnM hnE hcmp hmul hk hneed hA (t := t) (o := R .x19) (e := R .x22) h50 h174
  have h108 := at108 hp hA (k := k) (t := t) (o := R .x19) (e := R .x22) h116 h174
  exact search hp (by omega) hW1 hW.nextAddr_ge hF hVo
    (fun R' hK h27 => h108 R' M hK h27 h19 htk h22 hM hF hkf hFg) R h2 h18 rfl rfl h23 h24

/-! ## The entry -/

set_option rv_sym.heap true in
/-- **`Form::add_scaled` is total**, with 144 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needE needC needG needV : Nat} (hnM : 144 + needM ≤ need) (hnE : 144 + needE ≤ need)
    (hnC : 144 + needC ≤ need) (hnG : 144 + needG ≤ need) (hnV : 144 + needV ≤ need)
    (hcmp : MemcmpSpecT env p L.memcmp.idx needM) (hmul : Field.EMulT.specT env p L.mul.idx needE)
    (hcl : CloneCapSpecT env 8 p L.clone.idx needC) (hgo : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hmv : MemmoveSpecT env p L.memmove.idx needV) : SpecT env p i need := by
  rv_autoT hp stop [50, 324] with [hL]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    obtain ⟨hM0, hn0, hk0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    have hA : Args env m top regs := ⟨hlim, hpre_20, hpre_19, hpre_2, ⟨⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩,
      hpre_11⟩, hpre_12⟩, ⟨hpre_13, hpre_14⟩, hpre_15, hpre_16, hpre_17, hpre_18⟩
    have hF : FormT env m (regs .x10) := ⟨⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩, hpre_12⟩
    rw [hpre_2] at hpre_13
    have hkeep : ∀ b : Word, b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat →
        (saved m top ret regs).getMem b = m.getMem b := fun b h => hk0 b (by have := hpre_20.heapEnd_le; omega)
    have hF0 : FormT env (saved m top ret regs) (regs .x10) := hF.keep (by rw [hn0])
      (fun b h1 h2 => hkeep b (by rcases hpre_13 with h | h <;> omega)) fun b h1 h2 => hkeep b (.inl (by
        rcases hF.foot with h | ⟨-, h3, -⟩
        · omega
        · omega))
    have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have g8 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      hkeep _ (by rcases hpre_13 with h | h <;> omega)
    have g0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      hkeep _ (by rcases hpre_13 with h | h <;> omega)
    have hkf0 : KeptOrFresh env m (saved m top ret regs) (regs .x10) := .inl ⟨g8, by rw [vecCap_eq, vecCap_eq, g0]⟩
    have hg0 : Ghost env m (regs .x10) (saved m top ret regs) := by
      have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
      unfold Ghost
      rw [vecPtr_eq, vecLen_eq, g8, hkeep _ (by rcases hpre_13 with h | h <;> omega)]
      intro t ht
      have he := monoAt_entry (env := env) (m := m) (a := regs .x10) (t := t) (by rw [vecLen_eq]; exact ht)
      rw [vecPtr_eq] at he
      rcases hF.foot with h0 | ⟨-, h3, -⟩
      · rw [vecLen_eq] at h0; omega
      · rw [vecPtr_eq, vecLen_eq] at h3
        have et : (m.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t)).toNat =
            (m.getMem (regs .x10 + 8#64)).toNat + 40 * t := toNat_add_ofNat (by have := (env.next m).isLt; omega)
        have et8 : (m.getMem (regs .x10 + 8#64) + BitVec.ofNat 64 (40 * t) + 8#64).toNat =
            (m.getMem (regs .x10 + 8#64)).toNat + 40 * t + 8 := by
          rw [toNat_add_ofNat (by have := (env.next m).isLt; omega), et]
        exact he.keep (hkeep _ (.inl (by omega))) (hkeep _ (.inl (by omega)))
    simp only [saved] at hM0 hF0 hkf0 g8 hg0
  · -- no terms in `other`
    exact exit hp hk hA _ _ rfl hM0 hF0 hkf0 hg0
  · -- into the outer loop
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hp1, hp2⟩ : (regs .x11).toNat ≥ 0x10000000 ∧ (regs .x11).toNat + 40 * (regs .x12).toNat ≤
        (env.next m).toNat := by
      rcases hpre_15 with h | ⟨h1, h2, -⟩
      · omega
      · unfold Env.Live at h2; omega
    have e40 := sh40' (x := regs .x12) (by omega)
    exact outer hp hL hnM hnE hnC hnG hnV hcmp hmul hcl hgo hmv hk hstop hpre_3 hA ((regs .x12).toNat - 1) _ _
      ⟨rfl, rfl, rfl, g8.symm, by simp only [Tactic.rf]; rw [BitVec.toNat_add, e40]; omega, 0, by omega,
        by simp only [Tactic.rf]; omega, hM0, hF0, hkf0, hg0⟩

end Rv64mc.Proof.Layout.AddScaledFreshT

/-- info: 'Rv64mc.Proof.Layout.AddScaledFreshT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.AddScaledFreshT.total
