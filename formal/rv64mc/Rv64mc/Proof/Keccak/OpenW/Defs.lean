/-
  Rv64mc.Proof.Keccak.OpenW.Defs

  The functional total contract of `keccak::open` (`FnT`: `OpenT.PreT` and `Open.Pre` to `OpenT.PostT` and
  `Open.Post`), its windowed partial form (`specW`, `ofT`), and the values its parts carry beside `OpenT`'s
  invariants: the transcript, the slot's challenges and the final claim (`VS`), the row at `sp + 0xa8` (`RowAt`), the
  three lists the loops read (`VLoop`: the segments' `eq`, the slots' `eq`, the claim's weights). Keep lemmas: the
  claim from the entry (`claimAt_keep`), and what a call writing only the frame keeps (`keep_hi`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `VO`, `FstW`, `RowAt`, `VS`, `VLoop`, `LaneJ`, `X19`
  * `S90W`, `RetW`, `S182W`, `F326V`, `OInvW`, `MInvW`, `MAW`, `M262W`, `IInvW`, `ILW`, `IXW`

  ## Main results

  * `ofT`, `claimAt_keep`, `keep_hi`, `tr_hi`, `muW_hi`, `rowAt_keep`, `rowAt_set`, `rowAt_get`
-/

import Rv64mc.Proof.Keccak.OpenT
import Rv64mc.Proof.Keccak.OpenW.Model
import Rv64mc.Proof.Keccak.VerifyLayerW.RunB
import Rv64mc.Spec.Keccak.Open
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Proof.Runtime.VecReprT (VecT)

/-- The functional precondition: the safety one and the first contract's. -/
def PreF (env : Env) (t : Model.TState) (c : KeccakClaim) (v : E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Keccak.Open.Pre env t c v regs m

/-- The functional postcondition: the safety one and the first contract's. -/
def PostF (env : Env) (t : Model.TState) (c : KeccakClaim) (v : E) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ Spec.Keccak.Open.Post env t c v regs m r' m'

/-- **The functional total contract of `keccak::open`**, for every transcript state, claim and value. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c v, HoldsT env p i need (PreF env t c v) (PostF env t c v) Out AbortStop

/-- **The windowed partial contract** under `FnT`'s precondition: `Open.Post`. -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c v, HoldsW env p i need (PreF env t c v) (Spec.Keccak.Open.Post env t c v) Out

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun t c v => ((h t c v).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩)
    (fun _ _ _ _ h => h)

/-- The run the contract is about, at the entry's registers. -/
abbrev VO (regs : Reg → Word) (c : KeccakClaim) (v : E) : Model.TM (List E × List E × E) :=
  Model.openRust (Spec.Keccak.Open.shapeOf regs) c (regs .x15).toNat (regs .x16).toNat v

/-- The slot's bits the code computes, `shape.slot_bits()`. -/
abbrev sbOf (regs : Reg → Word) : Nat := (Spec.Keccak.Open.shapeOf regs).slotBits

/-- The segments' `eq` the code computes: `eq_kernel(&claim.point[pack_bits..])`. -/
abbrev segsOf (regs : Reg → Word) (c : KeccakClaim) : List E :=
  Model.eqKernelRust (c.point.drop (Spec.Keccak.Open.shapeOf regs).packBits)

/-- `first` (`a5`) saved at `sp + 0x60`. -/
def FstW (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550416#64) = regs .x15

/-- **The row at `sp + 0xa8`** (`top - 1128`): `64` `E`s. -/
def RowAt (top : Word) (M : MachineState) (row : List E) : Prop :=
  EListAt M (top + 18446744073709550488#64) (row.map Model.limbs) ∧ row.length = 64

/-- **What is carried from the slot's `eq_kernel` to the return**: the transcript at `t'`, the slot's challenges a
    vector at `sp + 0x20` (`top - 1264`), the final claim `v'` at `sp + 0x18`, `sp + 0x10`, `first` at `sp + 0x60`. -/
def VS (env : Env) (top : Word) (regs : Reg → Word) (slot : List E) (v' : E) (t' : Model.TState)
    (M : MachineState) : Prop :=
  TranscriptAt env M (regs .x11) t' ∧ MuW env M (top + 18446744073709550352#64) slot ∧
    M.getMem (top + 18446744073709550344#64) = (Model.limbs v').1 ∧
    M.getMem (top + 18446744073709550336#64) = (Model.limbs v').2 ∧ FstW top regs M

/-- **The lists the loops read**, allocated: the segments' `eq` `S` (pointer at `sp + 0x40`, length at `sp + 0x50`),
    the slots' `eq` `Z` (pointer `s4`, length `s6`), the claim's weights `W` (pointer at `sp + 0x48`, length at
    `sp + 0x58`). -/
def VLoop (env : Env) (top : Word) (S Z W : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  (EListAt M (M.getMem (top + 18446744073709550384#64)) (S.map Model.limbs) ∧
      M.getMem (top + 18446744073709550400#64) = BitVec.ofNat 64 S.length ∧
      env.Live M (M.getMem (top + 18446744073709550384#64)) (16 * S.length)) ∧
    (EListAt M (R .x20) (Z.map Model.limbs) ∧ R .x22 = BitVec.ofNat 64 Z.length ∧
      env.Live M (R .x20) (16 * Z.length)) ∧
    (EListAt M (M.getMem (top + 18446744073709550392#64)) (W.map Model.limbs) ∧
      M.getMem (top + 18446744073709550408#64) = BitVec.ofNat 64 W.length ∧
      env.Live M (M.getMem (top + 18446744073709550392#64)) (16 * W.length))

/-- **A call writing only the frame keeps the heap and everything from `top` on**: its stack top at most `top`, what
    it writes in the `1296` bytes below `top`. -/
theorem keep_hi {env : Env} {M X : MachineState} {top sp : Word} {out' : Word → Prop}
    (hf : env.Frame sp out' M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hout : ∀ a, out' a → top.toNat - 1296 ≤ a.toNat ∧ a.toNat < top.toNat) :
    ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → X.getMem b = M.getMem b := by
  have hlay := env.layout
  have hx := hf.2.1
  intro b hb
  refine hf.2.2 b fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · rw [hw] at hb; omega
  · have := hout b hw; omega

/-- **The transcript kept by a call writing only the frame** (`keep_hi`), the transcript and its proof safe from
    `top`. -/
theorem tr_hi {env : Env} {M X : MachineState} {top a : Word} {t : Model.TState} (ht : TranscriptAt env M a t)
    (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hta : top.toNat ≤ a.toNat) (hq : ProofSafe env M top a)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → X.getMem b = M.getMem b) :
    TranscriptAt env X a t :=
  VerifyLayerW.tr_keep ht ha hta hq hn hk

/-- **A vector of `E`s at a frame word kept** by a memory agreeing below `NEXT` and on its header. -/
theorem muW_hi {env : Env} {M X : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs)
    (ha : a.toNat + 24 < 2 ^ 64) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hh : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hd : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → X.getMem b = M.getMem b) : MuW env X a xs :=
  muW_keep h ha hn fun b hb => hb.elim (hh b) fun h => hd b h.1 h.2

/-- **The claim is kept** from the entry: its words by `claim_rd`, its vectors' buffers, allocated before the entry,
    by the frame (the result and the transcript in the caller's frame). -/
theorem claimAt_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c : KeccakClaim}
    (hCA : ClaimAt env m (regs .x14) c) (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) : ClaimAt env M (regs .x14) c := by
  have hlC := hC.cC.1.lt
  have hf := hB.1.1
  have hn := hf.1
  have hlay := env.layout
  have hbuf : ∀ {ptr : Word} {n : Nat}, env.Live m ptr n → Keeps m M ptr n := fun {ptr n} hl b hb => hf.2.2 b
    fun hw => by
      unfold Env.Live at hl; unfold InRange at hb
      have := hf.2.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hb; omega
      · simp only [Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize] at hw
        rcases hw with hw | hw | hw
        · omega
        · omega
        · rw [hw] at hb
          have : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat =
            (regs .x11).toNat + 336 := toNat_add_ofNat (by
              have := hC.tO.1.2; simp only [Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at this ⊢
              omega)
          omega
  have rd : ∀ (x : Word) (j : Nat), x.toNat + j + 8 ≤ (regs .x14).toNat + 88 → (regs .x14).toNat ≤ x.toNat →
      M.getMem (x + BitVec.ofNat 64 j) = m.getMem (x + BitVec.ofNat 64 j) := fun x j h1 h2 =>
    claim_rd hB hC hlim (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hvec : ∀ {k : Nat} {xs : List E}, k + 24 ≤ 88 →
      LiveVecAt env Layouts.E.byteSize EListAt m (regs .x14 + BitVec.ofNat 64 k) (xs.map Model.limbs) →
      LiveVecAt env Layouts.E.byteSize EListAt M (regs .x14 + BitVec.ofNat 64 k) (xs.map Model.limbs) :=
    fun {k xs} hk ⟨ptr, cap, hv, hl⟩ => by
      have ek : (regs .x14 + BitVec.ofNat 64 k).toNat = (regs .x14).toNat + k := toNat_add_ofNat (by omega)
      refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep (hbuf hl)⟩, by unfold Env.Live at hl ⊢; omega⟩
      · rw [vecPtr, rd _ _ (by simp only [Layouts.Vec.ptr]; omega) (by omega)]; exact hv.ptr_eq
      · rw [vecCap, rd _ _ (by simp only [Layouts.Vec.cap]; omega) (by omega)]; exact hv.cap_eq
      · rw [vecLen, rd _ _ (by simp only [Layouts.Vec.len]; omega) (by omega)]; exact hv.len_eq
  obtain ⟨h0, h24, h48, ⟨e0, e1⟩⟩ := hCA
  have e72 : (regs .x14 + BitVec.ofNat 64 Layouts.KeccakClaim.value).toNat = (regs .x14).toNat + 72 :=
    toNat_add_ofNat (by simp only [Layouts.KeccakClaim.value]; omega)
  refine ⟨hvec (by simp only [Layouts.KeccakClaim.mu]; omega) h0,
    hvec (by simp only [Layouts.KeccakClaim.point]; omega) h24,
    hvec (by simp only [Layouts.KeccakClaim.weights]; omega) h48, ?_, ?_⟩
  · rw [rd _ _ (by simp only [Layouts.E.c0]; omega) (by omega)]; exact e0
  · rw [rd _ _ (by simp only [Layouts.E.c1]; omega) (by omega)]; exact e1

/-! ### The invariants the parts hand over, with values -/

/-- After the prologue (instruction 45): `S90`, the transcript at `t`, `first` at `sp + 0x60`, `slot_bits` in
    `a2`. -/
def S90W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  S90 env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t ∧ FstW top regs M ∧
    R .x12 = BitVec.ofNat 64 (sbOf regs)

/-- At the return (instruction 183): `ret_ok`'s and `Open.Post`. -/
def RetW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (v : E) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
    (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16)) ∧
    Spec.Keccak.Open.Post env t c v regs m R M

/-- At the row's `memset`'s return (instruction 91): `S172`, `VS`, the segments' `eq` at `sp + 0x78`, the slots'
    at `sp + 0x90`, the row zero. -/
def S182W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : KeccakClaim) (slot : List E)
    (v' : E) (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  S172 env ret top regs m R M ∧ VS env top regs slot v' t' M ∧
    MuW env M (top + 18446744073709550440#64) (segsOf regs c) ∧
    MuW env M (top + 18446744073709550464#64) (Model.eqKernelRust slot) ∧ RowAt top M (List.replicate 64 0)

/-- At the row's copy (instruction 163): `F326`, `VS`, the row the segments `S`, the slots' `eq` `Z` and the
    weights `W` give over all `count` segments from `first`. -/
def F326V (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  F326 env ret top regs m R M ∧ VS env top regs slot v' t' M ∧
    RowAt top M (Model.openRow S Z W (regs .x15).toNat (regs .x16).toNat)

/-- The loop over the segments at its head (instruction 105), segment `s`: `OInv`, `VS`, `VLoop`, the row after
    `s` segments. -/
def OInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  OInv env ret top regs m s R M ∧ VS env top regs slot v' t' M ∧ VLoop env top S Z W R M ∧
    RowAt top M (Model.openRow S Z W (regs .x15).toNat s.toNat)

/-- The segment's `eq` address `s3` (instruction 116): the segments' pointer plus `16 s`. -/
def X19 (top s : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x19 = M.getMem (top + 18446744073709550384#64) + s <<< 4

/-- Lane `j` of segment `s` with `r` weights left at its entry: `64 j` weights before it, the lane count `s0 = k`
    (`j`, or `j + 1` once the lane's scale is taken), `s1 = 25 (first + s)`. -/
def LaneJ (regs : Reg → Word) (W : List E) (s r : Word) (j k : Nat) (R : Reg → Word) : Prop :=
  W.length = 64 * j + r.toNat ∧ R .x8 = BitVec.ofNat 64 k ∧
    R .x9 = BitVec.ofNat 64 (25 * ((regs .x15).toNat + s.toNat))

/-- The loop over the lanes at its head (instruction 119), lane `j` of segment `s`, `r` weights left: `MInv`, `VS`,
    `VLoop`, `LaneJ`, the row after `j` lanes. -/
def MInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s r : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  MInv env ret top regs m s r R M ∧ VS env top regs slot v' t' M ∧ VLoop env top S Z W R M ∧
    LaneJ regs W s r j j R ∧ RowAt top M (rowMid S Z W (regs .x15).toNat s.toNat j) ∧ X19 top s R M

/-- Lane `j`'s entry before its loads (instruction 125): `MA`, `MInvW`'s values, the slot index `a0`. -/
def MAW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s r : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  MA env ret top regs m s r R M ∧ VS env top regs slot v' t' M ∧ VLoop env top S Z W R M ∧
    LaneJ regs W s r j j R ∧ RowAt top M (rowMid S Z W (regs .x15).toNat s.toNat j) ∧
    R .x10 = BitVec.ofNat 64 (25 * ((regs .x15).toNat + s.toNat) + j) ∧ X19 top s R M

/-- After lane `j`'s loads (instruction 131): `MInv` and the lane's length, `MInvW`'s values, the segment's `eq` in
    `a0`, `a1` and the slot's in `a2`, `a3`. -/
def M262W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s r : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (MInv env ret top regs m s r R M ∧ (R .x14).toNat = min r.toNat 64) ∧ VS env top regs slot v' t' M ∧
    VLoop env top S Z W R M ∧ LaneJ regs W s r j j R ∧ RowAt top M (rowMid S Z W (regs .x15).toNat s.toNat j) ∧
    R .x10 = (Model.limbs (S.getD s.toNat 0)).1 ∧ R .x11 = (Model.limbs (S.getD s.toNat 0)).2 ∧
    R .x12 = (Model.limbs (Z.getD (25 * ((regs .x15).toNat + s.toNat) + j) 0)).1 ∧
    R .x13 = (Model.limbs (Z.getD (25 * ((regs .x15).toNat + s.toNat) + j) 0)).2 ∧ X19 top s R M

/-- The loop over lane `j`'s weights at its head (instruction 142), `e` done: `IInv`, `VS`, `VLoop`, `LaneJ` (the
    count on), the lane's scale in `s7`, `s8`, the row after `e` weights. -/
def IInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s r : Word) (j e : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m s r e R M ∧ VS env top regs slot v' t' M ∧ VLoop env top S Z W R M ∧
    LaneJ regs W s r j (j + 1) R ∧
    R .x23 = (Model.limbs (scaleOf S Z (regs .x15).toNat s.toNat j)).1 ∧
    R .x24 = (Model.limbs (scaleOf S Z (regs .x15).toNat s.toNat j)).2 ∧
    RowAt top M (rowIn S Z W (regs .x15).toNat s.toNat j e) ∧ X19 top s R M

/-- After weight `e`'s load (instruction 144): `IInvW` and the weight in `a2`, `a3`. -/
def ILW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s r : Word) (j e : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInvW env ret top regs m S Z W slot v' t' s r j e R M ∧ R .x12 = (Model.limbs (W.getD (64 * j + e) 0)).1 ∧
    R .x13 = (Model.limbs (W.getD (64 * j + e) 0)).2

/-- Out of lane `j` (instruction 157): `IX`, `VS`, `VLoop`, `LaneJ`, the row after `j + 1` lanes. -/
def IXW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (S Z W : List E) (slot : List E)
    (v' : E) (t' : Model.TState) (s r : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IX env ret top regs m s r R M ∧ VS env top regs slot v' t' M ∧ VLoop env top S Z W R M ∧
    LaneJ regs W s r j (j + 1) R ∧ RowAt top M (rowMid S Z W (regs .x15).toNat s.toNat (j + 1)) ∧
    X19 top s R M

/-! ### The row -/

/-- **The row kept** by a memory agreeing on its `1024` bytes. -/
theorem rowAt_keep {top : Word} {M X : MachineState} {row : List E} (h : RowAt top M row)
    (htop : 1296 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 1128 ≤ a.toNat → a.toNat < top.toNat - 104 → X.getMem a = M.getMem a) :
    RowAt top X row := by
  have e := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
  refine ⟨h.1.keep fun b hb => ?_, h.2⟩
  unfold InRange at hb
  simp only [List.length_map, h.2, Layouts.E.byteSize, e] at hb
  exact rd b (by omega) (by omega)

/-- **Entry `e` of the row stored**: its two words at `top - 1128 + 16 e` and `top - 1120 + 16 e`. -/
theorem rowAt_set {top lo hi : Word} {M : MachineState} {row : List E} {e : Nat} {x : E}
    (h : RowAt top M row) (htop : 1296 ≤ top.toNat)
    (hlo : lo.toNat = top.toNat - 1128 + 16 * e) (hhi : hi.toNat = top.toNat - 1120 + 16 * e) :
    RowAt top ((M.setMem lo (Model.limbs x).1).setMem hi (Model.limbs x).2) (row.set e x) := by
  have ea := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
  have htl := top.isLt
  obtain ⟨⟨hw, hel⟩, hl⟩ := h
  simp only [List.length_map, hl, Layouts.E.byteSize] at hw hel
  refine ⟨⟨by simp only [List.length_map, List.length_set, hl, Layouts.E.byteSize]; omega, fun k hk => ?_⟩,
    by rw [List.length_set, hl]⟩
  simp only [List.length_map, List.length_set, hl] at hk
  have e0 : (top + 18446744073709550488#64 + BitVec.ofNat 64 (Layouts.E.byteSize * k) +
      BitVec.ofNat 64 Layouts.E.c0).toNat = top.toNat - 1128 + 16 * k := by
    simp only [Layouts.E.byteSize, Layouts.E.c0, BitVec.add_zero]
    rw [toNat_add_ofNat (by omega), ea]
  have e8 : (top + 18446744073709550488#64 + BitVec.ofNat 64 (Layouts.E.byteSize * k) +
      BitVec.ofNat 64 Layouts.E.c1).toNat = top.toNat - 1120 + 16 * k := by
    simp only [Layouts.E.byteSize, Layouts.E.c1]
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega), ea]; omega), toNat_add_ofNat (by omega), ea]
    omega
  unfold EAt
  simp only [List.getElem_map, List.getElem_set]
  by_cases hke : e = k
  · subst hke
    simp only [ite_true]
    have q0 : top + 18446744073709550488#64 + BitVec.ofNat 64 (Layouts.E.byteSize * e) +
        BitVec.ofNat 64 Layouts.E.c0 = lo := BitVec.eq_of_toNat_eq (by rw [e0, hlo])
    have q8 : top + 18446744073709550488#64 + BitVec.ofNat 64 (Layouts.E.byteSize * e) +
        BitVec.ofNat 64 Layouts.E.c1 = hi := BitVec.eq_of_toNat_eq (by rw [e8, hhi])
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e0, hhi]; omega)), q0,
        MachineState.getMem_setMem_eq]
    · rw [q8, MachineState.getMem_setMem_eq]
  · simp only [hke, ite_false]
    have hk' := hel k (by omega)
    unfold EAt at hk'
    simp only [List.getElem_map] at hk'
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e0, hhi]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e0, hlo]; omega))]
      exact hk'.1
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, hhi]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, hlo]; omega))]
      exact hk'.2

/-- **A row entry read**: entry `e` (`e < 64`) of the row at `top - 1128 + 16 e`, `top - 1120 + 16 e`. -/
theorem rowAt_get {top lo hi : Word} {M : MachineState} {row : List E} {e : Nat}
    (h : RowAt top M row) (htop : 1296 ≤ top.toNat) (he : e < 64)
    (hlo : lo.toNat = top.toNat - 1128 + 16 * e) (hhi : hi.toNat = top.toNat - 1120 + 16 * e) :
    M.getMem lo = (Model.limbs (row.getD e 0)).1 ∧ M.getMem hi = (Model.limbs (row.getD e 0)).2 := by
  have ea := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
  have htl := top.isLt
  obtain ⟨⟨hw, hel⟩, hl⟩ := h
  simp only [List.length_map, hl, Layouts.E.byteSize] at hw hel
  have hk' := hel e (by omega)
  unfold EAt at hk'
  simp only [List.getElem_map, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] at hk'
  rw [List.getD_eq_getElem _ _ (by omega)]
  have q0 : lo = top + 18446744073709550488#64 + BitVec.ofNat 64 (16 * e) :=
    BitVec.eq_of_toNat_eq (by rw [hlo, toNat_add_ofNat (by omega), ea])
  have q8 : hi = top + 18446744073709550488#64 + BitVec.ofNat 64 (16 * e) + 8#64 :=
    BitVec.eq_of_toNat_eq (by
      rw [hhi, toNat_add_ofNat (k := 8) (by rw [toNat_add_ofNat (by omega), ea]; omega), toNat_add_ofNat (by omega),
        ea]
      omega)
  exact ⟨q0 ▸ hk'.1, q8 ▸ hk'.2⟩

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.ofT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.ofT

/-- info: 'Rv64mc.Proof.Keccak.OpenW.claimAt_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.claimAt_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.keep_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.keep_hi

/-- info: 'Rv64mc.Proof.Keccak.OpenW.tr_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.tr_hi

/-- info: 'Rv64mc.Proof.Keccak.OpenW.muW_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.muW_hi

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowAt_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowAt_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowAt_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowAt_set

/-- info: 'Rv64mc.Proof.Keccak.OpenW.rowAt_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.rowAt_get
