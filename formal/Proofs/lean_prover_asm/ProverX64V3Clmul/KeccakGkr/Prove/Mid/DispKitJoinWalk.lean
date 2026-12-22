module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitEnd

/-!
# `Witness::prove`'s inline dispatches: the join after `drain` (x86-64)

From `drain`'s return (`DispSite.back`): `entry`'s read (`joinS`, its leaf checked by `j0Ok`), the
`CLOSED` loop (`closeGood`; the `Pool` as `JoinAt` gives it, so the `cmpxchg` succeeds and `exited`
is the joined count `0`), both locks taken and released without a wake and no payload, `IN_TASK`
cleared, to the dispatch's end (`unlockGood`, `unS`: region `0` the frame, `1` `IN_TASK`, `2` the
`Pool`, `3` `GLOBAL_PANIC_COUNT`): `join_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (PubOff JoinOff JoinAt keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange apart_symm)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- After `drain`: region `0` the `Pool` (`pR`). -/
def joinS (pR : Reg64) : SState := init [640] [(pR, .ptr 0 0)]

/-- **`entry`'s read**: one leaf at the loop `cl`, RAX `entry`, RDX `CLOSED`, no write, RSP, `pR`
and `kr` kept. -/
def j0Ok (pR : Reg64) (kr : List Reg64) (cl : Nat) : List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .at cl) &&
      decide (lf.S.reg .rax = some (.load 0 256 8)) &&
      decide (lf.S.reg .rdx = some (.lit 9223372036854775808)) && decide (lf.S.mem = []) &&
      keepsAll lf.S (.rsp :: pR :: kr)
  | _ => false

/-- **The `CLOSED` loop's way out**, at `un`: `entry` written with `CLOSED`, nothing else; RSP,
`pR` and `kr` kept. -/
def closeGood (pR : Reg64) (kr : List Reg64) (un : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at un) &&
    decide (lf.S.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.reg .rdx)⟩]) && writesIn [0] lf.S &&
    keepsAll lf.S (.rsp :: pR :: kr)

/-- The locks' release's state: the frame, `IN_TASK` (aliased by the frame word at `itO`), the
`Pool` (`pR`, and the frame word at `lockO` its dispatch lock), `GLOBAL_PANIC_COUNT`. -/
def unS (itO lockO : Nat) (pR : Reg64) : SState :=
  endS itO [] [640, 8] [3] [(pR, .ptr 2 0)] [(globalPanicCountLabel, 3)] [(.load 0 lockO 8, 2, 536)]

/-- The registers `drain`'s return knows: the site's `callRegs` among the kept `kr`. -/
def knDrain (K : DispSite) (kr : List Reg64) (x : Reg64) (v : DVal) : Bool :=
  K.callRegs.any (fun q ↦ decide (q.1 = x) && decide (q.2 = v)) && kr.any fun y ↦ decide (y = x)

/-- The release writes in the `Pool` only the two locks' futex words and the payload's first
word, `0`. -/
def poolW (S : SState) : Bool :=
  keepsOff 2 640 [(536, 540), (544, 548), (552, 560)] S.mem && wroteAt 2 536 4 (.lit 0) S.mem &&
    wroteAt 2 544 4 (.lit 0) S.mem && wroteAt 2 552 8 (.lit 0) S.mem

/-- **The release's way out**: at the dispatch's end (`endOk` with every slot), the `Pool`'s writes
`poolW`. -/
def unlockGood (K : DispSite) (kr : List Reg64) (lf : Leaf) : Bool :=
  endOk K (knDrain K kr) K.slots [2] lf.S lf.stop && poolW lf.S

end

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : Call} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}
  {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
  {n : Nat} {sh : MachineState}

/-- **What `drain` keeps**: a fixed byte of the dispatch but the counter, and a byte of the call's
stack from region `0`'s `8`. -/
theorem drain_keeps (he : Entry c) (hh : AtHead K k c A P g st0 W lines bl σc n sh)
    (hT : 2 ≤ c.X.T) {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S) {md : MachineData} (hrsp : rspOf md = c.base + 8#64)
    (hkm : Kept sh.data.dmem md.dmem) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) {d : DataMem}
    (hso : SameOutside md.dmem d (fun q ↦ scratch md (Sd + drainFrame) q ∨
      InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Bf q ∨ RtMem σc c.X.T lines md.dmem q))
    {q : BitVec 64}
    (hq : (c.X.Fixed sh.data.dmem q ∧ ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q) ∨
      (scratchRet c.m0 c.n q ∧ c.base.toNat + 8 ≤ q.toNat)) :
    d.get? q = md.dmem.get? q := by
  have hrun := hh.away.run
  have hdisp := hrun.disp
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hb8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine hso q fun hx ↦ ?_
  rcases hq with ⟨hf, hc⟩ | ⟨hst, hle⟩
  · have hs : c.X.Shared lines sh.data.dmem q := Disp.shared_iff.mpr (.inl hf)
    rcases hx with hx | hx | hx | hx
    · refine hrun.stackX q (.inl ?_) hs
      unfold scratch at hx
      rw [he.stack_iff]
      rw [hrsp] at hx
      have e : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat =
          c.base.toNat + 8 - (Sd + drainFrame) := by
        rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold drainFrame at *; omega)]
            unfold drainFrame at *; omega), hb8, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold drainFrame at *; omega)]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold drainFrame at *; omega), e] at hx
      unfold drainFrame at *
      omega
    · exact hc hx
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact (hrun.blOff b hb q hin).1 hs
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact (hdisp.own q hs).1 hx
      · exact KeccakGkr.not_isNone_of_isSome (hkm q (hdisp.mapped q hs)) hx
      · exact hdisp.linesApart i hi q hin hf
  · rcases hx with hx | hx | hx | hx
    · unfold scratch at hx
      rw [hrsp] at hx
      unfold InRange at hx
      have := hx
      rw [BitVec.toNat_sub, BitVec.toNat_sub] at this
      have hq := q.isLt
      simp only [BitVec.toNat_ofNat] at this
      rw [hb8] at this
      unfold drainFrame at *
      rw [Nat.mod_eq_of_lt (show Sd + 128 < 2 ^ 64 by omega)] at this
      omega
    · refine hrun.stackX q (.inl hst) (.inl (.inl ⟨hT, .inl ?_⟩))
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      rw [add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolCounter poolBytes; omega)
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact he.block_not_stack hrun hb hin hst
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact KeccakGkr.Frame.not_own he.rt hrun.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst hx
      · exact KeccakGkr.not_isNone_of_isSome (hkm q (hh.away.kept _ (hh.away.at0.kept _
          (he.stack_mapped hst)))) hx
      · exact hrun.stackX q (.inl hst) (.inl (.inr (.inr ⟨i, hi, hin⟩)))

end

end ProverX64V3Clmul.KeccakGkr.Prove
