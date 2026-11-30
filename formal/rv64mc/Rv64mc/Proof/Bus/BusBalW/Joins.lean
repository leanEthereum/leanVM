/-
  Rv64mc.Proof.Bus.BusBalW.Joins

  The join invariants of `verify_bus_balance`'s (index 48) functional proof as its parts meet, and the groups'
  statements over them: `FDefs`' joins with the corrections batches 7 and 8 found (their defences) folded in.

  * `Mid.C2InvFB` (instruction 266): `C2InvF` and the three sides' bus layouts' values (`Mid.BLV`), written by the
    head's `bus_layout`s and read by the side loop, their placements' buffers none or allocated (`Mid.LiveE`).
  * `LInvH k` (477): `LInv k`, `LVals`; `Side.VLowP`: the transcript and `SVals` read below some `W` (`Side.VLow`,
    at memories where `Static` holds: side 2's weights are static), every piece of the forms and the totals' buffer
    at or above `W`; `Block.FormsSep` (each form a `self` for `add_scaled`); `PWLow`: the point's and the sides'
    weights' buffers below `W` (or static); `LExt`: `WLive`, each side's weights live or static.
  * `BLInvH` (674, block `j`) and `TlInvH` (794): `BLInv`/`TlInv`; the side's values at its start `M1`
    (`Block.Fix`, `Block.FixOk`: `LVals` and `SideSel`); the block count the pairs'; `Block.VB` at the fold of the
    first `j` blocks (the two tables, the point and the side's weights live or static and apart from every piece,
    `known`, the forms, `FormsSep`), at 794 `Block.VBT` at the fold of all (`VB` but `known`'s words, which a side
    with no block does not store); the fold's sum in `x19`, `x18` (`known` plus it in `x22`, `x21`); `VLowP` and the
    totals at the current memory; `PWLow` at `M1`; `BExt` (the four buffers' static words below the stack, `WLive`
    at `M1`), `TExt` (`WLive` at `M1`).

  The groups: `HeadFB` (14 to 266, to `C2InvFB`), `MidH` (266 to 477, `C2InvFB` to `LInvH 0`), `SideH` (477 to 843,
  `LInvH 0` to `OInvF`) from `SHeadH` (477 to 674 or 794), `BLoopH` (674 to 794) and `STailH` (794 to 477 or 843),
  by `side_okH`.

  ## Main definitions

  * `Mid.lays`, `Mid.LiveE`, `Mid.BLV`, `Mid.C2InvFB`
  * `Side.VLow`, `Side.VLowP`
  * `Block.Fix`, `Block.FixOk`, `Block.DataAt`, `Block.FHd`, `Block.FormsSep`, `Block.VB`, `Block.VBT`
  * `Below`, `PWLow`, `WLive`, `LExt`, `BExt`, `TExt`, `LInvH`, `BLInvH`, `TlInvH`
  * `HeadFB`, `MidH`, `SHeadH`, `BLoopH`, `STailH`, `SideH`

  ## Main results

  * `Mid.sidePs_layout`, `Side.VLow.mono`, `Block.VB.toT`, `side_okH`
-/

import Rv64mc.Proof.Bus.BusBalW.FDefs
import Rv64mc.Proof.Bus.BusBalT.SideB11
import Rv64mc.Proof.Bus.BusBalW.Block.Model
import Rv64mc.Proof.Layout.AddScaledF
import Rv64mc.Proof.Layout.FormEvaluateWE

namespace Rv64mc.Proof.Bus.BusBalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Spec.Bus

namespace Mid

open Rv64mc.Proof.Bus.BusBalT (BLA)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)

/-- The three sides' bus layouts, as `sidePs` holds them. -/
def lays (l : Model.LayoutRust) : List Model.BusLayoutRust :=
  [Model.busLayoutRust (fwLog l) l.push, Model.busLayoutRust (fwLog l) l.pull, Model.busLayoutRust [] l.count]

theorem sidePs_layout (l : Model.LayoutRust) (w : List E) (b : E) (pf qf : List E) (j : Nat)
    (hj : j < (sidePs l w b pf qf).length) :
    ((sidePs l w b pf qf)[j]).layout = (lays l)[j]'(by
      rw [sidePs_length] at hj; simp only [lays, List.length_cons, List.length_nil]; omega) := by
  rw [sidePs_length] at hj
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- `n` bytes at `q`, none or allocated. -/
def LiveE (env : Env) (M : MachineState) (q : Word) (n : Nat) : Prop := n = 0 ∨ env.Live M q n

/-- **Side `j`'s bus layout `lay` at `BLA top j`**: the framework's and the tables' placements and their counts. -/
def BLV (M : MachineState) (top : Word) (j : Nat) (lay : Model.BusLayoutRust) : Prop :=
  PlW M (vecPtr M (BLA top j)) lay.framework ∧ PlW M (vecPtr M (BLA top j + 24#64)) lay.tables ∧
    (vecLen M (BLA top j)).toNat = lay.framework.length ∧ (M.getMem (BLA top j + 40#64)).toNat = lay.tables.length

/-- **`C2InvF` with the bus layouts' values** (the conjunct `C2InvF` lacks), and `MidV` at its values. -/
def C2InvFB (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  C2InvF env a ret top regs m R M ∧
    ∀ j (hj : j < 3), BLV M top j ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)) ∧
      LiveE env M (vecPtr M (BLA top j))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).framework.length) ∧
      LiveE env M (vecPtr M (BLA top j + 24#64))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).tables.length)

end Mid

namespace Side

open Rv64mc.Proof.Bus.BusBalT (BKeep FPiece)

/-- **The values read below `W`**: the transcript at `tc` and `SVals` hold at every memory `X` with `NEXT` no lower
    than `M`'s that agrees with `M` below `W`, on `BKeep`'s frame ranges and at or above `top`, where `Static`
    holds (side 2's weights are static). -/
def VLow (env : Env) (a : Arg) (regs : Reg → Word) (top W : Word) (M : MachineState) (v : V1) (bcp : List E)
    (ps : List SideP) (tc : Model.TState) : Prop :=
  ∀ X : MachineState, (env.next M).toNat ≤ (env.next X).toNat →
    (∀ c : Word, c.toNat < W.toNat → X.getMem c = M.getMem c) → BKeep top M X →
    (∀ c : Word, top.toNat ≤ c.toNat → X.getMem c = M.getMem c) → env.Static X →
    TrF env a regs X tc ∧ SVals env a top X v bcp ps

/-- **`VLow` with the writes above `W`**: `W` at most `NEXT`, every piece of the forms (header at `sp + 0x298`) and
    the totals' buffer (header at `sp + 0x280`), unless it has none, at or above `W`. -/
def VLowP (env : Env) (a : Arg) (regs : Reg → Word) (top W : Word) (M : MachineState) (v : V1) (bcp : List E)
    (ps : List SideP) (tc : Model.TState) : Prop :=
  VLow env a regs top W M v bcp ps tc ∧ W.toNat ≤ (env.next M).toNat ∧
    (∀ b, FPiece M (vecPtr M (top + 18446744073709551128#64)) (vecLen M (top + 18446744073709551128#64)).toNat b →
      W.toNat ≤ b.toNat) ∧
    ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat)

/-- **`VLow` at a later memory** agreeing below `W`, on `BKeep`'s ranges and at or above `top`, `NEXT` no lower. -/
theorem VLow.mono {env : Env} {a : Arg} {regs : Reg → Word} {top W : Word} {M M' : MachineState} {v : V1}
    {bcp : List E} {ps : List SideP} {tc : Model.TState} (h : VLow env a regs top W M v bcp ps tc)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : ∀ c : Word, c.toNat < W.toNat → M'.getMem c = M.getMem c)
    (hk : BKeep top M M') (ht : ∀ c : Word, top.toNat ≤ c.toNat → M'.getMem c = M.getMem c) :
    VLow env a regs top W M' v bcp ps tc :=
  fun X hn' hw' hk' ht' => h X (by omega) (fun c hc => (hw' c hc).trans (hw c hc)) (hk.trans hk')
    (fun c hc => (ht' c hc).trans (ht c hc))

end Side

namespace Block

open Rv64mc.Proof.Bus.BusBalT (RW FH FPiece)

/-- The point's pointer, read at the side's start `M1` (`sp + 0xf0`). -/
abbrev ptP (top : Word) (M1 : MachineState) : Word := M1.getMem (top + 18446744073709550704#64)

/-- Side `k`'s weights' pointer, read from its record at `M1`. -/
abbrev ptW (top : Word) (k : Nat) (M1 : MachineState) : Word := RW top k 48 M1

/-- **The side's values at its block loop**: `LVals`' and `SideSel`'s witnesses. -/
structure Fix where
  v : V1
  bcp : List E
  pushF : List E
  pullF : List E
  forms : List (List Form)
  totals : List E
  tc : Model.TState
  fwSel : List E
  tabSel : List E
  known : E

/-- The side's parameters. -/
abbrev Fix.s (a : Arg) (k : Nat) (x : Fix) : SideP := (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF).getD k default

/-- The selectors and blocks, paired. -/
abbrev Fix.prs (a : Arg) (k : Nat) (x : Fix) : List (E × BusBlock) := x.tabSel.zip (x.s a k).blocks

/-- The fold of the first `j` pairs. -/
abbrev Fix.acc (a : Arg) (k : Nat) (x : Fix) (j : Nat) : List (List Form) × E :=
  ((x.prs a k).take j).foldl (Model.sideStepRust a.l.tables x.v.point k (x.s a k).weights (x.s a k).beta) (x.forms, 0)

/-- `LVals` at the side's start and the side's selectors. -/
def FixOk (env : Env) (a : Arg) (regs : Reg → Word) (top : Word) (k : Nat) (M1 : MachineState) (x : Fix) : Prop :=
  LVals env a regs top M1 k x.v x.bcp x.pushF x.pullF x.forms x.totals x.tc ∧
    SideSel x.v.point (x.s a k) x.fwSel x.tabSel x.known

/-- **The `E`s `xs` at `q` in `M`**: their limbs, live or static (at or above the heap's end, as the count side's
    weights `[ONE]`), apart from every piece of the forms. -/
def DataAt (env : Env) (top : Word) (M : MachineState) (q : Word) (xs : List E) : Prop :=
  EListAt M q (xs.map Model.limbs) ∧ (env.Live M q (16 * xs.length) ∨ env.heapEnd.toNat ≤ q.toNat) ∧
    ∀ b, InRange q (16 * xs.length) b → ¬ FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b

/-- The `Form` `s` of the `Vec<Form>` `i` of the forms' buffer `P`, its header's address. -/
abbrev FHd (M : MachineState) (P : Word) (i s : Nat) : Word :=
  vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)

/-- **Each form of `fs` a `self` for `add_scaled`**: each term's indices below `2^64`, its monomial's words apart
    from its form's header and terms' buffer (`AddScaledVals.Sep`). -/
def FormsSep (M : MachineState) (P : Word) (fs : List (List Form)) : Prop :=
  ∀ i (hi : i < fs.length) s (hs : s < fs[i].length) t (ht : t < fs[i][s].terms.length),
    Layout.AddScaledVals.Sep M (FHd M P i s) (vecPtr M (FHd M P i s)) (vecCap M (FHd M P i s)).toNat
      (vecPtr M (FHd M P i s) + BitVec.ofNat 64 (40 * t)) fs[i][s].terms[t]

/-- **What the loop keeps beside the forms `fs`** at `M`: the two tables, the point and the side's weights
    (`DataAt`), `known` at `sp + 0x10`, `sp + 0x18`, the forms at `sp + 0x298`, `FormsSep`. -/
def VB (env : Env) (a : Arg) (top : Word) (k : Nat) (M1 : MachineState) (t1 t2 : Word) (x : Fix)
    (fs : List (List Form)) (M : MachineState) : Prop :=
  DataAt env top M t1 x.fwSel ∧ DataAt env top M t2 x.tabSel ∧ DataAt env top M (ptP top M1) x.v.point ∧
    DataAt env top M (ptW top k M1) (x.s a k).weights ∧
    M.getMem (top + 18446744073709550480#64) = (Model.limbs x.known).1 ∧
    M.getMem (top + 18446744073709550488#64) = (Model.limbs x.known).2 ∧
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M (FH top) fs ∧
    FormsSep M (vecPtr M (FH top)) fs

/-- **`VB` without `known`'s words**, what the tail reads (a side with no block skips their stores). -/
def VBT (env : Env) (a : Arg) (top : Word) (k : Nat) (M1 : MachineState) (t1 t2 : Word) (x : Fix)
    (fs : List (List Form)) (M : MachineState) : Prop :=
  DataAt env top M t1 x.fwSel ∧ DataAt env top M t2 x.tabSel ∧ DataAt env top M (ptP top M1) x.v.point ∧
    DataAt env top M (ptW top k M1) (x.s a k).weights ∧
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M (FH top) fs ∧
    FormsSep M (vecPtr M (FH top)) fs

theorem VB.toT {env : Env} {a : Arg} {top : Word} {k : Nat} {M1 : MachineState} {t1 t2 : Word} {x : Fix}
    {fs : List (List Form)} {M : MachineState} (h : VB env a top k M1 t1 t2 x fs M) :
    VBT env a top k M1 t1 t2 x fs M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end Block

open Rv64mc.Proof.Bus.BusBalT (LInv BLInv TlInv RW FH)

/-- **`n` bytes at `q` below `W`**: none, below `W`, or at or above the heap's end (static). -/
def Below (env : Env) (W q : Word) (n : Nat) : Prop :=
  n = 0 ∨ q.toNat + n ≤ W.toNat ∨ env.heapEnd.toNat ≤ q.toNat

/-- **The point's and the sides' weights' buffers below `W`**, by their frame words in `M`: the point's pointer and
    length at `sp + 0xf0`, `sp + 0xe8`, side `j`'s weights' at `+ 48`, `+ 56` of its record. -/
def PWLow (env : Env) (top W : Word) (M : MachineState) : Prop :=
  Below env W (M.getMem (top + 18446744073709550704#64)) (16 * (M.getMem (top + 18446744073709550696#64)).toNat) ∧
    ∀ j, j < 3 → Below env W (RW top j 48 M) (16 * (RW top j 56 M).toNat)

/-- **Each side's weights live or static** (below the static data's end), by their record words in `M`, as
    numbers. -/
def WLive (env : Env) (top : Word) (M : MachineState) : Prop :=
  ∀ j, j < 3 → (RW top j 48 M).toNat + 16 * (RW top j 56 M).toNat ≤ (env.next M).toNat ∨
    env.heapEnd.toNat ≤ (RW top j 48 M).toNat ∧
      (RW top j 48 M).toNat + 16 * (RW top j 56 M).toNat ≤ env.staticHi.toNat

/-- **Room for what `LInvH` must add**: each side's weights live, or static data below `staticHi` (so below the
    stack and not `NEXT`'s word). -/
def LExt (env : Env) (_a : Arg) (top _W : Word) (_k : Nat) (M : MachineState) (_v : V1) (_pushF _pullF : List E)
    (_forms : List (List Form)) : Prop :=
  True ∧ WLive env top M

/-- **Room for what `BLInvH` must add**: the words of `VB`'s four buffers at or above the heap's end (static) lie
    below the stack and are not `NEXT`'s word, so no call writes them. -/
def BExt (env : Env) (a : Arg) (top _W : Word) (k : Nat) (M1 : MachineState) (t1 t2 _t3 : Word) (x : Block.Fix)
    (_j : Nat) (_M : MachineState) : Prop :=
  True ∧ (∀ b : Word, (InRange t1 (16 * x.fwSel.length) b ∨ InRange t2 (16 * x.tabSel.length) b ∨
    InRange (Block.ptP top M1) (16 * x.v.point.length) b ∨
    InRange (Block.ptW top k M1) (16 * (x.s a k).weights.length) b) →
    env.heapEnd.toNat ≤ b.toNat → b.toNat < env.stackLimit.toNat ∧ b ≠ env.nextAddr) ∧ WLive env top M1

/-- **Room for what `TlInvH` must add**: `WLive` at the side's start, for the next side's `LExt`. -/
def TExt (env : Env) (_a : Arg) (top _W : Word) (_k : Nat) (M1 : MachineState) (_t1 _t2 _t3 : Word) (_x : Block.Fix)
    (_M : MachineState) : Prop :=
  True ∧ WLive env top M1

/-- **At the side loop's head, side `k`** (instruction 477): `LInv k`, `LVals`, `VLowP` at the current memory, the
    forms `FormsSep`, `PWLow`. -/
def LInvH (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m k R M ∧ ∃ v bcp pushF pullF forms totals tc W,
    LVals env a regs top M k v bcp pushF pullF forms totals tc ∧
    Side.VLowP env a regs top W M v bcp (sidePs a.l v.weights v.beta pushF pullF) tc ∧
    Block.FormsSep M (vecPtr M (FH top)) forms ∧ PWLow env top W M ∧ LExt env a top W k M v pushF pullF forms

/-- **At side `k`'s block loop's head, block `j`** (instruction 674): `BLInv`; the side's values `x` at its start
    `M1`; the block count the pairs'; `VB` at the fold of the first `j` pairs, the fold's sum's limbs in `x19`, `x18`;
    `VLowP` and the totals at the current memory; `PWLow` at `M1`. -/
def BLInvH (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  BLInv env ret top regs m k M1 t1 t2 t3 cnt j R M ∧ ∃ (x : Block.Fix) (W : Word),
    Block.FixOk env a regs top k M1 x ∧ cnt.toNat = (x.prs a k).length ∧
    Block.VB env a top k M1 t1 t2 x (x.acc a k j).1 M ∧
    R .x19 = (Model.limbs (x.acc a k j).2).1 ∧ R .x18 = (Model.limbs (x.acc a k j).2).2 ∧
    Side.VLowP env a regs top W M x.v x.bcp (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF) x.tc ∧
    EVecAt env M (top + 18446744073709551104#64) x.totals ∧ PWLow env top W M1 ∧ BExt env a top W k M1 t1 t2 t3 x j M

/-- **At side `k`'s tail** (instruction 794): `TlInv`; the side's values `x` at its start `M1`; `VB` at the fold of
    all its pairs, `known` plus the fold's sum's limbs in `x22`, `x21`; `VLowP` and the totals at the current
    memory; `PWLow` at `M1`. -/
def TlInvH (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  TlInv env ret top regs m k M1 t1 t2 t3 R M ∧ ∃ (x : Block.Fix) (W : Word),
    Block.FixOk env a regs top k M1 x ∧ Block.VBT env a top k M1 t1 t2 x (x.acc a k (x.prs a k).length).1 M ∧
    R .x22 = (Model.limbs (x.known + (x.acc a k (x.prs a k).length).2)).1 ∧
    R .x21 = (Model.limbs (x.known + (x.acc a k (x.prs a k).length).2)).2 ∧
    Side.VLowP env a regs top W M x.v x.bcp (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF) x.tc ∧
    EVecAt env M (top + 18446744073709551104#64) x.totals ∧ PWLow env top W M1 ∧ TExt env a top W k M1 t1 t2 t3 x M

/-! ### The groups' statements -/

/-- **The head** (instructions 14 to 266): from `E14F` to `C2InvFB`. -/
def HeadFB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m →
    (∀ R M, Mid.C2InvFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, E14F env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩

/-- **The middle** (instructions 266 to 477: the bytecode's share, the framework, the forms, the sides): from
    `C2InvFB` to `LInvH 0`. -/
def MidH (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m →
    (∀ R M, LInvH env a ret top regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, Mid.C2InvFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩

/-- **Side `k`'s body to its block loop** (instructions 477 to 674, or to 794 with no block): the selectors, `dot`,
    the block loop's setup. -/
def SHeadH (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m → ∀ k : Nat,
    (∀ M1 t1 t2 t3 cnt R M, BLInvH env a ret top regs m k M1 t1 t2 t3 cnt 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩) →
    (∀ M1 t1 t2 t3 R M, TlInvH env a ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, LInvH env a ret top regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩

/-- **Side `k`'s block loop** (instructions 674 to 794): from `BLInvH … cnt 0` to `TlInvH`. -/
def BLoopH (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m →
    ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word),
      (∀ R M, TlInvH env a ret top regs m k M1 t1 t2 t3 R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, BLInvH env a ret top regs m k M1 t1 t2 t3 cnt 0 R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩

/-- **Side `k`'s tail** (instructions 794 to 843 or 477): the chain's sum, the total pushed, the next side's head or
    the loop's exit. -/
def STailH (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m → ∀ (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word),
    (∀ R M, LInvH env a ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) →
    (∀ R M, OInvF env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, TlInvH env a ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩

/-- **The side loop** (instructions 477 to 843): from `LInvH 0` to `OInvF`. -/
def SideH (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (a : Arg) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    Common env a p i need Q ret top rest regs m →
    (∀ R M, OInvF env a ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, LInvH env a ret top regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩

/-- **The side loop from its parts**, by induction on the sides left, as `BusBalT.side_ok`. -/
theorem side_okH {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hh : SHeadH env p i need)
    (ht : STailH env p i need) (hb : BLoopH env p i need) : SideH env p i need := by
  intro a Q ret top rest regs m hc hexit
  suffices h : ∀ d k R M, k + d = 2 → LInvH env a ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 2 0 R M rfl hI
  intro d
  induction d with
  | zero =>
    intro k R M hkd hI
    have hnext : ∀ R M, LInvH env a ret top regs m (k + 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
      fun R M h3 => absurd h3.1.2.2.2.2.2.1 (by omega)
    exact hh a hc k (fun M1 t1 t2 t3 cnt => hb a hc k M1 t1 t2 t3 cnt (ht a hc k M1 t1 t2 t3 hnext hexit))
      (fun M1 t1 t2 t3 => ht a hc k M1 t1 t2 t3 hnext hexit) R M hI
  | succ d ih =>
    intro k R M hkd hI
    have hnext : ∀ R M, LInvH env a ret top regs m (k + 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
      fun R M h3 => ih (k + 1) R M (by omega) h3
    exact hh a hc k (fun M1 t1 t2 t3 cnt => hb a hc k M1 t1 t2 t3 cnt (ht a hc k M1 t1 t2 t3 hnext hexit))
      (fun M1 t1 t2 t3 => ht a hc k M1 t1 t2 t3 hnext hexit) R M hI

end Rv64mc.Proof.Bus.BusBalW

/-- info: 'Rv64mc.Proof.Bus.BusBalW.side_okH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.side_okH
