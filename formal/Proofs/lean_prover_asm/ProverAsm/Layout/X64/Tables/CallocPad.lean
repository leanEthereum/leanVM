module

public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Commit.X64.Finish.Kit
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import NativeRustcX64.KeccakF.Bytes

/-!
# A padding row by `calloc`

`Table::padding` of `Arith`, `SetTable`, `DerefTable` and `JumpTable` (the trait's default) is the same code but for
the row's width `n`: it calls `calloc(8 n, 1)` through its GOT slot (`b0`); on success (`b1` tests RAX) it writes the
capacity `n`, the buffer and the length `n` to `out` (RDI) and returns `out` (`b2`); on failure it calls
`alloc::raw_vec::handle_error`, a stop entry (`b3`).

- `PadCode`: such a function's blocks in the program and their runs, which each instance checks (`Tables.Padding`);
- `pad_run`: from `PadPre`, the function returns with `PadPost` (the call of `calloc` between `m1` and `m2`, `out`
  written) or reaches the stop entry;
- `paddingPost_of`: `PadPost` is `Table::padding`'s postcondition, the vector of `n` zeros fresh.
-/

namespace ProverAsm.Layout.X64.Tables

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.Witness.Tables (TableKind)
open LeanVM.Parameters (K)

@[expose] public section

/-- The entry state of a function with `F` bytes of frame that calls `calloc` through its GOT slot: region 0 the
frame and the return address, region 1 the 24 bytes at `out` (RDI), region 2 `calloc`'s GOT slot. -/
def gotEntry (F : Nat) : SState :=
  (init [F + 8, 24, 8] [(.rsp, .ptr 0 F), (.rdi, .ptr 1 0)] [] [] [(.label "calloc@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "calloc")

/-- `gotEntry`'s environment at `m`, returning to `ret` from a call. -/
abbrev gotEnv [Kraken.Labels] (F : Nat) (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(stackBelow m F, F + 8), (reg m .rdi, 24), (gotAddr "calloc", 8)] (fun _ ↦ 0) ret

/-- The padding's entry state: 16 bytes of frame. -/
def entryS : SState := gotEntry 16

/-- The state at `calloc`'s return: region 0 as at entry, RSP 8 bytes into it, `out` in RBX. -/
def backS : SState := init [24, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The callee-saved registers. -/
def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `alloc::raw_vec::handle_error`'s label. -/
def handleError : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- `b1`'s test of `calloc`'s result. -/
def tstC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)

/-- `b0`'s run: RBX saved below the return address, `calloc(8 n, 1)`, `out` in RBX. -/
def HeadOk (n : Nat) (S : SState) : Prop :=
  S.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .rbx⟩] ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .rdi = some (.lit (8 * n)) ∧ S.reg .rsi = some (.lit 1) ∧ S.reg .rbx = some (.ptr 1 0) ∧
    ∀ q ∈ savedRegs.tail, S.reg q = some (.reg q)

instance (n : Nat) (S : SState) : Decidable (HeadOk n S) := by unfold HeadOk; infer_instance

/-- `b2`'s run: `out` written, RBX restored, RAX `out`, RSP past the return address. -/
def FillOk (n : Nat) (S : SState) : Prop :=
  S.mem = [⟨1, 16, 8, .lit n⟩, ⟨1, 8, 8, .reg .rax⟩, ⟨1, 0, 8, .lit n⟩] ∧
    S.reg .rsp = some (.ptr 0 ((16 + 8 : Nat) : Int)) ∧ S.reg .rax = some (.ptr 1 0) ∧
    S.reg .rbx = some (.load 0 8 8) ∧ ∀ q ∈ savedRegs.tail, S.reg q = some (.reg q)

instance (n : Nat) (S : SState) : Decidable (FillOk n S) := by unfold FillOk; infer_instance

/-- **A padding by `calloc`**, placed: its blocks `b0` to `b2` in a row from `k`, `b3` at `k3` (the label `lbl`), and
their runs. -/
structure PadCode [Host] (k k3 n : Nat) (lbl : Label) (b0 b1 b2 b3 : List Directive) : Prop where
  in0 : b0.IsInfixAt Host.prog k
  in1 : b1.IsInfixAt Host.prog (k + b0.length)
  in2 : b2.IsInfixAt Host.prog (k + b0.length + b1.length)
  in3 : b3.IsInfixAt Host.prog k3
  at3 : Kraken.label! lbl = Host.addrOf k3
  bound : 8 * n < 2 ^ 63
  head : ∃ S0, exec b0 entryS = some (S0, .call "calloc") ∧ HeadOk n S0
  tst : ∃ S1, exec b1 backS = some (S1, .cond tstC lbl) ∧
    (∃ S2, exec b2 S1 = some (S2, .ret (.load 0 16 8)) ∧ FillOk n S2) ∧
    ∃ S3, exec b3 S1 = some (S3, .call handleError)

/-- The precondition, with `S` bytes of stack: the runtime's, the direction flag clear, `out` data memory off the
stack and none of the runtime's, and `calloc`'s GOT slot. -/
def PadPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi
  RtPre rt S σ m ∧ m.df = false ∧ Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ GotAt m S [(out, 24)] ["calloc"] ∧
    ∀ i < 24, ¬ σ.own (out + BitVec.ofNat 64 i)

/-- **A padding's return** from the entry `m` to `m'`, its frame the `j` bytes below the entry's RSP (`fr`):
`calloc(8 n, 1)` was called in a state `m1` with RSP at `fr`, memory changed only in the frame, and returned in `m2`
with `CallocPost`, the direction flag clear and a nonzero buffer; memory then changed only in `out`, the frame and
the buffer; `out` holds the capacity `n`, the buffer and the length `n`; RAX is `out`; the callee-saved registers
are the entry's, the direction flag `m2`'s; the buffer holds `row` if it is apart from `out`. -/
def PadPost [Kraken.Labels] (rt : Runtime) (Sc j : Nat) (σ : RtState) (n : Nat) (row : List UInt8)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  let fr := rspOf m - BitVec.ofNat 64 j
  ∃ m1 m2 : MachineData, reg m1 .rdi = BitVec.ofNat 64 (8 * n) ∧ reg m1 .rsi = 1#64 ∧
    rspOf m1 = fr ∧ Kept m.dmem m1.dmem ∧ SameOutside m.dmem m1.dmem (InRange fr j) ∧
    CallocPost rt Sc σ m1 m2 ∧ m2.df = false ∧ reg m2 .rax ≠ 0 ∧ Kept m2.dmem m'.dmem ∧
    SameOutside m2.dmem m'.dmem (fun a ↦ InRange out 24 a ∨ InRange fr j a ∨ InRange (reg m2 .rax) (8 * n) a) ∧
    UsizeAt m'.dmem out n ∧ UsizeAt m'.dmem (out + 8#64) (reg m2 .rax).toNat ∧ UsizeAt m'.dmem (out + 16#64) n ∧
    reg m' .rax = out ∧ m'.df = m2.df ∧ (∀ q ∈ savedRegs, m'.regs.get64 q = m.regs.get64 q) ∧
    ((∀ a, InRange out 24 a → ¬ InRange (reg m2 .rax) (8 * n) a) → BytesAt m'.dmem (reg m2 .rax) row)

end

public section

/-- **A padding by `calloc`, placed** from a function's code `code` placed at `k`: its blocks at their offsets in
`code`, the label `lbl` at `b3`'s, and their runs. -/
theorem PadCode.of [Host] {code : List Directive} {k o o3 n : Nat} {lbl : Label} {b0 b1 b2 b3 : List Directive}
    (hp : Placed code k) (h0 : b0.IsInfixAt code o) (h1 : b1.IsInfixAt code (o + b0.length))
    (h2 : b2.IsInfixAt code (o + b0.length + b1.length)) (h3 : b3.IsInfixAt code o3)
    (hl : code[o3]? = some (.label lbl)) (hne : b0 ≠ [] ∧ b1 ≠ [] ∧ b2 ≠ [] ∧ b3 ≠ []) (bound : 8 * n < 2 ^ 63)
    (head : ∃ S0, exec b0 entryS = some (S0, .call "calloc") ∧ HeadOk n S0)
    (tst : ∃ S1, exec b1 backS = some (S1, .cond tstC lbl) ∧
      (∃ S2, exec b2 S1 = some (S2, .ret (.load 0 16 8)) ∧ FillOk n S2) ∧
      ∃ S3, exec b3 S1 = some (S3, .call handleError)) :
    PadCode (k + o) (k + o3) n lbl b0 b1 b2 b3 where
  in0 := h0.trans hp.1 hne.1
  in1 := by rw [Nat.add_assoc]; exact h1.trans hp.1 hne.2.1
  in2 := by rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc o]; exact h2.trans hp.1 hne.2.2.1
  in3 := h3.trans hp.1 hne.2.2.2
  at3 := hp.label hl
  bound := bound
  head := head
  tst := tst

/-- **The entry of a function with `F` bytes of frame that calls `calloc`**: with `S ≥ F` bytes of stack, `out`
mapped off the stack and `calloc`'s GOT slot, the environment is well formed and describes `m`. -/
theorem gotEntry_ok [Kraken.Labels] {m : MachineData} {S F : Nat} (hst : StackOk m S) (hF : F ≤ S)
    (hom : Mapped m.dmem (reg m .rdi) 24) (honw : NoWrap (reg m .rdi) 24)
    (hoap : Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8))
    (hgot : GotAt m S [(reg m .rdi, 24)] ["calloc"]) (ret : BitVec 64) :
    (gotEnv F m ret).WF ∧ Match (gotEnv F m ret) (gotEntry F) m := by
  have hS0 := hst.1
  have hr := (rspOf m).isLt
  have hrtop := hst.2.1
  have hgl : ("calloc" : Label) ∈ ["calloc"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, hga⟩ := hgot.1 "calloc" hgl
  have hgo := hga _ (List.mem_singleton_self _)
  dsimp only at hgo
  unfold NoWrap at honw hgnw
  have hrF : (stackBelow m F).toNat = (rspOf m).toNat - F := stackBelow_toNat (by omega)
  have hrS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold Apart at hoap hgo hgs
  rw [hrS] at hoap hgs
  have hfm : Mapped m.dmem (stackBelow m F) (F + 8) := fun i hi ↦ by
    have := hst.2.2 (S - F + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F + i) =
      stackBelow m F + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, hrF, hrS, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega] at this
  refine ⟨?_, ?_⟩
  · refine Env.wf_of ⟨⟨hfm, show NoWrap (stackBelow m F) (F + 8) by unfold NoWrap; rw [hrF]; omega⟩,
      ⟨hom, show NoWrap (reg m .rdi) 24 by unfold NoWrap; omega⟩,
      ⟨hgot.mapped hgl, show NoWrap (gotAddr "calloc") 8 by unfold NoWrap; omega⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · show Apart (stackBelow m F) (F + 8) (reg m .rdi) 24
        unfold Apart; rw [hrF]; omega
      · rw [List.mem_singleton] at he; subst he
        show Apart (stackBelow m F) (F + 8) (gotAddr "calloc") 8
        unfold Apart; rw [hrF]; omega
    · rw [List.mem_singleton] at he; subst he
      show Apart (reg m .rdi) 24 (gotAddr "calloc") 8
      unfold Apart; omega
  · have hb := match_ofMachine (m := m)
      (regions := [(stackBelow m F, F + 8), (reg m .rdi, 24), (gotAddr "calloc", 8)])
      (vars := fun _ ↦ 0) (ret := ret) (sregions := [F + 8, 24, 8])
      (known := [(.rsp, .ptr 0 F), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "calloc@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨(frame_rsp (m := m) F 0).trans (BitVec.add_zero _) |>.symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "calloc")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using hgot.byte hgl hi

theorem tst_eval [Kraken.Labels] (m : MachineData) (regions : List (BitVec 64 × Nat))
    (vars : Nat → BitVec 64) (ret : BitVec 64) :
    tstC.eval (Env.ofMachine m regions vars ret) = (NativeRustcX64.reg m .rax == 0) := by
  simp [tstC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Env.ofMachine, NativeRustcX64.reg]

theorem savedRegs_saved : ∀ q ∈ savedRegs, calleeSaved q = true := by decide

theorem mem_savedRegs {q : Reg64} (h : calleeSaved q = true) : q ∈ savedRegs := by
  cases q <;> simp_all [calleeSaved, savedRegs]

theorem handleError_stop : handleError ∈ stopEntries := by decide

theorem sub_add_16 (r : BitVec 64) : r - 16#64 + BitVec.ofNat 64 16 = r :=
  BitVec.sub_add_cancel r 16#64

/-- A write that does not cover byte `o + i` of region `r` leaves the newest write there. -/
theorem findWrite_skip {r o i : Nat} {w : Write} {ws : List Write}
    (hw : ¬ (w.r = r ∧ w.off ≤ o + i ∧ o + i < w.off + w.n)) {v : Sym}
    (h : findWrite r (o + i) ws = some (v, i)) : findWrite r (o + i) (w :: ws) = some (v, i) := by
  rw [findWrite_cons]
  split
  · contradiction
  · exact h

variable [Host] {k k3 n : Nat} {lbl : Label} {b0 b1 b2 b3 : List Directive}

/-- **The padding's run**: from `PadPre` with `S` bytes of stack, `Sc + 16` of them for `calloc`'s contract, the
function returns with `PadPost` or reaches `handle_error`. -/
theorem pad_run (hc : PadCode k k3 n lbl b0 b1 b2 b3) {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc)
    (hS : Sc + 16 ≤ S) (hn : 0 < n) (σ : RtState) :
    SpecOrStop (Host.addrOf k) (PadPre rt S σ) (PadPost rt Sc 16 σ n (List.replicate (8 * n) 0)) := by
  intro m ⟨hrt, hdf, hom, honw, hoap, hgot, hono⟩
  obtain ⟨S0, hx0, hmem0, hrsp1, hrdi1, hrsi1, hrbx1, hkr1⟩ := hc.head
  obtain ⟨S1, hx1, ⟨S2, hx2, hmem2, hrsp4, hrax4, hrbx4, hkr4⟩, S3, hx3⟩ := hc.tst
  have hst := hrt.1
  have hS0 := hst.1
  have hr := (rspOf m).isLt
  have hrtop := hst.2.1
  have hst16 : StackOk m 16 := StackOk.mono hst (by omega)
  unfold NoWrap at honw
  have hr16 : (rspOf m - 16#64).toNat = (rspOf m).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hrS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hfm : Mapped m.dmem (rspOf m - 16#64) 24 := fun i hi ↦ by
    have := hst.2.2 (S - 16 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 16 + i) =
      rspOf m - 16#64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega] at this
  -- The environment at entry.
  let env := gotEnv 16 m (Host.addrOf (k + b0.length)).toBitVec
  obtain ⟨hwf, hm⟩ := gotEntry_ok (F := 16) hst (by omega) hom (by unfold NoWrap; omega) hoap hgot
    (Host.addrOf (k + b0.length)).toBitVec
  refine exec_then (R := _) hc.in0 hx0 hwf (fun _ _ ↦ rfl) hm fun st hm1 hpc ↦ ?_
  have ersp : rspOf st.data = rspOf m - 16#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]; exact BitVec.add_zero _
  have erbx : reg st.data .rbx = reg m .rdi := by
    show st.data.regs.get64 .rbx = _
    rw [hm1.regs _ _ hrbx1]; exact BitVec.add_zero _
  have hb0 : env.regions[0]? = some (rspOf m - 16#64, 24) := rfl
  -- What the entry block writes: the saved RBX and the return address, below RSP.
  have hso1 : SameOutside m.dmem st.data.dmem (InRange (rspOf m - 16#64) 16) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem0] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only [stackBelow] at h1 h2 <;> bv_omega
  have hrbxw : BytesAt st.data.dmem (rspOf m - 16#64 + BitVec.ofNat 64 8)
      ((List.range 8).map (Sym.byteOf ((Sym.reg .rbx).eval env))) :=
    hm1.bytesAt_write hb0 (by decide) fun i hi ↦ by
      rw [hmem0]
      exact findWrite_skip (by simp only; omega) (findWrite_head hi)
  have hk1m : Kept m.dmem st.data.dmem := hm1.kept hwf
  have hpre : RtPre rt Sc σ st.data :=
    RtPre.of_push (j := 16) (RtPre.mono hrt hS) ersp hk1m hso1
  have erdi : reg st.data .rdi = BitVec.ofNat 64 (8 * n) := by
    show st.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]; rfl
  have ersi : reg st.data .rsi = 1#64 := by
    show st.data.regs.get64 .rsi = _
    rw [hm1.regs _ _ hrsi1]; rfl
  have hdf1 : st.data.df = false := hm1.df.trans hdf
  have hpos : 0 < (reg st.data .rdi).toNat * (reg st.data .rsi).toNat := by
    rw [erdi, ersi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bound; omega)]
    show 0 < 8 * n * 1
    omega
  refine call_then hpc (hcal σ) ⟨hpre, hpos, hdf1⟩ fun st' hpc' hrsp' ⟨hcp, hdf2⟩ ↦ ?_
  obtain ⟨σ', ⟨⟨hsv, -, -, hso, -⟩, -⟩, -⟩ := id hcp
  have ersp' : rspOf st'.data = rspOf m - 16#64 + 8#64 := by rw [hrsp', ersp]
  -- The frame above `calloc`'s return address is as the entry block left it.
  have hfr : ∀ q, InRange (rspOf m - 8#64) 16 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    refine hso q fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · refine hrt.2.2.2.1 q ?_ h'
      unfold scratchRet InRange at hq ⊢
      bv_omega
    · unfold scratch InRange at h' hq
      rw [ersp] at h'
      bv_omega
    · exact h'
    · have hq' : (st.data.dmem.get? q).isSome := by
        refine hk1m _ ?_
        have := hst.2.2 (S - 8 + (q - (rspOf m - 8#64)).toNat) (by unfold InRange at hq; omega)
        rwa [show rspOf m - BitVec.ofNat 64 S +
            BitVec.ofNat 64 (S - 8 + (q - (rspOf m - 8#64)).toNat) = q by
          unfold InRange at hq; bv_omega] at this
      rw [Option.isNone_iff_eq_none] at h'
      rw [h'] at hq'
      exact absurd hq' (by decide)
  -- The environment at `calloc`'s return.
  let ret3 := (Host.addrOf (k3 + b3.length)).toBitVec
  let env2 := Env.ofMachine st'.data [(stackBelow m 16, 16 + 8), (reg m .rdi, 24)] (fun _ ↦ 0) ret3
  have hkm2 : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome :=
    fun q ho hq ↦ hsv.2 _ (fun h ↦ h.elim ho False.elim) (hk1m _ hq)
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hkm2 _ (hrt.2.2.2.1 _ (by
      rw [show (stackBelow m 16, 16 + 8).1 + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 16 + i) by
        apply BitVec.eq_of_toNat_eq
        rw [show (stackBelow m 16, 16 + 8).1 = rspOf m - 16#64 from rfl, BitVec.toNat_add, BitVec.toNat_add, hr16, hrS,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega]
      show (_ + BitVec.ofNat 64 (S - 16 + i) - _).toNat < S + 8
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)) (hfm i hi), show NoWrap (rspOf m - 16#64) 24 by
      unfold NoWrap; rw [hr16]; omega⟩, ⟨fun i hi ↦ hkm2 _ (hono i hi) (hom i hi), show NoWrap (reg m .rdi) 24 by
      unfold NoWrap; omega⟩, trivial⟩ (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    show Apart (rspOf m - 16#64) 24 (reg m .rdi) 24
    unfold Apart at hoap ⊢; rw [hr16]; rw [hrS] at hoap; omega
  have erbx' : reg st'.data .rbx = reg m .rdi := (hsv.1 .rbx rfl).trans erbx
  have hm2 : Match env2 backS st'.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨ersp', (erbx'.trans (BitVec.add_zero _).symm), trivial⟩
      trivial trivial trivial
  refine exec_at hc.in1 hx1 hwf2 (fun _ h ↦ by cases h) hpc' hm2 fun st2 hm3 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  have ht : tstC.eval env2 = (NativeRustcX64.reg st'.data .rax == 0) := tst_eval _ _ _ _
  by_cases hz : reg st'.data .rax = 0
  · -- `calloc` failed: on to `handle_error`.
    replace hpc2 : st2.pc = Host.addrOf k3 := by
      simp only [ht, hz, beq_self_eq_true, ↓reduceIte] at hpc2
      rw [hpc2, hc.at3]
    refine exec_at hc.in3 hx3 hwf2 (fun _ _ ↦ rfl) hpc2 hm3 fun st3 _ hpc3 ↦ .done _ (.inr ?_)
    exact ⟨handleError, handleError_stop, hpc3.1⟩
  · -- `calloc` succeeded: fill `out` and return.
    replace hpc2 : st2.pc = Host.addrOf (k + b0.length + b1.length) := by
      simp only [ht, beq_iff_eq, hz, ↓reduceIte] at hpc2
      exact hpc2
    refine exec_at hc.in2 hx2 hwf2 (fun _ h ↦ by cases h) hpc2 hm3 fun st3 hm4 hpc3 ↦ .done _ (.inl ?_)
    have hb1 : env2.regions[1]? = some (reg m .rdi, 24) := rfl
    have hw : ∀ o (v : Sym), o + 8 ≤ 24 →
        (∀ i < 8, findWrite 1 (o + i) S2.mem = some (v, i)) →
        UsizeAt st3.data.dmem (reg m .rdi + BitVec.ofNat 64 o) (v.eval env2).toNat :=
      fun o v ho h ↦ ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ by
        have := hm4.bytesAt_write hb1 ho h i (by simpa using hi)
        simpa only [List.getElem_map, List.getElem_range] using this
    have hlit : ∀ c : Nat, c < 2 ^ 64 → ((Sym.lit c).eval env2).toNat = c := fun c hc ↦ by
      simp only [Sym.eval, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
    have hso3 : SameOutside st'.data.dmem st3.data.dmem (InRange (reg m .rdi) 24) := by
      intro q hq
      refine hm4.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      rw [hmem2] at hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only at h1 h2 <;>
        bv_omega
    refine ⟨?_, ?_, st.data, st'.data, erdi, ersi, ersp, hk1m, hso1, hcp, hdf2, hz, hm4.kept hwf2,
      fun q hq ↦ hso3 q fun h ↦ hq (.inl h), ?_, ?_, ?_, ?_, hm4.df, ?_, fun hap i hi ↦ ?_⟩
    · simp only [PcOk] at hpc3
      rw [hpc3]
      exact load_ret (F := 16) (rest := [(reg m .rdi, 24)]) hst16 fun j hj ↦ by
        rw [hfr _ (by unfold InRange; bv_omega)]
        exact hso1 _ fun h' ↦ by unfold InRange at h'; bv_omega
    · show st3.data.regs.get64 .rsp = _
      rw [hm4.regs _ _ hrsp4]
      exact frame_rsp (m := st'.data) (rest := [(reg m .rdi, 24)]) 16 8
    · have := hw 0 (.lit n) (by decide) fun i hi ↦ by
        rw [hmem2]
        exact findWrite_skip (by simp only; omega) (findWrite_skip (by simp only; omega)
          (findWrite_head hi))
      rwa [hlit n (by have := hc.bound; omega), BitVec.add_zero] at this
    · exact hw 8 (.reg .rax) (by decide) fun i hi ↦ by
        rw [hmem2]
        exact findWrite_skip (by simp only; omega) (findWrite_head hi)
    · have := hw 16 (.lit n) (by decide) fun i hi ↦ by
        rw [hmem2]
        exact findWrite_head hi
      rwa [hlit n (by have := hc.bound; omega)] at this
    · show st3.data.regs.get64 .rax = _
      rw [hm4.regs _ _ hrax4]
      exact BitVec.add_zero _
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · show st3.data.regs.get64 .rbx = _
        rw [hm4.regs _ _ hrbx4]
        refine KeccakF.load_of_wordAt (BytesAt.of_same hrbxw fun i hi ↦ ?_)
        simp only [List.length_map, List.length_range] at hi
        refine hfr _ ?_
        show InRange (rspOf m - 8#64) 16 (rspOf m - 16#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
        rw [show rspOf m - 16#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i =
          rspOf m - 8#64 + BitVec.ofNat 64 i by bv_omega]
        exact inRange_add (by decide) (by omega)
      · rw [hm4.regs _ _ (hkr4 q hq')]
        exact (hsv.1 q (savedRegs_saved q hq)).trans (hm1.regs _ _ (hkr1 q hq'))
    · -- The buffer, apart from `out`, keeps `calloc`'s zeros.
      obtain ⟨-, -, hzero⟩ := hcp
      have hN : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = 8 * n := by
        rw [erdi, ersi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.bound; omega)]
        simp
      rw [hN] at hzero
      simp only [List.length_replicate] at hi
      rw [hso3 _ (fun h ↦ hap _ h (inRange_add (by have := hc.bound; omega) hi))]
      exact (hzero hz).2 i (by rw [List.length_replicate]; exact hi)

end

/-! ## `Table::padding`'s postcondition -/

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sc n : Nat} {σ σ' : RtState} {W G R : BitVec 64 → Prop}
  {m m1 m2 m' : MachineData} {p : BitVec 64}

/-- **A run's effect, then writes to bytes `R`** that the runtime does not own, none of its GOT slots. -/
theorem frame_then_writes (hf : Frame rt σ σ' W G m m2) (hk : Kept m2.dmem m'.dmem) (hw : SameOutside m2.dmem m'.dmem R)
    (hown : ∀ p, R p → ¬ σ'.own p) (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ R (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ' (fun p ↦ W p ∨ R p) G m m' := by
  obtain ⟨hk0, hinv, hla, hs, ho, hgs⟩ := hf
  refine ⟨fun p ho hp ↦ hk p (hk0 p ho hp), rt.inv_frame σ' _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    LiveApart.of_kept hla hk, fun p hp ↦ (hw p fun h ↦ hp (.inr (.inl (.inr h)))).trans
      (hs p fun h ↦ hp (h.imp id fun h ↦ h.imp .inl id)), ho, GotSlots.of_sameOutside hgs.1 hw hgot, hgs.2⟩

/-- **At the function's return**, its `RtPost`: the callee-saved registers kept, every write on the scratch stack,
the runtime's, unmapped or in the gift `G`. -/
theorem rtPost_of_frame (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hf : Frame rt σ σ' W G m m')
    (hG : ∀ p, G p → (m'.dmem.get? p).isSome)
    (hW : ∀ p, W p → scratch m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) : RtPost rt S σ σ' G m m' :=
  ⟨⟨hs, fun p hp h ↦ Classical.byCases (hG p) fun hg ↦ hf.1 p (fun h' ↦ hp (h'.imp_right fun h ↦ hg h)) h⟩, hf.2.1, hf.2.2.1, fun p hp ↦ hf.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | h | h | h
      · exact .inl h
      · rcases hW p h with h | h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))), hf.2.2.2.2.1, hf.2.2.2.2.2⟩

omit [Kraken.Labels] in
/-- Byte `i` of `n` bytes that do not wrap around is in their range. -/
theorem inRange_of_noWrap {a : BitVec 64} {i : Nat} (h : NoWrap a n) (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at h
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

omit [Kraken.Labels] in
/-- The bytes of a region that are mapped and none of the runtime's, by address. -/
theorem inRange_mine {d : DataMem} {a : BitVec 64} (hmap : Mapped d a n) (hown : ∀ i < n, ¬ σ.own (off a i))
    {q : BitVec 64} (hq : InRange a n q) : (d.get? q).isSome ∧ ¬ σ.own q := by
  have he : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact ⟨he ▸ hmap _ hq, he ▸ hown _ hq⟩

omit [Kraken.Labels] in
/-- **A handed-out byte is none of the caller's**: it was the runtime's or unmapped at the allocation, so not a byte
mapped at `m` (before it) that the runtime does not own. -/
theorem handed_not_mine (hk1 : Kept m.dmem m1.dmem) (hand : Handed Sc σ σ' (fun _ ↦ False) m1 m2 p n) {q : BitVec 64}
    (hq : InRange p n q) (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q) : False := by
  have he : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rcases (hand.2.2 _ hq).1 with h | h | h
  · exact ho (he ▸ h)
  · exact not_isNone_of_isSome hm (isNone_of_kept hk1 (he ▸ h))
  · exact h

/-- A byte mapped at `m` and none of the runtime's is still none of it after an allocation. -/
theorem rtPost_not_own (hrtp : RtPost rt Sc σ σ' (fun _ ↦ False) m1 m2) (hk1 : Kept m.dmem m1.dmem) {q : BitVec 64}
    (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q) : ¬ σ'.own q := fun ho' ↦ by
  rcases hrtp.2.2.2.2.1 q ho' with h | h | h
  · exact ho h
  · exact not_isNone_of_isSome hm (isNone_of_kept hk1 h)
  · exact h

/-- **A block handed out since `m` is fresh** at a later state `m'` that keeps memory mapped. -/
theorem fresh_of_handed (hrt : RtPre rt S σ m) (hk1 : Kept m.dmem m1.dmem)
    (hand : Handed Sc σ σ' (fun _ ↦ False) m1 m2 p n) (hlive : σ'.live = (p, n) :: σ.live) (hn : 0 < n)
    (hk : Kept m2.dmem m'.dmem) : Fresh S σ σ' m m' p n := by
  have hin : ∀ i < n, InRange p n (p + BitVec.ofNat 64 i) := fun i hi ↦ inRange_of_noWrap hand.2.1 hi
  refine ⟨⟨fun i hi ↦ hk _ (hand.1 i hi), hand.2.1, fun i hi ↦ ⟨(hand.2.2 i hi).1.imp id fun h ↦
      h.imp (isNone_of_kept hk1) id, (hand.2.2 i hi).2.1, fun hs ↦ ?_⟩⟩, hlive ▸ List.mem_cons_self, fun hl ↦ ?_⟩
  · obtain ⟨hm, ho⟩ := Commit.X64.Finish.stack_ok hrt hs
    exact handed_not_mine hk1 hand (hin i hi) hm ho
  · obtain ⟨hown0, -, hmap0⟩ := hrt.2.2.1
    have := handed_not_mine hk1 hand (hin 0 hn) ((hmap0 _ hl).1 0 hn) (hown0 _ hl 0 hn)
    exact this

end

/-- Zero words are zero bytes. -/
theorem flatMap_zero (n : Nat) : (List.replicate n (0 : K)).flatMap K.toBytes = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show 8 * (n + 1) = 8 + 8 * n by omega, List.replicate_add]
    rfl

/-- **`PadPost` is `Table::padding`'s postcondition** for a table whose padding row is `kind.padding`, from
`Table::padding`'s precondition with `S` bytes of stack, `Sc + j` of them `calloc`'s and the frame's. -/
theorem paddingPost_of [Kraken.Labels] {rt : Runtime} {S Sc j : Nat} {σ : RtState} {kind : TableKind}
    {m m' : MachineData} (hpre : PaddingPre rt S σ kind m) (hS : Sc + j ≤ S) (hn : 0 < kind.padding.size)
    (hb : 8 * kind.padding.size < 2 ^ 63)
    (h : PadPost rt Sc j σ kind.padding.size (kind.padding.toList.flatMap K.toBytes) m m') :
    PaddingPost rt S σ kind m m' := by
  obtain ⟨hrt, -, hdf, hom, ⟨hreg, -⟩, -⟩ := hpre
  obtain ⟨⟨hnw, -⟩, hown, hga⟩ := hreg _ List.mem_cons_self
  obtain ⟨m1, m2, hrdi1, hrsi1, hrsp1, hk1, hso1, hcal, hdf2, hp0, hk3, hso3, hu0, hu8, hu16, hrax, hdf', hsv,
    hrow⟩ := h
  unfold PaddingPost
  set n := kind.padding.size
  obtain ⟨σ', ⟨hrtp, halloc⟩, -⟩ := hcal
  have hN : (reg m1 .rdi).toNat * (reg m1 .rsi).toNat = 8 * n := by
    rw [hrdi1, hrsi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp
  simp only [hN] at halloc
  rcases halloc with ⟨h0, -⟩ | ⟨-, hand, halign, hlive⟩
  · exact absurd h0 hp0
  have hS0 := hrt.1.1
  have hr := (rspOf m).isLt
  have hj : (rspOf m - BitVec.ofNat 64 j).toNat = (rspOf m).toNat - j := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hframe : ∀ q, InRange (rspOf m - BitVec.ofNat 64 j) j q → scratch m S q := fun q hq ↦ by
    unfold InRange at hq; unfold scratch InRange; bv_omega
  have hout : ∀ q, InRange (reg m .rdi) 24 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q ↦ inRange_mine hom hown
  have hblk : ∀ q, InRange (reg m2 .rax) (8 * n) q → ¬ σ'.own q := fun q hq ↦ by
    have he : reg m2 .rax + BitVec.ofNat 64 (q - reg m2 .rax).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact he ▸ (hand.2.2 _ hq).2.1
  have f1 : Frame rt σ σ (InRange (rspOf m - BitVec.ofNat 64 j) j) (fun _ ↦ False) m m1 :=
    Frame.of_writes hrt hk1 hso1 fun q hq ↦ Commit.X64.Finish.scratch_ret (hframe q hq)
  have f3 := frame_then_writes (f1.trans (Frame.of_post hrtp)) hk3 hso3 (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact rtPost_not_own hrtp hk1 (hout q hq).1 (hout q hq).2
      · obtain ⟨hm, ho⟩ := Commit.X64.Finish.stack_ok hrt (Commit.X64.Finish.scratch_ret (hframe q hq))
        exact rtPost_not_own hrtp hk1 hm ho
      · exact hblk q hq)
    fun l hl i hi hq ↦ by
      rcases hq with hq | hq | hq
      · exact hga l hl i hi hq
      · exact hrt.2.2.2.2.2 l hl i hi (Commit.X64.Finish.scratch_ret (hframe _ hq))
      · exact hrtp.2.2.2.2.2.1.2.1 _ (hlive ▸ List.mem_cons_self) l hl i hi hq
  refine ⟨σ', reg m2 .rax, rtPost_of_frame (fun r hr ↦ hsv r (mem_savedRegs hr))
      (f3.mono (fun _ h ↦ h) fun _ h ↦ h.elim False.elim False.elim)
      (fun q hq ↦ f3.kept_at (hout q hq).1 (hout q hq).2 fun h ↦ h.elim False.elim False.elim) fun q hq ↦ ?_,
    fun b hb ↦ hlive ▸ List.mem_cons_of_mem _ hb, hdf'.trans hdf2,
    ⟨n, hu0, hu8, hu16, Nat.le_refl _, by omega, hp0, halign 3 (by omega) (by omega)⟩, hu0,
    fresh_of_handed hrt hk1 hand hlive (by omega) hk3, by rw [Array.length_toList]; exact hand.2.1,
    hrow fun a ha hb ↦ handed_not_mine hk1 hand hb (hout a ha).1 (hout a ha).2⟩
  rcases hq with (hq | hq) | hq | hq | hq
  · exact .inl (hframe q hq)
  · exact .inl (by unfold scratch InRange at hq ⊢; rw [hrsp1] at hq; bv_omega)
  · exact .inr (.inr (.inr hq))
  · exact .inl (hframe q hq)
  · have he : reg m2 .rax + BitVec.ofNat 64 (q - reg m2 .rax).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rcases (hand.2.2 _ hq).1 with h | h | h
    · exact .inr (.inl (he ▸ h))
    · exact .inr (.inr (.inl (isNone_of_kept hk1 (he ▸ h))))
    · exact h.elim

/-- **A padding by `calloc` meets `Table::padding`'s contract** for a table whose padding row is its `n` zeros, with
`S` bytes of stack, `Sc + 16` of them `calloc`'s. -/
theorem padding_spec [Host] {k k3 n : Nat} {lbl : Label} {b0 b1 b2 b3 : List Directive}
    (hc : PadCode k k3 n lbl b0 b1 b2 b3) {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc) (hS : Sc + 16 ≤ S)
    (hn : 0 < n) {kind : TableKind} (hpad : kind.padding = Array.replicate n 0) (σ : RtState) :
    SpecOrStop (Host.addrOf k) (PaddingPre rt S σ kind) (PaddingPost rt S σ kind) := by
  intro m hpre
  have hrt := hpre.1
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hpre.2.2.2.2.1.1 _ List.mem_cons_self
  obtain ⟨hgot, -⟩ := ProverAsm.Bus.X64.gotAt_of_regions (syms := ["calloc"]) hrt hpre.2.2.2.2.1 (by decide)
  refine (pad_run hc hcal hS hn σ m ⟨hrt, hpre.2.2.1, hpre.2.2.2.1, hnw, hap, hgot, hown⟩).mono fun st h ↦
    h.imp (fun h ↦ ⟨h.1, h.2.1, paddingPost_of hpre hS (by rw [hpad, Array.size_replicate]; exact hn)
      (by rw [hpad, Array.size_replicate]; exact hc.bound)
      (by rw [hpad, Array.size_replicate, Array.toList_replicate, flatMap_zero]; exact h.2.2)⟩) id

end

end ProverAsm.Layout.X64.Tables
