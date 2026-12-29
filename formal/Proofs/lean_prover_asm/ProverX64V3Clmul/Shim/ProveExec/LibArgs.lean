module

public import ProverX64V3Clmul.Shim.ProveExec.LibCalls
public import ProverX64V3Clmul.Shim.Drop.Env
public import ProverAsm.Runtime.LibcWitness.Pool
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# The code before three library calls of `cpu::prove_execution` (x86-64)

The arguments of the calls in `LibCalls`, from the pinned blocks that lead to them:

- `powers_args`, 166 to 186: `malloc`'s size, or one of the two other ends (the overflow's branch at 176, the empty table's at 191);
- `copy_args`, 2624 to 2631: `memcpy`'s two areas and length;
- `page_enter`, 2632 to 2639, or to 2645 if the count is zero, and `page_load`, 2639 to 2642: the loop over the pages, and `free`'s argument;
- `page_run`, 2639 to 2643: one page loaded and freed, with `free`'s contract.

`powers_args` also says that no memory outside the frame changes (`frame_same`), `copy_args` that only the frame's word at 448 does, which
holds the source's word at 288.

Each starts at a directive inside the function, from hypotheses on the frame (`FrameOk`: its first 2208 bytes), on the registers and on the memory there. No
theorem here says that a run of `cpu::prove_execution` reaches these directives in such a state.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)
open ProverX64V3Clmul.Shim.Drop (wf_of_list loadW)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs bytes_of_wordAt)

@[expose] public section

/-! ## The blocks -/

/-- The registers `rs` are as at the block's start. -/
abbrev Keeps (rs : List Reg64) (S' : SState) : Prop := ∀ r ∈ rs, S'.reg r = some (.reg r)

/-- A block that reads and writes the frame alone. -/
abbrev fr0 (known : List (Reg64 × Sym) := []) : SState := init [2208] ((.rsp, .ptr 0 0) :: known)

/-- A block that also reads the GOT slot `g` of `l`. -/
abbrev frG (g l : Label) : SState :=
  (init [2208, 8] [(.rsp, .ptr 0 0)] [] [] [(.label g, 1, 0)]).withKnownBytes 1 0 8 (.label l)

/-- `size > 2 ^ 61 - 1`, as `seta` sets it. -/
abbrev over : SBool := .and (.not (.cmp .ult .W64 (.reg .rsi) (.lit 2305843009213693951)))
  (.not (.cmp .eq .W64 (.reg .rsi) (.lit 2305843009213693951)))

/-- `166` to `176`: the capacity's test and its store at 160. -/
theorem blk166 : Runs (sl peCode 166 10) (fr0 [(.rbp, .lit 2305843009213693951), (.rcx, .lit 9223372036854775808)]) fun S' x =>
    (∃ A, x = .cond (.cmp .eq .W8 (.bin .or .W8 A (.bin .merge .W8 (.reg .rax) (.ite over (.lit 1) (.lit 0)))) (.lit 0))
      ".LCpuProveExecution_22") ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.bin .mul .W64 (.reg .rsi) (.lit 8)) ∧
    (∀ t < 8, findWrite 0 (160 + t) S'.mem = some (.reg .rsi, t)) ∧ writesWithin S' [(0, 0, 2208)] = true := by
  refine ⟨_, _, rfl, ⟨_, rfl⟩, rfl, rfl, ?_⟩
  decide +kernel

/-- `179` to `184`: the test for zero; the store at 104 is not the size's. -/
theorem blk179 : Runs (sl peCode 179 5) fr0 fun S' x =>
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)) ".LCpuProveExecution_25" ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.reg .rbx) ∧ S'.mem = [⟨0, 104, 8, .load 0 632 8⟩] := by
  decide +kernel

/-- `184` to the call at `186`. -/
theorem blk184 : Runs (sl peCode 184 2) (init []) fun S' x => x = .fall ∧ S'.mem = [] ∧ S'.reg .rsp = some (.reg .rsp) ∧
    S'.reg .rdi = some (.reg .rbx) := by
  decide +kernel

/-- `2624` to the call at `2631`: region 1 the program, at the address in the frame's word 192. -/
theorem blk2624 : Runs (sl peCode 2624 7) (init [2208, 296] [(.rsp, .ptr 0 0)] [] [] [(.load 0 192 8, 1, 0)]) fun S' x =>
    x = .fall ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rdi = some (.ptr 0 480) ∧ S'.reg .rsi = some (.load 0 192 8) ∧
    S'.reg .rdx = some (.lit 296) ∧ writesWithin S' [(0, 448, 456)] = true ∧
    S'.reg .rbp = some (.reg .rbp) ∧ ∀ t < 8, findWrite 0 (448 + t) S'.mem = some (.load 1 288 8, t) := by
  decide +kernel

/-- `2632` to `2637`: the pages' `Vec`. -/
theorem blk2632 : Runs (sl peCode 2632 5) (frG "free@GOTPCREL" "free") fun S' x =>
    x = .cond (.cmp .eq .W64 (.bin .and .W64 (.load 0 496 8) (.load 0 496 8)) (.lit 0)) ".LCpuProveExecution_431" ∧
    S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rbx = some (.load 0 488 8) ∧
    S'.reg .r14 = some (.load 0 496 8) ∧ S'.reg .r12 = some (.label "free") ∧ S'.reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- The label after the loop. -/
theorem exit_code : peCode[2645]? = some (.label ".LCpuProveExecution_431") := by decide +kernel

/-- `2637` to `2639`: the index from zero. -/
theorem blk2637 : Runs (sl peCode 2637 2) (init []) fun S' x => x = .fall ∧ S'.mem = [] ∧
    Keeps [.rsp, .rbx, .r14, .r12, .rbp] S' ∧ S'.reg .r15 = some (.lit 0) := by
  decide +kernel

/-- `2639` to the call at `2642`: region 0 the page's pointer. -/
theorem blk2639 : Runs (sl peCode 2639 3)
    (init [8] [] [] [] [(.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .r15) (.lit 8)), 0, 0)]) fun S' x =>
    x = .fall ∧ S'.mem = [] ∧ Keeps [.rsp, .rbx, .r14, .r12, .rbp] S' ∧
    S'.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ S'.reg .rdi = some (.load 0 0 8) := by
  decide +kernel

theorem reach_code : peCode[179]? = some (.label ".LCpuProveExecution_22") ∧
    peCode[191]? = some (.label ".LCpuProveExecution_25") ∧ 2700 ≤ peCode.length := by
  decide +kernel

/-! ## The machine -/

/-- The frame's first 2208 bytes are data memory and do not wrap around. -/
def FrameOk (m : MachineData) : Prop := Mapped m.dmem (rspOf m) 2208 ∧ NoWrap (rspOf m) 2208

section
variable [Host] {k : Nat} {st : MachineState}

/-- A block that is no call. -/
theorem blkE (hp : NativeRustcX64.Placed peCode k) {i c : Nat} {S0 S' : SState} {x : Exit} {env : Env}
    (hx : exec (sl peCode i c) S0 = some (S', x)) (hi : i + c ≤ 2700) (hc : 0 < c) (hnc : ∀ l, x ≠ .call l)
    (hwf : env.WF) (hm : Match env S0 st.data) (hpc : st.pc = Host.addrOf (k + i)) {R : MachineState → Prop}
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + (i + c))) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hl := reach_code.2.2
  refine exec_at (sl_in hp (by omega) hc) hx hwf (fun l h => absurd h (hnc l)) hpc hm fun st' hm' hpc' => ?_
  rw [sl_len (by omega), Nat.add_assoc] at hpc'
  exact cont st' hm' hpc'

omit [Host] in
theorem wf_fr [Kraken.Labels] {m : MachineData} (h : FrameOk m) :
    (Env.ofMachine m [(rspOf m, 2208)] (fun _ => 0) 0).WF :=
  wf_of_list (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h) (List.pairwise_singleton _ _)

omit [Host] in
theorem wf_fr2 [Kraken.Labels] {m : MachineData} {b : BitVec 64} {n : Nat} (h : FrameOk m) (hb : Mapped m.dmem b n)
    (hn : NoWrap b n) (ha : Apart (rspOf m) 2208 b n) :
    (Env.ofMachine m [(rspOf m, 2208), (b, n)] (fun _ => 0) 0).WF :=
  wf_of_list (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact h
    · exact ⟨hb, hn⟩) (List.pairwise_pair.mpr ha)

omit [Host] in
/-- The start state of a block that reads the GOT slot of `l`. -/
theorem match_frG [Kraken.Labels] {m : MachineData} {l g : Label} (hg : gotLabel l = g)
    (hw : ProverAsm.Runtime.WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat) :
    Match (Env.ofMachine m [(rspOf m, 2208), (gotAddr l, 8)] (fun _ => 0) 0) (frG g l) m := by
  subst hg
  have hm := match_ofMachine (m := m) (regions := [(rspOf m, 2208), (gotAddr l, 8)]) (vars := fun _ => 0) (ret := 0)
    (sregions := [2208, 8]) (known := [(.rsp, .ptr 0 0)]) (labels := []) (bounds := [])
    (aliases := [(.label (gotLabel l), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  exact hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun j hj => by
    rw [Nat.zero_add]; exact bytes_of_wordAt hw j hj

omit [Host] in
/-- A block whose writes are in region 0 changes the frame alone. -/
theorem frame_same [Kraken.Labels] {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S' : SState} (hF : FrameOk m)
    (hwf : (Env.ofMachine m ((rspOf m, 2208) :: rs) (fun _ => 0) 0).WF) (hm : Match (Env.ofMachine m ((rspOf m, 2208) :: rs) (fun _ => 0) 0) S' m')
    (hw : writesWithin S' [(0, 0, 2208)] = true) : SameOutside m.dmem m'.dmem (InRange (rspOf m) 2208) :=
  (hm.sameOutside_within hwf.toWFRo hw).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hp
    subst hp
    cases hb
    exact (Runtime.inRange_iff hF.2).2 ⟨h1, h2⟩

omit [Host] in
/-- The load of a word of a region. -/
theorem load_at [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {b : BitVec 64} {r o n v : Nat}
    (h : rs[r]? = some (b, n)) (hw : ProverAsm.Runtime.WordAt m.dmem (b + BitVec.ofNat 64 o) 8 v) :
    (Env.ofMachine m rs (fun _ => 0) 0).load r o 8 = BitVec.ofNat 64 v := by
  rw [loadW, Env.base_ofMachine m rs (fun _ => 0) 0 h]
  show BitVec.ofNat 64 (wordOf m.dmem _ 8) = _
  rw [hw.2]

omit [Host] in
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- An address in region 0. -/
theorem ptr_eval [Kraken.Labels] {m : MachineData} {b : BitVec 64} {n o : Nat} {z : Int} {rs : List (BitVec 64 × Nat)}
    (hz : BitVec.ofInt 64 z = BitVec.ofNat 64 o) :
    (Sym.ptr 0 z).eval (Env.ofMachine m ((b, n) :: rs) (fun _ => 0) 0) = b + BitVec.ofNat 64 o := by
  show b + BitVec.ofInt 64 z = _
  rw [hz]

omit [Host] in
/-- The low bit of a register whose low byte is written over. -/
theorem replaceLow_bit0 (x : BitVec 64) (y : BitVec 8) : (x.replaceLow y)[0] = y[0] := by
  have h : (x.replaceLow y).getLsbD 0 = y.getLsbD 0 := by
    simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, show 0 < 64 from by decide, decide_true,
      Bool.true_and]
    have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ => rfl
    rw [e, BitVec.getLsbD_append]
    rfl
  rwa [BitVec.getLsbD_eq_getElem (by decide), BitVec.getLsbD_eq_getElem (by decide)] at h

omit [Host] in
/-- With the size's bit set, the test of the two bits fails. -/
theorem over_false [Kraken.Labels] {env : Env} {A : Sym} (h : over.eval env = true) :
    (SBool.cmp .eq .W8 (.bin .or .W8 A (.bin .merge .W8 (.reg .rax) (.ite over (.lit 1) (.lit 0)))) (.lit 0)).eval env =
      false := by
  have e : (Sym.ite over (.lit 1) (.lit 0)).eval env = 1#64 := by
    show (if over.eval env then _ else _) = _
    rw [h]
    rfl
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (A.eval env) (BinOp.apply .merge .W8 (env.regs .rax)
    ((Sym.ite over (.lit 1) (.lit 0)).eval env))) 0#64 = false
  rw [e]
  simp only [CmpOp.apply, beq_eq_false_iff_ne]
  intro h0
  have := congrArg (fun x : BitVec Width.W8.bits => x.getLsbD 0) h0
  simp [BinOp.apply, low, ext, replaceLow_bit0] at this

/-- **`malloc`'s size at `186`**: from the capacity `n` in RSI, the run reaches the call only with `0 < n < 2 ^ 61`, RDI
`8 * n` and `n` in the frame's word 160. The other two ends are the overflow's panic (`176`) and the empty table. -/
theorem powers_args (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 166)) (hF : FrameOk st.data)
    (hbp : reg st.data .rbp = 2305843009213693951#64) (hcx : reg st.data .rcx = 9223372036854775808#64) :
    let n := (reg st.data .rsi).toNat
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 176) ∨ s.pc = Host.addrOf (k + 191) ∨
      s.pc = Host.addrOf (k + 186) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = st.data.df ∧ 0 < n ∧ n < 2 ^ 61 ∧
        (reg s.data .rdi).toNat = 8 * n ∧
        ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 160#64) 8 n ∧ Kept st.data.dmem s.data.dmem ∧
        SameOutside st.data.dmem s.data.dmem (InRange (rspOf st.data) 2208)) st := by
  intro n
  obtain ⟨S1, x1, hx, ⟨A, rfl⟩, hrsp, hbx, hw, hin⟩ := blk166
  refine blkE hp hx (by decide) (by decide) nofun (wf_fr hF) (match_ofMachine ⟨rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, hbp, hcx, trivial⟩ trivial trivial trivial) hpc fun s M hpc1 => ?_
  have hW : ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 160#64) 8 n :=
    wordAt_of_write M (r := 0) rfl (by decide) hw (Nat.mod_eq_of_lt (BitVec.isLt _))
  by_cases ho : over.eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0) = true
  · simp only [PcOk, over_false ho, Bool.false_eq_true, ↓reduceIte] at hpc1
    exact .done _ (.inl hpc1)
  have hn : n < 2 ^ 61 := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, Bool.and_eq_true, Bool.not_eq_true',
      not_and, Bool.not_eq_false, beq_iff_eq, BitVec.ult_eq_decide, decide_eq_false_iff_not] at ho
    show (st.data.regs.get64 .rsi).toNat < _
    by_cases hlt : (st.data.regs.get64 .rsi).toNat < 2305843009213693951
    · omega
    · rw [ho hlt]
      decide
  simp only [PcOk] at hpc1
  split at hpc1
  case isFalse => exact .done _ (.inl hpc1)
  have r1 : rspOf s.data = rspOf st.data := (M.regs _ _ hrsp).trans (BitVec.add_zero _)
  have hb : (reg s.data .rbx).toNat = 8 * n := by
    rw [show reg s.data .rbx = _ from M.regs _ _ hbx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, BitVec.toNat_mul, BitVec.toNat_ofNat]
    show n * (8 % 2 ^ 64) % 2 ^ 64 = _
    omega
  have hF1 : FrameOk s.data := by
    unfold FrameOk
    rw [r1]
    exact ⟨fun i hi => M.kept (wf_fr hF) _ (hF.1 i hi), hF.2⟩
  obtain ⟨S2, x2, hx2, rfl, hrsp2, hbx2, hm2⟩ := blk179
  refine blkE hp hx2 (by decide) (by decide) nofun (wf_fr hF1) (match_ofMachine ⟨rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) (hpc1.trans (hp.label reach_code.1)) fun s2 M2 hpc2 => ?_
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval
      (Env.ofMachine s.data [(rspOf s.data, 2208)] (fun _ => 0) 0) = decide (n = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [show (s.data.regs.get64 .rbx).toNat = 8 * n from hb] at this
      simp at this
      omega
    · intro h
      exact BitVec.eq_of_toNat_eq (by rw [show (s.data.regs.get64 .rbx).toNat = 8 * n from hb, h]; rfl)
  simp only [PcOk, hz] at hpc2
  by_cases h0 : n = 0
  · rw [ite_eq_left (decide_eq_true h0)] at hpc2
    exact .done _ (.inr (.inl (hpc2.trans (hp.label reach_code.2.1))))
  rw [ite_eq_right (by simpa using h0)] at hpc2
  have hso := M2.sameOutside_within (wf_fr hF1).toWFRo (lim := [(0, 104, 112)]) (by rw [writesWithin, hm2]; decide)
  have hW2 : ProverAsm.Runtime.WordAt s2.data.dmem (rspOf st.data + 160#64) 8 n := by
    refine ProverAsm.Runtime.WordAt.of_sameOutside hW hso fun i hi _ ⟨q, hq, b, sz, hb', h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    cases hb'
    have := hF.2
    unfold NoWrap at this
    rw [r1] at h2
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
    omega
  obtain ⟨S3, x3, hx3, rfl, hm3, hrsp3, hdi⟩ := blk184
  refine blkE hp hx3 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc2 fun s3 M3 hpc3 => ?_
  refine .done _ (.inr (.inr ⟨hpc3, (M3.regs _ _ hrsp3).trans ((M2.regs _ _ hrsp2).trans ((BitVec.add_zero _).trans r1)),
    M3.df.trans (M2.df.trans M.df), by omega, hn, ?_, by rw [M3.dmem_eq (Env.wf_nil _ _ _) hm3]; exact hW2,
    by rw [M3.dmem_eq (Env.wf_nil _ _ _) hm3]; exact fun q hq => M2.kept (wf_fr hF1) q (M.kept (wf_fr hF) q hq), fun q hq => ?_⟩))
  swap
  · rw [M3.dmem_eq (Env.wf_nil _ _ _) hm3]
    exact (frame_same hF1 (wf_fr hF1) M2 (by rw [writesWithin, hm2]; decide) q (by rwa [r1])).trans (frame_same hF (wf_fr hF) M hin q hq)
  rw [show reg s3.data .rdi = _ from M3.regs _ _ hdi, ← hb]
  exact congrArg BitVec.toNat (M2.regs _ _ hbx2)

/-- **`memcpy`'s arguments at `2631`**: 296 bytes from the program `src` (the frame's word 192) to RSP+480; both areas
are data memory and apart. -/
theorem copy_args (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2624)) (hF : FrameOk st.data)
    {src : BitVec 64} (hs : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 192#64) 8 src.toNat)
    (hm : Mapped st.data.dmem src 296) (hn : NoWrap src 296) (ha : Apart (rspOf st.data) 2208 src 296) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2631) ∧ rspOf s.data = rspOf st.data ∧
      s.data.df = st.data.df ∧ reg s.data .rdi = rspOf st.data + 480#64 ∧ reg s.data .rsi = src ∧
      reg s.data .rdx = 296#64 ∧ Mapped s.data.dmem (rspOf st.data + 480#64) 296 ∧ Mapped s.data.dmem src 296 ∧
      NoWrap (rspOf st.data + 480#64) 296 ∧ Apart (rspOf st.data + 480#64) 296 src 296 ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange (rspOf st.data + 448#64) 8) ∧
      reg s.data .rbp = reg st.data .rbp ∧
      ProverAsm.Runtime.WordAt s.data.dmem (rspOf st.data + 448#64) 8 (ProverAsm.Runtime.wordOf st.data.dmem (src + 288#64) 8)) st := by
  obtain ⟨S1, x1, hx, rfl, hrsp, hdi, hsi, hdx, hin, hkr, hfw⟩ := blk2624
  have hl : (Env.ofMachine st.data [(rspOf st.data, 2208), (src, 296)] (fun _ => 0) 0).load 0 192 8 = src :=
    (load_at (r := 0) rfl hs).trans (ofNat_toNat64 _)
  have hwf := wf_fr2 hF hm hn ha
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨hl.trans (BitVec.add_zero _).symm, trivial⟩) hpc
    fun s M hpc1 => ?_
  have hnw := hF.2
  unfold NoWrap at hnw
  have h480 : (rspOf st.data + 480#64).toNat = (rspOf st.data).toNat + 480 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine .done _ ⟨hpc1, (M.regs _ _ hrsp).trans (BitVec.add_zero _), M.df,
    (M.regs _ _ hdi).trans (ptr_eval (o := 480) (by decide)), (M.regs _ _ hsi).trans hl,
    M.regs _ _ hdx, fun i hi => ?_, fun i hi => M.kept hwf _ (hm i hi), ?_, ?_, M.kept hwf,
    (M.sameOutside_within hwf.toWFRo hin).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_,
    M.regs _ _ hkr, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact M.kept hwf _ (hF.1 _ (by omega))
  · unfold NoWrap
    omega
  · unfold Apart at ha ⊢
    omega
  · rw [List.mem_singleton] at hp
    subst hp
    cases hb
    simp only at h1 h2
    have e448 : (rspOf st.data + 448#64).toNat = (rspOf st.data).toNat + 448 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact (Runtime.inRange_iff (by omega)).2 (by omega)
  · have h288 : ProverAsm.Runtime.WordAt st.data.dmem (src + BitVec.ofNat 64 288) 8 (ProverAsm.Runtime.wordOf st.data.dmem (src + 288#64) 8) :=
      ⟨fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega), rfl⟩
    have hv : (Env.ofMachine st.data [(rspOf st.data, 2208), (src, 296)] (fun _ => 0) 0).load 1 288 8 =
        BitVec.ofNat 64 (ProverAsm.Runtime.wordOf st.data.dmem (src + 288#64) 8) := load_at (r := 1) rfl h288
    have := wordAt_of_write M (r := 0) (o := 448) (n := 8) rfl (by decide) hfw (Nat.mod_eq_of_lt (BitVec.isLt _))
    rwa [show (Sym.load 1 288 8).eval _ = _ from hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow _ _ 8)] at this

omit [Host] in
/-- A part of the frame is in the frame. -/
theorem frame_part {a q : BitVec 64} {o c n : Nat} (ho : o + c ≤ n) (hn : n < 2 ^ 64) (hq : InRange (a + BitVec.ofNat 64 o) c q) : InRange a n q := by
  have eq : q = a + BitVec.ofNat 64 (o + (q - (a + BitVec.ofNat 64 o)).toNat) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold InRange at hq
  rw [eq]
  exact Runtime.inRange_add hn (by omega)

omit [Host] in
/-- A byte of the frame off a part of it. -/
theorem off_part {a : BitVec 64} {o o' c n : Nat} (hn : NoWrap a n) (ho' : o' + c ≤ n) (hc : 0 < c) (ho : o < n) (h : o < o' ∨ o' + c ≤ o) :
    ¬ InRange (a + BitVec.ofNat 64 o') c (a + BitVec.ofNat 64 o) := fun hx => by
  unfold NoWrap at hn
  have e : ∀ x < n, (a + BitVec.ofNat 64 x).toNat = a.toNat + x := fun x hx => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hx := (Runtime.inRange_iff (by rw [e _ (by omega)]; omega)).1 hx
  rw [e _ (by omega), e _ ho] at hx
  omega

/-- **The pages' loop is entered** with RBX the pages' buffer, R14 their count, R15 zero and R12 `free`'s address; with no
page the run goes past it. -/
theorem page_enter (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2632)) (hF : FrameOk st.data)
    {b c : BitVec 64} (hb : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 488#64) 8 b.toNat)
    (hc : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 496#64) 8 c.toNat)
    (hg : ProverAsm.Runtime.WordAt st.data.dmem (gotAddr "free") 8 (Kraken.label! "free").toBitVec.toNat)
    (hgn : NoWrap (gotAddr "free") 8) (hga : Apart (rspOf st.data) 2208 (gotAddr "free") 8) :
    Eventually (step1 Host.exe) (fun s => s.data.dmem = st.data.dmem ∧ rspOf s.data = rspOf st.data ∧
      s.data.df = st.data.df ∧ reg s.data .rbx = b ∧ reg s.data .rbp = reg st.data .rbp ∧ (s.pc = Host.addrOf (k + 2645) ∧ c = 0#64 ∨
        s.pc = Host.addrOf (k + 2639) ∧ c ≠ 0#64 ∧ reg s.data .r14 = c ∧ reg s.data .r15 = 0#64 ∧
          reg s.data .r12 = (Kraken.label! "free").toBitVec)) st := by
  obtain ⟨S1, x1, hx, rfl, hmem, hrsp, hbx, h14, h12, hkr⟩ := blk2632
  have hwf := wf_fr2 hF hg.1 hgn hga
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_frG (by decide) hg) hpc fun s M hpc1 => ?_
  have hd := M.dmem_eq hwf hmem
  have hr : rspOf s.data = rspOf st.data := (M.regs _ _ hrsp).trans (BitVec.add_zero _)
  have hbx' : reg s.data .rbx = b := (M.regs _ _ hbx).trans ((load_at (r := 0) rfl hb).trans (ofNat_toNat64 _))
  have hcv := (load_at (rs := [(rspOf st.data, 2208), (gotAddr "free", 8)]) (r := 0) (o := 496) rfl hc).trans (ofNat_toNat64 c)
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcv, BitVec.and_self] at hpc1
  split at hpc1
  · rename_i h0
    exact .done _ ⟨hd, hr, M.df, hbx', M.regs _ _ hkr, .inl ⟨hpc1.trans (hp.label exit_code), by simpa using h0⟩⟩
  rename_i h0
  obtain ⟨S2, x2, hx2, rfl, hmem2, hk2, h15⟩ := blk2637
  refine blkE hp hx2 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc1 fun s2 M2 hpc2 => ?_
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .r12, .rbp], s2.data.regs.get64 r = s.data.regs.get64 r := fun r hr =>
    M2.regs _ _ (hk2 r hr)
  exact .done _ ⟨(M2.dmem_eq (Env.wf_nil _ _ _) hmem2).trans hd, (kp .rsp (by simp)).trans hr, M2.df.trans M.df,
    (kp .rbx (by simp)).trans hbx', (kp .rbp (by simp)).trans (M.regs _ _ hkr), .inr ⟨hpc2, by simpa using h0, (kp .r14 (by simp)).trans ((M.regs _ _ h14).trans hcv),
      M2.regs _ _ h15, (kp .r12 (by simp)).trans (M.regs _ _ h12)⟩⟩

/-- **`free`'s argument at `2642`**: page R15 of the buffer at RBX. -/
theorem page_load (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2639)) {p : BitVec 64}
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (reg st.data .rbx + reg st.data .r15 * 8#64) 8 p.toNat)
    (hn : NoWrap (reg st.data .rbx + reg st.data .r15 * 8#64) 8) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2642) ∧ s.data.dmem = st.data.dmem ∧
      s.data.df = st.data.df ∧ rspOf s.data = rspOf st.data ∧ reg s.data .rdi = p ∧
      reg s.data .rbx = reg st.data .rbx ∧ reg s.data .r14 = reg st.data .r14 ∧
      reg s.data .r12 = reg st.data .r12 ∧ reg s.data .r15 = reg st.data .r15 + 1#64 ∧
      reg s.data .rbp = reg st.data .rbp) st := by
  obtain ⟨S1, x1, hx, rfl, hmem, hk, h15, hdi⟩ := blk2639
  have hwf : (Env.ofMachine st.data [(reg st.data .rbx + reg st.data .r15 * 8#64, 8)] (fun _ => 0) 0).WF :=
    wf_of_list (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact ⟨hw.1, hn⟩) (List.pairwise_singleton _ _)
  refine blkE hp hx (by decide) (by decide) nofun hwf (match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨?_, trivial⟩) hpc fun s M hpc1 => ?_
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    exact (BitVec.add_zero _).symm
  refine .done _ ⟨hpc1, M.dmem_eq hwf hmem, M.df, M.regs _ _ (hk .rsp (by simp)),
    (M.regs _ _ hdi).trans ((load_at (r := 0) rfl (by rw [BitVec.add_zero]; exact hw)).trans (ofNat_toNat64 _)),
    M.regs _ _ (hk .rbx (by simp)), M.regs _ _ (hk .r14 (by simp)), M.regs _ _ (hk .r12 (by simp)), ?_, M.regs _ _ (hk .rbp (by simp))⟩
  rw [show reg s.data .r15 = _ from M.regs _ _ h15]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]

/-- **One page of the loop** (2639 to 2643): the page R15 of the buffer at RBX is loaded and freed. The three instructions before the call write no memory, so
the runtime's precondition at 2639 gives it at the call. `c` is the state at `free`'s entry. -/
theorem page_run {S n : Nat} {rt : Runtime} {σ : RtState} (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2639)) {p : BitVec 64}
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (reg st.data .rbx + reg st.data .r15 * 8#64) 8 p.toNat)
    (hn : NoWrap (reg st.data .rbx + reg st.data .r15 * 8#64) 8) (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (h12 : reg st.data .r12 = addrOf "free") (hl : (p, n) ∈ σ.live) (hm : Mapped st.data.dmem p n) (hpn : NoWrap p n)
    (hoff : ∀ q, InRange p n q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2643) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      ∃ c : MachineState, c.pc = Kraken.label! "free" ∧ reg c.data .rdi = p ∧ FreePre rt S σ n c.data ∧ FreePost rt S σ n c.data s.data) st := by
  refine Eventually.bind (page_load hp hpc hw hn) fun s ⟨hpc1, hd, hdf1, hr, hdi, _, _, h12', _⟩ => ?_
  have hrt1 : RtPre rt (S + 8) σ s.data := RtPre.of_same (W := fun _ => False) hrt hr (by rw [hd]; exact fun _ h => h)
    (fun q _ => by rw [hd]) (fun _ h => h.elim) fun _ _ _ _ h => h
  have hoff1 : ∀ q, InRange (reg s.data .rdi) n q → ¬ scratchRet s.data (S + 8) q := fun q hq hx =>
    hoff q (by rwa [hdi] at hq) (by unfold scratchRet at hx ⊢; rwa [hr] at hx)
  refine .step _ _ (page_free (S := S) (n := n) hp hpc1 hrt1 (hdf1.trans hdf) (h12'.trans h12) (by rw [hdi]; exact hl)
    (by rw [hdi, hd]; exact hm) (by rw [hdi]; exact hpn) hoff1 hspec) fun c ⟨e, ed, hpre, h⟩ => ?_
  exact h.mono fun s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2.trans hr, h3, c, e.pc, ed.trans hdi, hpre, h4⟩

end

end

#guard_axioms powers_args
#guard_axioms copy_args
#guard_axioms page_enter
#guard_axioms page_load
#guard_axioms page_run

end ProverX64V3Clmul.Shim.ProveExec
