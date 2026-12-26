module

public import ProverAsm.Witness.X64.Tramp.Slice.LoopWalks
public import ProverAsm.Witness.X64.Tramp.Slice.Transpose
public import ProverAsm.Witness.X64.Tramp.Slice.Mem
public meta import ProverAsm.Witness.X64.Tramp.Slice.LoopWalks
public meta import ProverAsm.Witness.X64.Tramp.Slice.Transpose
-- The walks' states, which `decide +kernel` unfolds.
import all ProverAsm.Witness.X64.Tramp.Slice.LoopWalks

/-!
# The slice's loops' straight pieces on the machine

The walks of `ProverAsm.Witness.X64.Tramp.Slice.LoopWalks`, each from a machine state:

- `pre_spec` (`98 → 119`): R14 plus the frame word at `104`, RAX the state plus `192`, RCX `0`;
- `lane_spec` (`119 → 126`): the lane loop's head;
- `word_spec` (`126 → 141`): the word loop's head;
- `scatter_spec` (`484 → 126, 119, 507`): the frame's 64 words from `256` stored into the lane's
  words of the state, `64` bytes apart from `RDX − 192`, and the loops' counters.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl align_bound)
open ProverAsm.Witness.X64.Transpose (FrameRange word_of_loadInt Keeps keeps_get)

@[expose] public section

/-- The registers the lane loop's head keeps. -/
def laneKept : List Reg64 := [.rax, .rbx, .rbp, .rsp, .r13, .r14]

/-- The registers the word loop's head keeps. -/
def wordKept : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .rsp, .r8, .r9, .r13, .r14]

/-- The registers the prefix keeps. -/
def preKept : List Reg64 := [.rbx, .rbp, .r13]

/-- The registers the scatter keeps. -/
def scatterKept : List Reg64 := [.rbx, .rbp, .r13]

/-- The scatter's writes: the 64 words `64` bytes apart. -/
def scatterLim : List (Nat × Nat × Nat) := (List.range 64).map fun z ↦ (1, 64 * z, 64 * z + 8)

/-- The scatter's stores: word `64 z` of the lane's words is the frame's word `256 + 8 z`. -/
def ScatterOk (S : SState) : Bool :=
  (List.range 64).all fun z ↦ loadSym S.mem 1 (64 * z) 8 == .load 0 (256 + 8 * z) 8

/-- The 64 words of the state the scatter writes, from `a`. -/
def ScatterW (a p : BitVec 64) : Prop := ∃ z < 64, InRange (a + BitVec.ofNat 64 (64 * z)) 8 p

end

theorem wLane_regs : wLane.S0.reg .rcx = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    wLane.S0.reg .rdx = some (.reg .rax) ∧ wLane.S0.reg .rsi = some (.lit 0) ∧
    wLane.S0.reg .r8 = some (.reg .r14) ∧ wLane.S0.reg .r9 = some (.lit 0) ∧
    Keeps wLane.S0 laneKept = true ∧ writesWithin wLane.S0 [] = true := by heavy_decide

theorem wWord_regs : wWord.S0.reg .rdi = some (.reg .rsi) ∧ wWord.S0.reg .r10 = some (.reg .r8) ∧
    wWord.S0.reg .r11 = some (.lit 0) ∧ Keeps wWord.S0 wordKept = true ∧
    writesWithin wWord.S0 [] = true := by heavy_decide

theorem wPre_regs : wPre.S0.reg .rax = some (.bin .add .W64 (.reg .r13) (.lit 192)) ∧
    wPre.S0.reg .rcx = some (.lit 0) ∧ wPre.S0.reg .rsp = some (.ptr 0 0) ∧
    wPre.S0.reg .r14 = some (.bin .add .W64 (.load 0 104 8) (.reg .r14)) ∧
    Keeps wPre.S0 preKept = true ∧ writesWithin wPre.S0 [(0, 256, 768)] = true := by heavy_decide

theorem wScatter_regs (S : SState) (hS : S = wScatter.S0 ∨ S = wScatter.S1) :
    S.reg .rcx = some (.var 51) ∧ S.reg .r9 = some (.var 50) ∧ S.reg .rdx = some (.ptr 1 200) ∧
    S.reg .rsi = some (.bin .add .W64 (.lit 64) (.reg .rsi)) ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .r8 = some (.bin .add .W64 (.lit 12800) (.reg .r8)) ∧ Keeps S scatterKept = true ∧
    writesWithin S scatterLim = true ∧ ScatterOk S = true := by
  rcases hS with rfl | rfl <;> heavy_decide

theorem wScatter_S0 : Keeps wScatter.S0 [.rax, .r14] = true := by heavy_decide

theorem wScatter_S1 : wScatter.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.reg .rax)) ∧
    wScatter.S1.reg .r14 = some (.bin .add .W64 (.lit 8) (.reg .r14)) := by heavy_decide

public section

variable [Kraken.Labels]

/-- The environment without regions. -/
@[expose] def noneEnv (m : MachineData) : Env := noneT.env m [] fun _ ↦ 0

omit [Kraken.Labels] in
theorem noneT_wf (m : MachineData) : (noneEnv m).WFRo :=
  Tpl.wf_of (t := noneT) (fun _ h ↦ by cases h) (fun r _ _ _ _ _ _ _ hb ↦ by simp at hb)

theorem noneT_match (m : MachineData) : Match (noneEnv m) noneT.S m :=
  Tpl.match_of (t := noneT) trivial (fun p hp ↦ by simp [noneT] at hp) (fun p hp ↦ by simp [noneT] at hp)
    (fun p hp ↦ by simp [noneT] at hp) (fun p hp ↦ by simp [noneT] at hp)
    (fun w hw ↦ by simp [noneT] at hw) (fun p hp ↦ by simp [noneT] at hp)

theorem eval_reg (env : Env) (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl

theorem keeps_reg {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {rs : List Reg64}
    (h : Keeps S rs = true) {r : Reg64} (hr : r ∈ rs) : reg d r = env.regs r :=
  hm.regs r _ (keeps_get h hr)

end

section
variable [Host]

/-- **The lane loop's head** (`119 → 126`). -/
public theorem lane_spec {k : Nat} (hp : Placed runCode k) (m : MachineData) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 126) ∧
      reg st.data .rcx = reg m .rcx + 1#64 ∧ reg st.data .rdx = reg m .rax ∧
      reg st.data .rsi = 0#64 ∧ reg st.data .r8 = reg m .r14 ∧ reg st.data .r9 = 0#64 ∧
      (∀ r ∈ laneKept, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (fun _ ↦ False))
      ⟨m, Host.addrOf (k + 119)⟩ := by
  have hp' : Placed runT.code k := hp
  obtain ⟨hrcx, hrdx, hrsi, hr8, hr9, hk, hw⟩ := wLane_regs
  have hwf := noneT_wf m
  refine walk_then hp' wLane hwf ⟨trivial, trivial⟩ rfl (noneT_match m) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine .done _ ⟨hpc, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ keeps_reg hm hk hr, hm.df, hm.kept_ro hwf,
    (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, _⟩ ↦ by cases hp⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hrcx]; simp [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hrdx]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hrsi]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hr8]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hr9]; rfl

/-- **The word loop's head** (`126 → 141`). -/
public theorem word_spec {k : Nat} (hp : Placed runCode k) (m : MachineData) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 141) ∧
      reg st.data .rdi = reg m .rsi ∧ reg st.data .r10 = reg m .r8 ∧ reg st.data .r11 = 0#64 ∧
      (∀ r ∈ wordKept, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (fun _ ↦ False))
      ⟨m, Host.addrOf (k + 126)⟩ := by
  have hp' : Placed runT.code k := hp
  obtain ⟨hrdi, hr10, hr11, hk, hw⟩ := wWord_regs
  have hwf := noneT_wf m
  refine walk_then hp' wWord hwf ⟨trivial, trivial⟩ rfl (noneT_match m) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine .done _ ⟨hpc, ?_, ?_, ?_, fun r hr ↦ keeps_reg hm hk hr, hm.df, hm.kept_ro hwf,
    (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, _⟩ ↦ by cases hp⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hrdi]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hr10]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hr11]; rfl

end

section
variable [Kraken.Labels]

/-- The prefix's environment: the frame. -/
@[expose] public def preEnv (m : MachineData) : Env := frameT.env m [(rspOf m, frameBytes)] fun _ ↦ 0

/-- The scatter's ghosts: R9 and RCX. -/
@[expose] public def sVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 50 then reg m .r9 else if j = 51 then reg m .rcx else 0

/-- The scatter's environment: the frame and the lane's words of the state from `RDX − 192`. -/
@[expose] public def sEnv (m : MachineData) : Env :=
  scatterT.env m [(rspOf m, frameBytes), (reg m .rdx - 192#64, 4040)] (sVars m)

/-- **The frame at the prefix**: 32-aligned, data memory, not wrapping. -/
public structure FrameOk' (m : MachineData) : Prop where
  align : (rspOf m).toNat % 32 = 0
  frame : Mapped m.dmem (rspOf m) frameBytes
  noWrap : NoWrap (rspOf m) frameBytes

/-- **The scatter's start**: the frame and the lane's words of the state, data memory, not
wrapping, apart. -/
public structure ScatterPre (m : MachineData) : Prop where
  frame : Mapped m.dmem (rspOf m) frameBytes
  frameNoWrap : NoWrap (rspOf m) frameBytes
  lane : Mapped m.dmem (reg m .rdx - 192#64) 4040
  laneNoWrap : NoWrap (reg m .rdx - 192#64) 4040
  apart : Apart (reg m .rdx - 192#64) 4040 (rspOf m) frameBytes

omit [Kraken.Labels] in
public theorem pre_wf {m : MachineData} (h : FrameOk' m) : (preEnv m).WFRo :=
  Tpl.wf_of (t := frameT) (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨h.frame, h.noWrap⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r' <;> simp_all)

public theorem pre_match {m : MachineData} (h : FrameOk' m) : Match (preEnv m) frameT.S m := by
  refine Tpl.match_of (t := frameT) (by simp [RegionsOk, frameT]) (fun p hp ↦ ?_)
    (fun p hp ↦ by simp [frameT] at hp) (fun p hp ↦ ?_) (fun p hp ↦ by simp [frameT] at hp)
    (fun w hw ↦ by simp [frameT] at hw) (fun p hp ↦ ?_)
  · simp only [frameT, List.mem_singleton] at hp
    subst hp
    simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, rspOf]
  · simp only [frameT, List.mem_cons, List.not_mem_nil, or_false] at hp
    have ha := h.align
    rcases hp with rfl | rfl
    · exact align_bound (r := 0) (k := 4) (by decide) (show (rspOf m).toNat % 16 = 0 by omega)
    · exact align_bound (r := 0) (k := 5) (by decide) ha
  · simp only [frameT, List.mem_singleton] at hp
    subst hp
    intro j hj
    have hj8 : j < 8 := by change 64 * j < 512 at hj; omega
    simp only [vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj8,
      Option.map_some, Option.getD_some]
    rfl

omit [Kraken.Labels] in
public theorem scatter_wf {m : MachineData} (h : ScatterPre m) : (sEnv m).WFRo :=
  Tpl.wf_of (t := scatterT) (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨h.frame, h.frameNoWrap⟩
      · exact ⟨h.lane, h.laneNoWrap⟩)
    (fun r r' b b' n n' hro hne hb hb' ↦ by
      rcases r with _ | _ | r
      · exact absurd (by simp [scatterT]) hro
      · rcases r' with _ | _ | r'
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb hb'
          obtain ⟨rfl, rfl⟩ := hb
          obtain ⟨rfl, rfl⟩ := hb'
          exact h.apart
        · exact absurd rfl hne
        · simp at hb'
      · simp at hb)

public theorem scatter_match (m : MachineData) : Match (sEnv m) scatterT.S m := by
  refine Tpl.match_of (t := scatterT) (by simp [RegionsOk, scatterT]) (fun p hp ↦ ?_)
    (fun p hp ↦ by simp [scatterT] at hp) (fun p hp ↦ by simp [scatterT] at hp)
    (fun p hp ↦ by simp [scatterT] at hp) (fun w hw ↦ by simp [scatterT] at hw)
    (fun p hp ↦ by simp [scatterT] at hp)
  simp only [scatterT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, rspOf]
  · simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, NativeRustcX64.reg]
    exact (BitVec.sub_add_cancel _ _).symm
  · rfl
  · rfl

omit [Kraken.Labels] in
public theorem sEnv_vars (m : MachineData) : (sEnv m).vars = sVars m := rfl

omit [Kraken.Labels] in
public theorem sEnv_base0 (m : MachineData) : (sEnv m).base 0 = rspOf m := rfl

omit [Kraken.Labels] in
public theorem sEnv_regions1 (m : MachineData) :
    (sEnv m).regions[1]? = some (reg m .rdx - 192#64, 4040) := rfl

omit [Kraken.Labels] in
public theorem preEnv_regions0 (m : MachineData) :
    (preEnv m).regions[0]? = some (rspOf m, frameBytes) := rfl

omit [Kraken.Labels] in
public theorem sEnv_regions0 (m : MachineData) :
    (sEnv m).regions[0]? = some (rspOf m, frameBytes) := rfl

end

section
variable [Host]

/-- **The prefix** (`98 → 119`): R14 plus the frame word at `104`, RAX the state plus `192`, RCX
`0`; the rows' bytes of the frame written. -/
public theorem pre_spec {k : Nat} (hp : Placed runCode k) {m : MachineData} (h : FrameOk' m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 119) ∧
      reg st.data .r14 = word m.dmem (rspOf m + 104#64) + reg m .r14 ∧
      reg st.data .rax = reg m .r13 + 192#64 ∧ reg st.data .rcx = 0#64 ∧
      rspOf st.data = rspOf m ∧ (∀ r ∈ preKept, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 256 768))
      ⟨m, Host.addrOf (k + 98)⟩ := by
  have hp' : Placed runT.code k := hp
  obtain ⟨hrax, hrcx, hrsp, hr14, hk, hw⟩ := wPre_regs
  have hwf := pre_wf h
  refine walk_then hp' wPre hwf ⟨trivial, trivial⟩ rfl (pre_match h) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hload := word_of_loadInt ((pre_match h).load_mem0_ro hwf (preEnv_regions0 m) (o := 104)
    (by decide) (by decide) (fun _ _ _ ↦ rfl)).1
  refine .done _ ⟨hpc, ?_, ?_, ?_, ?_, fun r hr ↦ keeps_reg hm hk hr, hm.df, hm.kept_ro hwf, ?_⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hr14]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [← hload]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hrax]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hrcx]; rfl
  · rw [rspOf, hm.regs _ _ hrsp]
    simp [Sym.eval, Env.base, preEnv, Tpl.env, Env.ofMachine]
  · refine (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [List.mem_singleton] at hp
    subst hp
    rw [preEnv_regions0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h1, h2⟩

/-- **The scatter's end**: at the word loop's head (R9 not `8`), the lane loop's head (R9 `8`, RCX
not `25`, RAX and R14 advanced) or the loop's end (RCX `25`); RDX, RSI, R8 advanced; RSP, RCX, R9,
`scatterKept` and the direction flag kept; the frame's 64 words from `256` in the lane's words of
the state, `64` bytes apart from `RDX − 192`; memory kept mapped, the same outside them. -/
@[expose] public def ScatterPost (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ((st.pc = Host.addrOf (k + 126) ∧ reg m .r9 ≠ 8#64 ∧ reg st.data .rax = reg m .rax ∧
      reg st.data .r14 = reg m .r14) ∨
    (st.pc = Host.addrOf (k + 119) ∧ reg m .r9 = 8#64 ∧ reg m .rcx ≠ 25#64 ∧
      reg st.data .rax = reg m .rax + 4096#64 ∧ reg st.data .r14 = reg m .r14 + 8#64) ∨
    (st.pc = Host.addrOf (k + 507) ∧ reg m .r9 = 8#64 ∧ reg m .rcx = 25#64 ∧
      reg st.data .rax = reg m .rax + 4096#64 ∧ reg st.data .r14 = reg m .r14 + 8#64)) ∧
  reg st.data .rdx = reg m .rdx + 8#64 ∧ reg st.data .rsi = reg m .rsi + 64#64 ∧
  reg st.data .r8 = reg m .r8 + 12800#64 ∧ rspOf st.data = rspOf m ∧
  reg st.data .rcx = reg m .rcx ∧ reg st.data .r9 = reg m .r9 ∧
  (∀ r ∈ scatterKept, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
  (∀ z < 64, word st.data.dmem (reg m .rdx - 192#64 + BitVec.ofNat 64 (64 * z)) =
    word m.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * z))) ∧
  Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (ScatterW (reg m .rdx - 192#64))

/-- What both of the scatter's leaf states say. -/
theorem scatter_common {m : MachineData} (h : ScatterPre m) {S : SState}
    (hS : S = wScatter.S0 ∨ S = wScatter.S1) {d : MachineData} (hm : Match (sEnv m) S d) :
    reg d .rdx = reg m .rdx + 8#64 ∧ reg d .rsi = reg m .rsi + 64#64 ∧
    reg d .r8 = reg m .r8 + 12800#64 ∧ rspOf d = rspOf m ∧
    reg d .rcx = reg m .rcx ∧ reg d .r9 = reg m .r9 ∧
    (∀ r ∈ scatterKept, reg d r = reg m r) ∧ d.df = m.df ∧
    (∀ z < 64, word d.dmem (reg m .rdx - 192#64 + BitVec.ofNat 64 (64 * z)) =
      word m.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * z))) ∧
    Kept m.dmem d.dmem ∧ SameOutside m.dmem d.dmem (ScatterW (reg m .rdx - 192#64)) := by
  have hwf := scatter_wf h
  obtain ⟨hrcx, hr9, hrdx, hrsi, hrsp, hr8, hk, hw, hok⟩ := wScatter_regs S hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ keeps_reg hm hk hr, hm.df, fun z hz ↦ ?_,
    hm.kept_ro hwf, ?_⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hrdx]
    simp only [Sym.eval, Tpl.env, Env.base, Env.ofMachine, sEnv, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [show BitVec.ofInt 64 200 = 192#64 + 8#64 by decide, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  · rw [NativeRustcX64.reg, hm.regs _ _ hrsi]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · rw [NativeRustcX64.reg, hm.regs _ _ hr8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  · rw [rspOf, hm.regs _ _ hrsp]
    simp [Sym.eval, sEnv_base0]
  · rw [NativeRustcX64.reg, hm.regs _ _ hrcx]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hr9]; rfl
  · have hl := List.all_eq_true.mp hok z (List.mem_range.mpr hz)
    rw [beq_iff_eq] at hl
    rw [word_of_loadInt (hm.loadSym_ro hwf (sEnv_regions1 m) (o := 64 * z) (by omega)
      (by decide)).1, hl]
    exact (word_of_loadInt ((scatter_match m).load_mem0_ro hwf (sEnv_regions0 m)
      (o := 256 + 8 * z) (by simp only [frameBytes]; omega) (by decide) (fun _ _ _ ↦ rfl)).1).symm
  · refine (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [scatterLim, List.mem_map, List.mem_range] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [sEnv_regions1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := h.laneNoWrap
    simp only [NoWrap] at hnw
    simp only at h1 h2
    refine ⟨z, hz, inRange_of_toNat ?_ ?_⟩ <;>
      rw [toNat_add_ofNat' (by omega)] <;> omega

/-- **The scatter** (`484 → 126, 119, 507`). -/
public theorem scatter_spec {k : Nat} (hp : Placed runCode k) {m : MachineData} (h : ScatterPre m) :
    Eventually (step1 Host.exe) (ScatterPost k m) ⟨m, Host.addrOf (k + 484)⟩ := by
  have hp' : Placed runT.code k := hp
  have hwf := scatter_wf h
  refine walk_then hp' wScatter hwf ⟨trivial, trivial, trivial, trivial⟩ rfl (scatter_match m)
    ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, hc, hpc⟩ := hl
    simp [CondsOk, AllOf, SBool.eval, CmpOp.apply, Sym.eval, low_W64, sEnv_vars, sVars] at hc
    simp only [Stop.Ok] at hpc
  · have hcm := scatter_common h (.inl rfl) hm
    have hk := wScatter_S0
    refine .done _ ⟨.inl ⟨hpc, hc, keeps_reg hm hk (by simp), keeps_reg hm hk (by simp)⟩, hcm⟩
  all_goals
    have hcm := scatter_common h (.inr rfl) hm
    obtain ⟨hrax, hr14⟩ := wScatter_S1
    have e1 : reg st.data .rax = reg m .rax + 4096#64 := by
      rw [NativeRustcX64.reg, hm.regs _ _ hrax]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    have e2 : reg st.data .r14 = reg m .r14 + 8#64 := by
      rw [NativeRustcX64.reg, hm.regs _ _ hr14]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  · exact .done _ ⟨.inr (.inl ⟨hpc, hc.2, hc.1, e1, e2⟩), hcm⟩
  · exact .done _ ⟨.inr (.inr ⟨hpc, hc.2, hc.1, e1, e2⟩), hcm⟩

end

end ProverAsm.Witness.X64.Tramp.Slice
