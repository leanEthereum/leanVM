module

public import ProverAsm.Witness.X64.Tramp.Slice.GatherWalks
public meta import ProverAsm.Witness.X64.Tramp.Slice.GatherWalks
public import ProverAsm.Heavy
-- The walks' states, which `decide +kernel` unfolds.
import all ProverAsm.Witness.X64.Tramp.Slice.GatherWalks

/-!
# A turn of the slice's gather on the machine

A turn of the gather loop (`ProverAsm.Witness.X64.Tramp.Slice.GatherWalks`) from its head (`141`),
in one of three cases by the inputs' count `RBX` against `RDI`: both rows inputs (`n = 208` bytes
from `R10`), the first only (`n = 8`) or none (`n = 0`).

Each walk's leaves are checked by one decision (`LeafGood n`): a leaf at the head or the end says
which by the loop's condition, its registers are the turn's, its writes the frame's 16 bytes, and
each row's word the row's (`load`) when the condition that it is an input holds, `0` when it does
not; a stuck leaf's conditions contradict the case. `leaf_sound` proves a good leaf gives the turn's
contract (`TurnPost`), so `turn_spec`: from a machine state with `TurnOk`, the machine reaches the
loop's head or its end with `TurnPost`.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The loop's end condition: `R11 + 16 = 512`. -/
def cEnd : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 16) (.var 41)) (.lit 512)

/-- The first row past the inputs: `¬ RDI < RBX`. -/
def cOut0 : SBool := (SBool.cmp .ult .W64 (.var 42) (.var 43)).not

/-- The second row an input: `RDI + 1 < RBX`. -/
def cIn1 : SBool := .cmp .ult .W64 (.bin .add .W64 (.var 42) (.lit 1)) (.var 43)

/-- The registers the gather keeps. -/
def gKept : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r13, .r14]

/-- A leaf's registers are a turn's: RDI, R11, R10 advanced, RSP and RBX kept, `gKept` kept. -/
def RegsGood (n : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.bin .add .W64 (.lit 2) (.var 42)) &&
    S.reg .r11 == some (.bin .add .W64 (.lit 16) (.var 41)) &&
    S.reg .rsp == some (.var 40) && S.reg .rbx == some (.var 43) &&
    S.reg .r10 == some (if n = 0 then .bin .add .W64 (.lit 400) (.var 44) else .ptr 1 400) &&
    gKept.all fun r ↦ S.reg r == some (.reg r)

/-- A row's word at a leaf: the row's when the condition says it is an input (and the case has its
bytes), `0` when it says it is not. -/
def RowGood (n : Nat) (cs : List (SBool × Bool)) (v : Sym) (cIn : SBool × Bool) (cOut : SBool × Bool)
    (o : Nat) : Bool :=
  (decide (cIn ∈ cs) && decide (o + 8 ≤ n) && v == .load 1 o 8) ||
    (decide (cOut ∈ cs) && v == .lit 0)

/-- **A good leaf** of a turn in case `n`. -/
def LeafGood (n : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    ((j == 141 && decide ((cEnd, false) ∈ lf.conds)) || (j == 161 && decide ((cEnd, true) ∈ lf.conds))) &&
      RegsGood n lf.S && writesWithin lf.S [(0, 0, 16)] &&
      RowGood n lf.conds (loadSym lf.S.mem 0 0 8) (cOut0, false) (cOut0, true) 0 &&
      RowGood n lf.conds (loadSym lf.S.mem 0 8 8) (cIn1, true) (cIn1, false) 200
  | .stuck _ =>
    (decide (n < 208) && decide ((cIn1, true) ∈ lf.conds)) ||
      (decide (n < 8) && decide ((cOut0, false) ∈ lf.conds))
  | _ => false

section

/-- The frame's 16 bytes of the turn. -/
def gBase (m : MachineData) : BitVec 64 := rspOf m + reg m .r11 + 256#64

/-- A turn's ghosts: RSP, R11, RDI, RBX, R10. -/
def gVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 40 then rspOf m else if j = 41 then reg m .r11 else if j = 42 then reg m .rdi
  else if j = 43 then reg m .rbx else if j = 44 then reg m .r10 else 0

/-- A turn's regions: the frame's 16 bytes, the `n` bytes of rows from R10. -/
def gRegions (n : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  (gBase m, 16) :: if n = 0 then [] else [(reg m .r10, n)]

/-- A turn's environment. -/
def gEnv (n : Nat) (m : MachineData) : Env := (gT n).env m (gRegions n m) (gVars m)

/-- The case `n` of a turn, by the row `d` and the inputs' count `b`. -/
def CaseOk (n d b : Nat) : Prop :=
  (n = 208 ∧ d + 1 < b) ∨ (n = 8 ∧ d < b ∧ b ≤ d + 1) ∨ (n = 0 ∧ b ≤ d)

/-- **A turn's start**, in case `n`: the frame's 16 bytes; the `n` bytes of rows from R10, apart from
them; RDI small. -/
structure TurnOk (n : Nat) (m : MachineData) : Prop where
  case : CaseOk n (reg m .rdi).toNat (reg m .rbx).toNat
  rdi : (reg m .rdi).toNat + 2 < 2 ^ 64
  frame : Mapped m.dmem (gBase m) 16
  frameNoWrap : NoWrap (gBase m) 16
  rows : 0 < n → Mapped m.dmem (reg m .r10) n ∧ NoWrap (reg m .r10) n ∧
    Apart (gBase m) 16 (reg m .r10) n

/-- **A turn's end**: at the loop's head or its end, by R11; the frame's two words the rows (`0`
past the inputs); RDI, R11 and R10 advanced; RSP, RBX, `gKept` and the direction flag kept; memory
kept mapped and the same outside the frame's 16 bytes. -/
def TurnPost [Host] (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  let d := (reg m .rdi).toNat; let b := (reg m .rbx).toNat
  ((st.pc = Host.addrOf (k + 141) ∧ reg m .r11 + 16#64 ≠ 512#64) ∨
    (st.pc = Host.addrOf (k + 161) ∧ reg m .r11 + 16#64 = 512#64)) ∧
  word st.data.dmem (gBase m) = (if d < b then word m.dmem (reg m .r10) else 0) ∧
  word st.data.dmem (gBase m + 8#64) =
    (if d + 1 < b then word m.dmem (reg m .r10 + 200#64) else 0) ∧
  reg st.data .rdi = reg m .rdi + 2#64 ∧ reg st.data .r11 = reg m .r11 + 16#64 ∧
  reg st.data .r10 = reg m .r10 + 400#64 ∧ rspOf st.data = rspOf m ∧ reg st.data .rbx = reg m .rbx ∧
  (∀ r ∈ gKept, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
  Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (InRange (gBase m) 16)

end

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

theorem wA_good : ∀ lv, run runT.code (jumpTable runT.code) [141, 161] 141 (gT 208).S = some lv →
    lv.all (LeafGood 208) = true := by
  intro lv h; rw [wA] at h; cases h; heavy_decide

theorem wB_good : ∀ lv, run runT.code (jumpTable runT.code) [141, 161] 141 (gT 8).S = some lv →
    lv.all (LeafGood 8) = true := by
  intro lv h; rw [wB] at h; cases h; heavy_decide

theorem wC_good : ∀ lv, run runT.code (jumpTable runT.code) [141, 161] 141 (gT 0).S = some lv →
    lv.all (LeafGood 0) = true := by
  intro lv h; rw [wC] at h; cases h; heavy_decide

public section

theorem gEnv_vars [Kraken.Labels] (n : Nat) (m : MachineData) (j : Nat) : (Sym.var j).eval (gEnv n m) = gVars m j :=
  rfl

theorem gEnv_vars' (n : Nat) (m : MachineData) : (gEnv n m).vars = gVars m := rfl

theorem gEnv_base0 (n : Nat) (m : MachineData) : (gEnv n m).base 0 = gBase m := rfl

theorem gEnv_regions0 (n : Nat) (m : MachineData) : (gEnv n m).regions[0]? = some (gBase m, 16) :=
  rfl

theorem gEnv_regions1 {n : Nat} (hn : 0 < n) (m : MachineData) :
    (gEnv n m).regions[1]? = some (reg m .r10, n) := by
  simp [gEnv, Tpl.env, Env.ofMachine, gRegions, show n ≠ 0 by omega]

theorem gEnv_base1 {n : Nat} (hn : 0 < n) (m : MachineData) : (gEnv n m).base 1 = reg m .r10 :=
  Env.base_eq (gEnv_regions1 hn m)

theorem caseOk_n {n d b : Nat} (h : CaseOk n d b) : n = 208 ∨ n = 8 ∨ n = 0 := by
  unfold CaseOk at h; omega

/-- **A turn's environment is well formed.** -/
theorem turn_wf {n : Nat} {m : MachineData} (h : TurnOk n m) : (gEnv n m).WFRo := by
  refine Tpl.wf_of (t := gT n) (fun e he ↦ ?_) (fun r r' b b' n1 n2 hro hne hb hb' ↦ ?_)
  · simp only [gRegions, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨h.frame, h.frameNoWrap⟩
    · split at he
      · cases he
      · rename_i hn0
        simp only [List.mem_singleton] at he
        subst he
        obtain ⟨h1, h2, -⟩ := h.rows (by omega)
        exact ⟨h1, h2⟩
  · by_cases hn0 : n = 0
    · subst hn0
      simp only [gRegions, ↓reduceIte] at hb hb'
      rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;> simp_all
    · simp only [gT, hn0, ↓reduceIte, List.mem_singleton] at hro
      simp only [gRegions, hn0, ↓reduceIte] at hb hb'
      obtain ⟨-, -, hap⟩ := h.rows (by omega)
      rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;> simp_all [Apart]
      all_goals omega

theorem gAlias_ok (m : MachineData) :
    rspOf m + reg m .r11 = gBase m + BitVec.ofInt 64 (-256) := by
  simp only [gBase]
  rw [BitVec.add_assoc (rspOf m + reg m .r11)]
  have : (256#64 + BitVec.ofInt 64 (-256)) = 0#64 := by decide
  rw [this, BitVec.add_zero]

/-- **The template describes a turn's start.** -/
theorem turn_match [Kraken.Labels] {n : Nat} {m : MachineData} (h : TurnOk n m) : Match (gEnv n m) (gT n).S m := by
  rcases caseOk_n h.case with rfl | rfl | rfl
  all_goals
    refine Tpl.match_of (by simp [RegionsOk, gT, gRegions]) (fun p hp ↦ ?_) (fun p hp ↦ by
      simp [gT] at hp) (fun p hp ↦ by simp [gT] at hp) (fun p hp ↦ ?_) (fun w hw ↦ by
      simp [gT] at hw) (fun p hp ↦ by simp [gT] at hp)
    · simp only [gT, gRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, gRegions, gVars, rspOf, NativeRustcX64.reg]
    · simp only [gT, gAlias, List.mem_singleton] at hp
      subst hp
      exact gAlias_ok m

theorem cEnd_eval [Kraken.Labels] (n : Nat) (m : MachineData) :
    cEnd.eval (gEnv n m) = (reg m .r11 + 16#64 == 512#64) := by
  simp [cEnd, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, gEnv_vars', gVars,
    BitVec.add_comm]

theorem cOut0_eval [Kraken.Labels] (n : Nat) (m : MachineData) :
    cOut0.eval (gEnv n m) = !decide ((reg m .rdi).toNat < (reg m .rbx).toNat) := by
  simp [cOut0, SBool.eval, CmpOp.apply, Sym.eval, low_W64, gEnv_vars', gVars, BitVec.ult]

theorem cIn1_eval [Kraken.Labels] (n : Nat) {m : MachineData} (h : (reg m .rdi).toNat + 2 < 2 ^ 64) :
    cIn1.eval (gEnv n m) = decide ((reg m .rdi).toNat + 1 < (reg m .rbx).toNat) := by
  simp only [cIn1, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, gEnv_vars',
    gVars, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp
  rw [Nat.mod_eq_of_lt (by omega)]

/-- **A row's word at a good leaf**: the row's when it is an input, `0` when it is not. -/
theorem row_val [Kraken.Labels] {n : Nat} {m : MachineData} (h : TurnOk n m)
    {cs : List (SBool × Bool)} (hc : CondsOk (gEnv n m) cs) {v : Sym} {cIn cOut : SBool × Bool}
    {o : Nat} {P : Prop} [Decidable P] (hin : cIn.1.eval (gEnv n m) = cIn.2 → P)
    (hout : cOut.1.eval (gEnv n m) = cOut.2 → ¬ P) (hg : RowGood n cs v cIn cOut o = true) :
    v.eval (gEnv n m) = if P then word m.dmem (reg m .r10 + BitVec.ofNat 64 o) else 0 := by
  simp only [RowGood, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
  rcases hg with ⟨⟨hm, ho⟩, rfl⟩ | ⟨hm, rfl⟩
  · simp only [hin (mem_of_allOf hc hm), ↓reduceIte]
    have hn : 0 < n := by omega
    have := ((turn_match h).load_mem0_ro (turn_wf h) (gEnv_regions1 hn m) ho (by decide)
      (fun _ _ _ ↦ rfl)).1
    exact (ProverAsm.Witness.X64.Transpose.word_of_loadInt this).symm
  · simp only [hout (mem_of_allOf hc hm), ↓reduceIte]
    rfl

theorem good_retOk [Kraken.Labels] [Host] {n : Nat} {lf : Leaf} (hg : LeafGood n lf = true)
    (env : Env) (k : Nat) : lf.stop.RetOk env k := by
  unfold LeafGood at hg
  split at hg
  · rename_i j hj; rw [hj]; trivial
  · rename_i j hj; rw [hj]; trivial
  · cases hg

/-- **A good leaf gives the turn's end.** -/
theorem leaf_sound [Host] {n k : Nat} {m : MachineData} (h : TurnOk n m) {lf : Leaf}
    (hg : LeafGood n lf = true) {st : MachineState} (hl : lf.Holds (gEnv n m) k st) :
    TurnPost k m st := by
  obtain ⟨hm, hc, hst⟩ := hl
  have hwf := turn_wf h
  have hcase := h.case
  unfold LeafGood at hg
  split at hg
  · rename_i j hj
    rw [hj] at hst
    simp only [Stop.Ok] at hst
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hpc, hregs⟩, hwr⟩, hr0⟩, hr1⟩ := hg
    simp only [RegsGood, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hregs
    obtain ⟨⟨⟨⟨⟨hrdi, hr11⟩, hrsp⟩, hrbx⟩, hr10⟩, hkept⟩ := hregs
    have hw0 := ProverAsm.Witness.X64.Transpose.word_of_loadInt
      (hm.loadSym_ro hwf (gEnv_regions0 n m) (o := 0) (by decide) (by decide)).1
    have hw1 := ProverAsm.Witness.X64.Transpose.word_of_loadInt
      (hm.loadSym_ro hwf (gEnv_regions0 n m) (o := 8) (by decide) (by decide)).1
    rw [row_val h hc (P := (reg m .rdi).toNat < (reg m .rbx).toNat)
      (fun e ↦ by rw [cOut0_eval] at e; simpa using e)
      (fun e ↦ by rw [cOut0_eval] at e; simpa using e) hr0] at hw0
    rw [row_val h hc (P := (reg m .rdi).toNat + 1 < (reg m .rbx).toNat)
      (fun e ↦ by rw [cIn1_eval n h.rdi] at e; simpa using e)
      (fun e ↦ by rw [cIn1_eval n h.rdi] at e; simpa using e) hr1] at hw1
    refine ⟨?_, by simpa using hw0, by simpa using hw1, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_, hm.df,
      hm.kept_ro hwf, ?_⟩
    · rcases hpc with ⟨rfl, hcm⟩ | ⟨rfl, hcm⟩
      · have := mem_of_allOf hc hcm
        simp only [cEnd_eval, beq_eq_false_iff_ne] at this
        exact .inl ⟨hst, this⟩
      · have := mem_of_allOf hc hcm
        simp only [cEnd_eval, beq_iff_eq] at this
        exact .inr ⟨hst, this⟩
    · rw [NativeRustcX64.reg, hm.regs .rdi _ hrdi]
      simp [Sym.eval, BinOp.apply, low_W64, ext_W64, gEnv_vars', gVars, BitVec.add_comm]
    · rw [NativeRustcX64.reg, hm.regs .r11 _ hr11]
      simp [Sym.eval, BinOp.apply, low_W64, ext_W64, gEnv_vars', gVars, BitVec.add_comm]
    · rw [NativeRustcX64.reg, hm.regs .r10 _ hr10]
      rcases caseOk_n hcase with rfl | rfl | rfl
      all_goals simp [Sym.eval, BinOp.apply, low_W64, ext_W64, gEnv_vars', gVars, BitVec.add_comm,
        gEnv_base1, NativeRustcX64.reg]
    · rw [rspOf, hm.regs .rsp _ hrsp]; rfl
    · rw [NativeRustcX64.reg, hm.regs .rbx _ hrbx]; rfl
    · rw [NativeRustcX64.reg, hm.regs r _ (hkept r hr)]; rfl
    · refine (hm.sameOutside_within hwf hwr).mono fun a ⟨p, hp', b, sz, hb, h1, h2⟩ ↦ ?_
      simp only [List.mem_singleton] at hp'
      subst hp'
      rw [gEnv_regions0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only [InRange, BitVec.toNat_sub]
      have := h.frameNoWrap
      simp only [NoWrap] at this
      simp only at h1 h2
      omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    exfalso
    rcases hg with ⟨hn, hcm⟩ | ⟨hn, hcm⟩
    · have := mem_of_allOf hc hcm
      rw [cIn1_eval n h.rdi] at this
      simp only [decide_eq_true_eq] at this
      unfold CaseOk at hcase
      omega
    · have := mem_of_allOf hc hcm
      rw [cOut0_eval] at this
      simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      unfold CaseOk at hcase
      omega
  · cases hg

/-- **A turn of the gather**: from the loop's head, the machine reaches the head or the end with
`TurnPost`. -/
theorem turn_spec [Host] {k n : Nat} (hp : Placed runCode k) {m : MachineData} (h : TurnOk n m) :
    Eventually (step1 Host.exe) (TurnPost k m) ⟨m, Host.addrOf (k + 141)⟩ := by
  have hp' : Placed runT.code k := hp
  rcases caseOk_n h.case with rfl | rfl | rfl
  · exact walk_cases hp' wA (turn_wf h) (fun lf hlf ↦ good_retOk
      (List.all_eq_true.mp (wA_good _ wA) lf hlf) _ _) rfl (turn_match h)
      fun lf hlf st hl ↦ .done _ (leaf_sound h (List.all_eq_true.mp (wA_good _ wA) lf hlf) hl)
  · exact walk_cases hp' wB (turn_wf h) (fun lf hlf ↦ good_retOk
      (List.all_eq_true.mp (wB_good _ wB) lf hlf) _ _) rfl (turn_match h)
      fun lf hlf st hl ↦ .done _ (leaf_sound h (List.all_eq_true.mp (wB_good _ wB) lf hlf) hl)
  · exact walk_cases hp' wC (turn_wf h) (fun lf hlf ↦ good_retOk
      (List.all_eq_true.mp (wC_good _ wC) lf hlf) _ _) rfl (turn_match h)
      fun lf hlf st hl ↦ .done _ (leaf_sound h (List.all_eq_true.mp (wC_good _ wC) lf hlf) hl)

end

end ProverAsm.Witness.X64.Tramp.Slice
