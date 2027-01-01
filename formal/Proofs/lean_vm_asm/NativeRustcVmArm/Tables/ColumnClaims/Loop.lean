module

public import Bridge.NativeRustcVmArm.Code.Vm.PushClaim.Names
public import NativeRustcVmArm.Tables.ColumnClaims.Exec
public import NativeRustcVmArm.Tables.Frame
public import NativeRustcVmArm.Tables.Common
public import NativeRustcVm.Tables.Columns
public import NativeRustcVm.Tables.EvalReads
import NativeVm.Equiv.LayoutBuild

/-!
# The table column scan

The scan records only nonvirtual columns. The remaining byte count decreases by 24 as the value pointer and column advance, whether the iteration pushed a claim or skipped a virtual column.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.TableColumnClaims
open NativeRustcVm.Tables
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap pointCap)

@[expose] public section

abbrev slots : List (Nat × XReg) :=
  [(0, .X30), (16, .X26), (24, .X25), (32, .X24), (40, .X23), (48, .X22),
    (56, .X21), (64, .X20), (72, .X19)]

abbrev keep : List XReg := [.X27, .X28, .X29]

/-- Value pointer, column, remaining bytes, point pointer, and point length registers. -/
structure Regs where
  a : XReg
  c : XReg
  n : XReg
  p : XReg
  l : XReg

def R04 : Regs := ⟨.X21, .X24, .X26, .X22, .X23⟩
def R5 : Regs := ⟨.X21, .X23, .X24, .X20, .X22⟩

abbrev carryRegs : List XReg := [.X19, .X20, .X25]
abbrev stableRegs (R : Regs) : List XReg := carryRegs ++ [R.p, R.l]
abbrev loopRegs (R : Regs) : List XReg := R.a :: R.c :: R.n :: stableRegs R

abbrev outs (m0 : MachineData) (q : BitVec 64) : Prop := InRange m0.regs.X1.toBitVec claimsBytes q
abbrev InFrame (m0 m : MachineData) : Prop := Fr m0 80 tableColumnClaimsStack slots keep (outs m0) m

abbrev valueAddr (m0 : MachineData) (i j : Nat) : BitVec 64 :=
  m0.regs.X0.toBitVec + BitVec.ofNat 64 (lit% tableEvalBytes * i + 736 + 24 * j)

/-- The selected claims after examining the first `j` raw columns of table `i`. -/
structure PrefixAt [Labels] (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW)
    (m0 : MachineData) (i j : Nat) (m : MachineData) : Prop where
  fr : InFrame m0 m
  x19 : m.regs.getXReg .X19 = m0.regs.X1
  x20 : i < 5 → m.regs.getXReg .X20 = m0.regs.X0
  x25 : (m.regs.getXReg .X25).toBitVec = rodataAddr .keccakVirtual
  claims : ClaimsWAt m.dmem m0.regs.X1.toBitVec (cs ++ (pre ev i j).toArray)

/-- The scan's pointers and column number at raw index `j`. -/
structure LoopAt [Labels] (R : Regs) (ev : Array (Array EW × Array EW)) (cs : Array ColumnClaimW)
    (m0 : MachineData) (i j : Nat) (m : MachineData) : Prop extends PrefixAt ev cs m0 i j m where
  a : (m.regs.getXReg R.a).toBitVec = valueAddr m0 i j
  c : (m.regs.getXReg R.c).toNat = globalColumnBasesW.getD i 0 + j
  n : (m.regs.getXReg R.n).toBitVec = BitVec.ofNat 64 (24 * ((valsOf ev i).size - j))
  p : (m.regs.getXReg R.p).toBitVec = m0.regs.X0.toBitVec + BitVec.ofNat 64 (lit% tableEvalBytes * i + 8)
  l : (m.regs.getXReg R.l).toNat = (ptOf ev i).size

abbrev addReg (r : XReg) (n : Nat) : Sym := .bin .add .W64 (.reg r) (.lit n)
abbrev subReg (r : XReg) (n : Nat) : Sym := .bin .sub .W64 (.reg r) (.lit n)
abbrev atEnd (R : Regs) : SBool := .cmp .eq .W64 (.reg R.n) (.lit 24)
abbrev failed : SBool := .cmp .eq .W32 (.reg .X0) (.lit 0)
abbrev realFlag : SBool := .not (.bit .W32 (.load 1 0 1) 0)
abbrev outsideFlag (R : Regs) (c : Nat) : SBool :=
  let off := subReg R.c c
  .and (.not (.cmp .ult .W64 off (.lit (261 - c)))) (.not (.cmp .eq .W64 off (.lit (261 - c))))

abbrev Preserves (S T : SState) (rs : List XReg) : Prop :=
  rs.all (fun r ↦ (S.reg r).isSome && T.reg r == S.reg r) = true

/-- A placed symbolic block with its checked fall-through offset. -/
structure Window [Host] (k j e : Nat) (S : SState) (x : Exit) where
  D : List Directive
  inCode : D.IsInfixAt Host.prog (k + j)
  run : exec D S = some (Bus.after D S, x)
  len : j + D.length = e

abbrev Window.result [Host] {k j e : Nat} {S : SState} {x : Exit} (w : Window k j e S x) :=
  Bus.after w.D S

abbrev Quiet (S : SState) : Prop := S.mem = [] ∧ S.sp = .ptr 0 0

/-- The scan, virtual-byte branch, skip jump, optional push, result check, and advance. -/
structure LB [Host] (k : Nat) (R : Regs) (i js je : Nat) where
  jf : Nat
  jp : Nat
  ja : Nat
  jv : Nat
  jl : Nat
  ls : Label
  lp : Label
  la : Label
  le : Label
  scan : Window k js jv sF (.cond (outsideFlag R (globalColumnBasesW.getD i 0)) lp)
  flag : Window k jv jl (flagS R.c) (.cond realFlag lp)
  skip : Window k jl (jl + 1) sF (.jump la)
  push : Window k jp jf sF (.call NativeRustcVmArm.Vm.PushClaim.entryLabel)
  result : Window k jf ja sF (.cond failed label_37)
  advance : Window k ja js sF (.cond (atEnd R) le)
  scanOk : Quiet scan.result ∧ Preserves sF scan.result (loopRegs R ++ keep)
  flagOk : Quiet flag.result ∧ Preserves (flagS R.c) flag.result (loopRegs R ++ keep)
  skipOk : Quiet skip.result ∧ Preserves sF skip.result (loopRegs R ++ keep)
  pushOk : Quiet push.result ∧ Preserves sF push.result (loopRegs R ++ keep) ∧
    push.result.reg .X0 = some (.reg .X19) ∧ push.result.reg .X1 = some (.reg R.c) ∧
    push.result.reg .X2 = some (.reg R.p) ∧ push.result.reg .X3 = some (.reg R.l) ∧
    push.result.reg .X4 = some (.reg R.a)
  resultOk : Quiet result.result ∧ Preserves sF result.result (loopRegs R ++ [.X0] ++ keep)
  advanceOk : Quiet advance.result ∧ Preserves sF advance.result (stableRegs R ++ keep) ∧
    advance.result.reg R.a = some (addReg R.a 24) ∧ advance.result.reg R.c = some (addReg R.c 1) ∧
    advance.result.reg R.n = some (subReg R.n 24)
  callee : (loopRegs R).all calleeSaved = true
  labelScan : Labels.label ls = Host.addrOf (k + js)
  labelPush : Labels.label lp = Host.addrOf (k + jp)
  labelAdvance : Labels.label la = Host.addrOf (k + ja)
  labelEnd : Labels.label le = Host.addrOf (k + je)

end

public section

theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 80 := by decide
theorem F_le : 80 ≤ tableColumnClaimsStack := by decide
theorem le_push : 80 + pushClaimStack ≤ tableColumnClaimsStack := Nat.le_refl _
theorem evalsBytes_eq : tableEvalsBytes = 31920 := by
  rw [tableEvalsBytes, nTables_eq_six]
  rfl

theorem evals_size {d : DataMem} {a : BitVec 64} {ev : Array (Array EW × Array EW)}
    (h : TableEvalsAt d a ev) : ev.size = 6 :=
  h.1.trans nTables_eq_six

theorem base_le (i : Nat) : globalColumnBasesW.getD i 0 ≤ 71 := by
  rw [NativeVm.Math.Tables.globalColumnBasesW_eq]
  rcases i with _ | _ | _ | _ | _ | _ | i <;> simp

theorem saved_of {L : List XReg} (h : L.all calleeSaved = true) {r : XReg}
    (hr : r ∈ L) : calleeSaved r = true := List.all_eq_true.mp h r hr

theorem Preserves.sub {S T : SState} {L L' : List XReg} (h : Preserves S T L)
    (hs : ∀ r ∈ L', r ∈ L) : Preserves S T L' :=
  List.all_eq_true.mpr fun r hr ↦ List.all_eq_true.mp h r (hs r hr)

theorem Preserves.witness {S T : SState} {L : List XReg} (h : Preserves S T L) {r : XReg}
    (hr : r ∈ L) : ∃ v, S.reg r = some v ∧ T.reg r = some v := by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at this
  obtain ⟨⟨v, hv⟩, he⟩ := this
  exact ⟨v, hv, he.trans hv⟩

section
variable [Host] {k j e : Nat} {S : SState} {x : Exit}

/-- Place an ingested block and attach its symbolic run. -/
@[expose] def Window.ofRun (hp : Placed code k) {D : List Directive} {T : SState}
    (hi : D.IsInfixAt code j) (hn : D ≠ []) (hr : exec D S = some (T, x))
    (hl : j + D.length = e) : Window k j e S x :=
  ⟨D, hi.trans hp.1 hn, by rw [Bus.after_eq hr]; exact hr, hl⟩

/-- Run a block that writes nothing, allowing read regions in addition to the frame. -/
theorem Window.runRead (w : Window k j e S x) {m0 m : MachineData} {rs : List (BitVec 64 × Nat)}
    (hfr : InFrame m0 m) (hm : Match (Env.ofMachine m ((base m0 80, 80) :: rs)) S m)
    (hwf : (Env.ofMachine m ((base m0 80, 80) :: rs)).WF) (hsp0 : S.sp = .ptr 0 0)
    (hquiet : Quiet w.result)
    (hk : Preserves S w.result keep) {Q : MachineState → Prop}
    (cont : ∀ st, InFrame m0 st.data → st.data.dmem = m.dmem →
      Match (Env.ofMachine m ((base m0 80, 80) :: rs)) w.result st.data →
      PcOk (Env.ofMachine m ((base m0 80, 80) :: rs)) x (Host.addrOf (k + e)) st →
      Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + j)⟩ := by
  refine exec_then w.inCode w.run hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hmem, hsp⟩ := hquiet
  have hfr' := Fr.ofBlock hfr hm hm' hwf rfl hmem (hsp.trans hsp0.symm) (fun r hr ↦ hk.witness hr)
  rw [Nat.add_assoc, w.len] at hpc
  exact cont st hfr' (hm'.dmem_eq hwf hmem) hm' hpc

/-- The register-only case of `runRead`. -/
theorem Window.runRegs (w : Window k j e sF x) {m0 m : MachineData}
    (hS : StackOk m0 tableColumnClaimsStack) (hfr : InFrame m0 m)
    (hquiet : Quiet w.result) (hk : Preserves sF w.result keep) {Q : MachineState → Prop}
    (cont : ∀ st, InFrame m0 st.data → st.data.dmem = m.dmem →
      Match (Env.ofMachine m [(base m0 80, 80)]) w.result st.data →
      PcOk (Env.ofMachine m [(base m0 80, 80)]) x (Host.addrOf (k + e)) st →
      Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + j)⟩ :=
  w.runRead hfr (Bus.match_frame hS F_le rfl hfr.sp) (Bus.wf_frame hS F_le hfr.kept) rfl hquiet hk cont

end

section
variable [Labels] {R : Regs} {ev : Array (Array EW × Array EW)} {cs : Array ColumnClaimW}
  {m0 m m' : MachineData} {i j : Nat}

theorem PrefixAt.of_keep (h : PrefixAt ev cs m0 i j m) (hf : InFrame m0 m')
    (hk : Bus.KeepRegs carryRegs m m') (hd : m'.dmem = m.dmem) : PrefixAt ev cs m0 i j m' where
  fr := hf
  x19 := (hk _ (by simp)).trans h.x19
  x20 hi := (hk _ (by simp)).trans (h.x20 hi)
  x25 := by rw [hk _ (by simp)]; exact h.x25
  claims := hd ▸ h.claims

theorem LoopAt.of_keep (h : LoopAt R ev cs m0 i j m) (hf : InFrame m0 m')
    (hk : Bus.KeepRegs (loopRegs R) m m') (hd : m'.dmem = m.dmem) : LoopAt R ev cs m0 i j m' where
  toPrefixAt := h.toPrefixAt.of_keep hf
    (fun r hr ↦ hk r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hr))))) hd
  a := by rw [hk _ (by simp)]; exact h.a
  c := by rw [hk _ (by simp)]; exact h.c
  n := by rw [hk _ (by simp)]; exact h.n
  p := by rw [hk _ (by simp)]; exact h.p
  l := by rw [hk _ (by simp)]; exact h.l

/-- The evaluations are unchanged throughout the scan. -/
theorem evals_in (hpre : TableColumnClaimsPre ev cs m0) (h : InFrame m0 m) :
    TableEvalsAt m.dmem m0.regs.X0.toBitVec ev := by
  obtain ⟨hS, hin, hev, hcR, -, -, -, -⟩ := hpre
  have hA := hin.2.2 ⟨m0.regs.X1.toBitVec, claimsBytes⟩ (by simp)
  exact TableEvalsAt.of_same hev (same_in h hS hin.1.2 hin.2.1 fun j hj ho ↦
    Bus.not_inRange_of_apart hA hin.1.2 hcR.2 hj ho)

end

end

end NativeRustcVmArm.Tables.ColumnClaims
