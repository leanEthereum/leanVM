module

public import NativeRustcVmArm.Tables.ColumnClaims.Loop
public import NativeRustcVmArm.Arrays.Common
public import NativeRustcVmArm.Rodata.Items
import NativeRustcVmArm.Bus.Frame
import NativeVm.Equiv.LayoutBuild

/-!
# Executing a table scan

The scan reads the exact evaluation and the flag at its global column. It either advances without changing the claims or calls `push_claim`, then advances on success. A failed push proves that the final filtered claims cannot fit.
-/

namespace NativeRustcVmArm.Tables.ColumnClaims

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.TableColumnClaims (label_37 b49Offset)
open NativeRustcVm.Tables
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap pointCap)
open NativeRustcVm (addr_add_add addr_add_zero)

public section

abbrev PushSpec [Host] := ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel)
  (PushClaimPre cs) (PushClaimPost cs)

section
variable [Host] {k js je i j : Nat} {R : Regs} {ev : Array (Array EW × Array EW)}
  {cs : Array ColumnClaimW} {m0 : MachineData} {Q : MachineState → Prop}

private theorem guard_false {m : MachineData} {rs : List (BitVec 64 × Nat)} {c j : Nat}
    (hr : (m.regs.getXReg R.c).toNat = c + j) (hj : c + j < 194) :
    (outsideFlag R c).eval (Env.ofMachine m rs) = false := by
  have hsub : (BinOp.apply .sub .W64 (m.regs.getXReg R.c).toBitVec (BitVec.ofNat 64 c)).toNat = j :=
    (sub_lit _ _ (by show c ≤ (m.regs.getXReg R.c).toNat; omega)).trans
      (by show (m.regs.getXReg R.c).toNat - c = j; omega)
  simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, low_W64,
    BitVec.ult, Bus.beq_toNat, hsub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 193 - c < 2 ^ 64 by omega)]
  by_cases he : j = 193 - c
  · simp [he]
  · simp [he, show j < 193 - c by omega]

omit [Host] in
private theorem flag_length : (NativeRustcVm.Data.Item.keccakVirtual).bytes.length = 194 := by
  decide +kernel

omit [Host] in
private theorem flag_byte {c : Nat} (hc : c < 194) :
    (NativeRustcVm.Data.Item.keccakVirtual).bytes[c]'(by rw [flag_length]; exact hc) =
      if isVirtualColumn c then 1 else 0 := by
  have hc' : c < columnCount := by rw [show columnCount = 194 by decide +kernel]; exact hc
  simp only [NativeRustcVm.Data.Item.bytes, NativeRustcVm.Data.keccakVirtual,
    List.getElem_map, List.getElem_range, isVirtualColumn_eq hc']

private theorem flag_addr_eval (m : MachineData) (rs : List (BitVec 64 × Nat)) (r : XReg) :
    (flagAddr r).eval (Env.ofMachine m rs) =
      (m.regs.getXReg .X24).toBitVec + BitVec.ofNat 64 (m.regs.getXReg r).toNat := by
  rw [show flagAddr r = .bin .add .W64 (.reg .X24) (.un (.memExtend ⟨.UXTX, .E0⟩) .W64 (.reg r)) from rfl]
  sym_simp
  congr 1

private theorem rodata_byte {m : MachineData} {t : NativeRustcVm.Data.Item} {c : Nat}
    (hfr : InFrame m0 m) (hS : StackOk m0 tableColumnClaimsStack)
    (hcR : Readable m0 m0.regs.X1.toBitVec claimsBytes)
    (hro : RodataAt m0 tableColumnClaimsStack) (hap : RodataApart m0.regs.X1.toBitVec claimsBytes)
    (hc : c < t.bytes.length) : m.dmem.get? (rodataAddr t + BitVec.ofNat 64 c) = some t.bytes[c] := by
  rw [hfr.same _ (fun hq ↦ hq.elim
    ((hro.apart t).not_inRange_add (hro.noWrap t) (base_noWrap hS.2.1) hc)
    (Bus.rodataApart_out hap hro hcR.2 t c hc))]
  exact hro.bytesAt t c hc

/-- Read the flag after the value load. Only the nonvirtual branch can call `push_claim`. -/
private theorem flag (L : LB k R i js je) (hpre : TableColumnClaimsPre ev cs m0)
    {m : MachineData} (h : LoopAt R ev cs m0 i j m) (hc : globalColumnBasesW.getD i 0 + j < 194)
    (hreal : ∀ m', LoopAt R ev cs m0 i j m' → Bus.KeepRegs [.X4, .X5] m m' →
      isVirtualColumn (globalColumnBasesW.getD i 0 + j) = false →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + L.jp)⟩)
    (hvirt : ∀ m', LoopAt R ev cs m0 i j m' → isVirtualColumn (globalColumnBasesW.getD i 0 + j) = true →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + L.jl)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + L.jv)⟩ := by
  obtain ⟨hS, -, -, hcR, -, -, hro, hap⟩ := hpre
  let c := globalColumnBasesW.getD i 0 + j
  let t := NativeRustcVm.Data.Item.keccakVirtual
  let a := rodataAddr t + BitVec.ofNat 64 c
  have hct : c < t.bytes.length := by rw [flag_length]; exact hc
  have hn := hro.noWrap t
  have ha : a.toNat = (rodataAddr t).toNat + c :=
    NativeRustcVm.toNat_add_ofNat (by unfold NativeRustcVm.NoWrap at hn; omega)
  have hap' : OffStack m0 a 1 tableColumnClaimsStack :=
    NativeRustcVm.Apart.mono (hro.apart t) (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)
  have hwf := Bus.wf_frame2 hS F_le h.fr.kept
    ⟨NativeRustcVm.Mapped.sub (hro.bytesAt t).mapped (by omega),
      NativeRustcVm.NoWrap.sub hn (by omega)⟩ hap'
  let rs := [(base m0 80, 80), (a, 1)]
  have hm : Match (Env.ofMachine m rs) (flagS R.c) m := by
    refine match_ofMachine (sregions := [(80, true), (1, false)]) (regions := rs)
      ⟨rfl, fun _ ↦ Bus.base_aligned hS F_le rfl, rfl, nofun, trivial⟩ ?_ trivial trivial trivial ⟨?_, trivial⟩
    · rw [show (Sym.ptr 0 0).eval (Env.ofMachine m rs) = base m0 80 + BitVec.ofInt 64 0 from rfl, h.fr.sp]
      simp
    · show (flagAddr R.c).eval (Env.ofMachine m rs) = a + BitVec.ofInt 64 0
      rw [flag_addr_eval, h.x24, h.c]
      simp [a, t, c]
  let b : UInt8 := if isVirtualColumn c then 1 else 0
  have hbyte : m.dmem.get? a = some b := by
    have hb := rodata_byte h.fr hS hcR hro hap hct
    rwa [flag_byte hc] at hb
  have hload : (Env.ofMachine m rs).load 1 0 1 = BitVec.ofNat 64 b.toNat := by
    rw [Env.load_of_bytesAt (bs := [b]) (n := 1) rfl (fun n hn ↦ by
      simp only [List.length_singleton] at hn
      obtain rfl : n = 0 := by omega
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, rs, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, addr_add_zero]
      exact hbyte), ofBytes_natCast]
    simp [Nat.ofBytes]
  obtain ⟨hq, hk⟩ := L.flagOk
  refine L.flag.runRead h.fr hm hwf rfl hq (hk.sub fun r hr ↦ by simp [hr]) (fun st hf hd hm' hpc ↦ ?_)
  have hr := Bus.KeepRegs.of_block' hm hm' hk
  have hh := h.of_keep hf (fun r hr' ↦
    hr r (List.mem_append_left _ (List.mem_append_left _ hr'))) hd
  have he : realFlag.eval (Env.ofMachine m rs) = !isVirtualColumn c := by
    simp only [SBool.eval, Sym.eval, hload, b]
    cases isVirtualColumn c <;> decide
  cases hv : isVirtualColumn c with
  | false =>
    have hp := (Bus.pc_of_cond hpc).1 (by rw [he, hv]; rfl)
    rw [L.labelPush] at hp
    exact Bus.Gkr.at_pc hp (hreal _ hh (fun r hr' ↦
      hr r (List.mem_append_left _ (List.mem_append_right _ hr'))) hv)
  | true =>
    have hp := (Bus.pc_of_cond hpc).2 (by rw [he, hv]; rfl)
    exact Bus.Gkr.at_pc hp (hvirt _ hh hv)

/-- Load the exact table evaluation, then take the in-bounds route to the flag. -/
private theorem scan (L : LB k R i js je) (hpre : TableColumnClaimsPre ev cs m0) (hi : i < 6)
    (hj : j < (valsOf ev i).size) {m : MachineData} (h : LoopAt R ev cs m0 i j m)
    (cont : ∀ m', LoopAt R ev cs m0 i j m' → ewArg m'.regs.X4 m'.regs.X5 = (valsOf ev i)[j] →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + L.jv)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + js)⟩ := by
  have hin := hpre.2.1
  have hv : (valsOf ev i).size ≤ 128 := vals_le hpre.2.2.1 hi
  have hinA := ReadIn.sub hin (o := 2544 * i + 496 + 16 * j) (k := 16)
    (by rw [evalsBytes_eq]; omega) (by rw [evalsBytes_eq]; omega)
  have hwf := Bus.wf_frame2 hpre.1 F_le h.fr.kept (a := (m.regs.getXReg R.a).toBitVec) (n := 16)
    (by rw [h.a]; exact hinA.1) (by rw [h.a]; exact hinA.2.1)
  have hm := Bus.match_frame2 (r := R.a) (n := 16) hpre.1 F_le rfl h.fr.sp
  obtain ⟨hq, hk, h4, h5⟩ := L.scanOk
  refine L.scan.runRead h.fr hm hwf rfl hq (hk.sub fun r hr ↦ by simp [hr]) (fun st hf hd hm' hpc ↦ ?_)
  have hr := Bus.KeepRegs.of_block' hm hm' hk
  have hc : globalColumnBasesW.getD i 0 + j < 194 := by have := base_le i; omega
  have hp := (Bus.pc_of_cond hpc).2 (guard_false h.c hc)
  have hvj := NativeRustcVm.ewAt_iff.mp (val_at (evals_in hpre h.fr) hi hj)
  rw [show tableEvalBytes = 2544 from rfl] at hvj
  have x4 : st.data.regs.X4 = (valsOf ev i)[j].c0 := by
    apply UInt64.toBitVec_inj.mp
    show (st.data.regs.getXReg .X4).toBitVec = _
    rw [hm'.regs _ _ h4, Bus.load_r1, h.a, addr_add_zero, NativeRustcVm.wordOf_of_wordAt hvj.1]
  have x5 : st.data.regs.X5 = (valsOf ev i)[j].c1 := by
    apply UInt64.toBitVec_inj.mp
    show (st.data.regs.getXReg .X5).toBitVec = _
    rw [hm'.regs _ _ h5, Bus.load_r1, h.a, NativeRustcVm.wordOf_of_wordAt hvj.2]
  exact Bus.Gkr.at_pc hp (cont _ (h.of_keep hf (fun r hr' ↦
    hr r (List.mem_append_left _ hr')) hd) (by rw [x4, x5]; rfl))

omit [Host] in
private theorem advance_addr (m0 : MachineData) (i j : Nat) :
    valueAddr m0 i j + BitVec.ofNat 64 16 = valueAddr m0 i (j + 1) := by
  rw [addr_add_add, show 2544 * i + 496 + 16 * j + 16 = 2544 * i + 496 + 16 * (j + 1) by omega]

/-- The common advance after either a successful push or a virtual column. -/
private theorem advance (L : LB k R i js je) (hpre : TableColumnClaimsPre ev cs m0) (hi : i < 6)
    (hj : j < (valsOf ev i).size) {orig m : MachineData} (h : LoopAt R ev cs m0 i j orig)
    (hf : InFrame m0 m) (hr : Bus.KeepRegs (loopRegs R) orig m)
    (hclaims : ClaimsWAt m.dmem m0.regs.X1.toBitVec (cs ++ (pre ev i (j + 1)).toArray))
    (hnext : ∀ m', PrefixAt ev cs m0 i (valsOf ev i).size m' →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + je)⟩)
    (hmore : ∀ m', j + 1 < (valsOf ev i).size → LoopAt R ev cs m0 i (j + 1) m' →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + js)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + L.ja)⟩ := by
  obtain ⟨hq, hk, ha, hc⟩ := L.advanceOk
  refine L.advance.runRegs hpre.1 hf hq (hk.sub fun r hr' ↦ by simp [hr']) (fun st hf' hd hm' hpc ↦ ?_)
  have hr' := Bus.KeepRegs.of_block' (Bus.match_frame hpre.1 F_le rfl hf.sp) hm' hk
  have hstay : ∀ r ∈ stableRegs R, st.data.regs.getXReg r = orig.regs.getXReg r := fun r hs ↦
    (hr' r (List.mem_append_left _ hs)).trans
      (hr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
  have hprefix : PrefixAt ev cs m0 i (j + 1) st.data :=
    ⟨hf', (hstay _ (by simp)).trans h.x19, fun hi' ↦ (hstay _ (by simp)).trans (h.x20 hi'),
      by rw [hstay _ (by simp)]; exact h.x24, hd ▸ hclaims⟩
  have eA : (addReg R.a 16).eval (Env.ofMachine m [(base m0 80, 80)]) = valueAddr m0 i (j + 1) := by
    simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
    rw [hr _ (by simp), h.a, advance_addr]
  have eC : (st.data.regs.getXReg R.c).toNat = globalColumnBasesW.getD i 0 + (j + 1) := by
    show (st.data.regs.getXReg R.c).toBitVec.toNat = _
    rw [hm'.regs _ _ hc]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [hr _ (by simp), add_lit _ _ (by
      rw [UInt64.toNat_toBitVec, h.c]; have := base_le i
      have : (valsOf ev i).size ≤ 128 := vals_le hpre.2.2.1 hi
      omega), UInt64.toNat_toBitVec, h.c, Nat.add_assoc]
  have hv : (valsOf ev i).size ≤ 128 := vals_le hpre.2.2.1 hi
  have hend : (atEnd R).eval (Env.ofMachine m [(base m0 80, 80)]) =
      decide (j + 1 = (valsOf ev i).size) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, eA]
    rw [show (Sym.reg R.e).eval (Env.ofMachine m [(base m0 80, 80)]) = valueAddr m0 i (valsOf ev i).size by
      simp only [Sym.eval, Env.ofMachine_regs]; rw [hr _ (by simp), h.e]]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro he
      have he' := congrArg BitVec.toNat ((BitVec.add_right_inj m0.regs.X0.toBitVec).mp he)
      simp only [BitVec.toNat_ofNat] at he'
      omega
    · intro he; rw [he]
  by_cases he : j + 1 = (valsOf ev i).size
  · have hp := (Bus.pc_of_cond hpc).1 (by rw [hend, decide_eq_true he])
    rw [L.labelEnd] at hp
    exact Bus.Gkr.at_pc hp (hnext _ (he ▸ hprefix))
  · have hp := (Bus.pc_of_cond hpc).2 (by rw [hend, decide_eq_false he])
    exact Bus.Gkr.at_pc hp (hmore _ (by omega) ⟨hprefix, (hm'.regs _ _ ha).trans eA, eC,
      by rw [hstay _ (by simp)]; exact h.e,
      by rw [hstay _ (by simp)]; exact h.p,
      by rw [hstay _ (by simp)]; exact h.l⟩)

omit [Host] in
private theorem claim_index (hj : j < (valsOf ev i).size) : j < (claimsOf ev i).length := by
  rw [length_claimsOf]; exact hj

omit [Host] in
private theorem push_eq (hj : j < (claimsOf ev i).length)
    (hn : isVirtualColumn (globalColumnBasesW.getD i 0 + j) = false) :
    (cs ++ (pre ev i j).toArray).push (claimsOf ev i)[j] = cs ++ (pre ev i (j + 1)).toArray := by
  rw [pre_succ i j hj, hn]
  apply Array.toList_inj.mp
  simp

/-- Run `push_claim` on the already-loaded evaluation and branch on its result. -/
private theorem push (hpush : PushSpec) (L : LB k R i js je) (hpre : TableColumnClaimsPre ev cs m0)
    (hfailLabel : Labels.label label_37 = Host.addrOf (k + b49Offset))
    (hi : i < 6) (hj : j < (valsOf ev i).size) {m : MachineData} (h : LoopAt R ev cs m0 i j m)
    (hv : ewArg m.regs.X4 m.regs.X5 = (valsOf ev i)[j])
    (hn : isVirtualColumn (globalColumnBasesW.getD i 0 + j) = false)
    (hfail : ∀ m', InFrame m0 m' → m'.regs.X0 = 0 →
      ¬cs.size + (tableColumnClaims ev).size ≤ claimCap →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + b49Offset)⟩)
    (hsucc : ∀ m', InFrame m0 m' → Bus.KeepRegs (loopRegs R) m m' →
      ClaimsWAt m'.dmem m0.regs.X1.toBitVec (cs ++ (pre ev i (j + 1)).toArray) →
      Eventually (step1 Host.exe) Q ⟨m', Host.addrOf (k + L.ja)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + L.jp)⟩ := by
  have hpre' := hpre
  obtain ⟨hS, hin, hev, hcR, hcO, -, -, -⟩ := hpre'
  have hpl := pt_le hev hi
  have hinP := ReadIn.sub hin (o := 2544 * i + 8) (k := 16 * (ptOf ev i).size)
    (by rw [evalsBytes_eq]; omega) (by rw [evalsBytes_eq]; omega)
  obtain ⟨hq, hk, h0, h1, h2, h3⟩ := L.pushOk
  refine L.push.runRegs hS h.fr hq (hk.sub fun r hr ↦ by simp [hr]) (fun st hf hd hm hpc ↦ ?_)
  have ha := Bus.KeepRegs.of_block' (Bus.match_frame hS F_le rfl h.fr.sp) hm hk
  have x0 : st.data.regs.X0 = m0.regs.X1 := (Bus.Gkr.reg_of hm h0).trans h.x19
  have x1 : st.data.regs.X1.toNat = globalColumnBasesW.getD i 0 + j :=
    (congrArg UInt64.toNat (Bus.Gkr.reg_of hm h1)).trans h.c
  have x2 : st.data.regs.X2.toBitVec = m0.regs.X0.toBitVec + BitVec.ofNat 64 (2544 * i + 8) :=
    (congrArg UInt64.toBitVec (Bus.Gkr.reg_of hm h2)).trans h.p
  have x3 : st.data.regs.X3.toNat = (ptOf ev i).size :=
    (congrArg UInt64.toNat (Bus.Gkr.reg_of hm h3)).trans h.l
  have hval : ewArg st.data.regs.X4 st.data.regs.X5 = (valsOf ev i)[j] := by
    rw [show st.data.regs.X4 = m.regs.X4 from ha .X4 (by simp),
      show st.data.regs.X5 = m.regs.X5 from ha .X5 (by simp)]
    exact hv
  have hsl : slice st.data st.data.regs.X2 st.data.regs.X3 = ptOf ev i := by
    have hpt := NativeRustcVm.ewsOf_of_ewsAt (pt_at (evals_in hpre hf) hi)
    rw [Array.length_toList] at hpt
    rw [show tableEvalBytes = 2544 from rfl] at hpt
    unfold slice
    rw [x2, x3, hpt]
  have hap : Apart m0.regs.X1.toBitVec claimsBytes (base m0 80) 80 := apart_frame hS.2.1 F_le hcO
  have hfrO : ∀ q, outs m0 q → ¬InRange (base m0 80) 80 q := fun q hq ↦
    NativeRustcVm.Apart.not_inRange hap hcR.2 (base_noWrap (Nat.le_trans F_le hS.2.1)) hq
  have hP2 := ReadIn.fr hf hS le_push hinP
  refine Bus.Gkr.Fr.callSpec hf hS.2.1 le_push keep_callee slots_le hfrO
    (hpush (cs ++ (pre ev i j).toArray)) hpc ⟨hf.stackOk hS rfl le_push, ?_, ?_, ?_, ?_, ?_⟩
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq' ↦ hq'.elim
      (fun h' ↦ .inr (by rw [x0] at h'; exact h')) .inl, hq.2.2⟩) (fun m' hf' hpost hsv ↦ ?_)
  · rw [x0, hd]; exact h.claims
  · rw [x0]; exact Bus.Fr.readable hf hcR
  · rw [x0]; exact Bus.Fr.offStack hf hS hcO le_push
  · unfold SliceOk; rw [x2, x3]; exact ⟨hP2.1, hP2.2.1⟩
  · rw [x0, x2, x3]
    exact NativeRustcVm.Apart.symm (hinP.2.2 ⟨m0.regs.X1.toBitVec, claimsBytes⟩ (by simp))
  obtain ⟨hq', hk'⟩ := L.resultOk
  refine L.result.runRegs hS hf' hq' (hk'.sub fun r hr ↦ by simp [hr]) (fun st' hf'' hd' hm' hpc' ↦ ?_)
  have hr' := Bus.KeepRegs.of_block' (Bus.match_frame hS F_le rfl hf'.sp) hm' hk'
  have hr : Bus.KeepRegs (loopRegs R) m st'.data := fun r hr ↦
    (hr' r (List.mem_append_left _ (List.mem_append_left _ hr))).trans
      ((hsv r (saved_of L.callee hr)).trans (ha r (List.mem_append_left _ (List.mem_append_left _ hr))))
  have hx0 : st'.data.regs.X0 = m'.regs.X0 := hr' .X0 (by simp)
  obtain ⟨hif, -, -⟩ := hpost
  have hjc := claim_index (ev := ev) hj
  split at hif
  next _ =>
    have hp := (Bus.pc_of_cond hpc').2 (by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [show m'.regs.getXReg .X0 = 1 from hif.1]; decide)
    refine Bus.Gkr.at_pc hp (hsucc _ hf'' hr ?_)
    have hnew := hif.2
    rw [x0, x1, hsl, hval] at hnew
    rw [hd', ← push_eq hjc hn, getElem_claimsOf]
    exact hnew
  next hfl =>
    have hp := (Bus.pc_of_cond hpc').1 (by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [show m'.regs.getXReg .X0 = 0 from hif]; decide)
    rw [hfailLabel] at hp
    refine Bus.Gkr.at_pc hp (hfail _ hf'' (hx0.trans hif) (fun hfit ↦ hfl ⟨?_, ?_⟩))
    · have hlt := length_pre_lt hi hjc hev.1 hn
      simp only [Array.size_append, List.size_toArray]
      unfold claimCap at hfit ⊢
      omega
    · rw [x3]; unfold pointCap; omega

/-- A nonempty suffix of a table, through either the next table or the failure exit. -/
theorem loop (hpush : PushSpec) (L : LB k R i js je) (hpre : TableColumnClaimsPre ev cs m0)
    (hfailLabel : Labels.label label_37 = Host.addrOf (k + b49Offset)) (hi : i < 6)
    (hnext : ∀ m, PrefixAt ev cs m0 i (valsOf ev i).size m →
      Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + je)⟩)
    (hfail : ∀ m, InFrame m0 m → m.regs.X0 = 0 → ¬cs.size + (tableColumnClaims ev).size ≤ claimCap →
      Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + b49Offset)⟩) :
    ∀ n j m, (valsOf ev i).size - j = n → j < (valsOf ev i).size → LoopAt R ev cs m0 i j m →
      Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + js)⟩ := by
  intro n
  induction n with
  | zero => intro j m h hj; omega
  | succ n ih =>
    intro j m hlen hj h
    have hc : globalColumnBasesW.getD i 0 + j < 194 := by
      have := base_le i
      have : (valsOf ev i).size ≤ 128 := vals_le hpre.2.2.1 hi
      omega
    refine scan L hpre hi hj h (fun st hh hv ↦ flag L hpre hh hc ?_ ?_)
    · intro st' hh' hk hn
      have hv' : ewArg st'.regs.X4 st'.regs.X5 = (valsOf ev i)[j] := by
        rw [show st'.regs.X4 = st.regs.X4 from hk .X4 (by simp),
          show st'.regs.X5 = st.regs.X5 from hk .X5 (by simp)]
        exact hv
      exact push hpush L hpre hfailLabel hi hj hh' hv' hn hfail fun m' hf' hr hc' ↦
        advance L hpre hi hj hh' hf' hr hc' hnext (fun m'' hj' hm'' ↦ ih (j + 1) m'' (by omega) hj' hm'')
    · intro st' hh' hn
      obtain ⟨hq, hk⟩ := L.skipOk
      refine L.skip.runRegs hpre.1 hh'.fr hq (hk.sub fun r hr ↦ by simp [hr]) (fun st'' hf hd hm hpc ↦ ?_)
      have hr := Bus.KeepRegs.of_block' (Bus.match_frame hpre.1 F_le rfl hh'.fr.sp) hm hk
      have hcl : ClaimsWAt st''.data.dmem m0.regs.X1.toBitVec (cs ++ (pre ev i (j + 1)).toArray) := by
        rw [hd, pre_succ i j (claim_index hj), hn, ite_eq_left rfl]
        exact hh'.claims
      simp only [PcOk, L.labelAdvance] at hpc
      exact Bus.Gkr.at_pc hpc (advance L hpre hi hj hh' hf
        (fun r hr' ↦ hr r (List.mem_append_left _ hr')) hcl hnext (fun m' hj' hm' ↦ ih (j + 1) m' (by omega) hj' hm'))

end

end

end NativeRustcVmArm.Tables.ColumnClaims
