module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateQueryOpenings.Names
public import NativeRustcVmArm.Bus.Common
public import NativeRustcVmArm.Whir.NextLevel.Queries
public import NativeRustcVmArm.Whir.NextLevel.Exit
public meta import Bridge.NativeRustcVmArm.Code.Vm.NextLevel
public meta import NativeRustcVmArm.Whir.NextLevel.Exec

/-! Read and authenticate the requested rows into the local option. -/

namespace NativeRustcVmArm.Whir.NextLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.NextLevel
open NativeRustcVm (EWAt WordsAt WordAt)

@[expose] public section

/-- The modeled return after the rows have been authenticated. -/
def rowTail (m0 : MachineData) (w : WhirStateW) (point : Array EW) (v lam : EW) (qs : Array UInt64)
    (rws : RowsW) (st : TState) : Option (WhirStateW × TState) :=
  (qs.mapM rws.leaf).map fun words ↦
    (glueLevel w lam point v qs (batchedOf m0.regs.X1.toNat (alphas m0 w) words lam), st)

/-- Registers live through row setup and into the row iterator. -/
structure RowRegs (m0 : MachineData) (w : WhirStateW) (qs : Array UInt64) (m : MachineData) : Prop where
  index : m.regs.X19 = m0.regs.X1
  work : m.regs.X20.toBitVec = pA m0
  start : m.regs.X21 = m0.regs.X6
  count : m.regs.X23.toNat = qs.size
  query : m.regs.X24.toBitVec = queryA m0 w

/-- Local evidence after reading the rows option (before or after its copy). -/
structure Opened (a : NativeRustcVm.Region) (m0 : MachineData) (w : WhirStateW)
    (point : Array EW) (v lam : EW) (qs : Array UInt64) (rws : RowsW) (s' : TState)
    (o : Nat) (m : MachineData) : Prop where
  fr : NFr m0 m
  regs : RowRegs m0 w qs m
  payload : Payload m0 w point qs m.dmem
  ood : EWAt m.dmem (loc m0 0) v
  lambda : EWAt m.dmem (loc m0 24) lam
  rows : RowsAt m.dmem (loc m0 o) a (merkleA m0) rws
  ts : TStateAt m.dmem (tA m0) a s'

/-- Region 1 is the fresh glue slot, whose query count is at byte 760. -/
def openingS : SState := init [(272, true), (2576, false)] (.ptr 0 0) [(.X26, .ptr 1 0)]

end

set_option Elab.async false
sym_block suffix_b12 := exec b12 openingS
sym_block suffix_b13 := exec b13 fS

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 m m' : MachineData} {qs : Array UInt64}

theorem inWhir (h : NextLevelPre a s level w m0) {o n : Nat} (hle : o + n ≤ whirBytes)
    {q : BitVec 64} (hq : InRange (off (pA m0) o) n q) : InRange (pA m0) whirBytes q :=
  NativeRustcVm.InRange.of_sub hq (whirOut h).1.2.1 hle

theorem merkleIn (h : NextLevelPre a s level w m0) {q : BitVec 64} (hq : InRange (merkleA m0) merkleBytes q) :
    InRange (pA m0) whirBytes q := inWhir h (by decide : merkleOff + merkleBytes ≤ whirBytes) hq

omit [Labels] in
theorem queryBuf_words {d : Mem 64} {xs : Array UInt64}
    (hq : NativeRustcVm.BufWordsAt d (queryLenA m0 w) queryCap xs.toList) :
    WordsAt d (queryA m0 w) xs.toList := by
  simpa only [queryLenA, off_off] using hq.2.2

theorem queryIn (h : NextLevelPre a s level w m0) (hn : qs.size ≤ queryCap) :
    WhirIn m0 (queryA m0 w) (8 * qs.size) nextLevelStack := by
  have hspan := glueSpan (input h).glued
  rw [queryA, gA, off_off]
  exact whirIn_sub (pIn h) (by unfold stateBytes gluedBytes queryCap whirBytes at *; omega)

omit [Labels] in
theorem RowRegs.keep (hr : RowRegs m0 w qs m)
    (hk : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : RowRegs m0 w qs m' :=
  ⟨(hk .X19 rfl).trans hr.index, (congrArg UInt64.toBitVec (hk .X20 rfl)).trans hr.work,
    (hk .X21 rfl).trans hr.start, (congrArg UInt64.toNat (hk .X23 rfl)).trans hr.count,
    (congrArg UInt64.toBitVec (hk .X24 rfl)).trans hr.query⟩

/-- A block certificate preserves each of the five live row registers. -/
theorem RowRegs.block {env : Env} {S S' : SState} (hr : RowRegs m0 w qs m)
    (hm : Match env S m) (hm' : Match env S' m')
    (h : ([.X19, .X20, .X21, .X23, .X24] : List XReg).all
      (fun r ↦ (S.reg r).isSome && S'.reg r == S.reg r) = true) : RowRegs m0 w qs m' := by
  have hr' : ∀ r ∈ ([.X19, .X20, .X21, .X23, .X24] : List XReg), m'.regs.getXReg r = m.regs.getXReg r := by
    intro r hr
    obtain ⟨hs, he⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    exact Match.reg_eq hm hm' hv ((beq_iff_eq.mp he).trans hv)
  exact ⟨(hr' .X19 (by simp)).trans hr.index, (congrArg UInt64.toBitVec (hr' .X20 (by simp))).trans hr.work,
    (hr' .X21 (by simp)).trans hr.start, (congrArg UInt64.toNat (hr' .X23 (by simp))).trans hr.count,
    (congrArg UInt64.toBitVec (hr' .X24 (by simp))).trans hr.query⟩

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m0 : MachineData} {k : Nat} {point : Array EW} {qs : Array UInt64} {v lam : EW}

/-- Read the authenticated rows, returning failure on the null option. -/
theorem openRows (hp : Placed code k) (h : NextLevelPre a s level w m0)
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    {st : MachineState} {s8 : TState} (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hf : NFr m0 st.data) (hr : QueryRegs m0 w st.data)
    (hpay : Payload m0 w point qs st.data.dmem) (hv : EWAt st.data.dmem (loc m0 0) v)
    (hlam : EWAt st.data.dmem (loc m0 24) lam) (hts : TStateAt st.data.dmem (tA m0) a s8)
    (hoo : OpenOk a s8)
    (hmodel : runN level w m0 s = ((queryOpenings m0.regs.X1.toNat qs).run s8).bind fun (rows, s') ↦
      rowTail m0 w point v lam qs rows s')
    (cont : ∀ (st' : MachineState) (rws : RowsW) (s' : TState), st'.pc = Host.addrOf (k + b14Offset) →
      Opened a m0 w point v lam qs rws s' 96 st'.data →
      runN level w m0 s = rowTail m0 w point v lam qs rws s' →
      Eventually (step1 Host.exe) (Goal a s level w m0) st') :
    Eventually (step1 Host.exe) (Goal a s level w m0) st := by
  have c := ctx h
  have hwspan := glueSpan (input h).glued
  have hg : WhirIn m0 (gA m0 w) gluedBytes nextLevelStack :=
    ⟨⟨(g_out h).1.1, (g_out h).1.2.1⟩, (g_out h).1.2.2.2.2.1⟩
  let e := Env.ofMachine st.data [(base m0 272, 272), (gA m0 w, 2576)]
  have hwf : e.WF := Bus.wf_frame2 c.stack c.hF hf.kept hg.1 hg.2
  have hm : Match e openingS st.data := by
    have hh := Bus.match_frame2 (r := .X26) (n := 2576) c.stack c.hF c.h16 hf.sp
    rwa [show (st.data.regs.getXReg .X26).toBitVec = gA m0 w from hr.glue] at hh
  have hqs : qs.size ≤ queryCap := by simpa using hpay.queries.1
  have hqmod : qs.size < 2 ^ 64 := Nat.lt_of_le_of_lt hqs (by native_decide)
  have hlen : e.load 1 760 8 = qs.size.toUInt64.toBitVec := by
    apply load_word
    change WordAt st.data.dmem (queryLenA m0 w) qs.size.toUInt64
    simpa only [Array.length_toList] using hpay.queries.2.1
  have hcap : (e.load 1 760 8).toNat < 227 := by
    rw [hlen, toNat_toUInt64' hqmod]
    exact Nat.lt_of_le_of_lt hqs (by native_decide)
  refine blk hp h b12_in_code (by simp [b12]) suffix_b12 hwf hm
    (by native_decide) rfl (by native_decide) hf hpc fun st1 hm1 hpc1 hf1 _ ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have h0 : st1.data.regs.X0.toBitVec = loc m0 96 := hm1.regs .X0 (.ptr 0 96) rfl
  have h1 : st1.data.regs.X1.toBitVec = tA m0 :=
    (hm1.regs .X1 (.reg .X22) rfl).trans (congrArg UInt64.toBitVec hr.trans)
  have h2 : st1.data.regs.X2 = m0.regs.X1 :=
    (UInt64.toBitVec_inj.mp (hm1.regs .X2 (.reg .X19) rfl)).trans hr.index
  have h23 : (st1.data.regs.getXReg .X23).toNat = qs.size := by
    rw [← UInt64.toNat_toBitVec, hm1.regs .X23 _ rfl, ite_ult (by exact hcap) (by native_decide),
      show (Sym.load 1 760 8).eval e = e.load 1 760 8 from rfl, hlen, toNat_toUInt64' hqmod]
  have h24 : (st1.data.regs.getXReg .X24).toBitVec = queryA m0 w := by
    rw [hm1.regs .X24 _ rfl, ite_ult (by exact hcap) (by native_decide)]
    rfl
  have h3 : st1.data.regs.X3.toBitVec = queryA m0 w := by
    rw [show st1.data.regs.X3.toBitVec = (st1.data.regs.getXReg .X3).toBitVec from rfl,
      hm1.regs .X3 _ rfl, ite_ult (by exact hcap) (by native_decide)]
    rfl
  have h4 : st1.data.regs.X4.toNat = qs.size := by
    change (st1.data.regs.getXReg .X4).toNat = _
    rw [← UInt64.toNat_toBitVec, hm1.regs .X4 _ rfl, ite_ult (by exact hcap) (by native_decide),
      show (Sym.load 1 760 8).eval e = e.load 1 760 8 from rfl, hlen, toNat_toUInt64' hqmod]
  have h5 : st1.data.regs.X5.toBitVec = merkleA m0 := by
    have he := hm1.regs .X5 (Sym.bin .add .W64 (.reg .X20) (.lit 15456)) rfl
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at he
    change st1.data.regs.X5.toBitVec = st.data.regs.X20.toBitVec + 15456#64 at he
    rw [hr.work] at he
    exact he
  have h19 := (Match.reg_eq hm hm1 (r := .X19) (v := .reg .X19) rfl rfl).trans hr.index
  have h20 := (congrArg UInt64.toBitVec (Match.reg_eq hm hm1 (r := .X20) (v := .reg .X20) rfl rfl)).trans hr.work
  have h21 := (Match.reg_eq hm hm1 (r := .X21) (v := .reg .X21) rfl rfl).trans hr.start
  have hle : 272 + queryOpeningsStack ≤ nextLevelStack := by native_decide
  have hwout := (whirOut h).1
  have hwm := (whirOut' h hf1 hle (whirOut_sub (whirOut h) (o := merkleOff)
    (k := merkleBytes) (by native_decide))).1
  have hout := c.localOk hf1 hle (o := 96) (n := rowsBytes) (by native_decide)
  have hqi := whirIn' h hf1 hle (queryIn h hqs)
  have hqm : Apart (queryA m0 w) (8 * qs.size) (merkleA m0) merkleBytes := by
    have hn : (pA m0).toNat + 35344 ≤ 2 ^ 64 := hwout.2.1
    have hb : 760 + 2576 * w.glued.size + 2576 ≤ 13640 := hwspan
    have hl : qs.size ≤ 226 := hqs
    have hq : (queryA m0 w).toNat = (pA m0).toNat + (760 + 2576 * w.glued.size + 768) := by
      rw [queryA, gA, off_off]
      change (pA m0 + BitVec.ofNat 64 (760 + 2576 * w.glued.size + 768)).toNat = _
      exact NativeRustcVm.toNat_add_ofNat (by omega)
    have he : (merkleA m0).toNat = (pA m0).toNat + 15456 :=
      NativeRustcVm.toNat_add_ofNat (a := pA m0) (i := 15456) (by omega)
    refine Or.inl ?_
    show (queryA m0 w).toNat + 8 * qs.size ≤ (merkleA m0).toNat
    rw [hq, he, Nat.add_assoc]
    apply Nat.add_le_add_left
    clear * - hb hl
    omega
  have hom : Apart (loc m0 96) rowsBytes (merkleA m0) merkleBytes := by
    exact (apart_sub (o := 96) (k := rowsBytes)
      (apart_frame c.hN c.hF (whirOut_sub (whirOut h) (o := merkleOff) (k := merkleBytes)
        (by native_decide)).1.2.2.2.2.1).symm (frNoWrap h) (by native_decide))
  have hpre : QueryOpeningsPre a s8 qs st1.data := by
    unfold QueryOpeningsPre
    rw [h0, h1, h2, h3, h4, h5]
    exact ⟨c.stackOk hf1 hle, c.rcAt hf1 hle, hd ▸ hts, c.tstateOk hf1 hle,
      fun r hh ↦ hoo.1 r (Array.mem_of_getElem? hh), rfl, hqs, hd ▸ queryBuf_words hpay.queries,
      hqi.1.2, hqi.2, hqm, hout, hwm, hom⟩
  simp only [PcOk] at hpc1
  rw [Nat.add_assoc, b12_next] at hpc1
  have hchanges : ∀ m2, QueryOpeningsPost a s8 qs st1.data m2 →
      SameOutside st1.data.dmem m2.dmem (fun q ↦ InRange (loc m0 96) rowsBytes q ∨
        InRange (tA m0) tstateBytes q ∨ InRange (merkleA m0) merkleBytes q ∨
        InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q) := by
    intro m2 hpost
    have hs := hpost.2.2.1
    change SameOutside _ _ (fun q ↦ InRange st1.data.regs.X0.toBitVec rowsBytes q ∨
      InRange st1.data.regs.X1.toBitVec tstateBytes q ∨ InRange st1.data.regs.X5.toBitVec merkleBytes q ∨
      InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q) at hs
    rwa [h0, h1, h5] at hs
  have hR : ∀ q, (InRange (loc m0 96) rowsBytes q ∨ InRange (tA m0) tstateBytes q ∨
      InRange (merkleA m0) merkleBytes q ∨ InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q) →
      InRange (stackBelow st1.data queryOpeningsStack) queryOpeningsStack q ∨
        InRange (loc m0 96) rowsBytes q ∨ outs m0 q := by
    intro q hq
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (merkleIn h hq)))
    · exact .inl hq
  refine ncall c hf1 (N' := queryOpeningsStack) (o := 96) (n := rowsBytes) hle (by native_decide)
    (hqo a s8 qs) hpc1 hpre (fun m2 hpost ↦ ⟨NativeRustcVm.SameOutside.mono (hchanges m2 hpost) hR,
      hpost.2.2.2⟩) fun m2 hf2 hpost _ hregs ↦ ?_
  have hs2 := hchanges m2 hpost
  have hv2 := localEW_keep h hf1 hle (by decide : 96 + rowsBytes ≤ 272) (by decide : 0 + 24 ≤ 272)
    (by native_decide) hs2 hR (hd ▸ hv)
  have hlam2 := localEW_keep h hf1 hle (by decide : 96 + rowsBytes ≤ 272) (by decide : 24 + 24 ≤ 272)
    (by native_decide) hs2 hR (hd ▸ hlam)
  have hpay2 := payload_keep h hs2 (fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inl (suffixLocal h (by decide : 96 + rowsBytes ≤ 272) hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (suffixStack h hf1 hle hq)) (hd ▸ hpay)
  obtain ⟨hobs, hts2, -, -⟩ := hpost
  change OptRowsAt m2.dmem st1.data.regs.X0.toBitVec a st1.data.regs.X5.toBitVec
    (((queryOpenings st1.data.regs.X2.toNat qs).run s8).map (·.1)) at hobs
  change NextAt m2.dmem st1.data.regs.X1.toBitVec a ((queryOpenings st1.data.regs.X2.toNat qs).run s8) at hts2
  rw [h0, h2, h5] at hobs
  rw [h1, h2] at hts2
  have hr2 : RowRegs m0 w qs m2 := (⟨h19, h20, h21, h23, h24⟩ : RowRegs m0 w qs st1.data).keep hregs
  have hm2 := mF (rs := []) h hf2
  refine blk hp h b13_in_code (by simp [b13]) suffix_b13 (wfF h hf2) hm2
    (by native_decide) rfl (by native_decide) hf2 rfl fun st3 hm3 hpc3 hf3 _ ↦ ?_
  have hd3 := hm3.dmem_eq (wfF h hf2) rfl
  have hr3 := hr2.block hm2 hm3 (by native_decide)
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64] at hpc3
  cases hrun : (queryOpenings m0.regs.X1.toNat qs).run s8 with
  | none =>
    rw [hrun] at hmodel hobs
    have hz : (envF m0 m2).load 0 96 8 = 0#64 := load_word hobs
    rw [hz] at hpc3
    have hp20 := hp.label (j := b20Offset) label_10_at
    exact none_exit hp h hf3 (by simpa [hp20] using hpc3) hmodel
  | some p =>
    obtain ⟨rws, s'⟩ := p
    rw [hrun] at hmodel hobs hts2
    have hrows : RowsAt m2.dmem (loc m0 96) a (merkleA m0) rws := hobs
    obtain ⟨ptr, hp0, hw, -⟩ := hrows.bytes
    have hld : (envF m0 m2).load 0 96 8 = ptr := load_word hw
    have hpn : (ptr == 0#64) = false := by simpa using hp0
    rw [hld, hpn] at hpc3
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b13_next] at hpc3
    have hts3 : TStateAt st3.data.dmem (tA m0) a s' := hd3 ▸ hts2 rws s' rfl
    exact cont st3 rws s' hpc3 ⟨hf3, hr3, hd3 ▸ hpay2, hd3 ▸ hv2, hd3 ▸ hlam2, hd3 ▸ hrows, hts3⟩ hmodel

end

end NativeRustcVmArm.Whir.NextLevel
