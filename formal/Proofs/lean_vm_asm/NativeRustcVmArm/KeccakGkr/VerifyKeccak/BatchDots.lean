module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Base
public import NativeVm.Math.Tables.Model

/-! The two word-claim dot products and their transcript refinement. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region EWsAt EWAt InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (scratchBytes wordWeightsOff)
open LeanVM.Protocol.Verifier (keccakOut keccakInw keccakInputWords keccakOutputWords)

public section

variable {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

private theorem extractAt {d : DataMem} {p : BitVec 64} {xs : Array EW} (h : EWsAt d p xs.toList)
    (i n : Nat) : EWsAt d (off p (24 * i)) (xs.extract i (i + n)).toList := by
  rw [Array.toList_extract, List.extract_eq_take_drop, show i + n - i = n by omega]
  exact (h.drop i).take n

private theorem map_getD_eq_extract {xs : Array EW} {i n : Nat} (h : i + n ≤ xs.size) :
    ((Array.range n).map fun j ↦ xs.getD (i + j) 0) = xs.extract i (i + n) := by
  have hsize : (xs.extract i (i + n)).size = n := by rw [Array.size_extract, Nat.min_eq_left h]; omega
  apply Array.ext (by simp [hsize])
  intro j hj hj'
  have hjn : j < n := by simpa using hj
  rw [Array.getElem_map, Array.getElem_range, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by omega), Option.getD_some, Array.getElem_extract]

/-- Read-only bookkeeping blocks retain the original batch arguments. -/
theorem batch_kept [Labels] {env : Env} {A B : SState} {m' : MachineData}
    (h : BatchRegs m0 m) (hm : Match env A m) (hm' : Match env B m')
    (hk : ([.X19, .X20, .X21, .X22, .X23, .X24, .X25] : List XReg).all
      (fun r ↦ (A.reg r).isSome && B.reg r == A.reg r) = true) : BatchRegs m0 m' := by
  have f r hr := NativeRustcVmArm.Arrays.regs_eq_of hm hm' _ hk r hr
  exact ⟨(f .X19 (by simp)).trans h.x19, (f .X20 (by simp)).trans h.x20,
    (f .X21 (by simp)).trans h.x21, (f .X22 (by simp)).trans h.x22,
    (f .X23 (by simp)).trans h.x23, (f .X24 (by simp)).trans h.x24,
    (f .X25 (by simp)).trans h.x25⟩

variable [Host] {k : Nat}

private theorem stepGuard (hb : Body m0 m)
    {ds : List Directive} {i : Nat} {S : SState} {c : SBool} {l : Label} {R : MachineState → Prop}
    (hcode : ds.IsInfixAt Host.prog i) (hx : exec ds regsS = some (S, .cond c l))
    (hc : c.eval (Env.ofMachine m []) = false) (hn : S.mem = []) (hs : S.sp = regsS.sp)
    (hr : allXRegs.all (fun r ↦ !calleeSaved r || S.reg r == some (.reg r)) = true)
    (cont : ∀ m', Body m0 m' → m'.dmem = m.dmem →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  refine exec_then hcode hx (Env.wf_nil _) (body_regs_match m) fun st hm hpc ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at hpc
  subst pc
  have hreg (r : XReg) (h : calleeSaved r = true) : S.reg r = some (.reg r) := by
    simpa only [h, Bool.not_true, Bool.false_or, beq_iff_eq] using List.all_eq_true.mp hr r (mem_allXRegs r)
  exact cont d (hb.ofBlock (body_regs_match m) hm (Env.wf_nil _) rfl hn hs
    (fun r h ↦ ⟨.reg r, by rcases (show r = .X27 ∨ r = .X28 by simpa [keep] using h) with rfl | rfl <;> rfl,
      hreg r (keep_cs r h)⟩)) (hm.dmem_eq (Env.wf_nil _) hn) (fun r h ↦ UInt64.toBitVec_inj.mp (hm.regs r _ (hreg r h)))

private theorem callBatch (hpre : VerifyKeccakPre a s inst values m0)
    (spec : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    {st : MachineState} {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.Dot.entryLabel ∧
      retOf st.data = next) (hb : Body m0 st.data) {ws : Array EW} {n o i d : Nat}
    (hn : 0 < n) (hw : ws.size = n) (hov : o + 24 * n ≤ scratchBytes) (hiv : i + n ≤ values.size)
    (hds : d + 24 ≤ 3568)
    (h0 : st.data.regs.X0.toBitVec = loc m0 d)
    (h1 : st.data.regs.X1.toBitVec = off (scA m0) o) (h2 : st.data.regs.X2.toNat = n)
    (h3 : st.data.regs.X3.toBitVec = off (valuesA m0) (24 * i)) (h4 : st.data.regs.X4.toNat = n)
    (hws : EWsAt st.data.dmem (off (scA m0) o) ws.toList) {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z → EWAt z.dmem (loc m0 d) (dot ws (values.extract i (i + n))) →
      Changes st.data z dotStack (loc m0 d) 24 → Saved st.data z → Eventually (step1 Host.exe) R ⟨z, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hpre' := hpre
  obtain ⟨hs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hpre'
  have hA := mainAreas hpre
  have hr : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hvR : ewsRegion (valuesA m0) values.size ∈ inputs a inst values m0 := by simp [inputs]
  have hv' : EWsAt st.data.dmem (valuesA m0) values.toList :=
    NativeRustcVm.Tables.EWsAt.of_same hv (body_read hs hA hb hvR) (by simp [ewsRegion])
  have hn' : (values.extract i (i + n)).size = n := by
    rw [Array.size_extract, Nat.min_eq_left hiv]; omega
  have hN : 3648 + dotStack ≤ verifyKeccakStack := by native_decide
  refine hb.leafIn hs.2.1 (N' := dotStack) (lo := d) (n := 24) hN (by omega) keep_cs
    (fun p hp ↦ ⟨slots_fit p hp, .inr (hds.trans (slots_lower p hp))⟩)
    (fun _ q ↦ body_outside hs hA q) spec hpc ?_ ?_ ?_
  · unfold DotPre SliceOk
    rw [h0, h1, h2, h3, h4]
    exact ⟨body_stack hs hb hN,
      subSlice hpre hb (.inl hr) (by simpa using hov) (by omega) hN,
      subSlice hpre hb (.inr hvR) (by change 24 * i + 24 * n ≤ 24 * values.size; omega) (by omega) hN,
      loc_ok hs hb (by omega), loc_offStack hs hb (by omega) hN, by omega⟩
  · intro z ⟨_, hm, hs⟩
    unfold Changes at hm
    rw [h0] at hm
    exact ⟨NativeRustcVm.SameOutside.mono hm (fun _ hq ↦ hq.elim (fun h => Or.inr (Or.inl h)) Or.inl), hs⟩
  · intro z hb' ⟨hz, hsame, hsv⟩ _
    have ex := slice_val (h := (h1 ▸ hws)) (hw.trans h2.symm)
    have ey := slice_val (h := (h3 ▸ extractAt hv' i n)) (hn'.trans h4.symm)
    rw [h0, ex, ey] at hz
    rw [h0] at hsame
    exact cont z hb' hz hsame hsv

/-- Batch both word ranges and resume at segment sampling. -/
theorem batchDots (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0)
    (hdot : Spec (Labels.label NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost)
    (hb : Body m0 m) (hr : BatchRegs m0 m) (h26 : m.regs.X26.toNat = wordWeightsOff)
    {x : EW} {sj : TState} (hsample : sampleChallenge.run s = some (x, sj))
    (hker : EWsAt m.dmem (wordWeightsA m0) (powers x (keccakOutputWords + keccakInputWords)).toList)
    (hts : TStateAt m.dmem (tA m0) a sj) {R : MachineState → Prop}
    (cont : ∀ z ow iw out inp, V6.AfterDots a s inst values m0 z sj ow iw out inp →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have hpre' := hpre
  obtain ⟨hs, _, _, _, _, _, _, _, _, hl, _, _, _, hv, hfit, _, _⟩ := hpre'
  obtain ⟨hvo, hvi⟩ := hfit
  have hv79 : 79 ≤ values.size := hvo
  have hv106 : 106 ≤ values.size := hvi
  let ws := powers x (keccakOutputWords + keccakInputWords)
  have hsz' : ws.size = 63 := NativeVm.Math.Tables.powers_size ..
  let ow := ws.extract 0 keccakOutputWords
  let iw := ws.extract keccakOutputWords (keccakOutputWords + keccakInputWords)
  have how : ow.size = 36 := by simp [ow, Array.size_extract, hsz']; native_decide
  have hiw : iw.size = 27 := by simp [iw, Array.size_extract, hsz']; native_decide
  have hN : 3648 + dotStack ≤ verifyKeccakStack := by native_decide
  refine stepGuard hb (b3_in_code.trans hp.1 (by simp [b3])) e3 ?_ rfl rfl (by native_decide) fun m6 hb6 hd6 hrs6 ↦ ?_
  · have hlt : 79 ≤ m.regs.X24.toNat := by rw [hr.x24, ← hv]; exact hv79
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    change (m.regs.X24.toBitVec.ult 78#64 || m.regs.X24.toBitVec == 78#64) = false
    have hu : m.regs.X24.toBitVec.ult 78#64 = false := by
      rw [BitVec.ult_eq_decide, UInt64.toNat_toBitVec, show (78#64 : BitVec 64).toNat = 78 from rfl]
      exact decide_eq_false (by omega)
    have he : (m.regs.X24.toBitVec == 78#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have h' := congrArg BitVec.toNat h
      rw [UInt64.toNat_toBitVec, show (78#64 : BitVec 64).toNat = 78 from rfl] at h'
      omega
    rw [hu, he]
    rfl
  rw [Nat.add_assoc, b3_next]
  have hr6 := hr.kept hrs6
  have wf6 := body_wf hs hb6
  have hm6 := body_match hs hb6
  refine exec_then (b4_in_code.trans hp.1 (by simp [b4])) e4 wf6 hm6 fun st6 h6 pc6 ↦ ?_
  have hb6' := body_step hs hb6 wf6 h6 rfl rfl (by native_decide)
  have hr6' := batch_kept hr6 hm6 h6 (by native_decide)
  have hd6' := (h6.dmem_eq wf6 rfl).trans hd6
  have h26' : m6.regs.getXReg .X26 = wordWeightsOff.toUInt64 := by
    rw [hrs6 .X26 rfl]
    exact UInt64.toNat_inj.mp (h26.trans (by decide : wordWeightsOff = wordWeightsOff.toUInt64.toNat))
  have h1 : st6.data.regs.X1.toBitVec = wordWeightsA m0 := by
    rw [show st6.data.regs.X1.toBitVec = _ from h6.regs .X1 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h26']
    rw [show m6.regs.getXReg .X19 = _ from hr6.x19]
    rfl
  have h3 : st6.data.regs.X3.toBitVec = off (valuesA m0) (24 * keccakOut) := by
    rw [show st6.data.regs.X3.toBitVec = _ from h6.regs .X3 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m6.regs.getXReg .X23 = _ from hr6.x23]
    rfl
  have ker6 : EWsAt st6.data.dmem (wordWeightsA m0) ws.toList := by rw [hd6']; exact hker
  have ow6 : EWsAt st6.data.dmem (wordWeightsA m0) ow.toList := by
    simpa only [ow, off, Nat.zero_add, Nat.mul_zero, NativeRustcVm.addr_add_zero] using extractAt ker6 0 keccakOutputWords
  simp only [PcOk, Nat.add_assoc, b4_next] at pc6
  refine callBatch hpre hdot pc6 hb6' (n := 36) (o := wordWeightsOff) (i := keccakOut) (d := 32)
    (by native_decide) how (by native_decide) hv79 (by native_decide) (framePtr h6 (r := .X0) rfl) h1
    (congrArg BitVec.toNat (h6.regs .X2 _ rfl)) h3 (congrArg BitVec.toNat (h6.regs .X4 _ rfl)) ow6
    fun m7 hb7 hout hw7 hsv7 ↦ ?_
  have hr7 := hr6'.kept hsv7.1
  have k7 := V6.scratch_row_keep hpre (by rw [hsz']; native_decide) ker6 hw7
    (fun _ h ↦ Or.inl (h.elim (V6.local_in hs (by decide : 32 + 24 ≤ 3648)) (V6.callee_in hs hb6' hN)))
  have ts7 := keepTs hpre hb6' hN (by rw [hd6']; exact hts) hw7 hsv7.2.2
    (fun _ h ↦ h.elim (fun h => Or.inr (Or.inl (NativeRustcVm.InRange.of_sub h (base_noWrap (frame_le.trans hs.2.1)) (by native_decide)))) Or.inl)
  refine stepGuard hb7 (b5_in_code.trans hp.1 (by simp [b5])) e5 ?_ rfl rfl (by native_decide) fun m8 hb8 hd8 hrs8 ↦ ?_
  · have hlt : 106 ≤ m7.regs.X24.toNat := by rw [hr7.x24, ← hv]; exact hv106
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    change (m7.regs.X24.toBitVec.ult 106#64) = false
    rw [BitVec.ult_eq_decide, UInt64.toNat_toBitVec, show (106#64 : BitVec 64).toNat = 106 from rfl]
    exact decide_eq_false (by omega)
  rw [Nat.add_assoc, b5_next]
  have hr8 := hr7.kept hrs8
  have wf8 := body_wf hs hb8
  have hm8 := body_match hs hb8
  refine exec_then (b6_in_code.trans hp.1 (by simp [b6])) e6 wf8 hm8 fun st8 h8 pc8 ↦ ?_
  have hb8' := body_step hs hb8 wf8 h8 rfl rfl (by native_decide)
  have hr8' := batch_kept hr8 hm8 h8 (by native_decide)
  have hd8' := (h8.dmem_eq wf8 rfl).trans hd8
  have h1' : st8.data.regs.X1.toBitVec = V6.iwAddr m0 := by
    rw [show st8.data.regs.X1.toBitVec = _ from h8.regs .X1 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m8.regs.getXReg .X19 = _ from hr8.x19]
    rfl
  have h3' : st8.data.regs.X3.toBitVec = off (valuesA m0) (24 * keccakInw) := by
    rw [show st8.data.regs.X3.toBitVec = _ from h8.regs .X3 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show m8.regs.getXReg .X23 = _ from hr8.x23]
    rfl
  have ker8 : EWsAt st8.data.dmem (wordWeightsA m0) ws.toList := by rw [hd8']; exact k7
  have hiAddr : off (wordWeightsA m0) (24 * keccakOutputWords) = V6.iwAddr m0 := NativeRustcVm.addr_add_add ..
  have iw8 : EWsAt st8.data.dmem (V6.iwAddr m0) iw.toList := hiAddr ▸ extractAt ker8 keccakOutputWords keccakInputWords
  simp only [PcOk, Nat.add_assoc, b6_next] at pc8
  refine callBatch hpre hdot pc8 hb8' (n := 27) (o := wordWeightsOff + 24 * keccakOutputWords) (i := keccakInw) (d := 56)
    (by native_decide) hiw (by native_decide) hv106 (by native_decide) (framePtr h8 (r := .X0) rfl) h1'
    (congrArg BitVec.toNat (h8.regs .X2 _ rfl)) h3' (congrArg BitVec.toNat (h8.regs .X4 _ rfl)) iw8
    fun z hb9 hinp hw9 hsv9 ↦ ?_
  have ker9 := V6.scratch_row_keep hpre (by rw [hsz']; native_decide) ker8 hw9
    (fun _ h ↦ Or.inl (h.elim (V6.local_in hs (by decide : 56 + 24 ≤ 3648)) (V6.callee_in hs hb8' hN)))
  have ts9 := keepTs hpre hb8' hN (by rw [hd8']; exact ts7) hw9 hsv9.2.2
    (fun _ h ↦ h.elim (fun h => Or.inr (Or.inl (NativeRustcVm.InRange.of_sub h (base_noWrap (frame_le.trans hs.2.1)) (by native_decide)))) Or.inl)
  have hout9 := V6.local_ew_keep hpre hb8' (by decide : 32 + 24 ≤ 3648) (by decide : 56 + 24 ≤ 3648) hN
    (.inl (by native_decide)) (by rw [hd8']; exact hout) hw9 (fun _ h ↦ h.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hz26 : z.regs.X26.toNat = wordWeightsOff := by
    change (z.regs.getXReg .X26).toNat = _
    rw [hsv9.1 .X26 rfl, Match.reg_eq hm8 h8 (r := .X26) rfl rfl, hrs8 .X26 rfl, hsv7.1 .X26 rfl,
      Match.reg_eq hm6 h6 (r := .X26) rfl rfl, h26']
    native_decide
  refine cont z ow iw _ _ ⟨hb9, hr8'.kept hsv9.1, hz26, ts9, ⟨?_, how, ?_, hiw⟩, hout9, hinp, ?_⟩
  · simpa only [V6.owAddr, wordWeightsA, ow, off, Nat.zero_add, Nat.mul_zero, NativeRustcVm.addr_add_zero] using
      extractAt ker9 0 keccakOutputWords
  · exact hiAddr ▸ extractAt ker9 keccakOutputWords keccakInputWords
  · unfold verifyKeccakWords keccakClaims
    simp only [StateT.run_bind, hsample, Option.bind_eq_bind,
      Option.bind_some, StateT.run_pure]
    rw [map_getD_eq_extract hvo, map_getD_eq_extract hvi, ← hl]
    rfl

end
end NativeRustcVmArm.KeccakGkr.VerifyKeccak
