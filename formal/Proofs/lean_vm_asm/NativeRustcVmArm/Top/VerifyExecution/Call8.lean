module

public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Top.VerifyExecution.Call9
public import NativeRustcVmArm.Top.VerifyExecution.Areas
import NativeRustcVm.Top.Work

/-!
# `verify_execution`: `KECCAK`'s validity

`b12` reads `KECCAK`'s log-height from the layout and calls `keccak_phase` on the tables'
evaluations, scratch and Keccak output; on `None` `b13` fails, else ring switching (`call9`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region)
open NativeVm.Math (keccakPhase_roots)
open NativeRustcVm.Top (workAreaBytes walkKeccak walkRing run_bind_eq workOodOff workBusOff
  workClaimsOff workEvalsOff workKeccakOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt eqClaimBytes layoutBytes claimsBytes)
open NativeRustcVm.Tables (TableEvalsAt)
open LeanVM.Protocol.Verifier (opKeccak)
open NativeRustcVm.Bus (busBytecodePointOff)
open NativeRustcVm.KeccakGkr (outBytes scratchBytes)

public section

/-- `KECCAK`'s log-height in the layout's word at byte `72`. -/
theorem heightWord {d : DataMem} {x : BitVec 64} {L : LayoutW} (hL : LayoutWAt d x L) :
    NativeRustcVm.WordAt d (off x 72) (L.tableLogHeights.getD 5 0).toUInt64 := by
  have h6 := hL.heights_size
  have hw := NativeRustcVm.WordsAt.getElem hL.heights (i := 5) (by simp [h6, nTables_eq_six])
  rw [NativeRustcVm.Transcript.off, NativeRustcVm.addr_add_add] at hw
  simp only [List.getElem_map, Array.getElem_toList] at hw
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h6, nTables_eq_six]; decide),
    Option.getD_some]
  exact hw

variable [Host] {k : Nat}

/-- **`KECCAK`'s validity**, from `b12`: the function returns the walk's rest. -/
theorem call8 (hp : Placed code k)
    (hkp : ∀ a s layout evals, Spec (Labels.label NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b12Offset)) {rate : Nat} (h23 : st.data.regs.X23.toNat = rate)
    (h22 : st.data.regs.X22 = m0.regs.X0) (h27 : st.data.regs.X27 = lit% workEvalsOff)
    (h25 : st.data.regs.X25 = lit% workClaimsOff) (h26 : st.data.regs.X26 = lit% workOodOff) {s : TState}
    (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem m0.regs.X4.toBitVec L)
    {ev : Array (Array EW × Array EW)}
    (hev : TableEvalsAt st.data.dmem (off m0.regs.X4.toBitVec lit% workEvalsOff) ev)
    (hk1 : (ev.getD opKeccak (#[], #[])).1.size = L.tableLogHeights.getD opKeccak 0)
    (hkh : 9 ≤ L.tableLogHeights.getD opKeccak 0)
    (hk2 : KeccakWordValuesFit (ev.getD opKeccak (#[], #[])).2) {cs : Array ColumnClaimW}
    (hcl : ClaimsWAt st.data.dmem (off m0.regs.X4.toBitVec lit% workClaimsOff) cs)
    {ood : StackClaimW}
    (hood : OodAt st.data.dmem (off m0.regs.X4.toBitVec lit% workOodOff) ood)
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem m0.regs.X4.toBitVec bus) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkKeccak (progOf m0 m0.regs.X1 m0.regs.X2) bus L rate ood cs ev).run s)) st := by
  have hN : keccakPhaseStack ≤ 17984 := by decide
  obtain ⟨hwf, hm⟩ := h.env g
  refine exec_at (hb12 hp) run_b12 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have hk := call_keeps b12 (by simp)
  rw [after_eq run_b12] at hk
  obtain ⟨h1, hd1⟩ := h.block g hm1 hk.1 hk.2
  have r0 : st1.data.regs.X0.toBitVec = m0.regs.X0.toBitVec := by
    have := hm1.regs .X0 _ rfl
    rw [← h22]; exact this
  have r1 : st1.data.regs.X1 = (L.tableLogHeights.getD 5 0).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    have := hm1.regs .X1 _ rfl
    refine this.trans (load_wordAt (r := 1) ?_)
    exact heightWord hL
  have r2 : st1.data.regs.X2.toBitVec = off m0.regs.X4.toBitVec lit% workEvalsOff := by
    have := hm1.regs .X2 _ rfl
    rw [eval_addW] at this; refine this.trans ?_; show _ + st.data.regs.X27.toBitVec = _
    rw [h27]; rfl
  have r3 : st1.data.regs.X3.toBitVec = off m0.regs.X4.toBitVec lit% workScratchOff := by
    have := hm1.regs .X3 _ rfl
    rw [eval_ptrW] at this; exact this
  have r4 : st1.data.regs.X4.toBitVec = off m0.regs.X4.toBitVec lit% workKeccakOff := by
    have := hm1.regs .X4 _ rfl
    rw [eval_ptrW] at this; exact this
  have k22 : st1.data.regs.X22 = st.data.regs.X22 := UInt64.toBitVec_inj.mp (hm1.regs .X22 _ rfl)
  have k23 : st1.data.regs.X23 = st.data.regs.X23 := UInt64.toBitVec_inj.mp (hm1.regs .X23 _ rfl)
  have k24 : st1.data.regs.X24 = lit% workKeccakOff := UInt64.toBitVec_inj.mp (hm1.regs .X24 _ rfl)
  have k25 : st1.data.regs.X25 = st.data.regs.X25 := UInt64.toBitVec_inj.mp (hm1.regs .X25 _ rfl)
  have k26 : st1.data.regs.X26 = st.data.regs.X26 := UInt64.toBitVec_inj.mp (hm1.regs .X26 _ rfl)
  rw [← hd1] at hts hL hev hcl hood hbus
  have hhl : L.tableLogHeights.getD 5 0 ≤ 30 := by
    have h6 := hL.heights_size
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h6, nTables_eq_six]; decide),
      Option.getD_some]
    exact hL.heights_le _ (Array.getElem_mem _)
  have hx1 : st1.data.regs.X1.toNat = L.tableLogHeights.getD opKeccak 0 := by
    rw [r1]; show (L.tableLogHeights.getD 5 0).toUInt64.toNat = L.tableLogHeights.getD 5 0
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hR := h1.rodataAt g hN
  have hpre : KeccakPhasePre a s L ev st1.data := by
    unfold KeccakPhasePre keccakPhaseOutputs keccakPhaseInputs
    simp only [r0, r2, r3, r4]
    exact ⟨h1.stackOk g hN, hR.rcAt, projectAt_of hR, rhoAt_of hR,
      ⟨hR.bytesAt .rmfeEmbed, hR.bytesAt .yInv⟩,
      hR.bytesAt .keccakOutputWindows, hR.bytesAt .keccakInputWindows, hts, hev, hx1,
      hk1.trans hx1.symm, by omega, hk2, h1.keccakAreas g hts hN⟩
  refine call_then hpc1 (hkp a s L ev) hpre fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hres, hch, hsv⟩ := hpost
  simp only [r0, r4] at hres
  simp only [Writes, keccakPhaseOutputs, r0, r3, r4] at hch
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    obtain ⟨r, hr, hq⟩ := hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact wr_stk h1 g hN hq
    · exact wr_t g hq
    · exact wr_w g (o := lit% workScratchOff) (n := lit% scratchBytes) (by omega) (by omega) hq
    · exact wr_w g (o := lit% workKeccakOff) (n := lit% outBytes) (by omega) (by omega) hq
  have hsW : ∀ {o n : Nat}, o + n ≤ lit% workKeccakOff →
      NativeRustcVm.Layout.Same st1.data.dmem st2.data.dmem
        (off m0.regs.X4.toBitVec o) n := fun hn ↦
    g.sameW hch (by omega) (by omega) fun q hq ↦ by
      obtain ⟨r, hr, hq⟩ := hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · have := h1.inStk g hN hq; have := g.wS; omega
      · have := g.inT hq; have := g.tw; omega
      · have := g.inW (o := lit% workScratchOff) (n := lit% scratchBytes) (by omega) (by omega) hq; omega
      · have := g.inW (o := lit% workKeccakOff) (n := lit% outBytes) (by omega) (by omega) hq; omega
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b12Offset + b12.length = k + NativeRustcVmArm.Vm.VerifyExecution.b13Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b12_next]] at hpc2
  rw [walkKeccak, run_bind_eq]
  generalize hr : (keccakPhase L ev).run s = r at hx0 hres
  have bk := branch_keeps b13 (by simp)
  have ck := call_keeps b13 (by simp)
  rw [after_eq run_b13] at bk ck
  refine branch hp g (hb13 hp) run_b13 bk ck.1 h2 hpc2 (cbz_eval hx0) hx0 (fun hb ↦ ?_)
    fun hb st3 h3 hreg3 hd3 hpc3 ↦ ?_
  · cases r with
    | none => rfl
    | some _ => cases hb
  obtain ⟨⟨⟨kp, ks⟩, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hts', hko⟩ := hres _ _ _ rfl
  have hroots' : s'.roots = s.roots := (keccakPhase_roots L ev).keeps _ _ _ hr
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b13Offset + b13.length = k + NativeRustcVmArm.Vm.VerifyExecution.b14Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b13_next]] at hpc3
  have reg : ∀ x : XReg, calleeSaved x = true →
      st3.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    (hreg3 x).trans (hsv.1 x hx)
  have e22 : st3.data.regs.X22 = st1.data.regs.X22 := reg .X22 rfl
  have e23 : st3.data.regs.X23 = st1.data.regs.X23 := reg .X23 rfl
  have e24 : st3.data.regs.X24 = st1.data.regs.X24 := reg .X24 rfl
  have e25 : st3.data.regs.X25 = st1.data.regs.X25 := reg .X25 rfl
  have e26 : st3.data.regs.X26 = st1.data.regs.X26 := reg .X26 rfl
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same (by rw [off_zero]; exact hL)
    (hsW (o := 0) (n := lit% layoutBytes) (by omega))
  rw [off_zero] at hL2
  exact call9 hp hrs hvso hpe g h3 hpc3 (rate := rate) (by rw [e23, k23, h23])
    (e22.trans (k22.trans h22)) (e24.trans k24) (e25.trans (k25.trans h25))
    (e26.trans (k26.trans h26))
    (hd3 ▸ hts') (by rw [hroots']; exact hroots) ⟨by rw [hroots']; exact hop.1, hop.2⟩
    (hd3 ▸ hL2) (hd3 ▸ hko)
    (hd3 ▸ NativeRustcVm.Tables.ClaimsWAt.of_same hcl (hsW (o := lit% workClaimsOff) (n := lit% claimsBytes) (by omega)))
    (hd3 ▸ NativeRustcVm.Top.OodAt.of_same hood (hsW (o := lit% workOodOff) (n := lit% eqClaimBytes) (by omega)))
    (hd3 ▸ hbus.of_same (hsW (o := lit% (workBusOff + busBytecodePointOff)) (n := 1640) (by omega)))

end

end NativeRustcVmArm.Top.VerifyExecution
