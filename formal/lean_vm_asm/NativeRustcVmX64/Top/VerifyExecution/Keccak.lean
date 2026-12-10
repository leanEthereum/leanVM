module

public import NativeRustcVmX64.Top.VerifyExecution.Ring
public import NativeRustcVmX64.Code.Vm.KeccakPhase.Names

/-! `verify_execution`'s Keccak reduction and its working-area separation. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt)
open NativeRustcVm.Top (walkKeccak run_bind_eq)
open NativeRustcVm.Layout (LayoutWAt ClaimsWAt OodAt claimCap claimsBytes)
open NativeRustcVm.Tables (TableEvalsAt tableEvalsBytes)
open NativeRustcVm.KeccakGkr (scratchBytes outBytes)
open NativeRustcVm.Field (scaledBytes)
open LeanVM.Protocol.Verifier (opKeccak keccakOut)

public section

private theorem heightWord {d : DataMem} {w : BitVec 64} {L : LayoutW}
    (hL : LayoutWAt d (off w 0) L) : WordAt d (off w 72) (L.tableLogHeights.getD opKeccak 0).toUInt64 := by
  have h6 := hL.heights_size
  have h5 : 5 < L.tableLogHeights.size := by rw [h6]; decide
  have hw := NativeRustcVm.WordsAt.getElem hL.heights (i := 5) (by simpa using h5)
  simp only [List.getElem_map, Array.getElem_toList] at hw
  rw [show opKeccak = 5 from rfl, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h5, Option.getD_some]
  rw [off_zero, off, NativeRustcVm.addr_add_add] at hw
  exact hw

private theorem projectLength : (NativeRustcVm.Data.Item.bytes .rmfeProject).length = 128 := by
  rw [NativeRustcVm.Data.Item.bytes, NativeRustcVm.length_wordsBytes,
    NativeRustcVm.Data.rmfeProject, List.length_map]
  rfl

private theorem rhoLength : (NativeRustcVm.Data.Item.bytes .keccakRho).length = 100 := by
  have h4 : ∀ x, (NativeRustcVm.Data.u32Bytes x).length = 4 := fun x ↦ by
    simp [NativeRustcVm.Data.u32Bytes, NativeRustcVm.length_wordBytes]
  rw [NativeRustcVm.Data.Item.bytes, NativeRustcVm.length_flatMap_const h4]
  rfl

section
variable [Labels] {a : Region} {m0 d : MachineData}

private theorem projectAddr_eq : projectAddr = rodataAddr .rmfeProject := rfl
private theorem rhoAddr_eq : rhoAddr = rodataAddr .keccakRho := rfl

private theorem projectAt_of {m : MachineData} {n : Nat} (h : RodataAt m n) : ProjectAt m := by
  have e : rmfeProjectW.toList = NativeRustcVm.Data.rmfeProject := by
    simp [rmfeProjectW, NativeRustcVm.Data.rmfeProject]
  unfold ProjectAt
  rw [e]
  exact h.bytesAt .rmfeProject

private theorem rhoAt_of {m : MachineData} {n : Nat} (h : RodataAt m n) : RhoAt m := h.bytesAt .keccakRho

private theorem keccakAreas (h : AtCall m0 d) (g : Geo a m0) {s : TState}
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) {N : Nat} (hN : N ≤ 17824) (harg : ArgsOk d 1) :
    Areas d N
      [⟨reg m0 .rdi, tstateBytes⟩, ⟨off (reg m0 .r8) 311072, scratchBytes⟩,
        ⟨off (reg m0 .r8) 779040, scaledBytes⟩, ⟨off (reg m0 .r8) 125096, claimsBytes⟩,
        ⟨off (reg m0 .r8) 222384, outBytes⟩]
      [a, ⟨off (reg m0 .r8) 113288, tableEvalsBytes⟩, rcRegion, projectRegion, rhoRegion, argsRegion d 1] := by
  let w := reg m0 .r8
  let t := reg m0 .rdi
  have hR := h.rodataAt g hN
  have hT := h.tstateOk g hN
  have hsb := h.sb g hN
  have hrarg : (rspOf d + 8#64).toNat = vsb m0 + 17832 := by rw [h.sp]; exact g.fo (o := 8) (by decide)
  have hapT : Apart t 688 (rspOf d + 8#64) 8 := by
    unfold Apart
    rw [hrarg]
    dsimp only [t]
    have := g.tS
    omega
  have hapS : Apart (stackBelow d N) (N + 8) (rspOf d + 8#64) 8 := by
    unfold Apart
    rw [hsb, hrarg]
    omega
  have hapW : ∀ {o n}, o < 801568 → o + n ≤ 801568 →
      Apart (off w o) n (rspOf d + 8#64) 8 := fun ho hn ↦ by
    unfold Apart
    rw [g.wo ho, hrarg]
    have := g.wS
    omega
  have rok : ∀ r : NativeRustcVm.Data.Item, Region.Ok d.dmem ⟨rodataAddr r, r.bytes.length⟩ := fun r ↦
    ⟨(hR.bytesAt r).mapped, hR.noWrap r⟩
  have rst : ∀ r : NativeRustcVm.Data.Item, Apart (stackBelow d N) (N + 8) (rodataAddr r) r.bytes.length :=
    fun r ↦ NativeRustcVm.Apart.symm (hR.apart r)
  have wst : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      Apart (stackBelow d N) (N + 8) (off w o) n := fun ho hn ↦
    NativeRustcVm.Apart.symm (h.offStack g ho hn hN)
  have hwT : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 → Apart t 688 (off w o) n :=
    fun ho hn ↦ NativeRustcVm.Apart.symm (g.apartWT ho hn)
  show Areas d N
    [⟨t, 688⟩, ⟨off w 311072, 205824⟩, ⟨off w 779040, 22528⟩, ⟨off w 125096, 97288⟩,
      ⟨off w 222384, 1608⟩]
    [a, ⟨off w 113288, 11808⟩, ⟨rcAddr, 192⟩, ⟨projectAddr, 128⟩, ⟨rhoAddr, 100⟩,
      ⟨rspOf d + 8#64, 8⟩]
  rw [rcAddr_eq, projectAddr_eq, rhoAddr_eq, ← rc_len, ← projectLength, ← rhoLength]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hts.footprint.1
    · exact h.readable g (o := 311072) (n := 205824) (by decide) (by decide)
    · exact h.readable g (o := 779040) (n := 22528) (by decide) (by decide)
    · exact h.readable g (o := 125096) (n := 97288) (by decide) (by decide)
    · exact h.readable g (o := 222384) (n := 1608) (by decide) (by decide)
    · exact hts.footprint.2.1
    · exact h.readable g (o := 113288) (n := 11808) (by decide) (by decide)
    · exact rok .keccakRC
    · exact rok .rmfeProject
    · exact rok .keccakRho
    · refine ⟨harg.1, ?_⟩
      show (rspOf d + 8#64).toNat + 8 ≤ 2 ^ 64
      rw [hrarg]
      have := g.e8
      omega
  · simp only [NativeRustcVm.disjoint_cons_iff, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq, NativeRustcVm.disjoint_nil, and_true, stackRegion,
      false_implies, implies_true]
    exact ⟨⟨NativeRustcVm.Apart.symm hT.1,
        wst (o := 311072) (n := 205824) (by decide) (by decide),
        wst (o := 779040) (n := 22528) (by decide) (by decide),
        wst (o := 125096) (n := 97288) (by decide) (by decide),
        wst (o := 222384) (n := 1608) (by decide) (by decide)⟩,
      ⟨hwT (o := 311072) (n := 205824) (by decide) (by decide),
        hwT (o := 779040) (n := 22528) (by decide) (by decide),
        hwT (o := 125096) (n := 97288) (by decide) (by decide),
        hwT (o := 222384) (n := 1608) (by decide) (by decide)⟩,
      ⟨g.apartW (o := 311072) (n := 205824) (o' := 779040) (n' := 22528) (by decide) (by decide) (by decide),
        g.apartW (o := 311072) (n := 205824) (o' := 125096) (n' := 97288) (by decide) (by decide) (by decide),
        g.apartW (o := 311072) (n := 205824) (o' := 222384) (n' := 1608) (by decide) (by decide) (by decide)⟩,
      ⟨g.apartW (o := 779040) (n := 22528) (o' := 125096) (n' := 97288) (by decide) (by decide) (by decide),
        g.apartW (o := 779040) (n := 22528) (o' := 222384) (n' := 1608) (by decide) (by decide) (by decide)⟩,
      g.apartW (o := 125096) (n := 97288) (o' := 222384) (n' := 1608) (by decide) (by decide) (by decide)⟩
  · intro x hx r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false, stackRegion] at hx hr
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact NativeRustcVm.Apart.symm hT.2.1
      · exact wst (o := 113288) (n := 11808) (by decide) (by decide)
      · exact rst .keccakRC
      · exact rst .rmfeProject
      · exact rst .keccakRho
      · exact hapS
    · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hts.footprint.2.2
      · exact hwT (o := 113288) (n := 11808) (by decide) (by decide)
      · exact g.rt .keccakRC
      · exact g.rt .rmfeProject
      · exact g.rt .keccakRho
      · exact hapT
    all_goals
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · exact g.apartWA (by decide) (by decide)
      · exact g.apartW (by decide) (by decide) (by decide)
      · exact g.wRod (by decide) (by decide) .keccakRC
      · exact g.wRod (by decide) (by decide) .rmfeProject
      · exact g.wRod (by decide) (by decide) .keccakRho
      · exact hapW (by decide) (by decide)

end

variable [Host] {k : Nat}

/-- The placed Keccak phase appends its output claims, then runs the final checks. -/
theorem callKeccak (hp : Placed code k)
    (hkp : ∀ a s cs layout evals, Spec (Labels.label NativeRustcVmX64.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s cs layout evals) (KeccakPhasePost a s cs layout evals))
    (hrs : ∀ a s pt, Spec (Labels.label NativeRustcVmX64.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s pt))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    {a : Region} {m0 : MachineData} (g : Geo a m0) {st : MachineState} (h : At m0 st.data)
    (hpc : st.pc = Host.addrOf (k + b14Offset)) {s : TState}
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a s) (hroots : s.roots.size ≤ 1) (hop : OpenOk a s)
    {rate : Nat} (hrate : (reg st.data .r13).toNat = rate)
    (hr14 : reg st.data .r14 = off (reg m0 .r8) 125096)
    (hn : WordAt st.data.dmem (off (fb m0) 32) (UInt64.ofBitVec (reg m0 .rdx)))
    {bus : BusResultW} (hbus : BytecodeClaimAt st.data.dmem (reg m0 .r8) bus)
    {L : LayoutW} (hL : LayoutWAt st.data.dmem (off (reg m0 .r8) 0) L)
    {ev : Array (Array EW × Array EW)} (hev : TableEvalsAt st.data.dmem (off (reg m0 .r8) 113288) ev)
    (hk1 : (ev.getD opKeccak (#[], #[])).1.size = L.tableLogHeights.getD opKeccak 0)
    (hk2 : keccakOut ≤ (ev.getD opKeccak (#[], #[])).2.size)
    {cs : Array ColumnClaimW} (hcs : ClaimsWAt st.data.dmem (off (reg m0 .r8) 125096) cs)
    (hcsSize : cs.size < claimCap)
    {ood : StackClaimW} (hood : OodAt st.data.dmem (off (reg m0 .r8) 3920) ood) :
    Eventually (step1 Host.exe) (Done a m0
      ((walkKeccak (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) bus L rate ood cs ev).run s)) st := by
  have hN : keccakPhaseStack ≤ 17824 := by decide
  refine callBlock hp g h b14_in_code (by simp [b14]) exit_b14 ok_b14.1 (by decide) hpc
    fun st1 hm1 hC hk hs1 hpc1 ↦ ?_
  obtain ⟨-, hw8, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrbp, hregs⟩ := ok_b14
  have eRdi : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi).trans h.r12
  have eRdx : reg st1.data .rdx = off (reg m0 .r8) 113288 := (hm1.regs .rdx _ hrdx).trans (wptr 113288)
  have eRcx : reg st1.data .rcx = off (reg m0 .r8) 311072 := (hm1.regs .rcx _ hrcx).trans (wptr 311072)
  have eR8 : reg st1.data .r8 = off (reg m0 .r8) 779040 := (hm1.regs .r8 _ hr8).trans (wptr 779040)
  have eR9 : reg st1.data .r9 = off (reg m0 .r8) 125096 := (hm1.regs .r9 _ hr9).trans hr14
  have eRbp : reg st1.data .rbp = off (reg m0 .r8) 222384 := (hm1.regs .rbp _ hrbp).trans (wptr 222384)
  have eR13 : reg st1.data .r13 = reg st.data .r13 := by
    simp only [List.all_eq_true, beq_iff_eq] at hregs
    exact hm1.regs _ _ (hregs .r13 (by simp))
  have eRsi : (reg st1.data .rsi).toNat = L.tableLogHeights.getD opKeccak 0 := by
    have he := (hm1.regs .rsi _ hrsi).trans (wload (heightWord hL))
    rw [show reg st1.data .rsi = _ from he, UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    have h5 : opKeccak < L.tableLogHeights.size := by rw [hL.heights_size]; decide
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h5, Option.getD_some]
    have := hL.heights_le _ (Array.getElem_mem h5)
    omega
  have ea0 : phaseOut st1.data = off (reg m0 .r8) 222384 :=
    (hC.stackArg_written hm1 (by decide) hw8).trans (wptr 222384)
  have harg : ArgsOk st1.data 1 := hC.argsOk g (by decide)
  have hts1 := g.keepT hts hk hs1 (by decide) (by decide)
  have hsW : ∀ {o n : Nat}, o + n ≤ 801568 → NativeRustcVm.Layout.Same st.data.dmem st1.data.dmem
      (off (reg m0 .r8) o) n := fun hn ↦ g.keep (hs1.mono fun _ hq ↦ hq.chg) (by decide) hn (Or.inr (Nat.zero_le _))
  have hro := hC.rodataAt g hN
  have hpre : KeccakPhasePre a s cs L ev st1.data := by
    unfold KeccakPhasePre
    refine ⟨hC.stackOk g hN, harg, hro.rcAt, projectAt_of hro, rhoAt_of hro, ?_, ?_, hcsSize,
      ?_, eRsi, eRsi.symm ▸ hk1, hk2, ?_, ?_⟩
    · rw [eRdi]; exact hts1
    · rw [eR9]; exact NativeRustcVm.Tables.ClaimsWAt.of_same hcs (hsW (by decide))
    · rw [eRdx]; exact NativeRustcVm.Top.TableEvalsAt.of_same hev (hsW (by decide))
    · rw [eRdi, eRcx, eR8, eR9, ea0, eRdx]; exact keccakAreas hC g hts1 hN harg
    · rw [eRdi, eRcx, eR8, eR9, ea0, eRdx, hC.sp]
      apply GotAt.symbols (symbols := ["memcpy", "memset"]) (hs := by decide)
      apply hC.got g hN
      intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact covT
      · exact g.covW (by decide) (by decide)
      · exact g.covW (by decide) (by decide)
      · exact g.covW (by decide) (by decide)
      · exact g.covW (by decide) (by decide)
      · exact covA
      · exact g.covW (by decide) (by decide)
      · exact covRc
      · rw [projectAddr_eq, ← projectLength]
        exact covRod (List.mem_map.mpr ⟨.rmfeProject, by decide, rfl⟩)
      · rw [rhoAddr_eq, ← rhoLength]
        exact covRod (List.mem_map.mpr ⟨.keccakRho, by decide, rfl⟩)
      · exact g.covF (o := 8) (by decide) (by decide)
  refine call_then hpc1 (hkp a s cs L ev) hpre fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hok, hres, hch, hsv⟩ := hpost
  simp only [eRdi, eRcx, eR8, eR9, ea0] at hres hch
  have hR : ∀ q, NativeRustcVm.InAny [⟨stackBelow st1.data keccakPhaseStack, keccakPhaseStack⟩,
      ⟨reg m0 .rdi, tstateBytes⟩, ⟨off (reg m0 .r8) 311072, scratchBytes⟩,
      ⟨off (reg m0 .r8) 779040, scaledBytes⟩, ⟨off (reg m0 .r8) 125096, claimsBytes⟩,
      ⟨off (reg m0 .r8) 222384, outBytes⟩] q → Chg m0 16 125096 801568 q := by
    intro q hq
    rcases NativeRustcVm.inAny_cons_iff.mp hq with hq | hq
    · exact hC.chgS g hN hq 16 125096 801568
    rcases NativeRustcVm.inAny_cons_iff.mp hq with hq | hq
    · exact Or.inr (g.inT hq)
    have hw : ∀ {o n}, 125096 ≤ o → o < 801568 → o + n ≤ 801568 →
        NativeRustcVm.InRange (off (reg m0 .r8) o) n q → Chg m0 16 125096 801568 q := by
      intro o n hlo ho hn hq
      have := g.inW ho hn hq
      exact Or.inl (Or.inr (by omega))
    rcases NativeRustcVm.inAny_cons_iff.mp hq with hq | hq
    · exact hw (o := 311072) (n := scratchBytes) (by decide) (by decide) (by decide) hq
    rcases inAny3 hq with hq | hq | hq
    · exact hw (o := 779040) (n := scaledBytes) (by decide) (by decide) (by decide) hq
    · exact hw (o := 125096) (n := claimsBytes) (by decide) (by decide) (by decide) hq
    · exact hw (o := 222384) (n := outBytes) (by decide) (by decide) (by decide) hq
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem _ := hch
  have h2 := hC.ret g hsv hrsp2 hch' (by decide) (by decide) hR
  have hs2 : NativeRustcVm.SameOutside st.data.dmem st2.data.dmem (Chg m0 16 125096 801568) :=
    (hs1.trans (hch'.mono hR)).mono fun _ hq ↦ chg_join (by decide) (by decide) hq
  have hn2 := g.keepFrame hs2 (by decide) (by decide) (by decide) hn
  have hb2 := hbus.of_same (g.keep hs2 (by decide) (by decide) (by decide))
  have hL2 := NativeRustcVm.Tables.LayoutWAt.of_same hL (g.keep hs2 (by decide) (by decide) (by decide))
  have hood2 := NativeRustcVm.Top.OodAt.of_same hood (g.keep hs2 (by decide) (by decide) (by decide))
  rw [walkKeccak, run_bind_eq]
  generalize he : (keccakPhase L ev).run s = r at hok hres ⊢
  refine branch hp g b15_in_code (by simp [b15]) (by simp) h2
    (hpc2.trans (by rw [Nat.add_assoc, b14_next])) hok
    (fun hb ↦ by cases r with | none => rfl | some _ => cases hb) ?_
  intro st3 hb h3 hd hk3 hpc3
  obtain ⟨⟨⟨outs, kp, ks⟩, s'⟩, hr⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hts', hcs', hko'⟩ := hres _ _ _ _ hr
  have hroot := (NativeVm.Math.keccakPhase_roots L ev).keeps _ _ _ (he.trans hr)
  have k13 := (hk3 .r13 (by simp)).trans ((hsv.1 .r13 rfl).trans eR13)
  have kbp := (hk3 .rbp (by simp)).trans ((hsv.1 .rbp rfl).trans eRbp)
  rw [hr, Option.bind_some]
  exact callRing hp hrs hvso hpe g h3 (hpc3.trans (by rw [Nat.add_assoc, b15_next]))
    (by rw [hd]; exact hts') (by rw [hroot]; exact hroots) ⟨by rw [hroot]; exact hop.1, hop.2⟩
    (by rw [k13]; exact hrate) kbp (by rw [hd]; exact hn2) (by rw [hd]; exact hb2)
    (by rw [hd]; exact hL2) (by rw [hd]; exact hko') (by rw [hd]; exact hcs') (by rw [hd]; exact hood2)

end
end NativeRustcVmX64.Top.VerifyExecution
