module

public import Bridge.NativeRustcVmArm.Code.Vm.CommitStack.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PublicInputPhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ReadAnnouncedSizes.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ReadOod.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TableColumnClaims.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TablePhase.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ProgramEvaluate.Names
public import NativeRustcVmArm.Top.VerifyExecution.Call2

/-!
# `verify_execution` on AArch64

**`verifyExecution_spec`**: rustc's `verify_execution`, placed anywhere in the program, meets its
contract (`VerifyExecutionPre`, `VerifyExecutionPost`) given its callees' contracts. The prologue
(`b0`) calls `read_announced_sizes` into the layout, the working area's first bytes; `b1` returns
`0` when it failed, else the walk's rest from the stack's commitment on (`call2`, which calls the
next phases in turn down to the stacked opening and the prepared program's evaluation). The walk
uses the prepared program and the public input at entry.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordsAt wordsOf wordOf)
open NativeRustcVm.Top (run_bind_eq readAnnouncedSizes_some)
open NativeRustcVm.Layout (LayoutWAt)

public section

private theorem programLen (m : MachineData) (h5 : 5 ≤ m.regs.X2.toNat) :
    (progOf m m.regs.X1 m.regs.X2).len = wordOf m.dmem (m.regs.X1.toBitVec + BitVec.ofNat 64 32) := by
  simp only [progOf, Program.len, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    wordsOf, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

/-- The public input's words at the entry. -/
@[expose] def pubE (m0 : MachineData) : Vector UInt64 4 :=
  Vector.ofFn fun i ↦ wordOf m0.dmem (m0.regs.X3.toBitVec + BitVec.ofNat 64 (8 * i.val))

theorem pubE_eq {m0 : MachineData} {P : Vector UInt64 4}
    (h : WordsAt m0.dmem m0.regs.X3.toBitVec P.toList) : P = pubE m0 := by
  apply Vector.ext
  intro i hi
  have hw := NativeRustcVm.WordsAt.getElem h (i := i) (by simpa using hi)
  simp only [pubE, Vector.getElem_ofFn]
  rw [NativeRustcVm.wordOf_of_wordAt hw]
  simp

theorem wordsAt_pubE {m0 : MachineData} (h : NativeRustcVm.Mapped m0.dmem m0.regs.X3.toBitVec 32) :
    WordsAt m0.dmem m0.regs.X3.toBitVec (pubE m0).toList := by
  refine NativeRustcVm.wordsAt_iff.mpr fun i hi ↦ ?_
  have hi4 : i < 4 := by simpa using hi
  simp only [pubE, Vector.toList_ofFn, List.getElem_ofFn]
  exact wordAt_wordOf (NativeRustcVm.Mapped.sub h (by omega))

variable [Host] {k : Nat}

omit [Host] in
/-- An announced layout commits at most `2^initialFold` lanes of the stack. -/
private theorem readAnnouncedSizes_lanes {n : Nat} {s s' : TState} {L : LayoutW} {rate : Nat}
    (h : (readAnnouncedSizes n).run s = some ((L, rate), s')) :
    L.stackLanes ≤ 2 ^ LeanVM.Parameters.Whir.initialFold := by
  rw [NativeVm.Math.Layout.readAnnouncedSizes_run] at h
  rcases hr : (readScalars (2 + nTables)).run s with _ | ⟨a, t⟩
  · rw [hr] at h
    cases h
  rw [hr, Option.bind_some] at h
  have ha := NativeRustcVm.Sumcheck.readScalars_size hr
  rw [nTables_eq_six] at ha
  rw [NativeVm.Math.Layout.tailP_eq n a ha] at h
  split_ifs at h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    exact NativeVm.Math.Layout.placementsOf_lanes_le _
  · cases h

/-- **The walk**, from the entry: the function returns the walk's result on the prepared program
and public input at entry. -/
theorem walk (hp : Placed code k) (hR : Rest)
    (hras : ∀ n a s, Spec (Labels.label NativeRustcVmArm.Vm.ReadAnnouncedSizes.entryLabel) (ReadAnnouncedSizesPre n a s)
      (ReadAnnouncedSizesPost n a s))
    (hcs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.CommitStack.entryLabel) (CommitStackPre a s) (CommitStackPost a s))
    (hro : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s))
    {a : Region} {s : TState} {m0 : MachineData} (hpre : VerifyExecutionPre a s m0) :
    Eventually (step1 Host.exe)
      (Done a m0 ((verifyExecution (progOf m0 m0.regs.X1 m0.regs.X2) (pubE m0)).run s))
      ⟨m0, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyExecution.b0Offset)⟩ := by
  have g := geo_of hpre
  obtain ⟨-, -, -, -, hts0, hroots, -⟩ := hpre
  have hs := g.s
  have hal := g.al
  have hsl := m0.regs.SP.toBitVec.isLt
  have hF := frame_toNat g
  set F := m0.regs.SP.toBitVec - BitVec.ofNat 64 144 with hFdef
  have hsb0 : (stackBelow m0 verifyExecutionStack).toNat = m0.regs.SP.toBitVec.toNat - 18128 :=
    toNat_subAddr hs
  have hFm : Mapped m0.dmem F 144 :=
    Mapped.within g.mS (by rw [hsb0, verifyExecutionStack_eq]; omega)
      (by rw [hsb0, hF]; omega) (by rw [hsb0, hF, verifyExecutionStack_eq]; omega)
  have h40 : 40 ≤ 8 * m0.regs.X2.toNat := by have := g.hdr; omega
  have hPm : Mapped m0.dmem m0.regs.X1.toBitVec 40 :=
    Mapped.within g.mB g.bN le_rfl (by omega)
  have hPn : m0.regs.X1.toBitVec.toNat + 40 ≤ 2 ^ 64 := by have := g.bN; omega
  have hFP : F.toNat + 144 ≤ m0.regs.X1.toBitVec.toNat ∨
      m0.regs.X1.toBitVec.toNat + 40 ≤ F.toNat := by
    rw [hF]
    have := g.bS
    omega
  let E := Env.ofMachine m0 [(F, 144), (m0.regs.X1.toBitVec, 40)]
  have hwf0 : E.WF :=
    Env.wf_of ⟨⟨hFm, show F.toNat + 144 ≤ 2 ^ 64 by rw [hF]; omega⟩, ⟨hPm, hPn⟩, trivial⟩
      (List.pairwise_pair.mpr hFP)
  have hm0 : Match E entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ show F.toNat % 16 = 0 by rw [hF]; omega, rfl, nofun, trivial⟩
      (show m0.regs.SP.toBitVec = F + BitVec.ofInt 64 144 by
        rw [show BitVec.ofInt 64 144 = BitVec.ofNat 64 144 from rfl, hFdef, BitVec.sub_add_cancel])
      ⟨by show m0.regs.X1.toBitVec = m0.regs.X1.toBitVec + BitVec.ofInt 64 0; simp, trivial⟩
      trivial trivial trivial
  refine exec_then (hb0 hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  have hW0 : ∀ q, Written E (after b0 entryS) q →
      m0.regs.SP.toBitVec.toNat - 144 + 48 ≤ q.toNat ∧ q.toNat < m0.regs.SP.toBitVec.toNat := by
    intro q hq
    have hb0m := b0_mem
    have := written_sub (env := E) (r := 0) rfl hb0m hq
    have hFn : F.toNat = m0.regs.SP.toBitVec.toNat - 144 := hF
    omega
  have hm1' : Match E (after b0 entryS) st1.data := by
    rw [after_eq run_b0]; exact hm1
  have hB1 : Body m0 144 slots (Writable m0) st1.data := by
    refine ⟨?_, fun p hp ↦ ?_, fun r hr hn ↦ ?_, fun q hq ↦ ?_, hm1.kept hwf0⟩
    · rw [hm1.sp]; show F + BitVec.ofInt 64 0 = F; simp
    · have hw := b0_slots p hp
      rw [after_eq run_b0] at hw
      exact hm1.bytesAt_write (r := 0) (b := F) (sz := 144) rfl ((slotsIn p hp).2) hw
    · have hr' : r ∈ nonslots := by cases r <;> simp [calleeSaved, slots, nonslots] at hr hn ⊢
      have h := b0_regs r hr'
      rw [after_eq run_b0] at h
      exact UInt64.toBitVec_inj.mp (hm1.regs r _ h)
    · refine hm1.get?_mem0 hwf0 fun hw ↦ hq ?_
      have := hW0 q (by rw [after_eq run_b0]; exact hw)
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
      show InRange (m0.regs.SP.toBitVec - BitVec.ofNat 64 verifyExecutionStack)
        verifyExecutionStack q
      rw [inRange_below (show verifyExecutionStack ≤ _ from hs)]
      rw [verifyExecutionStack_eq]
      omega
  have rg : ∀ (r r' : XReg), (after b0 entryS).reg r = some (.reg r') →
      st1.data.regs.getXReg r = m0.regs.getXReg r' := fun _ _ h ↦
    UInt64.toBitVec_inj.mp (hm1'.regs _ _ h)
  have h1 : At m0 st1.data := ⟨hB1, rg .X19 .X2 (by rw [after_eq run_b0]; rfl),
    UInt64.toBitVec_inj.mp (show st1.data.regs.X20.toBitVec = m0.regs.X1.toBitVec by
      have h := hm1.regs .X20 _ rfl
      change st1.data.regs.X20.toBitVec = m0.regs.X1.toBitVec + BitVec.ofInt 64 0 at h
      simpa using h),
    rg .X21 .X4 (by rw [after_eq run_b0]; rfl)⟩
  have r0 : st1.data.regs.X0 = m0.regs.X0 := rg .X0 .X0 (by rw [after_eq run_b0]; rfl)
  have hlen : NativeRustcVm.WordAt m0.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 32)
      (progOf m0 m0.regs.X1 m0.regs.X2).len := by
    rw [programLen m0 g.hdr]
    exact wordAt_wordOf (NativeRustcVm.Mapped.sub hPm (by decide))
  have r1 : st1.data.regs.X1.toNat = (progOf m0 m0.regs.X1 m0.regs.X2).len.toNat :=
    congrArg UInt64.toNat (UInt64.toBitVec_inj.mp
      ((hm1.regs .X1 _ rfl).trans (load_wordAt (env := E) (r := 1) hlen)))
  have r2 : st1.data.regs.X2.toBitVec = m0.regs.X4.toBitVec + BitVec.ofNat 64 0 := by
    rw [NativeRustcVm.addr_add_zero]
    exact congrArg UInt64.toBitVec (rg .X2 .X4 (by rw [after_eq run_b0]; rfl))
  have k22 : st1.data.regs.X22 = m0.regs.X0 := rg .X22 .X0 (by rw [after_eq run_b0]; rfl)
  have k24 : st1.data.regs.X24 = m0.regs.X3 := rg .X24 .X3 (by rw [after_eq run_b0]; rfl)
  have hs1 : SameOutside m0.dmem st1.data.dmem (Written E (after b0 entryS)) := hm1'.sameOutside hwf0
  have hts1 : TStateAt st1.data.dmem m0.regs.X0.toBitVec a s :=
    hts0.frame (hm1'.kept hwf0) (fun q hq ↦ by
      have := hW0 q hq
      have := g.tS
      have := g.aS
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · have := (inRange_nat g.tN).mp hi; omega
      · have := (inRange_nat g.aN).mp hi; omega) hs1
  -- `read_announced_sizes`.
  have hN : readAnnouncedSizesStack ≤ 17984 := by decide
  have hRo := h1.rodataAt g hN
  have hpre1 : ReadAnnouncedSizesPre (progOf m0 m0.regs.X1 m0.regs.X2).len.toNat a s st1.data := by
    unfold ReadAnnouncedSizesPre
    simp only [r0, r2]
    exact ⟨h1.stackOk g hN, hRo.rcAt, hRo, hts1, h1.tstateOk g hN, g.rt,
      r1, h1.readable g (by decide) (by decide), h1.offStack g (by decide) (by decide) hN,
      g.rodataApart (by decide) (by decide), g.rcApart (by decide) (by decide),
      g.apartWT (by decide) (by decide), g.apartWA (by decide) (by decide)⟩
  refine call_then hpc1 (hras _ a s) hpre1 fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hx0, hres, hch, hsv⟩ := hpost
  simp only [r0, r2] at hres hch
  have h2 : At m0 st2.data := h1.call g hch hsv fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact wr_w g (o := 0) (n := NativeRustcVm.Layout.layoutBytes) (by decide) (by decide) hq
    · exact wr_t g hq
    · exact wr_stk h1 g hN hq
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b0Offset + b0.length = k + NativeRustcVmArm.Vm.VerifyExecution.b1Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b0_next]] at hpc2
  rw [NativeRustcVm.Top.verifyExecution_eq, run_bind_eq]
  generalize hr : (readAnnouncedSizes (progOf m0 m0.regs.X1 m0.regs.X2).len.toNat).run s = r at hx0 hres
  have bk := branch_keeps b1 (by simp)
  have ck := call_keeps b1 (by simp)
  rw [after_eq run_b1] at bk ck
  refine branchFail hp g (hb1 hp) run_b1 bk ck.1 h2 hpc2 (bne_eval hx0) (fun hb ↦ ?_)
    fun hb st3 h3 hreg3 hd3 hpc3 ↦ ?_
  · cases r with
    | none => rfl
    | some _ => cases hb
  obtain ⟨⟨⟨L, rate⟩, s'⟩, rfl⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨hrate, hL, hts'⟩ := hres _ _ _ rfl
  obtain ⟨-, hsl, hvc, hroots'⟩ := readAnnouncedSizes_some hr
  rw [show k + NativeRustcVmArm.Vm.VerifyExecution.b1Offset + b1.length = k + NativeRustcVmArm.Vm.VerifyExecution.b2Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.VerifyExecution.b1_next]] at hpc3
  have reg : ∀ x : XReg, calleeSaved x = true →
      st3.data.regs.getXReg x = st1.data.regs.getXReg x := fun x hx ↦
    (hreg3 x).trans (hsv.1 x hx)
  have e22 : st3.data.regs.X22 = st1.data.regs.X22 := reg .X22 rfl
  have e24 : st3.data.regs.X24 = st1.data.regs.X24 := reg .X24 rfl
  rw [NativeRustcVm.addr_add_zero] at hL
  exact call2 hp hR hcs hro g h3 hpc3 (rate := rate)
    (by rw [show st3.data.regs.X1 = st2.data.regs.X1 from hreg3 .X1]; exact hrate)
    (by rw [e22, k22]) (by rw [e24, k24]) (wordsAt_pubE g.mP) (hd3 ▸ hts')
    (by rw [hroots']; exact hroots) (hd3 ▸ hL) hsl hvc
    (NativeRustcVm.Top.readAnnouncedSizes_keccakHeight hr) (readAnnouncedSizes_lanes hr)

/-- **`verify_execution` meets its contract.** -/
theorem verifyExecution_spec (hp : Placed code k)
    (hras : ∀ n a s, Spec (Labels.label NativeRustcVmArm.Vm.ReadAnnouncedSizes.entryLabel) (ReadAnnouncedSizesPre n a s)
      (ReadAnnouncedSizesPost n a s))
    (hcs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.CommitStack.entryLabel) (CommitStackPre a s) (CommitStackPost a s))
    (hro : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.ReadOod.entryLabel) (ReadOodPre a s) (ReadOodPost a s))
    (hbb : ∀ a s L, Spec (Labels.label NativeRustcVmArm.Vm.VerifyBusBalance.entryLabel) (VerifyBusBalancePre a s L)
      (VerifyBusBalancePost a s L))
    (htp : ∀ a s layout bus, Spec (Labels.label NativeRustcVmArm.Vm.TablePhase.entryLabel) (TablePhasePre a s layout bus)
      (TablePhasePost a s layout bus))
    (htc : ∀ evals cs, Spec (Labels.label NativeRustcVmArm.Vm.TableColumnClaims.entryLabel) (TableColumnClaimsPre evals cs)
      (TableColumnClaimsPost evals cs))
    (hpi : ∀ a s layout pub cs, Spec (Labels.label NativeRustcVmArm.Vm.PublicInputPhase.entryLabel)
      (PublicInputPhasePre a s layout pub cs) (PublicInputPhasePost a s layout pub cs))
    (hkp : ∀ a s layout evals, Spec (Labels.label NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals))
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.RingSwitch.entryLabel) (RingSwitchPre a s)
      (RingSwitchPost a s))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Labels.label NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Labels.label NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel)
      ProgramEvaluatePre ProgramEvaluatePost)
    (a : Region) (s : TState) :
    Spec (Labels.label NativeRustcVmArm.Vm.VerifyExecution.entryLabel) (VerifyExecutionPre a s)
      (VerifyExecutionPost a s) := by
  intro m0 hpre
  rw [lbl_entry hp]
  refine Eventually.mono (walk hp ⟨hbb, htp, htc, hpi, hkp, hrs, hvso, hpe⟩ hras hcs hro hpre)
    fun st ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, fun P hP ↦ ?_, h4, h5⟩
  rw [pubE_eq hP]
  exact ⟨h2, h3⟩

end

end NativeRustcVmArm.Top.VerifyExecution
