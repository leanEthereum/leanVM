module

public import NativeRustcVmX64.Spec.Layout
public import NativeRustcVm.Top.Walk
public import NativeRustcVmX64.Top.VerifyExecution.Flow
public import NativeRustcVmX64.Spec.Program
import NativeVm.Equiv.LayoutBuild

/-! The `verify_execution` prologue reads the program header and the announced sizes. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordsAt wordOf wordsOf)
open NativeRustcVm.Top (walkCommit run_bind_eq readAnnouncedSizes_some)
open NativeRustcVm.Top (workLayoutOff workOodOff workBusOff workEvalsOff workClaimsOff
  workKeccakOff workRingOff workScalesOff workWhirOff workScratchOff)
open NativeRustcVm.Layout (LayoutWAt layoutBytes)
open LeanVM.Protocol.Verifier (memory0 opKeccak)

public section

/-- The public input's words at `verify_execution`'s entry. -/
@[expose] def pubE (m : MachineData) : Vector UInt64 4 :=
  Vector.ofFn fun i ↦ wordOf m.dmem (reg m .rcx + BitVec.ofNat 64 (8 * i.val))

theorem pubE_eq {m : MachineData} {P : Vector UInt64 4}
    (h : WordsAt m.dmem (reg m .rcx) P.toList) : P = pubE m := by
  apply Vector.ext
  intro i hi
  have hw := NativeRustcVm.WordsAt.getElem h (i := i) (by simpa using hi)
  simp only [pubE, Vector.getElem_ofFn]
  rw [NativeRustcVm.wordOf_of_wordAt hw]
  simp

private theorem wordsAt_pubE {m : MachineData} (h : NativeRustcVm.Mapped m.dmem (reg m .rcx) 32) :
    WordsAt m.dmem (reg m .rcx) (pubE m).toList := by
  refine NativeRustcVm.wordsAt_iff.mpr fun i hi ↦ ?_
  have hi4 : i < 4 := by simpa using hi
  simp only [pubE, Vector.toList_ofFn, List.getElem_ofFn]
  exact NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.sub h (by omega))

private theorem programLen (m : MachineData) (h5 : 5 ≤ (reg m .rdx).toNat) :
    (progOf m (reg m .rsi) (reg m .rdx)).len = wordOf m.dmem (off (reg m .rsi) 32) := by
  simp only [progOf, Program.len, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    wordsOf, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp

variable [Host] {k : Nat}

omit [Host] in
/-- An announced layout commits at most `2^initialFold` lanes of the stack. -/
theorem readAnnouncedSizes_lanes {n : Nat} {s s' : TState} {L : LayoutW} {rate : Nat}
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

/-- The entry reaches the stack commitment if and only if it reads the announced sizes. -/
theorem readSizes (hp : Placed code k)
    (hras : ∀ n a s, Spec (Labels.label NativeRustcVmX64.Vm.ReadAnnouncedSizes.entryLabel)
      (ReadAnnouncedSizesPre n a s) (ReadAnnouncedSizesPost n a s))
    {a : Region} {s : TState} {m0 : MachineData} (hpre : VerifyExecutionPre a s m0)
    (cont : ∀ {L rate s' st}, Geo a m0 → At m0 st.data → st.pc = Host.addrOf (k + b2Offset) →
      (reg st.data .rdx).toNat = rate → reg st.data .r14 = reg m0 .rdx → reg st.data .rbp = reg m0 .rcx →
      TStateAt st.data.dmem (reg m0 .rdi) a s' → s'.roots.size = 0 →
      LayoutWAt st.data.dmem (off (reg m0 .r8) workLayoutOff) L → L.stackLog ≤ 32 →
      (L.placement memory0).variableCount ≤ 30 → 9 ≤ L.tableLogHeights.getD opKeccak 0 → WordsAt m0.dmem (reg m0 .rcx) (pubE m0).toList →
      L.stackLanes ≤ 2 ^ LeanVM.Parameters.Whir.initialFold →
      Eventually (step1 Host.exe) (Done a m0 ((walkCommit (progOf m0 (reg m0 .rsi) (reg m0 .rdx))
        (pubE m0) L rate).run s')) st) :
    Eventually (step1 Host.exe)
      (Done a m0 ((verifyExecution (progOf m0 (reg m0 .rsi) (reg m0 .rdx)) (pubE m0)).run s))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  obtain ⟨-, -, -, -, hts0, hroots, -⟩ := hpre
  have h40 : 40 ≤ 8 * (reg m0 .rdx).toNat := by have := g.hdr; omega
  have hm40 : NativeRustcVm.Mapped m0.dmem (reg m0 .rsi) 40 := by
    simpa only [off_zero] using mapped_off (o := 0) g.mB h40
  have hn40 : NativeRustcVm.NoWrap (reg m0 .rsi) 40 := by
    unfold NativeRustcVm.NoWrap
    have := g.bN
    omega
  have ha40 : NativeRustcVm.Apart (fb m0) 136 (reg m0 .rsi) 40 := by
    unfold NativeRustcVm.Apart
    rw [g.F]
    have := g.bS
    omega
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf0 := frame_wf (m0 := m0) (d := m0) (F := 128) (rest := [(reg m0 .rsi, 40)])
    (vars := fun _ ↦ 0) (ret := ret) ⟨g.fmapped, g.fnw⟩
    (by intro x hx; rcases List.mem_singleton.mp hx with rfl; exact ⟨hm40, hn40⟩)
    (List.pairwise_cons.mpr ⟨by intro x hx; rcases List.mem_singleton.mp hx with rfl; exact ha40,
      List.pairwise_singleton _ _⟩)
  have hm0 : Match (frameEnv m0 m0 128 [(reg m0 .rsi, 40)] (fun _ ↦ 0) ret) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, by
      show m0.regs.get64 .rsi = (Sym.ptr 1 0).eval (frameEnv m0 m0 128 [(reg m0 .rsi, 40)] (fun _ ↦ 0) ret)
      rw [eval_ptr rfl], trivial⟩ trivial trivial trivial
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf0 (fun _ _ ↦ rfl) hm0
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw1, hrdi, hrsi, hrdx, hrbx, hrbp, hr12, hr14, hr15⟩ := ok_b0
  have hs0 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (NativeRustcVm.InRange (fb m0) 128) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (by decide) hw1
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (ChgS m0 128 0 0) :=
    hs0.mono fun _ hq ↦ Or.inl (by have := g.inF0 (by decide) hq; omega)
  have hC : AtCall m0 st1.data :=
    ⟨Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le slots_cs, by decide,
      hs1.mono fun _ hq ↦ g.writable_of (by decide) (by decide) hq.chg,
      hm1.regs .rbx _ hrbx, hm1.regs .r12 _ hr12, (hm1.regs .r15 _ hr15).trans (eval_ptr rfl)⟩
  have eRdi : reg st1.data .rdi = reg m0 .rdi := hm1.regs .rdi _ hrdi
  have eRdx : reg st1.data .rdx = off (reg m0 .r8) workLayoutOff := (hm1.regs .rdx _ hrdx).trans (off_zero _).symm
  have eRbp : reg st1.data .rbp = reg m0 .rcx := hm1.regs .rbp _ hrbp
  have eR14 : reg st1.data .r14 = reg m0 .rdx := hm1.regs .r14 _ hr14
  have hlen : NativeRustcVm.WordAt m0.dmem (off (reg m0 .rsi) 32)
      (progOf m0 (reg m0 .rsi) (reg m0 .rdx)).len := by
    rw [programLen m0 g.hdr]
    exact NativeRustcVm.wordAt_of_mapped (hm40.sub (by decide))
  have eRsi : (reg st1.data .rsi).toNat = (progOf m0 (reg m0 .rsi) (reg m0 .rdx)).len.toNat :=
    congrArg BitVec.toNat ((hm1.regs .rsi _ hrsi).trans (load_ofMachine (r := 1) (b := reg m0 .rsi) (n := 40) rfl hlen))
  have hN : readAnnouncedSizesStack ≤ 17568 := by decide
  have hRo := hC.rodataAt g hN
  have ht1 := g.keepT hts0 (fun p hh ↦ hm1.kept hwf0 p hh) hs1 (by decide) (by decide)
  have hpr : ReadAnnouncedSizesPre (progOf m0 (reg m0 .rsi) (reg m0 .rdx)).len.toNat a s st1.data := by
    unfold ReadAnnouncedSizesPre
    refine ⟨hC.stackOk g hN, hRo.rcAt, hRo, ?_, ?_, ?_, eRsi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eRdi]; exact ht1
    · rw [eRdi]; exact hC.tstateOk g hN
    · rw [eRdi]; exact g.rt
    · rw [eRdx]; exact hC.readable g (by decide) (by decide)
    · rw [eRdx]; exact hC.offStack g (by decide) (by decide) hN
    · rw [eRdx]; exact g.wRod (by decide) (by decide)
    · rw [eRdx]; exact g.wRc (by decide) (by decide)
    · rw [eRdx, eRdi]; exact g.apartWT (by decide) (by decide)
    · rw [eRdx]; exact g.apartWA (by decide) (by decide)
    · rw [eRdi, eRdx]
      apply hC.got g hN
      intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact covT
      · exact covA
      · exact g.covW (by decide) (by decide)
      · exact covRc
  refine call_then hpc1 (hras _ a s) hpr fun st2 hpc2 hrsp2 hpost ↦ ?_
  obtain ⟨hrax, hres, hch, hsv⟩ := hpost
  simp only [eRdi, eRdx] at hres hch
  have hR : ∀ q, (NativeRustcVm.InRange (off (reg m0 .r8) workLayoutOff) layoutBytes q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st1.data readAnnouncedSizesStack) readAnnouncedSizesStack q) →
      Chg m0 32 0 layoutBytes q := by
    rintro q (hq | hq | hq)
    · have hq' := g.inW (by decide) (by decide) hq
      rw [show workLayoutOff = 0 by decide, Nat.add_zero] at hq'
      exact Or.inl (Or.inr hq')
    · exact Or.inr (g.inT hq)
    · exact hC.chgS g hN hq 32 0 layoutBytes
  have h2 := hC.ret g hsv hrsp2 hch (by decide) (by decide) hR
  rw [NativeRustcVm.Top.verifyExecution_eq, run_bind_eq]
  generalize he : (readAnnouncedSizes (progOf m0 (reg m0 .rsi) (reg m0 .rdx)).len.toNat).run s = r at hrax hres ⊢
  obtain ⟨hwf2, hm2⟩ := h2.env g (ret := 0)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc, b0_next])) hm2 fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨h3, hd, hkeep⟩ := h2.block g hm3 ok_b1.1
  have hc : (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not.eval
      (frameEnv m0 st2.data 128 [] (fun _ ↦ 0) 0) = !r.isSome := by
    simp only [SBool.eval]
    rw [show (Sym.reg .rax).eval (frameEnv m0 st2.data 128 [] (fun _ ↦ 0) 0) = reg st2.data .rax from rfl, hrax]
    cases r.isSome <;> rfl
  simp only [PcOk, hc] at hpc3
  cases r with
  | none => exact fail hp g h3 (hpc3.trans (lbl_13 hp))
  | some p =>
    obtain ⟨⟨L, rate⟩, s'⟩ := p
    have hpc : st3.pc = Host.addrOf (k + b2Offset) := by
      simpa only [Option.isSome, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
        b1_next] using hpc3
    obtain ⟨hrate, hL, hts⟩ := hres _ _ _ rfl
    obtain ⟨-, hsl, hvc, hr⟩ := readAnnouncedSizes_some he
    rw [Option.bind_some]
    exact cont g h3 hpc (by rw [show reg st3.data .rdx = reg st2.data .rdx from hm3.regs .rdx _ ok_b1.2]; exact hrate)
      ((hkeep .r14 (by simp)).trans ((hsv.1 .r14 rfl).trans eR14))
      ((hkeep .rbp (by simp)).trans ((hsv.1 .rbp rfl).trans eRbp))
      (by rw [hd]; exact hts) (by rw [hr]; exact hroots) (by rw [hd]; exact hL) hsl hvc
      (NativeRustcVm.Top.readAnnouncedSizes_keccakHeight he) (wordsAt_pubE g.mP) (readAnnouncedSizes_lanes he)

end
end NativeRustcVmX64.Top.VerifyExecution
