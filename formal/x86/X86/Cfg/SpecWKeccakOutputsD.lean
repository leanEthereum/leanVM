module

public import X86.Cfg.SpecWKeccakOutputsC
public meta import X86.Code.F.New_call_9
public meta import X86.Sym
public meta import X86.Pilot.KeccakOutputs

/-!
# `keccak_outputs`' pool task, every step's writes confined: the contract

The pilot's `epilogue`, `spec_tail`, `spec` over `wstep (Wt m)`: the pushes (`saCov`), the frame and the states
(`fWin`).
-/

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_9
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

sym_walk pAL := run code jumps [10] 0 SP1
sym_walk pBL := run code jumps [30, 140] 10 SP2
theorem pAL_ok : (pAL.S0.reg .rsp == some alS && pAL.S0.reg .rbp == some (.ptr 0 40) &&
    pAL.S0.reg .rdi == some (.reg .rdi) && pAL.S0.reg .rsi == some (.reg .rsi) && pAL.S0.reg .rdx == some (.reg .rdx) &&
    loadSym pAL.S0.mem 0 0 8 == .reg .rbx && loadSym pAL.S0.mem 0 8 8 == .reg .r12 &&
    loadSym pAL.S0.mem 0 16 8 == .reg .r13 && loadSym pAL.S0.mem 0 24 8 == .reg .r14 &&
    loadSym pAL.S0.mem 0 32 8 == .reg .r15 && loadSym pAL.S0.mem 0 40 8 == .reg .rbp) = true := by decide +kernel
theorem pAL_ww : writesWithin pAL.S0 [(0, 0, 48)] = true := by decide +kernel
theorem pBL_ok : (pBL.S1.reg .rdi == some (.bin .sub .W64 (.load 1 16 8) wsS) && pBL.S1.reg .rsi == some (.reg .rsi) &&
    pBL.S1.reg .r8 == some (.load 1 8 8) && pBL.S1.reg .rsp == some (.ptr 0 1024) &&
    pBL.S1.reg .rbx == some (.ptr 0 1184) && pBL.S1.reg .r13 == some (.ptr 0 1160) &&
    pBL.S1.reg .rbp == some (.reg .rbp) && pBL.S0.reg .rbp == some (.reg .rbp) &&
    loadSym pBL.S1.mem 0 1024 8 == .bin .add .W64 (.bin .mul .W64 wsS (.lit 200))
      (.bin .add .W64 (.lit 200) (.load 1 0 8)) &&
    loadSym pBL.S1.mem 0 1048 8 == .bin .mul .W64 (.load 1 8 8) (.lit 200) &&
    loadSym pBL.S1.mem 0 1056 8 == .load 1 16 8 && loadSym pBL.S1.mem 0 1064 8 == .load 1 8 8 &&
    loadSym pBL.S1.mem 0 1072 8 == .load 1 0 8 && loadSym pBL.S1.mem 0 1080 8 == .reg .rdx) = true := by
  decide +kernel
theorem pBL_ww : (writesWithin pBL.S0 [(0, 1024, 2080)] && writesWithin pBL.S1 [(0, 1024, 2080)]) = true := by
  decide +kernel

section
variable [XHost]

/-- **The epilogue**: the saves restored, the machine returns, memory as it was. -/
theorem epilogueW {k : Nat} (hp : Placed code k) {m : MachineData} (st : MachineState)
    (hE : AtEnd k m st) :
    Eventually (wstep (Wt m)) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧
      st'.data.df = st.data.df) st := by
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hE.map, hE.nw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SP3 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hE.rbp.trans (by show _ = SA m + BitVec.ofInt 64 40; rfl), trivial⟩ trivial trivial trivial
  have hok := pC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp', hbp⟩, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → E.load 0 o 8 = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hE.map ho
  have hsv : ∀ p ∈ saves, ∀ v : Sym, v = .load 0 p.2 8 → v.eval E = m.regs.get64 p.1 := fun p hp v hv => by
    subst hv
    have h8 : p.2 + 8 ≤ 56 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hld p.2 h8).trans (hE.saves p hp)
  refine walk_thenW hp pC hwf (by walk_ret)
    (allWithin_cov pC pC_w nofun) hE.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_, ?_, hm'.df⟩, trivial⟩
  · simp only [Stop.Ok] at hpc'
    rw [hpc', show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl, hld 48 (by decide), hE.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp']
    show SA m + BitVec.ofInt 64 56 = rspOf m + 8#64
    apply BitVec.eq_of_toNat_eq
    simp only [SA, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  · exact Match.dmem_eq hm' hwf hmem
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ hbx).trans (hsv (.rbx, 0) (by simp [saves]) _ rfl)
    · exact (hm'.regs .rbp _ hbp).trans (hsv (.rbp, 40) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r12 _ h12).trans (hsv (.r12, 8) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r13 _ h13).trans (hsv (.r13, 16) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r14 _ h14).trans (hsv (.r14, 24) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r15 _ h15).trans (hsv (.r15, 32) (by simp [saves]) _ rfl)

/-- **The task after its prologue**: from the chunk loop's first head, the chunks, the epilogue, the contract's
postcondition. -/
theorem spec_tailW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    (hkf : SpecW (Labels.label kfL) Permute.Pre Permute.Wt Permute.Post) {m : MachineData} (hpre : Pre m)
    {st1 st2 : MachineState} (hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48))
    (hk1 : Kept m.dmem st1.data.dmem)
    (hsv1 : ∀ p ∈ saves, word st1.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (FOf m + BitVec.ofNat 64 1024) 1056))
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hbp2 : st2.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hlt : sOf m < eOf m)
    (hC : CHead k st2.data (FOf m) (baseOf m) (wOf m) (lenOf m) (eOf m) (sOf m) (sOf m) st2) :
    Eventually (wstep (Wt m))
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st2 := by
  obtain ⟨hT, hS, hTF, hFS, -, -, -⟩ := hpre.addr
  have hfr2 : SameOutside m.dmem st2.data.dmem fun p => InRange (baseOf m) (200 * lenOf m) p ∨ InRange (TOf m) 2160 p :=
    frame_tail hpre hf1 hf2 fun _ _ => rfl
  have hMC := memC_tail hpre hk1 hk2 hfr2
  refine Eventually.bindW (chunksW hp hms hpm hkf hpre.w0 (word m.dmem (clo m + BitVec.ofNat 64 8)).isLt hpre.lenLt
    (hpre.eLt hlt) (m.regs.get64 .rdx).isLt hMC st2 hC (fWin hpre)) fun st3 hE => ?_
  have hfx3 := hE.fix
  have hFnw : NoWrap (FOf m) 2080 := by have := hpre.tNw; unfold NoWrap at *; omega
  have hf13 : SameOutside st1.data.dmem st3.data.dmem (fun p => InRange (baseOf m) (200 * lenOf m) p ∨
      InRange (FOf m) 2080 p) := (hf2.trans hfx3.frame).mono fun q h => h.elim
    (fun h => .inr (h.widen (by omega) hFnw (by omega))) id
  have hE3 := atEnd_tail hpre hf1 hk1 hsv1 hf13 (hk2.trans hfx3.kept) hE.pc (hfx3.rbp.trans hbp2)
  refine Eventually.monoW (epilogueW hp st3 hE3)
    fun st4 ⟨hpc4, hsp4, hd4, hcs4, hdf4⟩ => ⟨hpc4, hsp4, fun t ht1 ht2 j hj => ?_,
      hd4 ▸ frame_tail hpre hf1 hf2 hfx3.frame, hcs4, hd4 ▸ (hk1.trans hk2).trans hfx3.kept,
      hdf4.trans (hfx3.df.trans hpre.df.symm)⟩
  rw [hd4, hE.cdone.done t ht1 ht2 j hj, lanes_tail hpre hf1 hf2 (by omega)]

/-- **The contract**: placed anywhere, with its callees' contracts, `keccak_outputs`'s pool task returns with every
state of its chunks Keccak-f[1600] of itself, as `formal/` defines it, every other byte as it was but the states
and its stack, the callee-saved registers kept. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    (hkf : SpecW (Labels.label kfL) Permute.Pre Permute.Wt Permute.Post) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  have hsp := hpre.sp
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have c0 := hpre.cNw
  have aST := hpre.sT
  have aCT := hpre.cT
  unfold NoWrap at t0 s0 c0
  unfold Apart at aST aCT
  have hT : (TOf m).toNat = (rspOf m).toNat - 2160 := by
    unfold TOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hS : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hal := and_m32 (SA m)
  have hF : (FOf m).toNat = 32 * ((SA m).toNat / 32) - 2080 := by
    unfold FOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal]; simp; omega), hal]
    simp
  have hSA : SA m = TOf m + BitVec.ofNat 64 2112 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hFT : FOf m = TOf m + BitVec.ofNat 64 ((FOf m).toNat - (TOf m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  -- The pushes and the alignment.
  have hSmap : Mapped m.dmem (SA m) 56 := hSA ▸ hpre.tMap.shift (by omega)
  have hSnw : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E1 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf1 : E1.WF := Env.wf_of ⟨⟨hSmap, hSnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm1 : Match E1 SP1 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by show rspOf m = SA m + BitVec.ofInt 64 48; unfold SA; rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl,
      BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial
  have hA := pAL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hA6⟩, hA7⟩, hA8⟩, hA9⟩, hA10⟩, hA11⟩ := hA
  refine walk_thenW hp pAL hwf1 (by walk_ret) (allWithin_box pAL pA_w (r := 0) (lo := 0) (hi := 48) rfl (by decide)
      (saCov hpre)) rfl hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1'.kept hwf1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) :=
    (hm1'.sameOutside_within hwf1 pAL_ww).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      simp only [E1, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
  have hrsp1 : rspOf st1.data = FOf m + BitVec.ofNat 64 1024 := by
    rw [show rspOf st1.data = _ from hm1'.regs .rsp _ hA1]
    simp only [alS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (E1.base 0 + BitVec.ofInt 64 0) = SA m by
      rw [Env.base_eq (b := SA m) (n := 56) rfl]; exact BitVec.add_zero _]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), hF, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal]; simp; omega), hal]
    simp
    omega
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 :=
    (hm1'.regs .rbp _ hA2).trans (by rw [show (Sym.ptr 0 40).eval E1 = E1.base 0 + BitVec.ofInt 64 40 from rfl,
      Env.base_eq (b := SA m) (n := 56) rfl]; rfl)
  have hsv1 : ∀ p ∈ saves, word st1.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
    intro p hp'
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA6]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA7]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA8]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA9]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA10]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA11]; rfl
  -- The slots, from the closure's data.
  have hFmap : Mapped st1.data.dmem (FOf m) 2080 := (hFT ▸ hpre.tMap.shift (by omega)).of_kept hk1
  have hFnw : NoWrap (FOf m) 2080 := by unfold NoWrap; omega
  have hCF : Apart (FOf m) 2080 (clo m) 24 := by unfold Apart; omega
  let E2 := Env.ofMachine st1.data [(FOf m, 2080), (clo m, 24)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hFmap, hFnw⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [E2, hCF])
  have hrdi1 : st1.data.regs.get64 .rdi = clo m := hm1'.regs .rdi _ hA3
  have hm2 : Match E2 SP2 st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hrsp1.trans (by rw [show (Sym.ptr 0 1024).eval E2 = E2.base 0 + BitVec.ofInt 64 1024 from rfl,
      Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl), hrdi1.trans (by
      rw [show (Sym.ptr 1 0).eval E2 = E2.base 1 + BitVec.ofInt 64 0 from rfl,
        Env.base_eq (b := clo m) (n := 24) rfl]; exact (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial
  have hww := pBL_ww
  simp only [Bool.and_eq_true] at hww
  have hframe2 : ∀ (S : SState) (d : MachineData), Match E2 S d → writesWithin S [(0, 1024, 2080)] = true →
      SameOutside st1.data.dmem d.dmem (InRange (FOf m + BitVec.ofNat 64 1024) 1056) := fun S d hm hw =>
    (hm.sameOutside_within hwf2 hw).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      simp only [E2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hB := pBL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩, hB7⟩, hBp0⟩, hS0⟩, hS24⟩, hS32⟩, hS40⟩, hS48⟩, hS56⟩ := hB
  -- At the exit: the saves and the return address where the pushes left them.
  have hend : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 140) →
      st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 →
      SameOutside st1.data.dmem st'.data.dmem (fun p => InRange (baseOf m) (200 * lenOf m) p ∨
        InRange (FOf m) 2080 p) → Kept st1.data.dmem st'.data.dmem →
      Eventually (wstep (Wt m)) (fun st'' => st''.pc = retOf m ∧ rspOf st''.data = rspOf m + 8#64 ∧
        st''.data.dmem = st'.data.dmem ∧ (∀ r, calleeSaved r = true → st''.data.regs.get64 r = m.regs.get64 r) ∧
        st''.data.df = st'.data.df) st' := by
    intro st' hpc' hbp' hfr' hk'
    refine epilogueW hp st' ⟨hpc', hbp', fun p hp' => ?_, ?_, (hSmap.of_kept hk1).of_kept hk', hSnw⟩
    · have h8 : p.2 + 8 ≤ 48 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hfr'.word fun t ht h => by rcases h with h | h <;> revert h <;> range_omega]
      exact hsv1 p hp'
    · rw [hfr'.word fun t ht h => by rcases h with h | h <;> revert h <;> range_omega,
        hf1.word fun t ht h => by revert h; range_omega]
      unfold SA
      rw [BitVec.sub_add_cancel]
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1'.regs .rsi _ hA4
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1'.regs .rdx _ hA5
  have hpost : ∀ st' : MachineState, SameOutside m.dmem st'.data.dmem
      (fun p => InRange (baseOf m) (200 * lenOf m) p ∨ InRange (TOf m) 2160 p) → Kept m.dmem st'.data.dmem →
      st'.data.df = m.df → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) →
      (∀ t, sOf m * wOf m ≤ t → t < min (eOf m * wOf m) (lenOf m) → ∀ j < 25,
        word st'.data.dmem (baseOf m + BitVec.ofNat 64 (200 * t + 8 * j)) =
          (lane (keccakF1600 (lanesAt m.dmem (baseOf m + BitVec.ofNat 64 (200 * t)))) j).toBitVec) →
      Post m st'.data := fun st' hfr hk hdf hcs hw => ⟨hw, hfr, hcs, hk, hdf⟩
  have hfr12 : ∀ d : MachineData, SameOutside st1.data.dmem d.dmem (InRange (FOf m + BitVec.ofNat 64 1024) 1056) →
      SameOutside m.dmem d.dmem (fun p => InRange (baseOf m) (200 * lenOf m) p ∨ InRange (TOf m) 2160 p) :=
    fun d hf q hq => (hf q fun h => hq (.inr (by revert h; range_omega))).trans
      (hf1 q fun h => hq (.inr (by revert h; range_omega)))
  refine walk_thenW hp pBL hwf2 (by walk_ret) (allWithin_box pBL pB_w (r := 0) (lo := 0) (hi := 2080) rfl (by decide)
      (covFr hFnw fun p h => fWin hpre p (.inr h))) hpc1 hm2
    ⟨fun st2 ⟨hm2', hc2, hpc2⟩ => ?_, fun st2 ⟨hm2', hc2, hpc2⟩ => ?_, trivial⟩
  · -- An empty range: straight to the exit.
    have hc : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E2 = true := hc2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not] at hc
    have hes : eOf m ≤ sOf m := by
      have : ¬(st1.data.regs.get64 .rsi).toNat < (st1.data.regs.get64 .rdx).toNat := hc
      rw [hrsi1, hrdx1] at this
      unfold sOf eOf
      omega
    have hf2 := hframe2 pBL.S0 st2.data hm2' hww.1
    have hk2 : Kept st1.data.dmem st2.data.dmem := hm2'.kept hwf2
    have hbp2 : st2.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm2'.regs .rbp _ hBp0).trans hrbp1
    refine Eventually.monoW (hend st2 hpc2 hbp2 (hf2.mono fun q h => .inr (h.widen (by omega) hFnw (by omega))) hk2)
      fun st3 ⟨hpc3, hsp3, hd3, hcs3, hdf3⟩ => ⟨hpc3, hsp3, hpost st3 (hd3 ▸ hfr12 st2.data hf2)
        (hd3 ▸ hk1.trans hk2) (hdf3.trans (hm2'.df.trans hm1'.df)) hcs3 fun t ht1 ht2 => ?_⟩
    have hle : eOf m * wOf m ≤ sOf m * wOf m := Nat.mul_le_mul_right _ hes
    omega
  · -- The chunk loop.
    have hc : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E2 = false := hc2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq] at hc
    have hlt : sOf m < eOf m := by
      have : (st1.data.regs.get64 .rsi).toNat < (st1.data.regs.get64 .rdx).toNat := hc
      rw [hrsi1, hrdx1] at this
      exact this
    have he := hpre.eLt hlt
    have hw := hpre.w0
    have hw64 : wOf m < 2 ^ 64 := (word m.dmem (clo m + BitVec.ofNat 64 8)).isLt
    have hs64 : sOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
    have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have hlen := hpre.lenLt
    have hsw : sOf m * wOf m < lenOf m := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) he
    have hf2 := hframe2 pBL.S1 st2.data hm2' hww.2
    have hk2 : Kept st1.data.dmem st2.data.dmem := hm2'.kept hwf2
    have hcl : ∀ o, o + 8 ≤ 24 → E2.load 1 o 8 = word m.dmem (clo m + BitVec.ofNat 64 o) := fun o ho =>
      (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hf1.word fun t ht h => by revert h; range_omega)
    have hbase : E2.load 1 0 8 = baseOf m := (hcl 0 (by decide)).trans (by unfold baseOf; rw [BitVec.add_zero])
    have hw8 : E2.load 1 8 8 = BitVec.ofNat 64 (wOf m) := (hcl 8 (by decide)).trans (ofNat_toNat64 _).symm
    have hl16 : E2.load 1 16 8 = BitVec.ofNat 64 (lenOf m) := (hcl 16 (by decide)).trans (ofNat_toNat64 _).symm
    have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := hrsi1.trans (ofNat_toNat64 _).symm
    have hws : wsS.eval E2 = BitVec.ofNat 64 (sOf m * wOf m) := by
      simp only [wsS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hw8, show E2.regs .rsi = _ from hrsi, ofNat_mul_ofNat hw64 hs64, Nat.mul_comm]
    have hwd2 : ∀ o, o + 8 ≤ 2080 → word st2.data.dmem (FOf m + BitVec.ofNat 64 o) =
        (loadSym pBL.S1.mem 0 o 8).eval E2 := fun o ho => hm2'.word hwf2 (r := 0) rfl rfl ho
    have hC : CHead k st2.data (FOf m) (baseOf m) (wOf m) (lenOf m) (eOf m) (sOf m) (sOf m) st2 := by
      refine ⟨hpc2, hlt, Nat.le_refl _, (hm2'.regs .rsi _ hB2).trans hrsi, (hm2'.regs .r8 _ hB3).trans hw8, ?_,
        ⟨(hm2'.regs .rsp _ hB4).trans ?_, (hm2'.regs .rbx _ hB5).trans ?_, (hm2'.regs .r13 _ hB6).trans ?_, rfl,
          hm2'.df.trans (hm1'.df.trans hpre.df), ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ h => h⟩,
        ⟨fun t h1 h2 => absurd h2 (by omega), fun _ _ _ _ _ => rfl⟩⟩
      · rw [hm2'.regs .rdi _ hB1]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hl16, hws, ofNat_sub_ofNat (by omega) (by omega)]
      · rw [show (Sym.ptr 0 1024).eval E2 = E2.base 0 + BitVec.ofInt 64 1024 from rfl,
          Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl
      · rw [show (Sym.ptr 0 1184).eval E2 = E2.base 0 + BitVec.ofInt 64 1184 from rfl,
          Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl
      · rw [show (Sym.ptr 0 1160).eval E2 = E2.base 0 + BitVec.ofInt 64 1160 from rfl,
          Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl
      · rw [hwd2 1024 (by decide), hS0]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hws, hbase, ofNat_mul_ofNat (by omega) (by decide),
          show BitVec.ofNat 64 (sOf m * wOf m * 200) + (BitVec.ofNat 64 200 + baseOf m) =
            baseOf m + BitVec.ofNat 64 200 + BitVec.ofNat 64 (sOf m * wOf m * 200) by ac_rfl, add_ofNat]
        congr 2
        omega
      · rw [hwd2 1048 (by decide), hS24]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hw8, ofNat_mul_ofNat hw64 (by decide), Nat.mul_comm]
      · rw [hwd2 1056 (by decide), hS32]; exact hl16
      · rw [hwd2 1064 (by decide), hS40]; exact hw8
      · rw [hwd2 1072 (by decide), hS48]; exact hbase
      · rw [hwd2 1080 (by decide), hS56]; exact hrdx1.trans (ofNat_toNat64 _).symm
    exact spec_tailW hp hms hpm hkf hpre hf1 hk1 hsv1 hf2 hk2 ((hm2'.regs .rbp _ hB7).trans hrbp1) hlt hC

end

end

end X86.Pilot.KeccakOutputs
