module

public import X86.Pilot.FirstNonceSearch

/-!
# `first_nonce`'s contract

The prologue (`fA` to `fC`: the pushes, the frame's alignment, the splat zeroed by `memset` then written, lane `at`'s
address), then the search (`search`) or, for an empty range, the exit (`empty_ret`), then the epilogue (`finish`).
-/

namespace X86.Pilot.FirstNonce

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.KeccakOutputs (SP1 SP3 add_ofNat ofNat_toNat64 and_m32 permL SA saves)

@[expose] public section

/-- The arguments: the template, lane `at`, the range of nonces, the mask. -/
def tplOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def atOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def sOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat
def maskOf (m : MachineData) : BitVec 64 := m.regs.get64 .r8
/-- The template's state. -/
def tplState (m : MachineData) : KeccakState := lanesAt m.dmem (tplOf m)
/-- The frame: 2752 bytes below the saves' area aligned down to 32 bytes. -/
def FOf (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2752
/-- The stack the search may use: 2832 bytes below the return address, and it. -/
def TOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2832

section
variable [Host]

/-- The precondition: the template, the stack and the tables data memory, apart, none wrapping around; lane `at`
in the state; the direction flag clear. -/
structure Pre (m : MachineData) : Prop where
  tMap : Mapped m.dmem (tplOf m) 200
  tNw : NoWrap (tplOf m) 200
  at25 : atOf m < 25
  sp : 2832 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (TOf m) 2840
  kNw : NoWrap (TOf m) 2840
  df : m.df = false
  tK : Apart (tplOf m) 200 (TOf m) 2840
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  kRc : Apart (TOf m) 2840 (tbl rcL) 192
  kM0 : Apart (TOf m) 2840 (tbl m0L) 32
  kM1 : Apart (TOf m) 2840 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The postcondition: RAX 1 and RDX the first nonce of the range that passes, or RAX 0 and none passes; every other
byte as it was but the stack below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  ((m'.regs.get64 .rax = 1 ∧ ∃ g, m'.regs.get64 .rdx = BitVec.ofNat 64 g ∧ sOf m ≤ g ∧ g < eOf m ∧
      good (tplState m) (atOf m) (maskOf m) g ∧ ∀ g', sOf m ≤ g' → g' < g → ¬good (tplState m) (atOf m) (maskOf m) g') ∨
    (m'.regs.get64 .rax = 0 ∧ ∀ g, sOf m ≤ g → g < eOf m → ¬good (tplState m) (atOf m) (maskOf m) g)) ∧
    SameOutside m.dmem m'.dmem (InRange (TOf m) 2832) ∧ Saved m m'

/-- Where the saves' area, the frame and the stack lie. -/
theorem Pre.addr {m : MachineData} (hpre : Pre m) :
    (TOf m).toNat = (rspOf m).toNat - 2832 ∧ (SA m).toNat = (rspOf m).toNat - 48 ∧
      (TOf m).toNat < (FOf m).toNat ∧ (FOf m).toNat + 2752 ≤ (SA m).toNat ∧ (FOf m).toNat % 2 ^ 5 = 0 ∧
      (FOf m).toNat = 32 * ((SA m).toNat / 32) - 2752 ∧
      SA m = TOf m + BitVec.ofNat 64 2784 ∧ FOf m = TOf m + BitVec.ofNat 64 ((FOf m).toNat - (TOf m).toNat) := by
  have hsp := hpre.sp
  have t0 := hpre.kNw
  unfold NoWrap at t0
  have hT : (TOf m).toNat = (rspOf m).toNat - 2832 := by
    unfold TOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hS : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hal := and_m32 (SA m)
  have hF : (FOf m).toNat = 32 * ((SA m).toNat / 32) - 2752 := by
    unfold FOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal]; simp; omega), hal]
    simp
  refine ⟨hT, hS, by omega, by omega, by omega, hF, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The frame and the saves' area lie in the stack. -/
theorem stack_of {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    (h : InRange (FOf m) 2752 p ∨ InRange (SA m) 48 p) : InRange (TOf m) 2832 p := by
  obtain ⟨hT, hS, hTF, hFS, -, -, -, -⟩ := hpre.addr
  have t0 := hpre.kNw
  unfold NoWrap at t0
  rcases h with h | h <;> revert h <;> range_omega

/-- The search's memory, from the precondition. -/
theorem memF_of {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d)
    (hfr : SameOutside m.dmem d (InRange (TOf m) 2832)) : MemF (FOf m) (SA m) d := by
  obtain ⟨hT, hS, hTF, hFS, hFal, -, hSA, hFT⟩ := hpre.addr
  have t0 := hpre.kNw
  have r0 := hpre.rcNw
  have h0n := hpre.m0Nw
  have h1n := hpre.m1Nw
  have a4 := hpre.kRc
  have a5 := hpre.kM0
  have a6 := hpre.kM1
  unfold NoWrap at t0 r0 h0n h1n
  unfold Apart at a4 a5 a6
  refine ⟨(hFT ▸ hpre.kMap.shift (by omega)).of_kept hk, by unfold NoWrap; omega, hFal,
    (hSA ▸ hpre.kMap.shift (by omega)).of_kept hk, by unfold NoWrap; omega, by unfold Apart; omega,
    hpre.rcAt.of_sameOutside hfr fun i hi => ?_, hpre.rcNw, hpre.m0At.of_sameOutside hfr fun i hi => ?_, hpre.m0Nw,
    hpre.m0Al, hpre.m1At.of_sameOutside hfr fun i hi => ?_, hpre.m1Nw, hpre.m1Al, by unfold Apart; omega,
    by unfold Apart; omega, by unfold Apart; omega, hpre.rcM0, hpre.rcM1, hpre.m0M1⟩
  · rw [rcBytes_length] at hi; range_omega
  · rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  · rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega

/-- **The epilogue**: from the return's directive, the saves restored, the result in RAX and RDX, the contract's
postcondition. -/
theorem finish {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hR : Ret k m (FOf m) (tplState m) (atOf m) (maskOf m) (sOf m) (eOf m) st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hmap : Mapped st.data.dmem (SA m) 56 := hR.mem.sMap
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hR.mem.sNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SP3 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hR.rbp.trans (by show _ = SA m + BitVec.ofInt 64 40; rfl), trivial⟩ trivial trivial trivial
  have hok := fH_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp', hbp⟩, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hrax⟩, hrdx⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → E.load 0 o 8 = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmap ho
  have hsv : ∀ p ∈ saves, ∀ v : Sym, v = .load 0 p.2 8 → v.eval E = m.regs.get64 p.1 := fun p hp v hv => by
    subst hv
    have h8 : p.2 + 8 ≤ 56 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hld p.2 h8).trans (hR.saves p hp)
  refine walk_then hp fH hwf (by walk_ret) hR.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩
  · simp only [Stop.Ok] at hpc'
    rw [hpc', show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl, hld 48 (by decide), hR.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp']
    show SA m + BitVec.ofInt 64 56 = rspOf m + 8#64
    apply BitVec.eq_of_toNat_eq
    simp only [SA, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  · rw [show st'.data.regs.get64 .rax = st.data.regs.get64 .r12 from hm'.regs .rax _ hrax,
      show st'.data.regs.get64 .rdx = st.data.regs.get64 .rdx from hm'.regs .rdx _ hrdx]
    exact hR.res
  · rw [Match.dmem_eq hm' hwf hmem]
    exact hR.frame.mono fun q h => stack_of hpre h
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ hbx).trans (hsv (.rbx, 0) (by simp [saves]) _ rfl)
    · exact (hm'.regs .rbp _ hbp).trans (hsv (.rbp, 40) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r12 _ h12).trans (hsv (.r12, 8) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r13 _ h13).trans (hsv (.r13, 16) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r14 _ h14).trans (hsv (.r14, 24) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r15 _ h15).trans (hsv (.r15, 32) (by simp [saves]) _ rfl)
  · rw [Match.dmem_eq hm' hwf hmem]
    exact hR.kept
  · exact hm'.df.trans (hR.df.trans hpre.df.symm)

/-- **An empty range**: from its directive, to the return's with RAX's source zero. -/
theorem empty_ret {k : Nat} (hp : Placed code k) {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat}
    {mask : BitVec 64} {s e : Nat} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 89))
    (hsp : rspOf st.data = F + BitVec.ofNat 64 1024) (hbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hsv : ∀ p ∈ saves, word st.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1)
    (hret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)) (hM : MemF F (SA m) st.data.dmem)
    (hdf : st.data.df = false) (hfr : SameOutside m.dmem st.data.dmem fun p => InRange F 2752 p ∨ InRange (SA m) 48 p)
    (hk : Kept m.dmem st.data.dmem) (hes : e ≤ s) : Eventually (step1 Host.exe) (Ret k m F T a mask s e) st := by
  have hwf := wf_EF hM 0
  have hm : Match (EF F st.data 0) S89 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hok := fJ_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨h12, hmem⟩ := hok
  refine walk_then hp fJ hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  exact ⟨hpc', (hm'.regs .rbp _ fJ_bp).trans hbp, hd ▸ hsv, hd ▸ hret, hd ▸ hM, hd ▸ hfr, hd ▸ hk,
    hm'.df.trans hdf, .inr ⟨(hm'.regs .r12 _ h12).trans rfl, fun g h1 h2 => absurd h2 (by omega)⟩⟩

/-- A walk whose writes `writesWithin` places in the frame changes only that. -/
theorem frame_F {F P : BitVec 64} {d d' : MachineData} {S : SState} {ret : BitVec 64} (hF : NoWrap F 2752)
    (hm : Match (Env.ofMachine d [(F, 2752), (P, 200)] (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d [(F, 2752), (P, 200)] (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 2752)) = true) :
    SameOutside d.dmem d'.dmem (InRange F 2752) := by
  have hF' := hF
  unfold NoWrap at hF'
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ?_
  have h := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hr, hle⟩ := h
  rw [hr] at hbq
  simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩

/-- Back from `memset`, before the splat. -/
structure AtSplat (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  rsp : rspOf st.data = FOf m + BitVec.ofNat 64 1024
  r13 : st.data.regs.get64 .r13 = tplOf m
  r15 : st.data.regs.get64 .r15 = 0
  rbx : st.data.regs.get64 .rbx = m.regs.get64 .rdx
  r12 : st.data.regs.get64 .r12 = m.regs.get64 .rsi
  r14 : st.data.regs.get64 .r14 = m.regs.get64 .r8
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  df : st.data.df = false
  s1048 : word st.data.dmem (FOf m + BitVec.ofNat 64 1048) = m.regs.get64 .rcx
  frame : SameOutside m.dmem st.data.dmem fun p => InRange (FOf m) 2752 p ∨ InRange (SA m) 48 p
  kept : Kept m.dmem st.data.dmem
  saves : ∀ p ∈ saves, word st.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1

/-- Lane `at`'s address. -/
theorem atS_eval {F : BitVec 64} {E : Env} (hb : E.regions[0]? = some (F, 2752)) {a : Nat}
    (h12 : E.regs .r12 = BitVec.ofNat 64 a) : atS.eval E = F + BitVec.ofNat 64 (1920 + 32 * a) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 896) (BinOp.apply .add .W64 ((Sym.ptr 0 1024).eval E)
    (BinOp.apply .shl .W64 (E.regs .r12) (BitVec.ofNat 64 5))) = _
  rw [show (Sym.ptr 0 1024).eval E = F + BitVec.ofNat 64 1024 from eval_ptr hb 1024, h12]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Width.bits]
  omega

/-- **The splat and the search**: from `memset`'s return, the splat, lane `at`'s address, the search or an empty
range, the epilogue. -/
theorem splat_step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hA : AtSplat k m st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data)
      st := by
  obtain ⟨hT, hS, hTF, hFS, hFal, -, -, hFT⟩ := hpre.addr
  have t0 := hpre.kNw
  have p0 := hpre.tNw
  have aTK := hpre.tK
  have ha := hpre.at25
  unfold NoWrap at t0 p0
  unfold Apart at aTK
  have hFmap : Mapped st.data.dmem (FOf m) 2752 := (hFT ▸ hpre.kMap.shift (by omega)).of_kept hA.kept
  have hFnw : NoWrap (FOf m) 2752 := by unfold NoWrap; omega
  have hTF' : Apart (FOf m) 2752 (tplOf m) 200 := by unfold Apart; omega
  let E3 := Env.ofMachine st.data [(FOf m, 2752), (tplOf m, 200)] (fun _ => 0) 0
  have hwf3 : E3.WF := Env.wf_of ⟨⟨hFmap, hFnw⟩, ⟨hpre.tMap.of_kept hA.kept, hpre.tNw⟩, trivial⟩ (by simp [E3, hTF'])
  have hm3 : Match E3 S20 st.data := by
    have h0 : Match E3 (init [2752, 200] [(.rsp, .ptr 0 1024), (.r13, .ptr 1 0), (.r15, .lit 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 1024).symm,
        hA.r13.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hA.r15, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) hFal
  have hld : E3.load 0 1048 8 = BitVec.ofNat 64 (eOf m) :=
    (load_eq (r := 0) rfl hFmap (by decide)).trans (hA.s1048.trans (ofNat_toNat64 _).symm)
  have h12 : E3.regs .r12 = BitVec.ofNat 64 (atOf m) := hA.r12.trans (ofNat_toNat64 _).symm
  have hbx : E3.regs .rbx = BitVec.ofNat 64 (sOf m) := hA.rbx.trans (ofNat_toNat64 _).symm
  have hok := fC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC1, hC2⟩, hC3⟩, hC15⟩, hCbx⟩, hC14⟩, hCsp⟩, hCbp⟩, hCsl⟩, hC0sp⟩, hC0bp⟩ := hok
  have hww := fC_ww
  simp only [Bool.and_eq_true] at hww
  -- What every leaf keeps.
  have tail : ∀ (S : SState) (st4 : MachineState), Match E3 S st4.data →
      writesWithin S [(0, 1040, 1048), (0, 1120, 1920)] = true →
      (SameOutside m.dmem st4.data.dmem fun p => InRange (FOf m) 2752 p ∨ InRange (SA m) 48 p) ∧
      Kept m.dmem st4.data.dmem ∧
      (∀ p ∈ saves, word st4.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1) ∧
      word st4.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) ∧ MemF (FOf m) (SA m) st4.data.dmem := by
    intro S st4 hm4 hw4
    have hF4 := frame_F hFnw hm4 hwf3 hw4 (by decide)
    have hk4 : Kept m.dmem st4.data.dmem := hA.kept.trans (hm4.kept hwf3)
    have hfr4 : SameOutside m.dmem st4.data.dmem fun p => InRange (FOf m) 2752 p ∨ InRange (SA m) 48 p :=
      (hA.frame.trans hF4).mono fun q h => h.elim id .inl
    refine ⟨hfr4, hk4, fun p hp' => ?_, ?_, memF_of hpre hk4 (hfr4.mono fun q h => stack_of hpre h)⟩
    · have h8 : p.2 + 8 ≤ 48 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hF4.word fun t ht h => by revert h; range_omega]
      exact hA.saves p hp'
    · rw [hfr4.word fun t ht h => by rcases h with h | h <;> revert h <;> range_omega]
      unfold SA
      rw [BitVec.sub_add_cancel]
  refine walk_then hp fC hwf3 (by walk_ret) hA.pc hm3 ⟨fun st4 ⟨hm4, hc4, hpc4⟩ => ?_,
    fun st4 ⟨hm4, hc4, hpc4⟩ => ?_, fun st4 ⟨hm4, hc4, hpc4⟩ => ?_, trivial⟩
  · -- An empty range.
    obtain ⟨hfr4, hk4, hsv4, hret4, hM4⟩ := tail _ st4 hm4 hww.1.1
    have hc : (SBool.not (SBool.cmp .ult .W64 (.reg .rbx) (.load 0 1048 8))).eval E3 = true := hc4.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not] at hc
    rw [show (Sym.reg .rbx).eval E3 = _ from hbx, show (Sym.load 0 1048 8).eval E3 = _ from hld] at hc
    simp only [BitVec.toNat_ofNat, Width.bits] at hc
    have hes : eOf m ≤ sOf m := by
      have h1 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
      have h2 : (m.regs.get64 .rcx).toNat < 2 ^ 64 := (m.regs.get64 .rcx).isLt
      unfold sOf eOf at *
      omega
    exact Eventually.bind (empty_ret hp (T := tplState m) (a := atOf m) (mask := maskOf m) st4 hpc4
      ((hm4.regs .rsp _ hC0sp).trans (eval_ptr rfl 1024)) ((hm4.regs .rbp _ hC0bp).trans hA.rbp) hsv4 hret4 hM4
      (hm4.df.trans hA.df) hfr4 hk4 hes) fun st5 hR => finish hp hpre st5 hR
  · -- Lane `at` out of the state: the bound check's trap, which the precondition excludes.
    have hc : (SBool.and (.not (.cmp .ult .W64 (.reg .r12) (.lit 24))) (.not (.cmp .eq .W64 (.reg .r12) (.lit 24)))).eval
        E3 = true := hc4.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at hc
    rw [show (Sym.reg .r12).eval E3 = _ from h12] at hc
    obtain ⟨h1, h2⟩ := hc
    exact absurd (show BitVec.ofNat 64 (atOf m) = (Sym.lit 24).eval E3 by
      simp only [Sym.eval, BitVec.toNat_ofNat, Width.bits] at h1 ⊢
      congr 1
      omega) h2
  · -- The search.
    obtain ⟨hfr4, hk4, hsv4, hret4, hM4⟩ := tail _ st4 hm4 hww.2
    have hc : (SBool.not (SBool.cmp .ult .W64 (.reg .rbx) (.load 0 1048 8))).eval E3 = false := hc4.2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq] at hc
    rw [show (Sym.reg .rbx).eval E3 = _ from hbx, show (Sym.load 0 1048 8).eval E3 = _ from hld] at hc
    simp only [BitVec.toNat_ofNat, Width.bits] at hc
    have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
    have hse : sOf m < eOf m := by
      have h1 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
      unfold sOf eOf at *
      omega
    have hwd : ∀ o, o + 8 ≤ 2752 → word st4.data.dmem (FOf m + BitVec.ofNat 64 o) = (loadSym fC.S2.mem 0 o 8).eval E3 :=
      fun o ho => hm4.word hwf3 (r := 0) (sz := 2752) fC_reg rfl ho
    have hspl := fC_splat
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hspl
    have hH : LHead k m (FOf m) (tplState m) (atOf m) (maskOf m) (sOf m) (eOf m) (sOf m) st4 := by
      refine ⟨hpc4, Nat.le_refl _, hse, he64, ha, (hm4.regs .rbx _ hCbx).trans hbx, (hm4.regs .r12 _ hC3).trans rfl,
        (hm4.regs .rdi _ hC1).trans (eval_ptr rfl 1920), (hm4.regs .rsi _ hC2).trans (eval_ptr rfl 1120),
        ⟨(hm4.regs .r15 _ hC15).trans hld, (hm4.regs .r14 _ hC14).trans hA.r14,
          (hm4.regs .rsp _ hCsp).trans (eval_ptr rfl 1024), (hm4.regs .rbp _ hCbp).trans hA.rbp,
          hm4.df.trans hA.df, fun j hj s hs => ?_, ?_, hsv4, hret4, hM4, hfr4, hk4⟩,
        fun g h1 h2 => absurd h2 (by omega)⟩
      · rw [hwd _ (by omega), hspl j hj s hs]
        show E3.load 1 (8 * j) 8 = _
        rw [load_eq (r := 1) rfl (hpre.tMap.of_kept hA.kept) (by omega),
          hA.frame.word fun t ht h => by rcases h with h | h <;> revert h <;> range_omega]
        unfold tplState lanesAt
        rw [lane_ofFn hj, UInt64.toBitVec_ofBitVec]
      · rw [hwd 1040 (by decide), hCsl]
        exact atS_eval rfl h12
    exact Eventually.bind (search hp hmc hpm st4 hH) fun st5 hR => finish hp hpre st5 hR

/-- **The contract**: placed anywhere, with its callees' contracts, `first_nonce` returns the first nonce of its
range that, written into lane `at` of the template, leaves lane 2 of the permuted state zero under the mask, or none;
every other byte as it was but its stack, the callee-saved registers kept. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hT, hS, hTF, hFS, hFal, hF, hSA, hFT⟩ := hpre.addr
  have hsp := hpre.sp
  have t0 := hpre.kNw
  have p0 := hpre.tNw
  have aTK := hpre.tK
  unfold NoWrap at t0 p0
  unfold Apart at aTK
  have hal := and_m32 (SA m)
  -- The pushes and the alignment.
  have hSmap : Mapped m.dmem (SA m) 56 := hSA ▸ hpre.kMap.shift (by omega)
  have hSnw : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E1 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf1 : E1.WF := Env.wf_of ⟨⟨hSmap, hSnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm1 : Match E1 SP1 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by show rspOf m = SA m + BitVec.ofInt 64 48; unfold SA; rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl,
      BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial
  have hA := fA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hAdi⟩, hAsi⟩, hAdx⟩, hAcx⟩, hAr8⟩, hL0⟩, hL8⟩, hL16⟩, hL24⟩, hL32⟩, hL40⟩ := hA
  refine walk_then hp fA hwf1 (by walk_ret) rfl hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1'.kept hwf1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) :=
    (hm1'.sameOutside_within hwf1 fA_ww).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      simp only [E1, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
  have hrsp1 : rspOf st1.data = FOf m + BitVec.ofNat 64 1024 := by
    rw [show rspOf st1.data = _ from hm1'.regs .rsp _ hA1]
    simp only [alS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (E1.base 0 + BitVec.ofInt 64 0) = SA m by rw [Env.base_eq (b := SA m) (n := 56) rfl]; exact BitVec.add_zero _]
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
    · rw [hm1'.word hwf1 (r := 0) fA_reg rfl (by decide), hL0]; rfl
    · rw [hm1'.word hwf1 (r := 0) fA_reg rfl (by decide), hL8]; rfl
    · rw [hm1'.word hwf1 (r := 0) fA_reg rfl (by decide), hL16]; rfl
    · rw [hm1'.word hwf1 (r := 0) fA_reg rfl (by decide), hL24]; rfl
    · rw [hm1'.word hwf1 (r := 0) fA_reg rfl (by decide), hL32]; rfl
    · rw [hm1'.word hwf1 (r := 0) fA_reg rfl (by decide), hL40]; rfl
  -- To `memset`'s call.
  have hFmap : Mapped st1.data.dmem (FOf m) 2752 := (hFT ▸ hpre.kMap.shift (by omega)).of_kept hk1
  have hFnw : NoWrap (FOf m) 2752 := by unfold NoWrap; omega
  have hTF' : Apart (FOf m) 2752 (tplOf m) 200 := by unfold Apart; omega
  let E2 := Env.ofMachine st1.data [(FOf m, 2752), (tplOf m, 200)] (fun _ => 0) (Host.addrOf (k + 20)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hFmap, hFnw⟩, ⟨hpre.tMap.of_kept hk1, hpre.tNw⟩, trivial⟩ (by simp [E2, hTF'])
  have hm2 : Match E2 S10 st1.data := by
    have h0 : Match E2 (init [2752, 200] [(.rsp, .ptr 0 1024), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 1024).symm,
        (hm1'.regs .rdi _ hAdi).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) hFal
  have hB := fB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB13⟩, hBbx⟩, hB12⟩, hB14⟩, hB15⟩, hBbp⟩, hBs⟩ := hB
  refine walk_then hp fB hwf2 (by walk_ret) hpc1 hm2 ⟨fun st2 ⟨hm2', _, hpc2⟩ => ?_, trivial⟩
  have hk2 : Kept st1.data.dmem st2.data.dmem := hm2'.kept hwf2
  have hf2 := frame_F hFnw hm2' hwf2 fB_ww (by decide)
  have hsp2 : rspOf st2.data = FOf m + BitVec.ofNat 64 1016 := (hm2'.regs .rsp _ hB4).trans (eval_ptr rfl 1016)
  have hd2 : Memset.dst st2.data = FOf m + BitVec.ofNat 64 1120 := (hm2'.regs .rdi _ hB1).trans (eval_ptr rfl 1120)
  have hn2 : Memset.len st2.data = 800 := by
    unfold Memset.len
    rw [show reg st2.data .rdx = _ from hm2'.regs .rdx _ hB3]
    rfl
  have hz2 : Memset.zone st2.data = FOf m + BitVec.ofNat 64 976 := by
    unfold Memset.zone
    rw [hsp2, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreS : Memset.Pre st2.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm2'.df.trans (hm1'.df.trans hpre.df)⟩ <;> try simp only [hd2, hn2, hz2]
    · exact (hFmap.shift (by omega)).of_kept hk2
    · exact hFnw.shift (by omega) (by omega)
    · exact (hFmap.shift (by omega)).of_kept hk2
    · exact hFnw.shift (by omega) (by omega)
    · range_omega
    · rw [hsp2, toNat_add_ofNat _ _ (by omega)]
      omega
  refine call_leaf hpc2 hms hpreS fun st3 hpc3 hsp3 hQ => ?_
  obtain ⟨-, -, hf3, hsv3⟩ := hQ
  rw [hd2, hn2, hz2] at hf3
  have hF3 : SameOutside st1.data.dmem st3.data.dmem (InRange (FOf m) 2752) :=
    (hf2.trans hf3).mono fun q h => h.elim id fun h => h.elim (fun h => h.widen (by omega) hFnw (by omega))
      fun h => h.widen (by omega) hFnw (by omega)
  refine splat_step hp hmc hpm hpre st3 ⟨hpc3, hsp3.trans (by rw [hsp2, add_ofNat]),
    (hsv3.1 .r13 rfl).trans ((hm2'.regs .r13 _ hB13).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))),
    (hsv3.1 .r15 rfl).trans ((hm2'.regs .r15 _ hB15).trans rfl),
    (hsv3.1 .rbx rfl).trans ((hm2'.regs .rbx _ hBbx).trans (hm1'.regs .rdx _ hAdx)),
    (hsv3.1 .r12 rfl).trans ((hm2'.regs .r12 _ hB12).trans (hm1'.regs .rsi _ hAsi)),
    (hsv3.1 .r14 rfl).trans ((hm2'.regs .r14 _ hB14).trans (hm1'.regs .r8 _ hAr8)),
    (hsv3.1 .rbp rfl).trans ((hm2'.regs .rbp _ hBbp).trans hrbp1),
    hsv3.2.2.trans (hm2'.df.trans (hm1'.df.trans hpre.df)), ?_,
    (hf1.trans hF3).mono fun q h => h.elim .inr .inl, hk1.trans (hk2.trans hsv3.2.1), fun p hp' => ?_⟩
  · rw [hf3.word fun t ht h => by rcases h with h | h <;> revert h <;> range_omega,
      hm2'.word hwf2 (r := 0) (o := 1048) (sz := 2752) fB_reg rfl (by decide), hBs]
    exact hm1'.regs .rcx _ hAcx
  · have h8 : p.2 + 8 ≤ 48 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hF3.word fun t ht h => by revert h; range_omega]
    exact hsv1 p hp'

end

end

end X86.Pilot.FirstNonce
