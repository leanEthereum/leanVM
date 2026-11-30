module

public import X86.Pilot.LeafBalanceRed1140

/-!
# `prove_balance`: into the partials' reduce (1096 to 1108 or 1140)

`sh_of_q`: `Q1096`'s state shares `Sh` (with the partials' block, the folded rows by `PassVals`). `step1096`: the walk
`wA` zeroes the accumulator, then with tasks to the loop's head (`LB` at block 0), without to 1140 (`M1140`, the
messages all zero: no block).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

theorem zeroS_false [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = false) : x.eval E ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

theorem cmp0_false [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = false) :
    x.eval E ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_eq_false_iff_ne] at h
  exact h

theorem parW_zero (d : DataMem) (p : BitVec 64) (o : Nat) : parW d p 0 o = 0 := rfl

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 : MachineData}

/-- `Q1096`'s state shares `Sh`. -/
theorem sh_of_q (hv : PassVals C I k K D) (hpre : Pre C I K m) {st : MachineState}
    (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st) :
    Sh C I K m al be point ls lam j r L chi (parB L p) st := by
  obtain ⟨b1, b2, b3⟩ := hQ.blk
  refine ⟨hQ.rsp, hQ.rn, hQ.ws, hQ.tag, hQ.eq, hQ.sp, (hv m hpre al be point ls lam j r L chi p st0 d1 st hQ).2, ?_⟩
  rw [b1, b2, b3]
  exact hQ.own

/-- A frame range at `Q1096` as at the call. -/
theorem qAg (hpre : Pre C I K m) {st : MachineState} (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st)
    {o n : Nat} (ho : o + n ≤ 2400) : Ag st0.data.dmem st.data.dmem (fa m o) n :=
  fun q hq => hQ.fr q (x_fr hpre hQ.src ho hq)

theorem qWord (hpre : Pre C I K m) {st : MachineState}
    (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st) {o : Nat} (ho : o + 8 ≤ 2400) :
    word st.data.dmem (fa m o) = word st0.data.dmem (fa m o) := by
  have := (qAg hpre hQ ho).word (o := 0) (by decide); rwa [at_zero] at this

/-- The partials' pointer and the blocks' flag (frame 8 and 40) at `Q1096`. -/
theorem q40 (hpre : Pre C I K m) {st : MachineState}
    (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st) :
    word st.data.dmem (fa m 8) = p ∧
      word st.data.dmem (fa m 40) = BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L) := by
  have hw := hQ.src.ws
  refine ⟨(qWord hpre hQ (by decide)).trans (hw (8, p) ?_),
    (qWord hpre hQ (by decide)).trans (hw (40, BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L)) ?_)⟩
  · exact List.mem_append_left _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))))
  · exact List.mem_append_left _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

/-- **Into the reduce.** -/
theorem step1096 (hK : 64 ≤ K) (hv : PassVals C I k K D) (hp : Placed code k) (hpre : Pre C I K m)
    {st : MachineState} (hQ : Q1096 C I k K D m al be point ls lam j r L chi p st0 d1 st) :
    Eventually stepX (fun st' => M1140 C I k K m al be point ls lam j r L chi st' ∨
      LB k K m st p (nbOf L) 0 st') st := by
  have hsh := sh_of_q hv hpre hQ
  have hbd := hsh.rn.bd
  have hP := hQ.src
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  have hmx : mxN L < 2 ^ 53 := mx_lt fun t ht => spLen_lt95 hP ht
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 q = st0.data.regs.get64 q :=
    hQ.regs
  have r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (mxN L) := (hreg .r15 (by simp)).trans hP.r15
  obtain ⟨w8, w40⟩ := q40 hpre hQ
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1140)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hsh.rsp.trans (b0_add m).symm
  have hm : Match E LeafBalanceRedW.S0 st.data := by match_with using [LeafBalanceRedW.S0] [hrsp] [hal]
  have l40 : E.load 0 40 8 = p :=
    (load_eq (r := 0) rfl fM (by decide)).trans (by rw [b0_off m (by decide)]; exact w8)
  have l72 : E.load 0 72 8 = BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L) :=
    (load_eq (r := 0) rfl fM (by decide)).trans (by rw [b0_off m (by decide)]; exact w40)
  have hz : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → S.regions = [2400] →
      LeafBalanceRedW.zeros S = true → ∀ i < 24, word st1.data.dmem (fa m (160 + 8 * i)) = 0 :=
    fun {S st1} hm1 rg z i hi => by
      have e := hm1.word hwf (r := 0) (sz := 2400) (o := 192 + 8 * i) (by rw [rg]; rfl) rfl (by omega)
      rw [b0_off m (by omega), show 192 + 8 * i - 32 = 160 + 8 * i by omega] at e
      rw [e, beq_iff_eq.mp (List.all_eq_true.mp z i (List.mem_range.mpr hi))]
      rfl
  walk_open hp LeafBalanceRedW.wA hwf hQ.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  · -- no task: to 1140
    ok_split LeafBalanceRedW.wA_S0 with kp sp z ww rg
    have hm0 : mxN L = 0 := by
      have e : (Sym.reg .r15).eval E = 0 := zeroS_of hc1.2.1
      have e' : BitVec.ofNat 64 (mxN L) = 0 := r15.symm.trans e
      have := congrArg BitVec.toNat e'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hmx])] at this
      exact this
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 192, 384)]) := frR hm1 hwf ww (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have hXR : ∀ q, FW m [(0, 192, 384)] q → XR K m q := fun q ⟨w, hw, a1, a2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [] at a1 a2
      exact .inl (by rw [inF_iff hpre (by decide)]; omega_only [a1, a2, e0, eB])
    have hpb : parB L p = [] := by simp [parB, hm0]
    rw [hpb] at hsh
    have hsh1 := Sh.keep hpre hsh hXR hf1 hk1 hsp1 (reg_all hm1 kp (q := .rbp) (by simp [LeafBalanceRedW.allR]))
      hm1.df
    have hz1 := hz hm1 rg z
    refine .done _ (.inl ⟨hpc1, (reg_all hm1 kp (q := .r14) (by simp [LeafBalanceRedW.allR])).trans
      ((hreg .r14 (by simp)).trans hP.r14), hsh1, fun t ht c hc => ?_⟩)
    have e := (hv m hpre al be point ls lam j r L chi p st0 d1 st hQ).1 t ht c hc
    rw [show nbOf L = 0 by simp [nbOf, hm0], parW_zero, parW_zero] at e
    rw [← e]
    unfold eAt
    rw [fa_add, fa_add, show 160 + 64 * t + (16 * c + 8) = 160 + 8 * (8 * t + 2 * c + 1) by omega,
      show 160 + 64 * t + 16 * c = 160 + 8 * (8 * t + 2 * c) by omega, hz1 _ (by omega), hz1 _ (by omega)]
  · -- no task and a block count: impossible
    have hm0 : mxN L = 0 := by
      have e : (Sym.reg .r15).eval E = 0 := zeroS_of hc1.2.1
      have e' : BitVec.ofNat 64 (mxN L) = 0 := r15.symm.trans e
      have := congrArg BitVec.toNat e'
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hmx])] at this
      exact this
    have e : (Sym.load 0 72 8).eval E ≠ 0 := cmp0_false hc1.1
    exact absurd (by show E.load 0 72 8 = 0; rw [l72]; simp [hm0]) e
  · -- tasks: the loop's head
    ok_split LeafBalanceRedW.wA_S2 with kp bx r12 r15' sp z ww rg
    have hne : mxN L ≠ 0 := fun h0 => zeroS_false hc1.1 (by
      show st.data.regs.get64 .r15 = 0; rw [r15, h0]; rfl)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 192, 384)]) := frR hm1 hwf ww (r := 0) rfl rfl
    have hz1 := hz hm1 rg z
    have hnb : nbOf L = blkN L := by simp [nbOf, hne]
    refine .done _ (.inr ⟨hpc1, by rw [hnb]; unfold blkN; omega_only [hne], by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m), ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => by rw [hz1 i hi]; rfl, ?_, hk1, hm1.df⟩)
    · exact (reg_all hm1 kp (q := .r13) (by simp)).trans ((hreg .r13 (by simp)).trans hP.r13)
    · exact (reg_all hm1 kp (q := .r14) (by simp)).trans ((hreg .r14 (by simp)).trans hP.r14)
    · show st1.data.regs.get64 .r15 = _
      rw [reg_of hm1 r15']
      exact (hreg .r12 (by simp)).trans hP.r12
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 r12, Nat.mul_zero, BitVec.add_zero]
      exact l40
    · show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 bx, hnb]
      show E.load 0 40 8 + st.data.regs.get64 .rbx = _
      rw [l40, (hreg .rbx (by simp)).trans hP.rbx]
    · exact reg_all hm1 kp (q := .rbp) (by simp)
    · refine hf1.mono fun q ⟨w, hw, a1, a2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [] at a1 a2
      exact .inl (by rw [inF_iff hpre (by decide)]; omega_only [a1, a2, e0, eB])

end

end

end X86.Pilot.LeafBalanceRound
