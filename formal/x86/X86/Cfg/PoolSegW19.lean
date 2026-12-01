module

public import X86.Cfg.PoolSegW17
public import X86.Cfg.PoolSegW18

/-!
# The workers' segments: the boot

`seg_wBoot`: `start`'s first step, then `start`'s push and call and `worker_main`'s prologue (seven pushes and the
`IN_TASK` store), to the first spin load. The two blocks are placed (`hps`, `hp`) and `IN_TASK` is in the worker's
bytes (`hIT`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem scode0 : X86.Code.F.Spawn_start_32824ac5.code.drop 0 =
    .label startL :: X86.Code.F.Spawn_start_32824ac5.code.drop 1 := by rfl

theorem scode1 : X86.Code.F.Spawn_start_32824ac5.code.drop 1 =
    (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64))))) : Directive) ::
      X86.Code.F.Spawn_start_32824ac5.code.drop 2 := by rfl

theorem scode2 : X86.Code.F.Spawn_start_32824ac5.code.drop 2 =
    (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label wmL) .after_current_instruction)))) : Directive) ::
      X86.Code.F.Spawn_start_32824ac5.code.drop 3 := by rfl

theorem wcode0 : code.drop 0 = .label wmL :: code.drop 1 := by rfl

theorem wcode1 : code.drop 1 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbp .W64))))) : Directive) ::
    code.drop 2 := by rfl

theorem wcode2 : code.drop 2 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r15 .W64))))) : Directive) ::
    code.drop 3 := by rfl

theorem wcode3 : code.drop 3 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r14 .W64))))) : Directive) ::
    code.drop 4 := by rfl

theorem wcode4 : code.drop 4 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r13 .W64))))) : Directive) ::
    code.drop 5 := by rfl

theorem wcode5 : code.drop 5 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .r12 .W64))))) : Directive) ::
    code.drop 6 := by rfl

theorem wcode6 : code.drop 6 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rbx .W64))))) : Directive) ::
    code.drop 7 := by rfl

theorem wcode7 : code.drop 7 = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64))))) : Directive) ::
    code.drop 8 := by rfl

theorem wcode8 : code.drop 8 = Sym.movbFsD inTaskLabel 1 :: code.drop 9 := by rfl

theorem wW9_ok : (keepsR wW9.S0 [.rsp] && wW9.S0.mem == [] && wW9.S0.reg .r15 == some (.lit 1) &&
    wW9.S0.reg .rbx == some (.lit 0) && wW9.S0.reg .rax == some (.lit 4096)) = true := by decide +kernel

variable [XHost]

/-- A label is the address of the next directive. -/
theorem lab_next {F : List Directive} {k j : Nat} {l : Label} (hp : Placed F k)
    (hd : F.drop j = .label l :: F.drop (j + 1)) (hj : F[j]? = some (.label l)) :
    Labels.label l = Host.addrOf (k + (j + 1)) := by
  have hdp := infix_at hp hd
  rw [hp.label hj, ← Nat.add_assoc, Host.addrOf_succ hdp.cons.1]
  show Host.addrOf (k + j) = Host.addrOf (k + j) + Int64.ofNat 0
  simp

/-- The machine after the `IN_TASK` store of `worker_main`'s prologue. -/
def storeIT (m : MachineData) : MachineData :=
  { m with dmem := Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 ((1 : Int64).toBitVec.truncate 8).toInt }

/-- **The boot's tail**: from `worker_main`'s directive 8 with seven words pushed, the `IN_TASK` store and the walk
to the first spin load. -/
theorem wBootTail {c : Ctx} (hs : 80 ≤ c.stk) (hp : Placed code c.kw) {d : WkD}
    (hIT : wW c.toEnv d (inTaskOf d.fs)) {m : MachineData} (hi : BootInv d 72 m) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) (wGoal c d 0 (.spin spinLimit) 16)
      ⟨m, Host.addrOf (c.kw + 8)⟩ := by
  have hdp := infix_at hp wcode8
  have hfa : Sym.fsAddr m inTaskLabel = inTaskOf d.fs := by
    unfold Sym.fsAddr inTaskOf
    rw [hi.fs]
  have hb : (m.dmem.get? (Sym.fsAddr m inTaskLabel)).isSome := by
    rw [hfa]
    exact hi.inTask
  have hso : SameOutside m.dmem
      (Mem.storeInt m.dmem (Sym.fsAddr m inTaskLabel) 1 ((1 : Int64).toBitVec.truncate 8).toInt)
      (wW c.toEnv d) := fun q hq ↦ by
    rw [Sym.get?_storeInt _ _ _ _ _ (by decide)]
    by_cases h : (q - Sym.fsAddr m inTaskLabel).toNat < 1
    · exfalso
      refine hq ?_
      have : q = inTaskOf d.fs := by rw [← hfa]; bv_omega
      rw [this]
      exact hIT
    · simp only [h, ↓reduceIte]
  have hfr : wFr c.toEnv d ⟨storeIT m, Host.addrOf (c.kw + 8 + 1)⟩ :=
    ⟨hi.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨9, by omega, rfl, rfl⟩)))), hi.rsp⟩
  refine .step _ (fun st ↦ st = ⟨storeIT m, Host.addrOf (c.kw + 8 + 1)⟩)
    (lstepP_step1 hdp (.inr (.inl ⟨8, by omega, rfl⟩)) (by decide) (step_movbFs hdp hb ⟨hso, hfr, rfl⟩)) ?_
  rintro _ rfl
  have hdm : (storeIT m).dmem.get? (inTaskOf d.fs) = some 1 := by
    show (Mem.storeInt _ _ _ _).get? _ = _
    rw [Sym.get?_storeInt _ _ _ _ _ (by decide), hfa]
    simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte]
    decide +kernel
  ok_split wW9_ok with hk hm0 hr15 hrbx hrax
  refine wsegP (reg := false) hs hp (s := ⟨storeIT m, Host.addrOf (c.kw + 8 + 1)⟩) (i := 9) rfl nofun nofun hi.rsp
    hi.fs (L := []) (by simp) 0 wW9 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, trivial⟩
  have hd : st'.data.dmem = (storeIT m).dmem :=
    Match.dmem_eq hm (wEnv_wf (reg := false) (s := ⟨storeIT m, Host.addrOf (c.kw + 8 + 1)⟩)
      (fun h ↦ nomatch h) (fun h ↦ nomatch h) 0) hm0
  refine ⟨hpc', ⟨(rqw_keep hm hk (by simp)).trans hi.rsp, by rw [hfs]; exact hi.fs, hm.df.trans hi.df, ?_,
    rqw_lit hm hr15, rqw_lit hm hrbx⟩, rqw_lit hm hrax, le_refl _⟩
  unfold inTaskIs
  rw [hd, hfs]
  show (storeIT m).dmem.get? (inTaskOf m.regs.fsBase.toBitVec) = _
  rw [hi.fs]
  exact hdm

theorem seg_wBoot {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw)
    (hps : Placed X86.Code.F.Spawn_start_32824ac5.code c.ks) (d : WkD) (q : Nat) (s : MachineState)
    (hg : wGoal c d 0 .boot q s) (hmap : Mapped s.data.dmem (d.sp - 72#64) 72) (_hnw : NoWrap (d.sp - 72#64) 72)
    (hit : (s.data.dmem.get? (inTaskOf d.fs)).isSome) (hIT : wW c.toEnv d (inTaskOf d.fs)) :
    lstep c.toEnv ⟨s, wGoal c d 0 (.spin spinLimit) 16, wW c.toEnv d, wFr c.toEnv d⟩
      (Eventually (lstep c.toEnv) Run.at) := by
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  obtain ⟨hpc, hrsp, hfs, hdf, -⟩ := hg
  obtain ⟨m, pc⟩ := s
  simp only at hpc hfs hdf hmap hit
  have hrsp' : rspOf m = d.sp := hrsp
  have hinv0 : BootInv d 0 m := ⟨by rw [hrsp']; simp, hfs, hdf, hmap, hit⟩
  change pc = Labels.label startL at hpc
  rw [lab_next hps scode0 rfl] at hpc
  subst hpc
  show lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d) ⟨m, Host.addrOf (c.ks + (0 + 1))⟩
    fun s' ↦ Eventually (lstep c.toEnv) Run.at ⟨s', wGoal c d 0 (.spin spinLimit) 16, wW c.toEnv d, wFr c.toEnv d⟩
  have hdp1 := infix_at hps scode1
  refine lstepP_mono (pushStep hs (o := 0) (by omega) hinv0 (.inr (.inr ⟨1, by omega, rfl⟩))
    (lockedAt_of hdp1 (by decide)) (step_pushR hdp1 (boot_map8 hinv0 (by omega)))
    (.inr (.inr (.inl ⟨rfl, rfl⟩)))) fun st ⟨hst, hi1⟩ ↦ ev_lstep ?_
  subst hst
  have hdp2 := infix_at hps scode2
  refine pushThen hs (o := 8) (by omega) hi1 (.inr (.inr ⟨2, by omega, rfl⟩)) (lockedAt_of hdp2 (by decide))
    (step_callRel hdp2 (boot_map8 hi1 (by omega))) (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))) fun hi2 ↦ ?_
  rw [lab_next hp wcode0 rfl]
  refine wPushAt hs hp (q := 1) ⟨by omega, by omega⟩ wcode1 hi2 fun hi3 ↦ ?_
  refine wPushAt hs hp (q := 2) ⟨by omega, by omega⟩ wcode2 hi3 fun hi4 ↦ ?_
  refine wPushAt hs hp (q := 3) ⟨by omega, by omega⟩ wcode3 hi4 fun hi5 ↦ ?_
  refine wPushAt hs hp (q := 4) ⟨by omega, by omega⟩ wcode4 hi5 fun hi6 ↦ ?_
  refine wPushAt hs hp (q := 5) ⟨by omega, by omega⟩ wcode5 hi6 fun hi7 ↦ ?_
  refine wPushAt hs hp (q := 6) ⟨by omega, by omega⟩ wcode6 hi7 fun hi8 ↦ ?_
  refine wPushAt hs hp (q := 7) ⟨by omega, by omega⟩ wcode7 hi8 fun hi9 ↦ ?_
  exact wBootTail hs hp hIT hi9

end

end X86.Conc.Rel
