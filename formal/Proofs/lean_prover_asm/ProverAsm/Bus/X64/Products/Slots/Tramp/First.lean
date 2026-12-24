module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Loop

/-!
# A slot trampoline after its first task

`FirstAt`: the claim's first task folded in (after `b5` or `b8`), RBP the next task. From there
`b9` enters the loop (`first_b9`), or, the claim's last task done, `b6` jumps to the epilogue
(`first_b6`, or `b8` straight to it, `FirstAt.epi`).

Also the shared facts of the blocks that run from `yS` (`withY_reg`, `withY_vreg`, `yAt_keep`) and
`Ctx.mid_slot`: a block of the head writing only the frame below the saved registers and the slot's
tag keeps `Mid`.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

@[expose] public section

/-- After the claim's first task, at `b6`, `b9` or the epilogue. -/
structure FirstAt [Kraken.Labels] (tc : TrampCode) (S : Nat) (y : SlotView) (val : Nat → List E)
    (out : Nat → DataMem → DataMem) (c : Claim) (m : MachineData) (dT : DataMem) (st : MachineState) :
    Prop where
  sp : rspOf st.data = fb (3 * tc.m3) m + 8#64
  bx : reg st.data .rbx = BitVec.ofNat 64 c.stop
  bp : reg st.data .rbp = BitVec.ofNat 64 (c.start + 1)
  r12 : reg st.data .r12 = y.slot c.worker
  r13 : reg st.data .r13 = 1#64
  r14 : reg st.data .r14 = y.env
  ym : YAt (3 * tc.m3) st.data (accW (acc y val c dT (c.start + 1)))
  mid : Mid S y c.worker m (eT out c dT (c.start + 1)) st.data.dmem
  df : st.data.df = false

end

public section

theorem ymm_inj : ∀ r < 9, ∀ r' < 9, ymm r = ymm r' → r = r' := by decide

theorem withY_reg (n : Nat) (S : SState) (r : Reg64) : (withY n S).reg r = S.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [withY_succ]; exact ih

theorem withY_mem (n : Nat) (S : SState) : (withY n S).mem = S.mem := by
  induction n with
  | zero => rfl
  | succ n ih => rw [withY_succ]; exact ih

theorem withY_vreg {n : Nat} (S : SState) (hn : n ≤ 9) {r : Nat} (hr : r < n) :
    (withY n S).vreg (ymm r) = some (mkLanes 4 (.vreg (ymm r))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [withY_succ, SState.vreg_setVReg]
    split
    · rename_i h
      rw [ymm_inj n (by omega) r (by omega) h]
    · rename_i h
      exact ih (by omega) (by
        rcases Nat.lt_or_ge r n with h' | h'
        · exact h'
        · exact absurd (by rw [show r = n by omega]) h)

theorem yS_rsp (n : Nat) : (yS n).reg .rsp = some (.ptr 0 8) := by rw [yS, withY_reg]; rfl

theorem yS_reg {r : Reg64} (n : Nat) (hr : r ≠ .rsp) : (yS n).reg r = some (.reg r) := by
  rw [yS, withY_reg]
  cases r <;> first | rfl | exact absurd rfl hr

theorem yS_mem (n : Nat) : (yS n).mem = [] := by rw [yS, withY_mem]; rfl

/-- The `ymm`s kept by a block that leaves them their atoms. -/
theorem yAt_keep [Kraken.Labels] {env : Env} {S' : SState} {st st' : MachineData} {n : Nat}
    {a : Nat → BitVec 64} (hz : ∀ r, env.zmms r = st.zmms.get512 r) (hm : Match env S' st')
    (hv : ∀ r < n, S'.vreg (ymm r) = some (mkLanes 4 (.vreg (ymm r)))) (hy : YAt n st a) :
    YAt n st' a := fun r hr j hj ↦ by
  rw [lane_of_match hm (hv r hr) hj]
  split
  · show lane64 (env.zmms (ymm r)) j = _
    rw [hz, hy r hr j hj, ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
  · rfl

section
variable [Kraken.Labels] {n S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}

/-- A block of the head that writes only the frame below the saved registers and the slot's tag
keeps the memory it starts from but there. -/
theorem Ctx.mid_slot (hx : Ctx n S S' y cell tasks P inputs W σ c m) {env : Env} {S0 : SState}
    {st : MachineData} (hm : Match env S0 st) (hwf : env.WFRo)
    (hb0 : env.regions[0]? = some (fb n m, fr n + 8))
    (hb4 : env.regions[4]? = some (y.slot c.worker, 8 + 32 * n))
    (hwr : ∀ w ∈ S0.mem, (w.r = 0 ∧ w.off + w.n ≤ fr n - 48) ∨ (w.r = 4 ∧ w.off + w.n ≤ 8)) :
    Mid S y c.worker m env.mem0 st.dmem := by
  have h1 := hx.rsp_ge
  have hfb := hx.fb_toNat
  have hfS := hx.fr_le
  have hsl := hx.slot_lt
  refine ⟨fun p hp ↦ ?_, hm.kept_ro hwf⟩
  have hnw : ¬ Written env S0 p := fun ⟨w, hw, b, sz, hbs, hb1, hb2⟩ ↦ by
    rcases hwr w hw with ⟨hr, hle⟩ | ⟨hr, hle⟩ <;> rw [hr] at hbs
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hbs
      obtain ⟨rfl, rfl⟩ := hbs
      exact hp (.inl (by rw [low_iff hx]; omega))
    · rw [hb4, Option.some.injEq, Prod.mk.injEq] at hbs
      obtain ⟨rfl, rfl⟩ := hbs
      refine hp (.inr ?_)
      unfold SlotView.SlotB
      rw [hx.slotB_len, Sym.inRange_iff hsl]
      omega
  exact hm.get?_mem0_ro hwf hnw

end

section
variable [Host] {tc : TrampCode} {k S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
  {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)}
  {Q : Nat → DataMem → Prop} {dT : DataMem}

/-- The frame's environment and `yS` at a state of `FirstAt`. -/
theorem FirstAt.match (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hok : OutsOk y tasks W val out outs Q) (hT : MemOk (3 * tc.m3) S σ m dT) {st : MachineState}
    (h : FirstAt tc S y val out c m dT st) :
    (Env.ofMachine st.data [(fb (3 * tc.m3) m, fr (3 * tc.m3) + 8)] (fun _ ↦ 0) 0).WF ∧
      Match (Env.ofMachine st.data [(fb (3 * tc.m3) m, fr (3 * tc.m3) + 8)] (fun _ ↦ 0) 0)
        (yS (3 * tc.m3)) st.data :=
  ⟨envF_wf (hx.frame_mid hok hT h.mid) hx.frame_noWrap 0,
    match_withY (match_ofMachine (m := st.data) (regions := [(fb (3 * tc.m3) m, fr (3 * tc.m3) + 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [fr (3 * tc.m3) + 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show rspOf st.data = _ + BitVec.ofInt 64 8; rw [h.sp]; rfl, trivial⟩ trivial trivial trivial)
      (fun _ ↦ rfl) h.ym⟩

/-- **Into the loop**: `b9` from `FirstAt`, another task left. -/
theorem first_b9 (hp : Placed tc.code k) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hok : OutsOk y tasks W val out outs Q) (hT : MemOk (3 * tc.m3) S σ m dT) {st : MachineState}
    (h : FirstAt tc S y val out c m dT st) (hpc : st.pc = Host.addrOf (k + tc.o 9))
    (hlt : c.start + 1 < c.stop) :
    Eventually (step1 Host.exe) (LoopAt tc k S y val out c m dT (c.start + 1)) st := by
  obtain ⟨hwf, hm⟩ := h.match hx hok hT
  refine exec_at (blk_at hp (i := 9) (by decide)) tc.r9 hwf (fun _ h ↦ by cases h) hpc hm
    fun st1 hm1 hpc1 ↦ .done _ ?_
  obtain ⟨hrdx, hrsp, hr15, hkeep, hmem, hv⟩ := tc.f9
  have hreg : ∀ r v, (tc.s 9).reg r = some v → reg st1.data r = v.eval _ := fun r v hv ↦ hm1.regs r v hv
  have kreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll hreg hkeep hr
  refine ⟨by rw [hpc1, Nat.add_assoc, tc.next 9 (by simp)], ?_, by rw [kreg .rbx (by simp), h.bx],
    by rw [hreg _ _ hrdx]; exact h.bp, by rw [kreg .r12 (by simp), h.r12], by rw [kreg .r13 (by simp), h.r13],
    by rw [kreg .r14 (by simp), h.r14], ?_, yAt_keep (fun _ ↦ rfl) hm1 hv h.ym,
    (hm1.dmem_eq hwf hmem) ▸ h.mid, hm1.df.trans h.df, by omega, hlt⟩
  · show reg st1.data .rsp = _; rw [hreg _ _ hrsp]; rfl
  · rw [hreg _ _ hr15]
    show fb (3 * tc.m3) m + BitVec.ofInt 64 ((bufA (3 * tc.m3) : Nat) : Int) = _
    rw [BitVec.ofInt_natCast]

/-- `FirstAt` at the epilogue, the claim's only task done. -/
theorem FirstAt.epi {st : MachineState} (h : FirstAt tc S y val out c m dT st)
    (hpc : st.pc = Host.addrOf (k + tc.o 12)) (heq : c.start + 1 = c.stop) :
    EpiAt tc k S y val out c m dT st := by
  have hym := h.ym
  have hmid := h.mid
  rw [heq] at hym hmid
  exact ⟨hpc, h.sp, h.r12, h.r13, hym, hmid, h.df⟩

/-- **To the epilogue**: `b6` from `FirstAt`, the claim's only task done. -/
theorem first_b6 (hp : Placed tc.code k) (hx : Ctx (3 * tc.m3) S S' y cell tasks P inputs W σ c m)
    (hok : OutsOk y tasks W val out outs Q) (hT : MemOk (3 * tc.m3) S σ m dT) {st : MachineState}
    (h : FirstAt tc S y val out c m dT st) (hpc : st.pc = Host.addrOf (k + tc.o 6))
    (heq : c.start + 1 = c.stop) :
    Eventually (step1 Host.exe) (EpiAt tc k S y val out c m dT) st := by
  obtain ⟨hwf, hm⟩ := h.match hx hok hT
  refine exec_at (blk_at hp (i := 6) (by decide)) tc.r6 hwf (fun _ h ↦ by cases h) hpc hm
    fun st1 hm1 hpc1 ↦ .done _ ?_
  have hreg : ∀ r, r ≠ .rsp → reg st1.data r = reg st.data r := fun r hr ↦ hm1.regs r _ (yS_reg _ hr)
  have hv : ∀ r < 3 * tc.m3, (yS (3 * tc.m3)).vreg (ymm r) = some (mkLanes 4 (.vreg (ymm r))) :=
    fun r hr ↦ withY_vreg _ (by have := tc.m3_le; omega) hr
  refine FirstAt.epi ⟨?_, by rw [hreg _ (by decide), h.bx], by rw [hreg _ (by decide), h.bp],
    by rw [hreg _ (by decide), h.r12], by rw [hreg _ (by decide), h.r13], by rw [hreg _ (by decide), h.r14],
    yAt_keep (fun _ ↦ rfl) hm1 hv h.ym, (hm1.dmem_eq hwf (yS_mem _)) ▸ h.mid, hm1.df.trans h.df⟩
    (by rw [hpc1, hp.label tc.l8_at]) heq
  exact hm1.regs _ _ (yS_rsp _)

end

end

end ProverAsm.Bus.X64.Products.Tramp
