module

public import ProverX64V3Clmul.Pool.Leaves.ToHead
public import ProverX64V3Clmul.Pool.Leaves.Stages

/-!
# `build_leaves`' trampoline: the task loop

- `head_step`: from the task loop's head at task `t`, its range empty: the task's end, the output
  as after `t` (an empty task writes nothing, `leavesTask_empty`); else the task's first chunk
  (`Pc`), fresh stages; or a panic;
- `tend_step`: from a task's end, the next task's head, or the claim's `ret` (`ClaimEnd`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages chunk)

public section

theorem task_eq {y : LeavesJob} {t : Nat} (ht : t < y.tasks.length) : task y t = y.tasks[t] := by
  simp [task, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

/-- **An empty task writes nothing.** -/
theorem leavesTask_empty {y : LeavesJob} (hf : ∀ l < 3, ∀ s < 3, NoWrap (y.bases l s) (24 * y.levelLen l s))
    {t : Nat} (h : (task y t).2.2 ≤ (task y t).2.1) (d : DataMem) (p : BitVec 64) :
    (leavesTask y t d).get? p = d.get? p := by
  have hn : nchOf y t = 0 := by
    show ((task y t).2.2 - (task y t).2.1 + 2048 - 1) / 2048 = 0
    omega
  rw [leavesTask_eq, taskLv_eq, hn, stC_zero, lvWrite_get? hf (fun l hl s _ ↦ size_noLevels _ hl s)]
  exact foldr_or_none fun a ha ↦ by
    rw [lvSlots_eq] at ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    exact slotByte_noLevels _ (mem_pairs9 hq).1 _ _ _

section
variable [Host] {k : Nat} {x : Ctx}

theorem Ok.fit (hx : Ok x) : ∀ l < 3, ∀ s < 3, NoWrap (x.y.bases l s) (24 * x.y.levelLen l s) :=
  fun l hl s hs ↦ (hx.inv.2.2.2.2.2.2.2.2.2 l hl s hs).2.1

omit [Host] in
theorem bef_succ {t : Nat} (h : x.start ≤ t) : bef x (t + 1) = leavesTask x.y t (bef x t) :=
  before_succ h _

omit [Host] in
theorem ro_tend : ∀ r < tend.rs.length, r ∉ tend.ro → r = 0 := by decide
omit [Host] in
theorem ro_chunk : ∀ r < chunk.rs.length, r ∉ chunk.ro → r = 0 := by decide

theorem g17_of {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out H c P g st (rtRel x.σ0.own)) : g 17 = x.fb := by
  have := hA.fixed.base
  simp only [Ctx.fb, Ctx.rsp0]
  rw [← this, BitVec.add_sub_cancel]

/-- What a task's head reaches: the task's end, its first chunk, or a stop entry. -/
@[expose] def HeadEnd (x : Ctx) (t : Nat) (st : MachineState) : Prop :=
  (∃ g', At2 k x.m0 fsz x.Out NoH tend (Pt x) g' st (rtRel x.σ0.own) ∧ (g' 22).toNat = t) ∨
    (∃ g', At2 k x.m0 fsz x.Out NoH chunk (Pc x) g' st (rtRel x.σ0.own) ∧ (g' 22).toNat = t) ∨ AtStop st

/-- **The task loop's head.** -/
theorem head_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH head (Ph x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (HeadEnd (k := k) x (g 22).toNat) st := by
  obtain ⟨⟨f20, f21, f81⟩, ⟨ht1, ht2, f22, f23⟩, hrt, hmem, hdf⟩ := hA.p
  set t := (g 22).toNat with ht
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have htl : t < x.y.tasks.length := by have := hx.stopLe; omega
  have hlen := hx.len_lt
  have hT := R.task hr htl
  rw [← task_eq htl] at hT
  have nwTp := R.nwTp hr
  unfold NoWrap at nwTp
  let env := head.envAt k g st.data
  have b6 : env.base 6 = off x.y.tp (24 * t) := (base_of rfl).trans f23
  have hlo : (Sym.load 6 8 8).eval env = BitVec.ofNat 64 (task x.y t).2.1 :=
    load_usize (by rw [b6]; show UsizeAt _ (off (off _ _) 8) _; rw [off_off]; exact hT.2.1)
  have hhi : (Sym.load 6 16 8).eval env = BitVec.ofNat 64 (task x.y t).2.2 :=
    load_usize (by rw [b6]; show UsizeAt _ (off (off _ _) 16) _; rw [off_off]; exact hT.2.2)
  have hg : (Sym.load 6 0 8).eval env = BitVec.ofNat 64 (task x.y t).1 :=
    load_usize (by rw [b6, BitVec.add_zero]; exact hT.1)
  have hlt1 := hT.2.1.1
  have hlt2 := hT.2.2.1
  have hempty : (SBool.or (.cmp .ult .W64 (.load 6 16 8) (.load 6 8 8))
      (.cmp .eq .W64 (.load 6 16 8) (.load 6 8 8))).eval env = decide ((task x.y t).2.2 ≤ (task x.y t).2.1) := by
    simp only [SBool.eval, Sym.eval] at hlo hhi ⊢
    rw [hlo, hhi, ult_ofNat' hlt2 hlt1, eq_ofNat' hlt2 hlt1]
    by_cases h : (task x.y t).2.2 < (task x.y t).2.1
    · simp [h, Nat.le_of_lt h]
    · by_cases h' : (task x.y t).2.2 = (task x.y t).2.1 <;> simp [h, h']; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- a task past the tasks' `Vec`: a panic
    exact (hx.stopLeaf hp hA rfl hm (by
      have := stops_rsp; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1.1.1)
      (by decide) hpc).mono fun _ h ↦ .inr (.inr h)
  · -- an empty task: its end
    have he : (task x.y t).2.2 ≤ (task x.y t).2.1 := by
      have h1 : SBool.eval env _ = true := hc.1
      rw [hempty] at h1; simpa using h1
    obtain ⟨hs, hk, -, -⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_edge e_head_tend)
    have e0 : gOf [] (head.envAt k g st.data) = g := funext fun _ ↦ gOf_var rfl
    have hB := frameEdge (B := tend) (σ := []) (p := 6) (P' := Pt x) hA rfl (fun q hq ↦ by
        simp only [head, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_head_tend rfl rfl (fresh2_none (B := tend) (p := 6) (by decide)) (by
        rw [e0]
        intro q hq
        simp only [tend, claimAl, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact al_self rfl
        · exact al_m8 (j := 21) (a := x.y.tv) rfl f21 f81) (fun q hq ↦ by cases hq) (by
        rw [e0]
        refine ⟨⟨f20, f21, f81⟩, ht1, ht2, (hx.stackKeep hs hk hrt).1, fun p hp ↦ ?_, hm.df.trans hdf⟩
        rw [← ht, hx.memT hs hmem p hp, bef_succ ht1, leavesTask_empty hx.fit he])
    rw [e0] at hB
    exact .done _ (.inl ⟨g, hB, rfl⟩)
  · -- a task's first chunk
    have hne : (task x.y t).2.1 < (task x.y t).2.2 := by
      have h1 : SBool.eval env _ = false := hc.1
      rw [hempty] at h1; simp at h1; omega
    obtain ⟨hs, hk, -, hr'⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_edge e_head_chunk)
    have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
    have b4 : env.base 4 = x.y.c := (base_of rfl).trans f20
    have l4 : ∀ o v, UsizeAt st.data.dmem (off x.y.c o) v → (Sym.load 4 o 8).eval env = BitVec.ofNat 64 v :=
      fun o v h ↦ load_usize (by rw [b4]; exact h)
    have e24 : gOf σC (head.envAt k g st.data) 24 = BitVec.ofNat 64 (task x.y t).1 := (gOf_some rfl).trans hg
    have e25 : gOf σC (head.envAt k g st.data) 25 = x.y.gv := by
      show gOf σC env 25 = _; rw [gOf_some rfl, l4 8 _ (R.gv hr), ofNat_toNat']
    have e82 : gOf σC (head.envAt k g st.data) 82 = off x.y.gv 8 := by
      show gOf σC env 82 = _; rw [gOf_some rfl]
      show BinOp.apply .add .W64 _ _ = _; rw [l4 8 _ (R.gv hr), ofNat_toNat']; rfl
    have e26 : gOf σC (head.envAt k g st.data) 26 = x.y.cv := by
      show gOf σC env 26 = _; rw [gOf_some rfl, l4 16 _ (R.cv hr), ofNat_toNat']
    have e83 : gOf σC (head.envAt k g st.data) 83 = off x.y.cv 8 := by
      show gOf σC env 83 = _; rw [gOf_some rfl]
      show BinOp.apply .add .W64 _ _ = _; rw [l4 16 _ (R.cv hr), ofNat_toNat']; rfl
    have e27 : gOf σC (head.envAt k g st.data) 27 = x.y.pv := by
      show gOf σC env 27 = _; rw [gOf_some rfl, l4 24 _ (R.pv hr), ofNat_toNat']
    have e29 : gOf σC (head.envAt k g st.data) 29 = BitVec.ofNat 64 (z0Of x.y t 0) := by
      show gOf σC env 29 = _; rw [gOf_some rfl, hlo]; simp [z0Of]
    have e28 : gOf σC (head.envAt k g st.data) 28 = BitVec.ofNat 64 (nchOf x.y t - 0) := by
      show gOf σC env 28 = _
      rw [gOf_some rfl, Nat.sub_zero]
      have hd : (Sym.eval env rowsD) = BitVec.ofNat 64 ((task x.y t).2.2 - (task x.y t).2.1) := by
        show BinOp.apply .sub .W64 _ _ = _
        rw [hhi, hlo, sub_ofNat (by omega) hlt2]
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (Sym.eval env rowsD) _) _)
        (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (Sym.eval env rowsD) _) _ then _ else _) = _
      rw [hd]
      exact nch_eval (by omega) (by omega)
    have e86 : gOf σC (head.envAt k g st.data) 86 = off x.y.tp (24 * t) := by
      show gOf σC env 86 = _; rw [gOf_some rfl]
      exact eval_entry (by rw [base_of rfl, f81, BitVec.add_zero]; exact R.tp hr) (f22.trans rfl)
    have o20 : gOf σC (head.envAt k g st.data) 20 = x.y.c := (gOf_var rfl).trans f20
    have o21 : gOf σC (head.envAt k g st.data) 21 = x.y.tv := (gOf_var rfl).trans f21
    have o81 : gOf σC (head.envAt k g st.data) 81 = off x.y.tv 8 := (gOf_var rfl).trans f81
    have o22 : gOf σC (head.envAt k g st.data) 22 = g 22 := gOf_var rfl
    have o23 : gOf σC (head.envAt k g st.data) 23 = off x.y.tp (24 * t) := (gOf_var rfl).trans f23
    have o17 : gOf σC (head.envAt k g st.data) 17 = x.fb := (gOf_var rfl).trans (g17_of hA)
    have nwGv := R.nwGv hr
    have nwCv := R.nwCv hr
    unfold NoWrap at nwGv nwCv
    have hnch : 0 < nchOf x.y t := by
      show 0 < ((task x.y t).2.2 - (task x.y t).2.1 + 2048 - 1) / 2048; omega
    refine .done _ (.inr (.inl ⟨gOf σC (head.envAt k g st.data), frameEdge (B := chunk) (σ := σC) (p := 7) (P' := Pc x) hA rfl
      (fun q hq ↦ by simp only [head, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_head_chunk rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_, by rw [o22]⟩))
    · refine fresh_in hx hk0 ro_chunk rfl rfl o17 (by decide) fun r hr7 b n hb ↦ ?_
      have hr9 : r < 10 := regions_lt (B := chunk.toCut) hb
      rw [Cut.regions_get] at hb
      obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
      · simp only [show chunk.rs[7]? = some (82, 16) from rfl, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [e82]
        exact ⟨by decide, by unfold NoWrap; rw [toNat_off (by omega)]; omega, hx.rgGv⟩
      · simp only [show chunk.rs[8]? = some (83, 16) from rfl, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [e83]
        exact ⟨by decide, by unfold NoWrap; rw [toNat_off (by omega)]; omega, hx.rgCv⟩
      · simp only [show chunk.rs[9]? = some (27, 72) from rfl, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [e27]
        exact ⟨by decide, R.nwPv hr, hx.rgPv⟩
    · intro q hq
      simp only [chunk, chunkAl, taskAl, claimAl, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact al_self rfl
      · exact al_m8 (j := 21) (a := x.y.tv) rfl o21 o81
      · rw [base_of rfl, ofInt_zero, BitVec.add_zero, o23]
        exact eval_entry (by rw [base_of rfl, o81, BitVec.add_zero]; exact R.tp hr') (o22.trans f22)
      · rw [base_of rfl, ofInt_zero, BitVec.add_zero, o23]; exact e86
      · exact al_m8 (j := 25) (a := x.y.gv) rfl e25 e82
      · exact al_m8 (j := 26) (a := x.y.cv) rfl e26 e83
      · exact al_self rfl
    · refine ⟨⟨o20, o21, o81⟩, 0, ?_, ⟨e24, e25, e82, e26, e83, e27, e86, e28, e29, hnch⟩, ?_, ?_, ?_, ?_⟩
      · rw [o22]; exact ⟨ht1, ht2, f22, f23⟩
      · rw [o22]; exact hne
      · exact (hx.stackKeep hs hk hrt).1
      · rw [o22]; exact hx.stAt_fresh hk0 (hx.memT hs hmem)
      · exact hm.df.trans hdf

omit [Host] in
theorem ro_head' : ∀ r < head.rs.length, r ∉ head.ro → r = 0 := by decide

/-- **A task's end**: the next task's head, or the claim's `ret`. -/
theorem tend_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH tend (Pt x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 fsz x.Out NoH head (Ph x) g' st' (rtRel x.σ0.own) ∧
      (g' 22).toNat = (g 22).toNat + 1) ∨ ClaimEnd x st') st := by
  obtain ⟨⟨f20, f21, f81⟩, ht1, ht2, hrt, hmem, hdf⟩ := hA.p
  set t := (g 22).toNat with ht
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have hlen := hx.len_lt
  have hstop := hx.stopLe
  have g3 : g 3 = BitVec.ofNat 64 x.stop := by
    have h3 : g 3 = reg x.m0 .rdx := hA.fixed.regs .rdx
    rw [h3, ← hx.rdx, ofNat_toNat']
  have g22 : g 22 = BitVec.ofNat 64 t := by rw [ht, ofNat_toNat']
  let env := tend.envAt k g st.data
  have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 22) (.lit 1)) (.var 3)).eval env =
      decide (t + 1 = x.stop) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1)) (g 3) = _
    rw [g22, g3, add_ofNat, eq_ofNat' (by omega) (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wTend ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the claim's last task: the `ret`
    have hl : t + 1 = x.stop := by
      have h1 : SBool.eval env _ = true := hc.1
      rw [hcond] at h1; simpa using h1
    have hex := e_tend_exit
    simp only [exitOk, Bool.and_eq_true] at hex
    obtain ⟨hs, hk, -, -⟩ := hx.leaf hA (.inl rfl) rfl hm hex.2
    obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc e_tend_exit
    refine .done _ (.inr (Or.inl ⟨h1, h2, saved_rt _ h3 fun _ h ↦ h, h4.mono fun q h ↦ ?_, (hx.stackKeep hs hk hrt).1,
      by rw [← hl]; exact hx.memT hs hmem, hm.df.trans hdf⟩))
    rcases h with h | h | h | h
    · have h' : InLim (tend.envAt k g st.data) [(0, 0, fsz)] q := by
        obtain ⟨p, hp', b, sz, hb, hq1, hq2⟩ := h
        rcases List.mem_append.mp hp' with hp' | hp' <;>
          simp only [tend, List.mem_singleton] at hp' <;> subst hp' <;>
          exact ⟨_, List.mem_singleton_self _, b, sz, hb, hq1, hq2⟩
      obtain ⟨p, hp', b, sz, hb, hq1, hq2⟩ := h'
      simp only [List.mem_singleton] at hp'
      subst hp'
      obtain ⟨rfl, rfl⟩ := region0 rfl hb
      rw [g17_of hA] at hq1 hq2
      have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big; have := hx.rsp_toNat
      exact .inl (hx.scratchOf (by simp only at hq1; omega) (by simp only at hq2; omega))
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · -- the next task
    have hl : t + 1 ≠ x.stop := by
      have h1 : SBool.eval env _ = false := hc.1
      rw [hcond] at h1; simpa using h1
    have htl : t + 1 < x.y.tasks.length := by omega
    obtain ⟨hs, hk, -, hr'⟩ := hx.leaf hA (.inl rfl) rfl hm (writes_edge e_tend_head)
    have hk0 : KeptRel (rtRel x.σ0.own) x.m0.dmem st'.data.dmem := hA.kept.trans hk
    have nwTp := R.nwTp hr
    unfold NoWrap at nwTp
    have e22 : gOf σH env 22 = BitVec.ofNat 64 (t + 1) := by
      rw [gOf_some rfl]
      show BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1) = _
      rw [g22, add_ofNat]
    have t22 : (gOf σH env 22).toNat = t + 1 := by rw [e22, toNat_ofNat_lt (by omega)]
    have o81 : gOf σH env 81 = off x.y.tv 8 := (gOf_var rfl).trans f81
    have e23 : gOf σH env 23 = off x.y.tp (24 * (t + 1)) := by
      rw [gOf_some rfl]
      exact eval_entry (by rw [base_of rfl, f81, BitVec.add_zero]; exact R.tp hr) e22
    refine .done _ (.inl ⟨gOf σH env, frameEdge (B := head) (σ := σH) (p := 6) (P' := Ph x) hA rfl
      (fun q hq ↦ by simp only [tend, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) hm hpc
      e_tend_head rfl rfl ?_ ?_ (fun q hq ↦ by cases hq) ?_, t22⟩)
    · refine fresh_in hx hk0 ro_head' rfl rfl ((gOf_var rfl).trans (g17_of hA)) (by decide)
        fun r hr6 b n hb ↦ ?_
      have hr6' : r = 6 := by have := regions_lt (B := head.toCut) hb; have : head.rs.length = 7 := rfl; omega
      subst hr6'
      rw [Cut.regions_get] at hb
      simp only [show head.rs[6]? = some (23, 24) from rfl, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e23]
      exact ⟨by decide, by unfold NoWrap; rw [toNat_off (by omega)]; omega, hx.rgTask htl⟩
    · intro q hq
      simp only [head, taskAl, claimAl, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact al_self rfl
      · exact al_m8 (j := 21) (a := x.y.tv) rfl ((gOf_var rfl).trans f21) o81
      · rw [base_of rfl, ofInt_zero, BitVec.add_zero, e23]
        exact eval_entry (by rw [base_of rfl, o81, BitVec.add_zero]; exact R.tp hr') e22
    · refine ⟨⟨(gOf_var rfl).trans f20, (gOf_var rfl).trans f21, o81⟩,
        ⟨by rw [t22]; omega, by rw [t22]; omega, by rw [t22, e22], by rw [t22, e23]⟩,
        (hx.stackKeep hs hk hrt).1, by rw [t22]; exact hx.memT hs hmem, hm.df.trans hdf⟩

end

end

end ProverX64V3Clmul.Pool.Leaves
