module

public import X86.Cfg.PoolSegDKit

/-!
# The workers' segments: the walks' environment, the frame check, the facts at their leaves

A worker's walk inside `worker_main`'s body keeps RSP at `d.sp - 72`; a call pushes its return address at
`d.sp - 80`. With `reg` the walk has one region, those 8 bytes (`wR d true`, RSP `.ptr 0 8`), else none (RSP its
atom). `okW code reg` checks every step: the writes in the region, the next pc in the body (a directive past the
prologue or a label there, `bodyL`), RSP kept, or a call of `syscall` with RSP at the slot. `frW` is what it means:
the after state in the worker's frame `wFr`.

* `wseg`: a checked walk from a worker's state is a run of `lstep`.
* `step_lP`: one hand step (`pause`, a division) as a local step.
* At a leaf: `WBase.leaf`, `rqw_reg`, `rqw_lit`.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool

@[expose] public section

/-- A label of the body (past the prologue). -/
def bodyL (code : List Directive) (l : Label) : Bool :=
  (List.range code.length).any fun j ↦ decide (8 < j) && decide (code[j]? = some (.label l))

/-- RSP kept at a worker's site depth. -/
def rspW (reg : Bool) (S : SState) : Bool := S.reg .rsp == some (if reg then .ptr 0 8 else .reg .rsp)

/-- **A worker's step check.** -/
def okW (code : List Directive) (reg : Bool) : Nat → Directive → SState → SState → Exit → Bool :=
  fun i _ _ S' x ↦ writesWithin S' (if reg then [(0, 0, 8)] else []) &&
    match x with
    | .fall => decide (8 < i + 1) && decide (i + 1 < code.length) && rspW reg S'
    | .jump l => bodyL code l && rspW reg S'
    | .cond _ l => bodyL code l && decide (8 < i + 1) && decide (i + 1 < code.length) && rspW reg S'
    | .call l => reg && decide (l = "syscall") && S'.reg .rsp == some (.ptr 0 0)
    | .ret _ => false

/-- The worker's sites, where its walks stop. -/
def cutsW : List Nat := [16, 25, 35, 38, 43, 55, 76, 94]

/-- A worker's walk regions: the call slot, or none. -/
def wR (d : WkD) (reg : Bool) : List (BitVec 64 × Nat) := if reg then [(d.sp - 80#64, 8)] else []

/-- A worker's walk start: RSP at the site depth, the registers of `L` literals. -/
def wS (reg : Bool) (L : List (Reg64 × Nat)) : SState :=
  init (if reg then [8] else []) ((if reg then [(.rsp, .ptr 0 8)] else []) ++ L.map fun p ↦ (p.1, .lit p.2))

theorem wR_r0 (d : WkD) : (wR d true)[0]? = some (d.sp - 80#64, 8) := rfl

theorem wSlot_add (d : WkD) : d.sp - 80#64 + 8#64 = d.sp - BitVec.ofNat 64 72 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem wR_cov {c : Ctx} (hs : 80 ≤ c.stk) (d : WkD) {a : BitVec 64} (ha : InRange (d.sp - 80#64) 8 a) :
    wW c.toEnv d a := by
  refine .inl ?_
  unfold InRange at ha ⊢
  have e : a - (d.sp - BitVec.ofNat 64 c.stk) = (a - (d.sp - 80#64)) + (BitVec.ofNat 64 c.stk - 80#64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]
  revert ha
  generalize a - (d.sp - 80#64) = t
  intro ha
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The stack bound the worker segments need. -/
theorem CtxOk.stk80 [Host] {c : Ctx} (hc : CtxOk c) : 80 ≤ c.stk := by have := hc.stk; omega

variable [XHost]

/-- The environment of a worker's walk from `s`. -/
def wEnv (d : WkD) (reg : Bool) (s : MachineState) (ret : BitVec 64) : Sym.Env :=
  Env.ofMachine s.data (wR d reg) (ret := ret)

omit [XHost] in
theorem wEnv_wf {d : WkD} {reg : Bool} {s : MachineState} (hmap : reg = true → Mapped s.data.dmem (d.sp - 80#64) 8)
    (hnw : reg = true → NoWrap (d.sp - 80#64) 8) (ret : BitVec 64) : (wEnv d reg s ret).WF where
  noWrap r b n hr := by
    cases reg
    · simp [wEnv, Env.ofMachine, wR] at hr
    · rcases r with _ | r
      · simp only [wEnv, Env.ofMachine, wR, ite_true, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hnw rfl
      · simp [wEnv, Env.ofMachine, wR] at hr
  mapped r b n hr i hi := by
    cases reg
    · simp [wEnv, Env.ofMachine, wR] at hr
    · rcases r with _ | r
      · simp only [wEnv, Env.ofMachine, wR, ite_true, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap rfl i hi
      · simp [wEnv, Env.ofMachine, wR] at hr
  disjoint r r' b b' n n' hne hr hr' := by
    cases reg
    · simp [wEnv, Env.ofMachine, wR] at hr
    · rcases r with _ | r
      · rcases r' with _ | r'
        · exact absurd rfl hne
        · simp [wEnv, Env.ofMachine, wR] at hr'
      · simp [wEnv, Env.ofMachine, wR] at hr

omit [XHost] in
/-- **What `okW` means**: the after state's writes in the worker's bytes. -/
theorem covW {c : Ctx} {code : List Directive} (hs : 80 ≤ c.stk) (d : WkD) {reg : Bool} (s : MachineState)
    (ret : BitVec 64)
    (hnw : reg = true → NoWrap (d.sp - 80#64) 8) : CovOk (wEnv d reg s ret) (wW c.toEnv d) (okW code reg) := by
  intro i dd S S' x a hok hw
  have hw' := ((Bool.and_eq_true _ _).mp hok).1
  cases reg
  · obtain ⟨w, hw, -⟩ := hw
    have := List.all_eq_true.mp hw' w hw
    simp at this
  · have hn := hnw rfl
    unfold NoWrap at hn
    have hr := written_range (lo := 0) (hi := 8) hw' (wR_r0 d) (by unfold NoWrap; omega) (by decide) hw
    have : InRange (d.sp - 80#64 + BitVec.ofNat 64 0) (8 - 0) a := hr
    simp only [BitVec.add_zero, Nat.sub_zero] at this
    exact wR_cov hs d this

/-- The worker's RSP at its site depth, as the walk's check reads it. -/
theorem rspW_eval {d : WkD} {reg : Bool} {s : MachineState} {ret : BitVec 64} {S : SState}
    (hrsp : rq s .rsp = d.sp - BitVec.ofNat 64 72) (h : rspW reg S = true) {st : MachineState}
    (hm : Match (wEnv d reg s ret) S st.data) : rq st .rsp = d.sp - BitVec.ofNat 64 72 := by
  have h' := beq_iff_eq.mp h
  cases reg
  · exact (hm.regs .rsp _ h').trans hrsp
  · exact ((hm.regs .rsp _ h').trans (eval_ptr (wR_r0 d) 8)).trans (wSlot_add d)

/-- **What `okW` means**: the after state in the worker's frame. -/
theorem frW {c : Ctx} {code : List Directive} (hp : Placed code c.kw) (hlen : code.length ≤ 105) {d : WkD}
    {reg : Bool} {s : MachineState} {ret : BitVec 64} (hrsp : rq s .rsp = d.sp - BitVec.ofNat 64 72)
    (hfsd : s.data.regs.fsBase.toBitVec = d.fs) :
    FrOk (wEnv d reg s ret) c.kw (wFr c.toEnv d) s.data.regs.fsBase (okW code reg) := by
  intro i dd S S' x st hok _ hm hpc hfs
  have hfs' : st.data.regs.fsBase.toBitVec = d.fs := by rw [hfs]; exact hfsd
  have hx := ((Bool.and_eq_true _ _).mp hok).2
  have atJ : ∀ j, 8 < j → j < code.length → rq st .rsp = d.sp - BitVec.ofNat 64 72 →
      wFr c.toEnv d ⟨st.data, Host.addrOf (c.kw + j)⟩ := fun j h1 h2 hr ↦ by
    refine ⟨hfs', 72, .inr (.inr (.inr (.inr (.inl ⟨j, by omega, rfl, ?_⟩)))), hr⟩
    unfold wDepthQ
    split
    · omega
    · split
      · omega
      · rfl
  have lab : ∀ l, bodyL code l = true → rq st .rsp = d.sp - BitVec.ofNat 64 72 → st.pc = Labels.label l →
      wFr c.toEnv d st := fun l hb hr hpc ↦ by
    obtain ⟨j, hj, hj2⟩ := List.any_eq_true.mp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj2
    obtain ⟨st1, pc⟩ := st
    simp only at hpc
    rw [hp.label hj2.2] at hpc
    subst hpc
    exact atJ j hj2.1 (List.mem_range.mp hj) hr
  cases x with
  | fall =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    obtain ⟨st1, pc⟩ := st
    simp only [PcOk] at hpc
    subst hpc
    exact atJ (i + 1) h1 h2 (rspW_eval hrsp h3 hm)
  | jump l =>
    simp only [Bool.and_eq_true] at hx
    exact lab l hx.1 (rspW_eval hrsp hx.2 hm) hpc
  | cond cc l =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨⟨hb, h1⟩, h2⟩, h3⟩ := hx
    simp only [PcOk] at hpc
    split at hpc
    · exact lab l hb (rspW_eval hrsp h3 hm) hpc
    · obtain ⟨st1, pc⟩ := st
      simp only at hpc
      subst hpc
      exact atJ (i + 1) h1 h2 (rspW_eval hrsp h3 hm)
  | call l =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    obtain ⟨⟨hr, rfl⟩, h3⟩ := hx
    subst hr
    refine ⟨hfs', 80, .inr (.inr (.inr (.inr (.inr (.inl ⟨hpc.1, rfl⟩))))), ?_⟩
    exact ((hm.regs .rsp _ h3).trans (eval_ptr (wR_r0 d) 0)).trans (BitVec.add_zero _)
  | ret a => simp at hx

theorem wS_match {d : WkD} {reg : Bool} {s : MachineState} (ret : BitVec 64)
    (hrsp : rq s .rsp = d.sp - BitVec.ofNat 64 72) {L : List (Reg64 × Nat)}
    (hL : ∀ p ∈ L, rq s p.1 = BitVec.ofNat 64 p.2) : Match (wEnv d reg s ret) (wS reg L) s.data := by
  refine match_init (fun _ _ ↦ rfl) (fun r v h ↦ ?_) rfl (fun r n hr ↦ ?_) (fun _ _ h ↦ by cases h)
    (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl (fun _ ↦ rfl) rfl
  · cases reg
    · simp only [Bool.false_eq_true, ite_false, List.nil_append] at h
      obtain ⟨n, hn, rfl⟩ := lookup_lits h
      exact hL _ hn
    · simp only [ite_true, List.cons_append, List.nil_append, List.lookup] at h
      split at h
      · rename_i he
        cases h
        rw [reg_beq _ _ he]
        exact (hrsp.trans (wSlot_add d).symm).trans (eval_ptr (wR_r0 d) 8).symm
      · obtain ⟨n, hn, rfl⟩ := lookup_lits h
        exact hL _ hn
  · cases reg
    · simp at hr
    · rcases r with _ | r
      · simp only [ite_true, List.getElem?_cons_zero, Option.some.injEq] at hr
        exact ⟨d.sp - 80#64, by rw [← hr]; rfl⟩
      · simp at hr

/-- **A worker's segment by a checked walk** from directive `i` of `worker_main`, as local steps. -/
theorem wsegP {c : Ctx} (hs : 80 ≤ c.stk)
    (hp : Placed X86.Code.F.Stable_parallel_worker_main_b52f9916.code c.kw) {d : WkD} {reg : Bool}
    {s : MachineState} {i : Nat} (hpc : s.pc = wA c.toEnv i) (hmap : reg = true → Mapped s.data.dmem (d.sp - 80#64) 8)
    (hnw : reg = true → NoWrap (d.sp - 80#64) 8) (hrsp : rq s .rsp = d.sp - BitVec.ofNat 64 72)
    (hfsd : s.data.regs.fsBase.toBitVec = d.fs) {L : List (Reg64 × Nat)}
    (hL : ∀ p ∈ L, rq s p.1 = BitVec.ofNat 64 p.2) (ret : BitVec 64) {lv : List Leaf}
    (hw : runC (okW X86.Code.F.Stable_parallel_worker_main_b52f9916.code reg)
      X86.Code.F.Stable_parallel_worker_main_b52f9916.code X86.Code.F.Stable_parallel_worker_main_b52f9916.jumps
      cutsW i (wS reg L) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (wEnv d reg s ret) c.kw) lv) {goal : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (wEnv d reg s ret) c.kw st' →
      st'.data.regs.fsBase = s.data.regs.fsBase →
      Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) goal st') lv) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) goal s := by
  have hlen : X86.Code.F.Stable_parallel_worker_main_b52f9916.code.length = 105 := by decide +kernel
  exact walkC_then hp (fun j hj ↦ .inr (.inl ⟨j, by omega, rfl⟩)) (covW hs d s ret hnw)
    (frW hp (by omega) hrsp hfsd) hw (wEnv_wf hmap hnw ret) hret (fun a hw ↦ (written_nil rfl hw).elim) hpc
    (wS_match ret hrsp hL) rfl cont

/-! ## At a leaf -/

section
variable {d : WkD} {reg : Bool} {s st' : MachineState} {ret : BitVec 64} {S' : SState}

theorem rqw_reg (hm : Match (wEnv d reg s ret) S' st'.data) {r q : Reg64} (h : S'.reg r = some (.reg q)) :
    rq st' r = rq s q := hm.regs r _ h

theorem rqw_lit (hm : Match (wEnv d reg s ret) S' st'.data) {r : Reg64} {n : Nat} (h : S'.reg r = some (.lit n)) :
    rq st' r = BitVec.ofNat 64 n := hm.regs r _ h

theorem rqw_keep (hm : Match (wEnv d reg s ret) S' st'.data) {qs : List Reg64} (hk : keepsR S' qs = true)
    {q : Reg64} (hq : q ∈ qs) : rq st' q = rq s q := hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))

/-- **`WBase` at a leaf without writes or RSP change.** -/
theorem WBase.leaf0 {seen : Nat} (hW : WBase d seen 0 s) (hm : Match (wEnv d false s ret) S' st'.data)
    (hfs : st'.data.regs.fsBase = s.data.regs.fsBase) (hk : keepsR S' [.rsp, .rbx, .r15] = true)
    (hmem : S'.mem = []) : WBase d seen 0 st' := by
  have hd : st'.data.dmem = s.data.dmem :=
    Match.dmem_eq hm (wEnv_wf (reg := false) (fun h ↦ nomatch h) (fun h ↦ nomatch h) ret) hmem
  refine ⟨?_, hfs ▸ hW.fs, hm.df.trans hW.df, ?_, ?_, ?_⟩
  · rw [rqw_keep hm hk (by simp)]; exact hW.rsp
  · unfold inTaskIs
    rw [hfs, hd]
    exact hW.inTask
  · rw [rqw_keep hm hk (by simp)]; exact hW.r15
  · rw [rqw_keep hm hk (by simp)]; exact hW.rbx

/-- **`WBase` at a call leaf**: RSP at the slot, the slot the only write, `IN_TASK` elsewhere. -/
theorem WBase.leaf1 {seen : Nat} (hW : WBase d seen 0 s) (hm : Match (wEnv d true s ret) S' st'.data)
    (hmap : Mapped s.data.dmem (d.sp - 80#64) 8) (hnw : NoWrap (d.sp - 80#64) 8)
    (hit : ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs)) (hfs : st'.data.regs.fsBase = s.data.regs.fsBase)
    (hk : keepsR S' [.rbx, .r15] = true) (hw : writesWithin S' [(0, 0, 8)] = true)
    (hrsp : S'.reg .rsp = some (.ptr 0 0)) : WBase d seen 8 st' := by
  have hwf := wEnv_wf (s := s) (reg := true) (fun _ ↦ hmap) (fun _ ↦ hnw) ret
  refine ⟨?_, hfs ▸ hW.fs, hm.df.trans hW.df, ?_, ?_, ?_⟩
  · exact ((hm.regs .rsp _ hrsp).trans (eval_ptr (wR_r0 d) 0)).trans (BitVec.add_zero _)
  · unfold inTaskIs
    rw [hfs, hW.fs]
    have hi := hW.inTask
    unfold inTaskIs at hi
    rw [hW.fs] at hi
    rw [Match.get?_mem0 hm hwf fun hwr ↦ ?_]
    · exact hi
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := written_within hw hwr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [wEnv, Env.ofMachine, wR, ite_true, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    exact hit ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)
  · rw [rqw_keep hm hk (by simp)]; exact hW.r15
  · rw [rqw_keep hm hk (by simp)]; exact hW.rbx

end

/-- The worker's frame at a directive of the body, RSP at the site depth. -/
theorem wFr_at {c : Ctx} {d : WkD} {m : MachineData} (hfs : m.regs.fsBase.toBitVec = d.fs) {j : Nat} (h1 : 8 < j)
    (h2 : j < 105) (hr : m.regs.get64 .rsp = d.sp - BitVec.ofNat 64 72) : wFr c.toEnv d ⟨m, wA c.toEnv j⟩ := by
  refine ⟨hfs, 72, .inr (.inr (.inr (.inr (.inl ⟨j, h2, rfl, ?_⟩)))), hr⟩
  unfold wDepthQ
  split
  · omega
  · split
    · omega
    · rfl

end

end X86.Conc.Rel
