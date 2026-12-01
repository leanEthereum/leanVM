module

public import X86.Cfg.PoolSegKit
public import X86.Cfg.PoolRelCtx
public import X86.Spec.Kit

/-!
# The dispatcher's segments: the walks' environment and the facts at their leaves

A dispatcher's walk runs over one region, `dB c`: 152 bytes from the call slot below its frame (`dFrame c - 8`) to
the end of its return address, RSP 8 into it at a site outside a call. Its steps write only below the saved
registers (`okD`: offsets `[0, 96)`), in the dispatcher's window `dW c` (`covD`). Its frame is `fun _ ↦ True`.

* `DFr c`: the window's arithmetic (from `CtxOk`: `dFr_of`).
* `dseg`: a checked walk from a dispatcher's state is a run of `lstep` (`walkC_then` + `ev_lstep`), the walk's start
  `dS L` (RSP and the literal registers `L`) matched.
* At a leaf: `DBase.leaf` (RSP, the saved words, the return word, `%fs`, DF, `IN_TASK`), `rq_reg`, `rq_lit`,
  `mq_leaf` (a frame word above the walk's writes).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool

@[expose] public section

/-- The dispatcher's walk region: from the call slot below its frame to the end of its return address. -/
def dB (c : Ctx) : BitVec 64 := dFrame c - 8#64

/-- A dispatcher's walk writes only below its saved registers. -/
def okD : Nat → Directive → SState → SState → Exit → Bool := fun _ _ _ S' _ ↦ writesWithin S' [(0, 0, 96)]

/-- The dispatcher's sites, where its walks stop. -/
def cutsD : List Nat := [14, 31, 34, 44, 86, 90, 91, 92, 93, 94, 96, 97, 98, 108, 121, 142, 162, 178, 182, 184, 197]

/-- A dispatcher's walk start: RSP 8 into the region, the registers of `L` literals. -/
def dS (L : List (Reg64 × Nat)) : SState := init [152] ((.rsp, .ptr 0 8) :: L.map fun p ↦ (p.1, .lit p.2))

/-- The registers a walk state keeps. -/
def keepsR (S : SState) (qs : List Reg64) : Bool := qs.all fun q ↦ S.reg q == some (.reg q)

/-- The window's arithmetic. -/
structure DFr (c : Ctx) : Prop where
  D : 152 ≤ c.D
  lo : c.D ≤ (rspOf c.m0).toNat
  top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64

theorem dFr_of [Host] {c : Ctx} (hc : CtxOk c) : DFr c := ⟨by have := hc.D; omega, hc.dstk.1, hc.dstk.2.1⟩

theorem DFr.bN {c : Ctx} (h : DFr c) : (dB c).toNat = (rspOf c.m0).toNat - 144 := by
  have := h.D
  have := h.lo
  have e : dB c = rspOf c.m0 - BitVec.ofNat 64 144 := by
    simp only [dB, dFrame]
    rw [BitVec.sub_sub]
    rfl
  rw [e, toNat_below (by omega)]

theorem DFr.fN {c : Ctx} (h : DFr c) : (dFrame c).toNat = (rspOf c.m0).toNat - 136 := by
  have := h.D
  have := h.lo
  exact toNat_below (x := rspOf c.m0) (c := 136) (by omega)

theorem DFr.nw {c : Ctx} (h : DFr c) : NoWrap (dB c) 152 := by
  unfold NoWrap
  have := h.bN
  have := h.top
  have := h.D
  have := h.lo
  omega

theorem dB_add (c : Ctx) : dB c + 8#64 = dFrame c := BitVec.sub_add_cancel _ _

theorem DBase.rsp0 [Host] {c : Ctx} {v : UInt8} {s : MachineState} (hB : DBase c 0 v s) : rq s .rsp = dFrame c :=
  hB.rsp.trans (BitVec.sub_zero _)

variable [XHost]

/-- The environment of a dispatcher's walk from `s`, `ret` the return address of its call. -/
def dEnv (c : Ctx) (s : MachineState) (ret : BitVec 64) : Sym.Env := Env.ofMachine s.data [(dB c, 152)] (ret := ret)

omit [XHost] in
theorem dEnv_r0 (c : Ctx) (s : MachineState) (ret : BitVec 64) : (dEnv c s ret).regions[0]? = some (dB c, 152) := rfl

/-- The window bytes a walk writes are the dispatcher's. -/
theorem dlo_dW {c : Ctx} (h : DFr c) {a : BitVec 64} (ha : (dB c).toNat ≤ a.toNat ∧ a.toNat < (dB c).toNat + 96) :
    dW c a := by
  have := h.bN
  have := h.D
  have := h.lo
  refine .inl ((inRange_iff ?_).mpr ⟨?_, ?_⟩) <;>
    simp only [stackWin, toNat_below h.lo] <;> omega

/-- **What `okD` means**: the after state's writes in the dispatcher's window. -/
theorem covD {c : Ctx} (h : DFr c) (s : MachineState) (ret : BitVec 64) : CovOk (dEnv c s ret) (dW c) okD := by
  intro i d S S' x a hok hw
  have hnw := h.nw
  unfold NoWrap at hnw
  have hr := written_range (lo := 0) (hi := 96) hok (dEnv_r0 c s ret) (by unfold NoWrap; omega) (by decide) hw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hr
  exact dlo_dW h ⟨by omega, by omega⟩

theorem frT (env : Sym.Env) (k : Nat) (fs0 : UInt64) : FrOk env k (fun _ ↦ True) fs0 okD :=
  fun _ _ _ _ _ _ _ _ _ _ _ ↦ trivial

omit [XHost] in
theorem dEnv_wf {c : Ctx} (h : DFr c) {s : MachineState} (hmap : Mapped s.data.dmem (dB c) 152) (ret : BitVec 64) :
    (dEnv c s ret).WF where
  noWrap r b n hr := by
    rcases r with _ | r
    · simp only [dEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact h.nw
    · simp [dEnv, Env.ofMachine] at hr
  mapped r b n hr i hi := by
    rcases r with _ | r
    · simp only [dEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact hmap i hi
    · simp [dEnv, Env.ofMachine] at hr
  disjoint r r' b b' n n' hne hr hr' := by
    rcases r with _ | r
    · rcases r' with _ | r'
      · exact absurd rfl hne
      · simp [dEnv, Env.ofMachine] at hr'
    · simp [dEnv, Env.ofMachine] at hr

omit [XHost] in
theorem reg_beq : ∀ a b : Reg64, (a == b) = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

omit [XHost] in
theorem lookup_lits {L : List (Reg64 × Nat)} {r : Reg64} {v : Sym}
    (h : (L.map fun p ↦ (p.1, Sym.lit p.2)).lookup r = some v) : ∃ n, (r, n) ∈ L ∧ v = .lit n := by
  induction L with
  | nil => cases h
  | cons p L ih =>
    simp only [List.map_cons, List.lookup] at h
    split at h
    · rename_i he
      cases h
      exact ⟨p.2, by rw [reg_beq _ _ he]; exact List.mem_cons_self, rfl⟩
    · obtain ⟨n, hn, e⟩ := ih h
      exact ⟨n, List.mem_cons_of_mem _ hn, e⟩

/-- **A dispatcher's walk start matches.** -/
theorem dS_match {c : Ctx} {s : MachineState} (ret : BitVec 64) (hrsp : rq s .rsp = dFrame c)
    {L : List (Reg64 × Nat)} (hL : ∀ p ∈ L, rq s p.1 = BitVec.ofNat 64 p.2) :
    Match (dEnv c s ret) (dS L) s.data := by
  refine match_init (fun _ _ ↦ rfl) (fun r v h ↦ ?_) rfl (fun r n hr ↦ ?_) (fun _ _ h ↦ by cases h)
    (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl (fun _ ↦ rfl) rfl
  · simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      rw [reg_beq _ _ he]
      exact (hrsp.trans (dB_add c).symm).trans (eval_ptr (dEnv_r0 c s ret) 8).symm
    · obtain ⟨n, hn, rfl⟩ := lookup_lits h
      exact hL _ hn
  · rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      exact ⟨dB c, by rw [← hr]; rfl⟩
    · simp at hr

/-- **A dispatcher's segment by a checked walk** from directive `i`. -/
theorem dseg {c : Ctx} (h : DFr c) (hp : Placed X86.Code.F.Stable_parallel_dispatch_b14088d6.code c.kd)
    {s : MachineState} {i : Nat} (hpc : s.pc = dA c.toEnv i) (hmap : Mapped s.data.dmem (dB c) 152)
    (hrsp : rq s .rsp = dFrame c) {L : List (Reg64 × Nat)} (hL : ∀ p ∈ L, rq s p.1 = BitVec.ofNat 64 p.2)
    (ret : BitVec 64) {lv : List Leaf}
    (hw : runC okD X86.Code.F.Stable_parallel_dispatch_b14088d6.code X86.Code.F.Stable_parallel_dispatch_b14088d6.jumps
      cutsD i (dS L) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (dEnv c s ret) c.kd) lv) {goal : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (dEnv c s ret) c.kd st' →
      st'.data.regs.fsBase = s.data.regs.fsBase →
      Eventually (lstepP c.toEnv (dW c) fun _ ↦ True) goal st') lv) :
    Eventually (lstep c.toEnv) Run.at ⟨s, goal, dW c, fun _ ↦ True⟩ := by
  refine ev_lstep (walkC_then hp (fun j hj ↦ .inl ⟨j, ?_, rfl⟩) (covD h s ret) (frT _ _ _) hw
    (dEnv_wf h hmap ret) hret (fun a hw ↦ (written_nil rfl hw).elim) hpc (dS_match ret hrsp hL) rfl cont)
  have : X86.Code.F.Stable_parallel_dispatch_b14088d6.code.length = 211 := by decide +kernel
  omega

/-! ## At a leaf -/

section
variable {c : Ctx} {s st' : MachineState} {ret : BitVec 64} {S' : SState}

theorem rq_reg (hm : Match (dEnv c s ret) S' st'.data) {r q : Reg64} (h : S'.reg r = some (.reg q)) :
    rq st' r = rq s q := hm.regs r _ h

theorem rq_lit (hm : Match (dEnv c s ret) S' st'.data) {r : Reg64} {n : Nat} (h : S'.reg r = some (.lit n)) :
    rq st' r = BitVec.ofNat 64 n := hm.regs r _ h

theorem rq_ptr (hm : Match (dEnv c s ret) S' st'.data) {r : Reg64} {n : Nat} (h : S'.reg r = some (.ptr 0 n)) :
    rq st' r = dB c + BitVec.ofNat 64 n := (hm.regs r _ h).trans (eval_ptr (dEnv_r0 c s ret) n)

/-- Memory outside the ranges `R` (offsets in the walk's region) is the start's. -/
abbrev DOut (c : Ctx) (R : List (Nat × Nat)) (s st' : MachineState) : Prop :=
  SameOutside s.data.dmem st'.data.dmem fun a ↦ ∃ p ∈ R, (dB c).toNat + p.1 ≤ a.toNat ∧ a.toNat < (dB c).toNat + p.2

/-- The walk's writes as ranges of its region. -/
def limD (R : List (Nat × Nat)) : List (Nat × Nat × Nat) := R.map fun p ↦ (0, p.1, p.2)

/-- **The walk's frame**: memory outside its writes, within the ranges `R`, is the start's. -/
theorem dframe (h : DFr c) (hm : Match (dEnv c s ret) S' st'.data) (hwf : (dEnv c s ret).WF)
    {R : List (Nat × Nat)} (hR : (R.all fun p ↦ decide (p.2 ≤ 96)) = true) (hw : writesWithin S' (limD R) = true) :
    DOut c R s st' := by
  have hnw := h.nw
  unfold NoWrap at hnw
  have hlim : ((limD R).all fun p ↦ p.1 == 0 && decide (p.2.2 ≤ 152)) = true := by
    simp only [limD, List.all_map, Function.comp_def, beq_self_eq_true, Bool.true_and]
    refine List.all_eq_true.mpr fun p hp ↦ ?_
    have := of_decide_eq_true (List.all_eq_true.mp hR p hp)
    exact decide_eq_true (by omega)
  refine (X86.Match.sameOutside_lim hm hwf hw (dEnv_r0 c s ret) h.nw hlim).mono fun a ⟨p, hp, ha⟩ ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hq2 := of_decide_eq_true (List.all_eq_true.mp hR q hq)
  dsimp only at ha
  refine ⟨q, hq, ?_⟩
  by_cases hle : q.1 ≤ q.2
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
    omega
  · unfold InRange at ha
    omega

/-- The bytes `[lo, hi)` of the region miss the ranges `R`. -/
def missR (R : List (Nat × Nat)) (lo hi : Nat) : Bool := R.all fun p ↦ p.2 ≤ lo || hi ≤ p.1

omit [XHost] in
theorem DOut.loadInt (h : DFr c) {R : List (Nat × Nat)} (hf : DOut c R s st') {o n : Nat} (hon : o + n ≤ 152)
    (hm : missR R o (o + n) = true) :
    Mem.loadInt st'.data.dmem (dB c + BitVec.ofNat 64 o) n = Mem.loadInt s.data.dmem (dB c + BitVec.ofNat 64 o) n := by
  refine SameOutside.loadInt hf fun i hi ⟨p, hp, h1, h2⟩ ↦ ?_
  have := h.nw
  unfold NoWrap at this
  have hq := List.all_eq_true.mp hm p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

omit [XHost] in
theorem dB_rsp (h : DFr c) {o : Nat} (ho : o ≤ 144) :
    rspOf c.m0 - BitVec.ofNat 64 o = dB c + BitVec.ofNat 64 (144 - o) := by
  have := h.bN
  have := h.lo
  have := h.D
  have := h.top
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHost] in
theorem dB_fr (h : DFr c) {o : Nat} (ho : o ≤ 136) :
    dFrame c + BitVec.ofNat 64 o = dB c + BitVec.ofNat 64 (o + 8) := by
  have := h.bN
  have := h.fN
  have := h.lo
  have := h.D
  have := h.top
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A register the walk loaded from its region. -/
theorem rq_load (hmap : Mapped s.data.dmem (dB c) 152) (hm : Match (dEnv c s ret) S' st'.data) {r : Reg64}
    {o : Nat} (h : S'.reg r = some (.load 0 o 8)) (ho : o + 8 ≤ 152) :
    rq st' r = word s.data.dmem (dB c + BitVec.ofNat 64 o) :=
  (hm.regs r _ h).trans (load_eq (R := [(dB c, 152)]) rfl hmap ho)

omit [XHost] in
theorem word_of_mq {a x : BitVec 64} (h : mq s a = some (x.toNat : Int)) : word s.data.dmem a = x := by
  unfold word
  unfold mq at h
  rw [h]
  simp

/-- **`DBase` at a leaf**: RSP `o` below the frame, the words above the walk's writes kept. -/
theorem DBase.leaf (h : DFr c) (hit : ¬ InRange (stackWin c.D c.m0) (c.D + 8) (inTaskOf c.m0.regs.fsBase.toBitVec))
    {v : UInt8} (hB : DBase c 0 v s) (hm : Match (dEnv c s ret) S' st'.data) {R : List (Nat × Nat)}
    (hf : DOut c R s st') (hR : (R.all fun p ↦ decide (p.2 ≤ 96)) = true)
    (hfs : st'.data.regs.fsBase = s.data.regs.fsBase) {o : Nat}
    (ho : o = 0 ∨ o = 8) (hrsp : S'.reg .rsp = some (.ptr 0 ((8 - o : Nat) : Int))) : DBase c o v st' := by
  have hmw : ∀ o', 96 ≤ o' → o' + 8 ≤ 152 → missR R o' (o' + 8) = true := fun o' h1 h2 ↦ by
    unfold missR
    rw [List.all_eq_true] at hR ⊢
    intro p hp
    have := of_decide_eq_true (hR p hp)
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  refine ⟨?_, fun k hk ↦ ?_, ?_, hfs.trans hB.fs, hm.df.trans hB.df, ?_⟩
  · rw [rq_ptr hm hrsp]
    rcases ho with rfl | rfl
    · exact (dB_add c).trans (BitVec.sub_zero _).symm
    · show dFrame c - 8#64 + 0#64 = dFrame c - 8#64
      exact BitVec.add_zero _
  · have e := hB.saved k hk
    unfold mq at e ⊢
    rw [dB_rsp h (by omega)] at e ⊢
    rw [DOut.loadInt h hf (by omega) (hmw _ (by omega) (by omega))]
    exact e
  · have e := hB.ret
    unfold mq at e ⊢
    rw [show rspOf c.m0 = dB c + BitVec.ofNat 64 144 by rw [← dB_rsp h (o := 0) (by omega), BitVec.sub_zero]]
      at e ⊢
    rw [DOut.loadInt h hf (by omega) (hmw _ (by omega) (by omega))]
    exact e
  · have hi := hB.inTask
    unfold inTaskIs at hi ⊢
    rw [hfs, ← hi]
    rw [hB.fs] at hi ⊢
    refine hf _ fun ⟨p, hp, h1, h2⟩ ↦ hit ((inRange_iff ?_).mpr ⟨?_, ?_⟩)
    all_goals have hq := of_decide_eq_true (List.all_eq_true.mp hR p hp)
    all_goals simp only [stackWin, toNat_below h.lo]
    all_goals have := h.bN; have := h.D; have := h.lo; have := h.top; omega

/-- A register the walk keeps. -/
theorem rq_keep (hm : Match (dEnv c s ret) S' st'.data) {qs : List Reg64} (hk : keepsR S' qs = true) {q : Reg64}
    (hq : q ∈ qs) : rq st' q = rq s q := hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk q hq))

/-- **The spawn loop's registers at a leaf**: kept, and the two words the walk does not write. -/
theorem dSpawn.leaf (h : DFr c) {k : Nat} (hsp : dSpawn c k s) (hm : Match (dEnv c s ret) S' st'.data)
    (hk : keepsR S' [.rbx, .r12, .r13, .r14, .r15] = true) {R : List (Nat × Nat)} (hf : DOut c R s st')
    (hR : missR R 16 32 = true) : dSpawn c k st' := by
  have hmw : ∀ o', 16 ≤ o' → o' + 8 ≤ 32 → missR R o' (o' + 8) = true := fun o' h1 h2 ↦ by
    unfold missR at hR ⊢
    rw [List.all_eq_true] at hR ⊢
    intro p hp
    have := hR p hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this ⊢
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rq_keep hm hk (by simp)]; exact h1
  · rw [rq_keep hm hk (by simp)]; exact h2
  · rw [rq_keep hm hk (by simp)]; exact h3
  · unfold mq at h4 ⊢
    rw [dB_fr h (by omega)] at h4 ⊢
    rw [DOut.loadInt h hf (by omega) (hmw _ (by omega) (by omega))]
    exact h4
  · unfold mq at h5 ⊢
    rw [dB_fr h (by omega)] at h5 ⊢
    rw [DOut.loadInt h hf (by omega) (hmw _ (by omega) (by omega))]
    exact h5
  · rw [rq_keep hm hk (by simp)]; exact h6
  · rw [rq_keep hm hk (by simp)]; exact h7

/-- **The job's registers at a leaf**, kept. -/
theorem dJob.leaf {f : Bool} (hj : dJob c f s) (hm : Match (dEnv c s ret) S' st'.data)
    (hk : keepsR S' [.rbx, .r13, .r14, .r15] = true) : dJob c f st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rq_keep hm hk (by simp)]; exact h1
  · rw [rq_keep hm hk (by simp)]; exact h2
  · rw [rq_keep hm hk (by simp)]; exact h3
  · rw [rq_keep hm hk (by simp)]; exact h4

end

end

end X86.Conc.Rel
