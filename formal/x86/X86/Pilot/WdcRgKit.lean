module

public import X86.Pilot.WdcLvExit
public import X86.Pilot.Reg0Inv

/-!
# `derive_config` keeping the registry's invariant: the invariant, the entry, the table's read

`RgI m d`: `LvI m d` (every entry at a byte of the entry's data memory as it was), and `Alloc.RegInv` of `d` when the
entry had it. Walks keep the registry and data memory (`regInv_same`), `malloc` and `free` keep `RegInv`
(`regInv_malloc`, `regInv_free`), and so does `grow_one` (`regInv_grow`: its block moved, `regInv_moved`; a
resized block in general, `regInv_resized`). `PostRg` is `PostLv` with it: a caller that holds `RegInv` (hence `Reg0`,
`RegInv.r0`) holds it after the call. The steps are `WdcLv`'s, each carrying it.
-/

namespace X86.Pilot.Reg0Alloc

open X86 X86.Alloc X86.AllocModel X86.Pilot.GrowKit

@[expose] public section

variable [AllocModel]

/-- **A resized block** (`PushKit.Realloc`, the new block live and data memory) keeps `RegInv`: the old block live
when nonempty, every data byte outside it still data memory. -/
theorem regInv_resized {d d' : DataMem} {p0 p : BitVec 64} {n0 n : Nat} (h : RegInv d)
    (hR : PushKit.Realloc d d' p0 n0 p n) (hMp : Mapped d' p n) (hlp : live d' p = some n) (hn : n ≠ 0)
    (hl0 : n0 ≠ 0 → live d p0 = some n0)
    (hk : ∀ q, ¬InRange p0 n0 q → (d.get? q).isSome → (d'.get? q).isSome) : RegInv d' := by
  obtain ⟨hnew, hgone, hkp⟩ := hR
  have hnone : ∀ q, InRange p n q → ¬InRange p0 n0 q → d.get? q = none := fun q hq hc =>
    none_at (C := fun x => ¬InRange p0 n0 x) hnew hq hc
  have nz : ∀ {q}, InRange p0 n0 q → n0 ≠ 0 := fun hq h0 => by
    rw [h0] at hq; exact Nat.not_lt_zero _ hq
  have lv : ∀ q, q ≠ p → ¬(n0 ≠ 0 ∧ q = p0) → live d' q = live d q := fun q hq hq0 =>
    hkp q (fun h0 e => hq0 ⟨h0, e⟩) hq
  intro P N hP
  by_cases eP : P = p
  · subst eP
    rw [hlp] at hP
    cases hP
    refine ⟨start_of_mapped hMp hn, hMp, fun q hq hr => ?_⟩
    by_cases e0 : n0 ≠ 0 ∧ q = p0
    · obtain ⟨h0, rfl⟩ := e0
      exact hgone h0 hq
    rw [lv q hq e0]
    by_cases hro : InRange p0 n0 q
    · exact (h p0 n0 (hl0 (nz hro))).2.2 q (fun e => e0 ⟨nz hro, e⟩) hro
    · exact h.r0 q (hnone q hr hro)
  · have e0 : ¬(n0 ≠ 0 ∧ P = p0) := fun ⟨h0, e⟩ => by
      rw [e, hgone h0 (e ▸ eP)] at hP
      exact Option.some_ne_none _ hP.symm
    rw [lv P eP e0] at hP
    obtain ⟨a, b, c⟩ := h P N hP
    have out : ∀ x, InRange P N x → ¬InRange p0 n0 x := fun x hx hx' =>
      h.apart hP (hl0 (nz hx')) (fun e => e0 ⟨nz hx', e⟩) hx hx'
    have hns : ¬InRange p0 n0 P := fun h0' => by
      have := (h p0 n0 (hl0 (nz h0'))).2.2 P (fun e => e0 ⟨nz h0', e⟩) h0'
      rw [hP] at this
      exact Option.some_ne_none _ this
    refine ⟨hk P hns a, fun i hi => hk _ (out _ (inRange_add P hi)) (b i hi), fun q hq hr => ?_⟩
    by_cases eqa : q = p
    · exfalso
      subst eqa
      have h1 := mapped_at b hr
      rw [hnone q (inRange_self _ hn) (out q hr)] at h1
      exact absurd h1 (by decide)
    by_cases e0q : n0 ≠ 0 ∧ q = p0
    · obtain ⟨h0, rfl⟩ := e0q
      exact hgone h0 eqa
    · rw [lv q eqa e0q]
      exact c q hq hr

/-- **A moved block** (`GrowKit.Moved`) keeps `RegInv`. -/
theorem regInv_moved {d d' : DataMem} {p0 p : BitVec 64} {n0 n al : Nat} (h : RegInv d)
    (hM : Moved d d' p0 n0 p n al) (hn : n ≠ 0) (hl0 : n0 ≠ 0 → live d p0 = some n0)
    (hk : ∀ q, ¬InRange p0 n0 q → (d.get? q).isSome → (d'.get? q).isSome) : RegInv d' :=
  regInv_resized h (PushKit.Realloc.of_moved hM) hM.2.2.1 hM.2.2.2.2.2.2.2.2.1 hn hl0 hk

/-- **`grow_one`** keeps `RegInv`. -/
theorem regInv_grow {a e : Nat} {m m' : MachineData} (h : RegInv m.dmem) (hpre : GrowOne.Pre e m)
    (hp : GrowOne.Post a e m m') (he : e ≠ 0) : RegInv m'.dmem := by
  refine regInv_moved h hp.2.1 (Nat.mul_ne_zero ?_ he) (fun h0 => ?_) hp.2.2.2.2.1
  · unfold GrowOne.newCap
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  · unfold GrowOne.osz at h0 ⊢
    by_cases hc : GrowOne.capOf m = 0
    · simp [hc] at h0
    · simp only [hc, ite_false]
      exact (hpre.own hc).2.1

end

end X86.Pilot.Reg0Alloc

namespace X86.Pilot.WdcRg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd
open X86.Pilot.WdcWalks X86.Pilot.WdcModel X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2
open X86.Pilot.WdcAlloc X86.Pilot.WdcEntry X86.Pilot.WdcExit2 X86.Pilot.WdcLv
open X86.Pilot.WdcLoopKit (walkFr)

@[expose] public section

section
variable [AllocModel]

/-- `LvI`, and `RegInv` when the entry had it. -/
def RgI (m : MachineData) (d : DataMem) : Prop := LvI m d ∧ (RegInv m.dmem → RegInv d)

theorem RgI.start (m : MachineData) : RgI m m.dmem := ⟨LvI.start m, id⟩

/-- Through a step that keeps the registry and data memory. -/
theorem RgI.same {m : MachineData} {d d' : DataMem} (h : RgI m d) (hl : ∀ q, live d' q = live d q)
    (hk : Kept d d') : RgI m d' :=
  ⟨h.1.same hl, fun r => Reg0Alloc.regInv_same (h.2 r) hl hk⟩

/-- Through a call: `LvI` from its entries kept, `RegInv` from its contract. -/
theorem RgI.call {m : MachineData} {d d' : DataMem} (h : RgI m d)
    (hl : ∀ q, (m.dmem.get? q).isSome → live d' q = live d q) (hr : RegInv d → RegInv d') : RgI m d' :=
  ⟨fun q hq => (hl q hq).trans (h.1 q hq), fun r => hr (h.2 r)⟩

/-- Through a `free` of a block whose first byte was not data memory at the entry. -/
theorem RgI.free {m : MachineData} {d d' : DataMem} {p : BitVec 64} (h : RgI m d) (hp : m.dmem.get? p = none)
    (hl : ∀ q, q ≠ p → live d' q = live d q) (hr : RegInv d → RegInv d') : RgI m d' :=
  ⟨h.1.add hp hl, fun r => hr (h.2 r)⟩

/-- Through a `malloc(8)` whose block was not data memory. -/
theorem rg_malloc {m d1 d2 : MachineData} (h : RgI m d1.dmem) (hk : Kept m.dmem d1.dmem)
    (hdi : (d1.regs.get64 .rdi).toNat = 8) (hq : NonNull MallocPost d1 d2) : RgI m d2.dmem := by
  obtain ⟨-, hfL, -, hlv, -⟩ := mallocBack hk hdi hq
  exact ⟨lv_malloc h.1 hk hfL hlv, fun r => Reg0Alloc.regInv_malloc (h.2 r) hq.1 (by
    show (d1.regs.get64 .rdi).toNat ≠ 0
    rw [hdi]; decide)⟩

end

section
variable [AllocModel] [XHostV]

/-- `PostLv`, and `RegInv` kept. -/
def PostRg (m m' : MachineData) : Prop := PostLv m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

def RetRg (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostRg m st.data

theorem retRg {m : MachineData} {st : MachineState} (h : Ret m st) (hl : RgI m st.data.dmem) : RetRg m st :=
  ⟨h.1, h.2.1, ⟨h.2.2, hl.1⟩, hl.2⟩

/-- **A `free` of a block from the frame's base** (`WdcExit2.freeStep`), its contract's `RegInv` passed on. -/
theorem freeStepRg {k i : Nat} {env : Env} {m : MachineData} (hpre : Pre m)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {st : MachineState} (hpc : Stop.Ok env k st (.call "free" i))
    {ws' : List (Nat × BitVec 64)} (hws : ∀ q ∈ ws', 8 ≤ q.1 ∧ q.1 + 8 ≤ 208) (hcf : CallFrame m (B m) ws' st.data)
    (hsp : rspOf st.data = B m + BitVec.ofNat 64 8) {p : BitVec 64} {c : Nat} (hb : Blk m st.data.dmem p c)
    (hc : 0 < c) (hdi : st.data.regs.get64 .rdi = p) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → CallFrame m (B m) ws' st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange p (c * 8) q ∨ InRange base size q ∨
        InRange (win st.data) stack q) →
      (∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q) →
      (RegInv st.data.dmem → RegInv st'.data.dmem) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
  have hP := freePre hpre hcf.kept hcf.df hsp hb hc hdi
  have hl0 : live st.data.dmem (reg st.data .rdi) = some (c * 8) := by
    rw [show reg st.data .rdi = p from hdi]; exact hb.live
  have hnz : reg st.data .rdi ≠ 0 := by rw [show reg st.data .rdi = p from hdi]; exact hb.nz
  refine CallFrame.free hcf hpc hfree hP (X := fun q => InRange p (c * 8) q ∨ InRange base size q ∨
      InRange (win st.data) stack q) (Rf := InRange p (c * 8)) (fun d' hq => ?_) (fun q hq j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨-, -, -, hA, hS⟩ := hq.2 _ hl0 hnz
    rw [show reg st.data .rdi = p from hdi] at hA hS
    exact ⟨hA, hS⟩
  · obtain ⟨o1, o2⟩ := hws q hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact freeX hpre hsp hb (j := q.1 + j) (by omega) (by omega) hx
  · have hri : RegInv st.data.dmem → RegInv st2.data.dmem := fun r => Reg0Alloc.regInv_free r hP hq
    obtain ⟨-, -, hlv, hA, -⟩ := hq.2 _ hl0 hnz
    rw [show reg st.data .rdi = p from hdi] at hA hlv
    have hk2 : Kept m.dmem st2.data.dmem := fun q hq' => by
      by_cases hin : InRange p (c * 8) q
      · rw [fresh_byte hb.fr hin] at hq'
        exact absurd hq' (by decide)
      · exact hcfo.kept q hin hq'
    exact cont st2 hpc2 (rsp_back hsp hsp2) hcs (CallFrame.rebase hcfo rfl hk2) hA hlv hri

/-- An `Err(WhirShape)` leaf keeps the invariant. -/
theorem errRg {m : MachineData} (hpre : Pre m) {S : SState} {st : MachineState} (hm : Match (EE m) S st.data)
    (hwf : (EE m).WF) (hok : errOk S = true) : RgI m st.data.dmem := by
  unfold errOk at hok
  ok_split hok with hcs hsp h0 h8 hww hrg
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  exact (RgI.start m).same (live_walk hm hwf hww (allOf2 (fg.mono (by decide) (Nat.le_refl _))
    (hpre.oG.mono (by decide) (Nat.le_refl _)))) (hm.kept hwf)

/-- **The entry**, the invariant kept. -/
theorem entryRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => RetRg m st ∨ (AtT k m st ∧ RgI m st.data.dmem)) ⟨m, Host.addrOf k⟩ := by
  have tN := hpre.tNw
  have t0 : T.toNat ≠ 0 := fun h => hpre.t0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at tN
  have hwf := EE_wf hpre
  have hm := EE_match hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  ok_split wE_ok with e0 e1 e3 sbx scx sax ssp s13 s14 skp ssv sww srg
  walk_keep hp wE hwf rfl hm as st1 hm1 hc1 hpc1
  · refine .done _ (.inl (retRg (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errRg hpre hm1 hwf e0)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s1]
  · refine .done _ (.inl (retRg (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errRg hpre hm1 hwf e0)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s3]
  · refine .done _ (.inl (retRg (errLeaf hpre hm1 hwf e0 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errRg hpre hm1 hwf e0)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    cnd hc1
    omega_only [hc1, s2]
  · refine .done _ (.inl (retRg (errLeaf hpre hm1 hwf e1 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errRg hpre hm1 hwf e1)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, lblT, andZ, row_eval _ _ s1 s2, eqN,
      decide_eq_true_eq] at h
    rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat, Nat.zero_mod] at h
    omega_only [h, t0]
  · have r0 := hc1.2.2.2.2.1
    have r4 := hc1.2.2.1
    have n16 := hc1.2.2.2.1
    have n30 := hc1.1
    cnd r0
    cnd r4
    cnd n16
    have s3 : 16 ≤ (m.regs.get64 .rsi).toNat := by omega_only [n16]
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_true_eq] at n30
    refine .done _ (.inr ⟨leafT hpre hwf hm1 hpc1 ⟨?_, ?_, ?_, ?_⟩,
      (RgI.start m).same (live_walk hm1 hwf sww (allOf1 (fg.mono (by decide) (Nat.le_refl _)))) (hm1.kept hwf)⟩)
    all_goals simp only [rOf, nOf, reg]
    · omega_only [r0]
    · omega_only [r4]
    · exact s3
    · omega_only [n30]
  · refine .done _ (.inl (retRg (errLeaf hpre hm1 hwf e3 hpc1 fun ⟨s1, s2, s3, s4⟩ => ?_) (errRg hpre hm1 hwf e3)))
    simp only [rOf, nOf, reg] at s1 s2 s3 s4
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, c_n30 _ s3, decide_eq_false_iff_not] at h
    omega_only [h, s4]

end

end

end X86.Pilot.WdcRg
