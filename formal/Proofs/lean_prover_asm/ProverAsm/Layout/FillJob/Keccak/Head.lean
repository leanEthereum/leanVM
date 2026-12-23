module

public import ProverAsm.Layout.FillJob.Keccak.Entry
public import ProverAsm.Witness.X64.Tramp.Stream
import Mathlib.Tactic.IntervalCases

/-!
# `KECCAK`'s fill's trampoline: a task's head

`head_step`: from the task loop's head, `memcpy` of the padding block into the frame's buffer
(`c78`); `c78_step`: the trace rows' count, `32 t` stored, to the block's piece's start (`c82`).
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp (Copied)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The frame's buffer: `16392` above RSP. -/
abbrev bufA (x : Ctx) : BitVec 64 := x.fr + 16392#64

section
variable [Kraken.Labels]

/-- The task's ghosts after the padding's copy: the height (`32`), the block's rows (`33`), `32 t`
(`34`). -/
def RowsG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 32 = BitVec.ofNat 64 x.a.height ∧ (g 33).toNat = rowsOf x (g 26).toNat ∧
    g 34 = BitVec.ofNat 64 (32 * (g 26).toNat)

/-- After the padding's copy (`c78`): the head's facts, the task's ghosts, the padding block in the
buffer. -/
def P78 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ph x g d ∧ RowsG x g ∧ BufAt d.dmem (bufA x) (padBuf .keccak)

/-- At the block's piece (`c82`): the trace rows' count (`35`). -/
def P82 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P78 x g d ∧ g 35 = BitVec.ofNat 64 (fillRows .keccak x.a.trace)

end

theorem keccakN_eq : TableKind.keccak.nCommittedColumns = 137 := by decide

section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
/-- A `usize` is a word. -/
theorem wordAt_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ProverAsm.Statement.Commit.UsizeAt d a n) : WordAt d a 8 n :=
  ⟨fun i hi ↦ by
    have := h.2 i (by rw [length_wordBytes8]; exact hi)
    rw [this]; rfl, wordOf_usizeAt h⟩

/-- The task's first row is below the height. -/
theorem Ok.task_lt (hx : Ok x) {t : Nat} (ht : t < x.cl.stop) : 32 * t < x.a.height := by
  have := hx.stopLe
  unfold runRows at this
  have : t < (x.a.height + 31) / 32 := by omega
  omega

/-- Region `4` of a cut from the head on, and its other regions' bases. -/
theorem base_rsH {c : Cut2} (hrs : c.rs = rsH) {g : Nat → BitVec 64} {d : MachineData} :
    (c.envAt k g d).base 4 = g 20 ∧ (c.envAt k g d).base 5 = g 21 ∧ (c.envAt k g d).base 6 = g 23 ∧
      (c.envAt k g d).regions[4]? = some (g 20, 51496) ∧ (c.envAt k g d).regions[0]? = some (g 17, 56) := by
  have e : ∀ r, (c.envAt k g d).base r = ((rsH[r]?).map (fun p ↦ g p.1)).getD 0 := fun r ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs, Option.map_map]; rfl
  refine ⟨e 4, e 5, e 6, ?_, ?_⟩ <;>
  · show (c.regions g)[_]? = _
    rw [Cut.regions_get, hrs]; rfl

/-- The dirty ranges of a cut from the head on are on the claim's stack. -/
theorem dirtyH (hx : Ok x) {c : Cut2} (hrs : c.rs = rsH) {g : Nat → BitVec 64} {d : MachineData}
    (h20 : g 20 = x.fr - 8#64) (h17 : g 17 = x.rsp0 - 48#64) {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 56) ∨ (q.1 = 4 ∧ q.2.2 ≤ 51496)) {a : BitVec 64}
    (h : InLim (c.envAt k g d) l a) : scratchRet x.m0 x.S a ∧ ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat a := by
  obtain ⟨-, -, -, b4, b0⟩ := base_rsH (k := k) (g := g) (d := d) hrs
  refine hx.dirtyIn (fun q hq ↦ ?_) h
  rcases hl q hq with ⟨e, he⟩ | ⟨e, he⟩
  · exact .inl ⟨e, he, by rw [b0, h17]⟩
  · exact .inr ⟨e, he, by rw [b4, h20]⟩

theorem g17_of {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 Out H c P g st) : g 17 = x.rsp0 - 48#64 := by
  have := hA.fixed.base
  simp only [Ctx.rsp0] at *
  rw [← this]; exact (BitVec.add_sub_cancel _ _).symm

/-- **The job's bytes along the claim**: a byte the claims read, outside `TABLES`' 56, is as at
the entry at a cut whose dirty ranges are on the stack. -/
theorem readSame (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → scratchRet x.m0 x.S a) {p : BitVec 64}
    (hp : InRegions (fillEnvRegions .keccak x.y ++ fillRodata) p) : st.data.dmem.get? p = x.m0.dmem.get? p :=
  let h := hx.envByte hp
  same0 hA hd h.1 h.2.1 h.2.2.1

/-- An environment's word as at the entry. -/
theorem envWordSame (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → scratchRet x.m0 x.S a) {r : BitVec 64 × Nat}
    (hr : r ∈ fillEnvRegions .keccak x.y) {o v : Nat} (ho : o + 8 ≤ r.2)
    (hw : WordAt x.m0.dmem (r.1 + BitVec.ofNat 64 o) 8 v) : WordAt st.data.dmem (r.1 + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readSame hx hA hd (envRegions_of hr (by omega))

omit [Host] in
theorem shiftCount5 : shiftCount Width.W64 5#64 = 5 := by decide

omit [Host] in
/-- A byte of the claim's rows of tasks is a window's. -/
theorem inWords_col {lo hi k : Nat} {p : BitVec 64} (h : InWordsOf (fillAddrs .keccak x.a) lo hi k p)
    (hhi : hi ≤ x.a.height) : InRegions (fillColRegions .keccak x.a) p := by
  refine ⟨((fillAddrs .keccak x.a).getD k 0, 8 * x.a.height), ?_, h.inRange hhi⟩
  show _ ∈ fillWindows .keccak x.a
  rw [fillWindows_eq]
  exact List.mem_map.mpr ⟨_, getD_mem h.1, rfl⟩

/-- A task's facts survive a change of memory on the claim's stack. -/
theorem Ph.frame (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : Ph x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → scratchRet x.m0 x.S a) (hdf : d'.df = false) : Ph x g d' := by
  obtain ⟨hB, hT, ⟨σ, hc⟩, hdone, -⟩ := h
  refine ⟨hB, hT, ⟨σ, hc.frame hx hk hs fun a h ↦ .inl (hW a h)⟩, fun c p hp ↦ ?_, hdf⟩
  rw [hs p fun h ↦ hx.noJ p (hW p h) (hx.col_J (inWords_col hp (Nat.min_le_right _ _)))]
  exact hdone c p hp

/-- The frame's top. -/
theorem Ok.frTop (hx : Ok x) : 8 ≤ x.fr.toNat ∧ x.fr.toNat + 51488 ≤ 2 ^ 64 := by
  have h := hx.frameNoWrap
  have h0 := (hx.frameByte (i := 0) (by decide)).1
  rw [BitVec.add_zero] at h0
  unfold NoWrap at h
  have := hx.fr_toNat
  omega

/-- Frame offset `o` from the frame's region base. -/
theorem Ok.frOff (hx : Ok x) {o : Nat} (ho : o < 51496) :
    (x.fr - 8#64 + BitVec.ofNat 64 o).toNat = x.fr.toNat - 8 + o := by
  have := hx.frTop
  have e8 : (x.fr - 8#64).toNat = x.fr.toNat - 8 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]; rfl
  rw [ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (by omega), e8]

/-- A byte of the claim's stack, from its place. -/
theorem Ok.stackAt (hx : Ok x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat) (h2 : p.toNat < x.rsp0.toNat + 8) :
    scratchRet x.m0 x.S p ∧ (x.m0.dmem.get? p).isSome := by
  have hs := hx.stackOf h1 h2
  exact ⟨hs, isSome_of_not_unm (hx.stackOff hs).2.1⟩

/-- **The callee's stack**: with RSP the frame less `8`, `Sb` bytes below and the return address
are on the claim's stack; the bytes below RSP are the outer stack. -/
theorem Ok.callee (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) (hk : Kept x.m0.dmem m1.dmem) :
    StackOk m1 x.Sb ∧ (∀ a, scratchRet m1 x.Sb a → scratchRet x.m0 x.S a) ∧
      (∀ a, scratch m1 x.Sb a → InRange x.lo (x.fr - 8#64 - x.lo).toNat a) := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  have ht := hx.frTop
  unfold StackOk at hst
  have e8 : (x.fr - 8#64).toNat = x.fr.toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have eS : (x.fr - 8#64 - BitVec.ofNat 64 x.Sb).toNat = x.fr.toNat - 8 - x.Sb := by
    rw [BitVec.toNat_sub, e8, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
  have eL : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    rw [BitVec.toNat_sub, e8]; simp only [Ctx.rsp0] at *; omega
  have inr : ∀ a, scratchRet m1 x.Sb a → x.fr.toNat - 8 - x.Sb ≤ a.toNat ∧ a.toNat < x.fr.toNat := by
    intro a h
    simp only [scratchRet, InRange, hr] at h
    rw [BitVec.toNat_sub, eS] at h
    have := a.isLt
    simp only [Ctx.rsp0] at *
    omega
  refine ⟨⟨by rw [hr, e8]; simp only [Ctx.rsp0] at *; omega, by rw [hr, e8]; omega, fun i hi ↦ ?_⟩,
    fun a h ↦ (hx.stackAt (by have := inr a h; simp only [Ctx.rsp0] at *; omega)
      (by have := inr a h; simp only [Ctx.rsp0] at *; omega)).1, fun a h ↦ ?_⟩
  · have hin : scratchRet m1 x.Sb (rspOf m1 - BitVec.ofNat 64 x.Sb + BitVec.ofNat 64 i) := by
      simp only [scratchRet, InRange]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    have := inr _ hin
    exact hk _ (hx.stackAt (p := rspOf m1 - BitVec.ofNat 64 x.Sb + BitVec.ofNat 64 i)
      (by simp only [Ctx.rsp0] at *; omega) (by simp only [Ctx.rsp0] at *; omega)).2
  · have hs : scratchRet m1 x.Sb a := by simp only [scratch, scratchRet, InRange] at h ⊢; omega
    have := inr a hs
    have h' : a.toNat < x.fr.toNat - 8 := by
      simp only [scratch, InRange, hr] at h
      rw [BitVec.toNat_sub, eS] at h
      have := a.isLt
      omega
    simp only [InRange]
    rw [eL, BitVec.toNat_sub]
    have := a.isLt
    simp only [Ctx.rsp0] at *
    omega

/-- **What a callee does at a call from a cut from the head on**: memory changed in its ranges
`clim` and its stack (outer memory), the mapped memory and the callee-saved registers kept. -/
theorem Ok.callEffH (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH A P g st)
    (hborn : A.born = []) {st1 st2 : MachineState} (hr : rspOf st1.data = x.fr - 8#64)
    {clim : List (Nat × Nat × Nat)} {W : BitVec 64 → Prop}
    (hk1 : Kept x.m0.dmem st1.data.dmem)
    (hframe : SameOutside st1.data.dmem st2.data.dmem (fun a ↦ W a ∨ scratch st1.data x.Sb a))
    (hWc : ∀ a, W a → InLim (A.envAt k g st.data) clim a) (hk : Kept st1.data.dmem st2.data.dmem)
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p clim (scratch st1.data x.Sb) st1.data st2.data := by
  have rc : ∀ a, scratch st1.data x.Sb a → x.Out a := fun a h ↦ .inl ((hx.callee hr hk1).2.2 a h)
  exact ⟨hframe.mono fun a h ↦ h.elim (fun h ↦ .inl (hWc a h)) fun h ↦ .inr (.inl h),
    fun a h ↦ .inl (rc a h), fun r b n hb i hi h ↦
      hA.outer r b n hb (by rw [hborn]; exact List.not_mem_nil) i hi (rc _ h), hk, hsv⟩

omit [Host] in
/-- The block's rows: `min 32 (height - 32 t)`, as the code computes it. -/
theorem rows_eval {h s : Nat} (hh : h < 2 ^ 64) (hs : s < h) :
    (if (!(BitVec.ofNat 64 h - BitVec.ofNat 64 s).ult 32#64) = true then 32#64
      else BitVec.ofNat 64 h - BitVec.ofNat 64 s).toNat = min 32 (h - s) := by
  have e : (BitVec.ofNat 64 h - BitVec.ofNat 64 s).toNat = h - s := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  split
  · rename_i hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, BitVec.ult, decide_eq_false_iff_not, e] at hc
    show 32 = _
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · rename_i hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, BitVec.ult, Bool.not_eq_false, decide_eq_true_eq, e] at hc
    rw [e]
    simp only [BitVec.toNat_ofNat] at hc
    omega

/-- The head's facts under other ghosts that agree from `20` to `31`. -/
theorem Ph.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : Ph x g d)
    (e : ∀ j, 20 ≤ j → j < 32 → g' j = g j) : Ph x g' d := by
  obtain ⟨⟨f20, f21, f22, f23, f24, f25⟩, ⟨t1, t2, t3, t4, t5, t6, t7⟩, hrt, hdone, hdf⟩ := h
  have e26 := e 26 (by decide) (by decide)
  unfold FrameG at f20
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrt, ?_, hdf⟩
  all_goals first
    | (show g' 20 = _; rw [e 20 (by decide) (by decide)]; exact f20)
    | (rw [e 21 (by decide) (by decide)]; exact f21)
    | (rw [e 22 (by decide) (by decide)]; exact f22)
    | (rw [e 23 (by decide) (by decide)]; exact f23)
    | (rw [e 24 (by decide) (by decide)]; exact f24)
    | (rw [e 25 (by decide) (by decide)]; exact f25)
    | (rw [e26]; exact t1)
    | (rw [e26]; exact t2)
    | (rw [e26, e 27 (by decide) (by decide)]; exact t3)
    | (rw [e26, e 28 (by decide) (by decide)]; exact t4)
    | (rw [e26, e 29 (by decide) (by decide)]; exact t5)
    | (rw [e26, e 30 (by decide) (by decide)]; exact t6)
    | (rw [e26, e 31 (by decide) (by decide)]; exact t7)
    | (rw [e26]; exact hdone)

/-- **The padding's copy**: from the head, `memcpy` of the padding block into the frame's buffer. -/
theorem head_step (hp : Placed code k) (hx : Ok x) (hmc : MemcpySpec x.Sb) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH head (Ph x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out NoH c78 (P78 x) g' st' ∧ g' 26 = g 26) st := by
  have hP := hA.p
  obtain ⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩ := hP
  have h17 := g17_of hA
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wHead ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := head.envAt k g st.data
  obtain ⟨b4, b5, -, r4, r0⟩ := base_rsH (k := k) (g := g) (d := st.data) (c := head) rfl
  have hdL : ∀ (l : List (Nat × Nat × Nat)), (∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 56) ∨ (q.1 = 4 ∧ q.2.2 ≤ 51496)) →
      ∀ a, InLim env l a → scratchRet x.m0 x.S a := fun l hl a h ↦
    (dirtyH hx (c := head) rfl f20 h17 hl h).1
  have hd : ∀ a, InLim env head.dirty a → scratchRet x.m0 x.S a := hdL _ (fun q hq ↦ by
    simp only [head, base, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨rfl, le_rfl⟩)
  have hW := hm.sameOutside_within hA.wf (lim := limR) chk_head.1
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, hrsp, hrdi, hrsi, hrdx, hok⟩ := chk_head
  have frameIn : ∀ i < 51496, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have hft := hx.frTop
  have hr : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [b4, f20, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdst : reg st1.data .rdi = x.fr - 8#64 + BitVec.ofNat 64 16400 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show env.base 4 + BitVec.ofInt 64 16400 = _
    rw [b4, f20]; rfl
  have hsrc : reg st1.data .rsi = x.y.pad := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]; exact f22
  have hn : (reg st1.data .rdx).toNat = 35072 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hrdx]; rfl
  have hpadR : (x.y.pad, 35072) ∈ fillEnvRegions .keccak x.y := by
    have := pad_mem (x := x); rw [keccakN_eq] at this; exact this
  have padB : ∀ i < 35072, ¬ x.Out (x.y.pad + BitVec.ofNat 64 i) ∧
      ¬ scratchRet x.m0 x.S (x.y.pad + BitVec.ofNat 64 i) ∧ ¬ Unm x.m0 (x.y.pad + BitVec.ofNat 64 i) ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines (x.y.pad + BitVec.ofNat 64 i) := fun i hi ↦
    hx.envByte (envRegions_of hpadR hi)
  have padNW : NoWrap x.y.pad 35072 := hx.inv.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hpadR)
  have dstB : ∀ i, x.fr - 8#64 + BitVec.ofNat 64 16400 + BitVec.ofNat 64 i =
      x.fr - 8#64 + BitVec.ofNat 64 (16400 + i) := fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have dstS : ∀ i < 35072, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 16400 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [dstB i]; exact frameIn _ (by omega)
  obtain ⟨hstk, -, -⟩ := hx.callee hr hk1
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data x.Sb ∧ st1.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, hstk.2.1, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstk, hm.df.trans hdf⟩
    · rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hk1 _ (isSome_of_not_unm (hx.stackOff (frameIn i (by omega))).2.1)
    · rw [hdst, hn]; intro i hi
      exact hk1 _ (isSome_of_not_unm (hx.stackOff (dstS i hi)).2.1)
    · rw [hsrc, hn]; intro i hi; exact hk1 _ (isSome_of_not_unm (padB i hi).2.2.1)
    · rw [hdst, hn]; unfold NoWrap; rw [hx.frOff (by decide)]; omega
    · rw [hsrc, hn]; exact padNW
    · rw [hdst, hsrc, hn]
      exact apart_stack (x := x) (by decide) (by decide) dstS fun j hj ↦ (padB j hj).2.1
    · rw [hdst, hn, hr]; unfold Apart
      right
      have h1 := hx.frOff (o := 16400) (by decide)
      have h0 := hx.frOff (o := 0) (by decide)
      rw [BitVec.add_zero] at h0
      omega
  refine (At2.call hA hm hpc (B := c78) hmc hPc rfl (σ := σ78) (res := []) (resM := []) (p := 7)
    (lim := limR) (clim := [(4, 0, 8), (4, 16400, 51472)]) (cp := []) (Rc := scratch st1.data x.Sb)
    hok fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono fun st2 h ↦ ⟨_, h, rfl⟩
  have hsrcM : Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat := hPc.1.2.2.1
  have hsc : ∀ i < (reg st1.data .rdx).toNat,
      ¬ scratch st1.data x.Sb (reg st1.data .rdi + BitVec.ofNat 64 i) := fun i hi h ↦ by
    rw [hn] at hi
    have h' := (hx.callee hr hk1).2.2 _ h
    rw [hdst] at h'
    exact (hx.frameByte (i := 16400 + i) (by omega)).2.2 (by rw [← dstB]; exact h')
  obtain ⟨hcp, hso, hkp, hsv⟩ := Copied.of_memcpy hpost hsrcM hsc
  rw [hdst, hsrc, hn] at hcp
  rw [hdst, hn] at hso
  have hE4 : (head.envAt k g st.data).regions[4]? = some (x.fr - 8#64, 51496) := by rw [r4, f20]
  refine ⟨hx.callEffH hA rfl hr hk1 hso (fun a h ↦ ⟨(4, 16400, 51472), by simp, _, _, hE4, ?_, ?_⟩) hkp hsv,
    (fun c hc ↦ by cases hc), fresh2_none (by decide), ?_, ?_, ?_, ?_⟩
  · have h1 := hx.frOff (o := 16400) (by decide)
    have h0 := hx.frOff (o := 0) (by decide)
    rw [BitVec.add_zero] at h0
    dsimp only
    rw [h0]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h1]; omega), h1] at h
    omega
  · have h1 := hx.frOff (o := 16400) (by decide)
    have h0 := hx.frOff (o := 0) (by decide)
    rw [BitVec.add_zero] at h0
    dsimp only
    rw [h0]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h1]; omega), h1] at h
    omega
  · intro q hq
    simp only [c78, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl
  · intro q hq
    simp only [c78, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show gC σ78 [] [] env st2.data 20 = _ from f20) (by decide) (by decide)
  · exact fun a h ↦ (covered_cov (gC_gok σ78 [] [] env st2.data) (by decide +kernel)
      (H' := NoH (gC σ78 [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h)
  · -- the facts after the copy
    have hg : ∀ j, 20 ≤ j → j < 32 → gC σ78 [] [] env st2.data j = g j := by
      intro j h1 h2
      interval_cases j <;> rfl
    have hs02 : SameOutside st.data.dmem st2.data.dmem
        (fun a ↦ InLim env limR a ∨ (InRange (x.fr - 8#64 + BitVec.ofNat 64 16400) 35072 a ∨
          ProverAsm.Runtime.scratch st1.data x.Sb a)) := hW.trans hso
    have hstk2 : ∀ a, (InLim env limR a ∨ (InRange (x.fr - 8#64 + BitVec.ofNat 64 16400) 35072 a ∨
        ProverAsm.Runtime.scratch st1.data x.Sb a)) → scratchRet x.m0 x.S a := by
      rintro a (h | h | h)
      · exact hdL limR (fun q hq ↦ by
          simp only [limR, List.mem_singleton] at hq; subst hq; exact .inr ⟨rfl, by decide⟩) a h
      · have h1 := hx.frOff (o := 16400) (by decide)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h1]; omega), h1] at h
        obtain ⟨i, hi, rfl⟩ := addr_of_range (b := x.fr - 8#64) (n := 51496) (a := a)
          (by have h0 := hx.frOff (o := 0) (by decide); rw [BitVec.add_zero] at h0; rw [h0]; omega)
          (by have h0 := hx.frOff (o := 0) (by decide); rw [BitVec.add_zero] at h0; rw [h0]; omega)
        exact frameIn i hi
      · exact (hx.callee hr hk1).2.1 a (by simp only [ProverAsm.Runtime.scratch, scratchRet, InRange] at h ⊢; omega)
    have hk02 : Kept st.data.dmem st2.data.dmem := (hm.kept_ro hA.wf).trans hkp
    have hh := hx.inv.1.2.2.2.2.2.1
    have hL : env.load 5 0 8 = BitVec.ofNat 64 x.a.height := by
      rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt (v := x.a.height)]
      show WordAt st.data.dmem (env.base 5 + BitVec.ofNat 64 0) 8 x.a.height
      rw [b5, f21]
      exact envWordSame hx hA hd hp_mem (o := 0) (by simp) (by rw [BitVec.add_zero]; exact wordAt_of_usizeAt hh)
    have t26 : 32 * (g 26).toNat < x.a.height := hx.task_lt ht.2.1
    refine ⟨(hA.p.frame hx hk02 hs02 hstk2 hdf2).congr hg, ⟨?_, ?_, ?_⟩, ?_⟩
    · show env.load 5 0 8 = _
      exact hL
    · have eL : leftE.eval env = BitVec.ofNat 64 x.a.height - BitVec.ofNat 64 (32 * (g 26).toNat) := by
        show (Sym.bin .sub .W64 (.load 5 0 8) (.bin .shl .W64 (.var 26) (.lit 5))).eval env = _
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
        rw [shiftCount5, shl5, ← hL]
        rfl
      show ((Sym.ite (SBool.cmp .ult .W64 leftE (.lit 32)).not (.lit 32) leftE).eval env).toNat = _
      rw [hg 26 (by decide) (by decide)]
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, eL]
      exact rows_eval hh.1 t26
    · show (Sym.bin .shl .W64 (.var 26) (.lit 5)).eval env = _
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [shiftCount5, hg 26 (by decide) (by decide)]
      exact shl5 _
    · -- the padding block in the buffer
      have hbuf : x.fr - 8#64 + BitVec.ofNat 64 16400 = bufA x := by
        apply BitVec.eq_of_toNat_eq
        rw [hx.frOff (by decide), BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      intro c hc
      have hc' : c < 137 := keccakN_eq ▸ hc
      have hks := hx.inv.1.2.2.2.2.2.2.2.2.2.1 c hc
      simp only [padBuf, Vector.getElem_ofFn, Vector.toList_replicate]
      have hlen : ((List.replicate runRows (TableKind.keccak.padding.getD c 0)).flatMap
          LeanVM.Parameters.K.toBytes).length = 256 := by rw [length_ksBytes]; simp [runRows]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simp only [List.length_replicate]
        unfold NoWrap
        rw [← hbuf, BitVec.add_assoc, ← BitVec.ofNat_add, hx.frOff (by unfold runRows; omega)]
        unfold runRows; omega
      · rw [hlen] at hi
        have e1 : bufA x + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i =
            x.fr - 8#64 + BitVec.ofNat 64 16400 + BitVec.ofNat 64 (256 * c + i) := by
          rw [← hbuf, BitVec.add_assoc, ← BitVec.ofNat_add]; unfold runRows; congr 2
        rw [e1, hcp (256 * c + i) (by omega)]
        have hpb := padB (256 * c + i) (by omega)
        rw [hW _ fun h ↦ hpb.2.1 (hdL limR (fun q hq ↦ by
          simp only [limR, List.mem_singleton] at hq; subst hq; exact .inr ⟨rfl, by decide⟩) _ h)]
        show st.data.dmem.get? _ = _
        rw [readSame hx hA hd (envRegions_of hpadR (by omega))]
        have := hks.2 i (by rw [hlen]; exact hi)
        rw [show x.y.pad + BitVec.ofNat 64 (256 * c + i) =
          ProverAsm.Statement.Commit.off x.y.pad (8 * runRows * c) + BitVec.ofNat 64 i by
            unfold ProverAsm.Statement.Commit.off runRows
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
        exact this

omit [Host] in
/-- A buffer survives a change of memory off it. -/
theorem BufAt.frame {d d' : DataMem} {b : BitVec 64} {buf : ProverAsm.Model.Witness.Tables.Buf 137}
    (h : BufAt d b buf) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ c < 137, ∀ i < 256, ¬ W (b + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i)) :
    BufAt d' b buf := fun c hc ↦
  ksAt_agree (h c hc) fun i hi ↦ hs _ (hW c hc i (by simpa [runRows] using hi))

/-- **After the padding's copy**: the trace rows' count and `32 t` stored, to the block's piece. -/
theorem c78_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c78 (P78 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out NoH c82 (P82 x) g' st' ∧ g' 26 = g 26) st := by
  obtain ⟨hph, hrows, hbuf⟩ := hA.p
  obtain ⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩ := hph
  have h17 := g17_of hA
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w78 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c78.envAt k g st.data
  obtain ⟨b4, -, b6, r4, r0⟩ := base_rsH (k := k) (g := g) (d := st.data) (c := c78) rfl
  have hdL : ∀ (l : List (Nat × Nat × Nat)), (∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 56) ∨ (q.1 = 4 ∧ q.2.2 ≤ 51496)) →
      ∀ a, InLim env l a → scratchRet x.m0 x.S a := fun l hl a h ↦
    (dirtyH hx (c := c78) rfl f20 h17 hl h).1
  have hd : ∀ a, InLim env c78.dirty a → scratchRet x.m0 x.S a := hdL _ (fun q hq ↦ by
    simp only [c78, base, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨rfl, le_rfl⟩)
  have hW := hm.sameOutside_within hA.wf (lim := lim672) chk_78.1
  have hWs : ∀ a, InLim env lim672 a → scratchRet x.m0 x.S a := hdL _ (fun q hq ↦ by
    simp only [lim672, List.mem_singleton] at hq; subst hq; exact .inr ⟨rfl, by decide⟩)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hg : ∀ j, j ≠ 35 → gOf σ82 env j = g j := fun j hj ↦ by
    show (sv σ82 j).eval env = g j
    simp only [sv, σ82, List.lookup, show (j == 35) = false from by simpa using hj, Option.getD_none]
    rfl
  have hrows' := hx.inv.1.2.2.2.2.2.2.1
  have hR : env.load 6 0 8 = BitVec.ofNat 64 (fillRows .keccak x.a.trace) := by
    rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt (v := fillRows .keccak x.a.trace)]
    show WordAt st.data.dmem (env.base 6 + BitVec.ofNat 64 0) 8 _
    rw [b6, f23]
    exact envWordSame hx hA hd np_mem (o := 0) (by simp) (by rw [BitVec.add_zero]; exact wordAt_of_usizeAt hrows')
  refine .done _ ⟨_, hA.next hm hpc (B := c82) (σ := σ82) (p := 7) (lim := lim672) chk_78.2
    (fresh2_none (by decide)) ?_ ?_ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
    ⟨⟨(hA.p.1.frame hx hk hW hWs (hm.df.trans hdf)).congr fun j h1 h2 ↦ hg j (by omega), ?_, ?_⟩, hR⟩,
    hg 26 (by decide)⟩
  · intro q hq
    simp only [c82, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] <;> rfl
  · intro q hq
    simp only [c82, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show gOf σ82 env 20 = _ from f20) (by decide) (by decide)
  · obtain ⟨r32, r33, r34⟩ := hrows
    exact ⟨by rw [hg 32 (by decide)]; exact r32, by rw [hg 33 (by decide), hg 26 (by decide)]; exact r33,
      by rw [hg 34 (by decide), hg 26 (by decide)]; exact r34⟩
  · refine BufAt.frame hbuf hW fun c hc i hi h ↦ ?_
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    simp only [lim672, List.mem_singleton] at hq
    subst hq
    rw [r4, f20] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have hft := hx.frTop
    have e : bufA x + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i =
        x.fr - 8#64 + BitVec.ofNat 64 (16400 + 256 * c + i) := by
      have hc' : c < 137 := keccakN_eq ▸ hc
      have eb : bufA x = x.fr - 8#64 + BitVec.ofNat 64 16400 := by
        apply BitVec.eq_of_toNat_eq
        rw [hx.frOff (by decide), bufA, ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of (i := 16392) (by omega)]
        omega
      rw [eb, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      unfold runRows
      congr 2
      omega
    have h0 := hx.frOff (o := 0) (by decide)
    rw [BitVec.add_zero] at h0
    have hc' : c < 137 := keccakN_eq ▸ hc
    simp only at h1 h2
    rw [e, hx.frOff (by omega), h0] at h1 h2
    omega

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
