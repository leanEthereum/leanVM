module

public import ProverAsm.Witness.X64.Tramp.Run.Pad

/-!
# `run`'s trampoline: the padding task by its contract

`padPre`: at `c749`, `PadSpec`'s precondition holds, for a callee's stack of `S'` bytes.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- A known word of a cut, as a word in memory. -/
theorem knownWord {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H c P g st (rtRel x.σ0.own)) {w : Write} (hw : w ∈ c.words) (hn : w.n = 8) :
    WordAt st.data.dmem ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8
      (w.v.eval (c.envAt k g st.data)).toNat :=
  wordAt_of_known fun i hi ↦ hA.m.known w hw i (hn ▸ hi)

/-- Bytes of consecutive words of the environment are off the claim's stack. -/
theorem Ok.wordsOffStack (hx : Ok x) {a : BitVec 64} {m : Nat}
    (h : ∀ o < m, ∃ v, (a + BitVec.ofNat 64 (8 * o), v) ∈ x.ws) {j : Nat} (hj : j < 8 * m) :
    ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 j) := by
  obtain ⟨v, hv⟩ := h (j / 8) (by omega)
  have e : a + BitVec.ofNat 64 j = (a + BitVec.ofNat 64 (8 * (j / 8))) + BitVec.ofNat 64 (j % 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [e]
  exact (hx.wordByte hv (Nat.mod_lt _ (by decide))).2.1

theorem padPre (hx : Ok x) {S' : Nat} (hS : S' = x.S') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c749 (P749 x) g st (rtRel x.σ0.own)) : PadPre S' st.data := by
  subst hS
  obtain ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hrt, hcol, hdf⟩, hwr⟩ := hA.p
  have hws := hx.wordsAtBase hA rfl rfl f20 fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h
  obtain ⟨σ, hrtσ, -, -, hown, -⟩ := hrt
  have hk : KeptOff x.σ0.own x.m0.dmem st.data.dmem := hA.kept.off
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have hrsp : rspOf st.data = x.fr := by
    rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 4 8) rfl]
    show g 20 + BitVec.ofInt 64 8 = _
    rw [f20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hrsi : reg st.data .rsi = x.c := by
    rw [show reg st.data .rsi = _ from hA.m.regs .rsi (.var 26) rfl]
    exact f26
  -- the frame's words the cut knows
  have fw : ∀ o, ∀ v : Sym, (⟨4, o + 8, 8, v⟩ : Write) ∈ c749.words →
      frameWord st.data o = (v.eval (c749.envAt k g st.data)).toNat := fun o v hw ↦ by
    have h := (knownWord hA hw rfl).2
    unfold frameWord
    rw [hrsp]
    rw [show (c749.envAt k g st.data).base 4 = g 20 from rfl, f20] at h
    rw [← h]
    congr 1
    rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have ht112 : frameWord st.data 112 = (g 25).toNat := fw 112 (.var 25) (by simp [c749, base])
  have h88 : frameWord st.data 88 = (BitVec.ofNat 64 (4096 * (g 25).toNat + 63)).toNat := by
    rw [fw 88 (.var 29) (by simp [c749, base, loopWords])]
    exact congrArg BitVec.toNat ht.2.2.1
  have h96 : frameWord st.data 96 = (0#64 - BitVec.ofNat 64 (4096 * (g 25).toNat)).toNat := by
    rw [fw 96 (.var 30) (by simp [c749, base, loopWords])]
    exact congrArg BitVec.toNat ht.2.2.2.1
  have hgot := (hrtσ.2.2.1 "memcpy" (by decide))
  -- bytes of the claim's stack, the column, the padding, the GOT slot
  have stk : ∀ a : BitVec 64, x.lo.toNat ≤ a.toNat → a.toNat < x.rsp0.toNat + 8 →
      scratchRet x.m0 x.S a := fun a h1 h2 ↦ hx.stackOf h1 h2
  have colB : ∀ i < 8 * (x.slots * x.n), ¬ scratchRet x.m0 x.S (x.col + BitVec.ofNat 64 i) ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines (x.col + BitVec.ofNat 64 i) := fun i hi ↦
    hx.colOff _ (inRange_add hi)
  have padB : ∀ i < 8 * x.padLen, ¬ scratchRet x.m0 x.S (x.pad + BitVec.ofNat 64 i) ∧
      OffRt x.σ0 x.T x.tbs x.off x.lines (x.pad + BitVec.ofNat 64 i) := fun i hi ↦
    hx.padOff _ (inRange_add hi)
  have gotB : ∀ i < 8, ¬ scratchRet x.m0 x.S (gotAddr "memcpy" + BitVec.ofNat 64 i) :=
    fun i hi h ↦ hx.gotOffStack (by decide) hi h rfl
  -- the frame and the stack below it
  have frB : ∀ (lo n : Nat), x.lo.toNat ≤ (x.fr - BitVec.ofNat 64 lo).toNat →
      lo ≤ x.fr.toNat → x.fr.toNat - lo + n ≤ x.rsp0.toNat + 8 → ∀ i < n,
      scratchRet x.m0 x.S (x.fr - BitVec.ofNat 64 lo + BitVec.ofNat 64 i) :=
    fun lo n h0 h1 h2 i hi ↦ by
      have e : (x.fr - BitVec.ofNat 64 lo).toNat = x.fr.toNat - lo := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
          BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by have := x.fr.isLt; omega)]
      apply stk
      · rw [toNat_add_ofNat _ _ (by rw [e]; simp only [Ctx.rsp0] at *; omega)]; omega
      · rw [toNat_add_ofNat _ _ (by rw [e]; simp only [Ctx.rsp0] at *; omega)]; omega
  have hS' := hx.big
  have hc8 : ∀ o, o < 7 → (x.c + BitVec.ofNat 64 (8 * o)).toNat = x.c.toNat + 8 * o := fun o ho ↦
    toNat_add_ofNat _ _ (by have := hx.closure; unfold NoWrap at this; omega)
  refine ⟨x.c.toNat, x.pd.toNat, x.pad.toNat, x.padLen, x.cp.toNat, x.col.toNat, x.n, x.slots, ?_⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ht112, hrsp]
  have fr8 := hfr.2.1
  have hlt0 : x.rsp0.toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hlo' : x.lo.toNat + x.S' + 8 ≤ x.fr.toNat - 8 := hfr.2.2.2
  have frS : ∀ i < 1312, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := fun i hi ↦ by
    apply stk <;> rw [toNat_add_ofNat _ _ (by omega)] <;> omega
  have below : ∀ (n : Nat), n ≤ x.S' + 16 → ∀ i < n,
      scratchRet x.m0 x.S (x.fr - BitVec.ofNat 64 (x.S' + 8) + BitVec.ofNat 64 i) :=
    fun n hn ↦ frB (x.S' + 8) n (by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by omega)
      (by omega)
  have frame8 : ∀ i < 1320, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have offGot : ∀ p, OffRt x.σ0 x.T x.tbs x.off x.lines p → ∀ i < 8,
      gotAddr "memcpy" + BitVec.ofNat 64 i ≠ p := fun p hp i hi e ↦
    hp.2.1 "memcpy" (by decide) i hi (inRange_one.mpr e)
  have w48 := hws (x.c + 48#64, x.pd.toNat) (by simp [Ctx.ws, runWords])
  have wpd := hws (x.pd, x.pad.toNat) (by simp [Ctx.ws, runWords])
  have wpd8 := hws (x.pd + 8#64, x.padLen) (by simp [Ctx.ws, runWords])
  have w40 := hws (x.c + 40#64, x.cp.toNat) (by simp [Ctx.ws, runWords])
  have wcp := hws (x.cp, x.col.toNat) (by simp [Ctx.ws, runWords])
  have wcp8 := hws (x.cp + 8#64, x.n) (by simp [Ctx.ws, runWords])
  have wcp16 := hws (x.cp + 16#64, x.slots) (by simp [Ctx.ws, runWords])
  have hFr : FrameOk st.data := by
    refine ⟨by rw [hrsp]; exact hfr.1, by rw [hrsp]; exact fun i hi ↦ hk _ (hx.stackOff (frS i hi)).1 (hx.stackMapped (frS i hi)),
      by rw [hrsp]; unfold NoWrap frameBytes; omega⟩
  refine ⟨hrsi, w48, wpd, wpd8, w40, wcp, wcp8, wcp16, hFr, ?_, ?_, ?_, ?_,
    fun i hi ↦ hk _ (hx.colOff _ (inRange_at hi)).2.1 (hx.colMapped i hi), hx.colNoWrap, fun i hi ↦ hk _ (hx.padOff _ (inRange_at hi)).2.1 (hx.padMapped i hi),
    hx.padNoWrap, hx.colPad, ?_, ⟨fun l hl ↦ ?_, by simp⟩, ?_,
    hx.pdNoWrap, hx.cpNoWrap, ?_, ?_, ?_, hdf⟩
  · refine ⟨by rw [hrsp]; unfold padStack; omega, ?_⟩
    rw [hrsp]
    intro i hi
    exact hk _ (hx.stackOff (below (x.S' + 8) (by omega) i hi)).1 (hx.stackMapped (below (x.S' + 8) (by omega) i hi))
  · rw [h88, BitVec.toNat_ofNat]
  · rw [h96, BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp
  · have := ht.2.1
    have := hx.stopLe
    have := hx.hn
    omega
  · intro p hp
    unfold FrameAndBelow at hp
    rw [hrsp] at hp
    have hb : (x.fr - BitVec.ofNat 64 (padStack x.S')).toNat = x.fr.toNat - (x.S' + 8) := by
      unfold padStack
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hle : x.fr.toNat + 1312 ≤ 2 ^ 64 := by omega
    have hS8 : x.S' + 8 ≤ x.fr.toNat := by omega
    have hnw : (x.fr - BitVec.ofNat 64 (padStack x.S')).toNat + (padStack x.S' + frameBytes) ≤
        2 ^ 64 := by
      rw [hb]
      have e : padStack x.S' + frameBytes = x.S' + 8 + 1312 := rfl
      rw [e]
      exact Nat.le_trans (Nat.le_of_eq (by omega)) hle
    have hp' := (inRange_iff hnw).mp hp
    rw [hb] at hp'
    have hs : scratchRet x.m0 x.S p := stk p (by omega) (by unfold padStack frameBytes at hp'; omega)
    exact ⟨fun h ↦ (hx.colOff p h).1 hs, fun h ↦ (hx.padOff p h).1 hs⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨bytesAt_of_word hgot.1, hgot.2.1, ?_, fun a ha ↦ ?_⟩
    · rw [hrsp]
      exact apart_of_ne (by decide) (by unfold padStack; omega) fun i hi j hj e ↦
        gotB i hi (e ▸ below (x.S' + 16) (by omega) j (by unfold padStack at hj; omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · have h0 : 0 < 8 * (x.slots * x.n) := by
          have := hx.slotsPos; have := hx.hn; have := hx.stopLe; have := hx.claim
          have : 0 < x.slots * x.n := Nat.mul_pos (by omega) (by omega)
          omega
        exact apart_of_ne (by decide) h0 fun i hi j hj ↦ offGot _ (colB j hj).2 i hi
      · have h0 : 0 < 8 * x.padLen := by have := hx.slotsPos; have := hx.padLen_eq; omega
        exact apart_of_ne (by decide) h0 fun i hi j hj ↦ offGot _ (padB j hj).2 i hi
      · exact apart_of_ne (by decide) (by show 0 < 1312; decide) fun i hi j hj e ↦
          gotB i hi (e ▸ frS j hj)
  · unfold NoWrap
    have := hx.closure
    unfold NoWrap at this
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 (8 * 5) from rfl, hc8 5 (by decide)]
    omega
  · exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      hx.wordsOffStack (a := x.c + 40#64) (m := 2) (fun o ho ↦ by
        match o, ho with
        | 0, _ => exact ⟨x.cp.toNat, by simp [Ctx.ws, runWords]⟩
        | 1, _ => exact ⟨x.pd.toNat, by rw [BitVec.add_assoc]; simp [Ctx.ws, runWords]⟩)
        hi (e ▸ frame8 j hj)
  · exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      hx.wordsOffStack (a := x.pd) (m := 2) (fun o ho ↦ by
        match o, ho with
        | 0, _ => exact ⟨x.pad.toNat, by simp [Ctx.ws, runWords]⟩
        | 1, _ => exact ⟨x.padLen, by simp [Ctx.ws, runWords]⟩) hi (e ▸ frame8 j hj)
  · exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      hx.wordsOffStack (a := x.cp) (m := 3) (fun o ho ↦ by
        match o, ho with
        | 0, _ => exact ⟨x.col.toNat, by simp [Ctx.ws, runWords]⟩
        | 1, _ => exact ⟨x.n, by simp [Ctx.ws, runWords]⟩
        | 2, _ => exact ⟨x.slots, by simp [Ctx.ws, runWords]⟩) hi (e ▸ frame8 j hj)

/-- The heap part after a task: the column's blocks of the claim's tasks up to the current one. -/
def H34 (x : Ctx) (g : Nat → BitVec 64) : BitVec 64 → Prop := x.Cols x.start ((g 25).toNat + 1)

/-- At a task's end (`c34`): the head's facts, the current task's block done. -/
def P34 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ RtNow x [] d.dmem ∧ ColDone x x.start ((g 25).toNat + 1) d.dmem ∧
    d.df = false

omit [Host] in
/-- Block `t`'s words of the column miss block `t'`'s. -/
theorem Ok.colBlock_disj [Kraken.Labels] (hx : Ok x) {t t' : Nat} (ht : t < x.nBlocks)
    (ht' : t' < x.nBlocks) (hne : t' ≠ t) {p : BitVec 64} (hp : ColBlock x.col x.n x.slots t p)
    {s i j : Nat} (hs : s < x.slots) (hi : i < 512) (hj : j < 8) :
    p ≠ x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t' + i)) + BitVec.ofNat 64 j := by
  rintro rfl
  obtain ⟨s0, hs0, hp⟩ := hp
  have hn := hx.hn
  have hnw := hx.colNoWrap
  unfold NoWrap at hnw
  have b1 : 8 * (s0 * x.n + 512 * t) + 4096 ≤ 8 * (x.slots * x.n) := by
    have : (s0 + 1) * x.n ≤ x.slots * x.n := Nat.mul_le_mul_right _ hs0
    rw [Nat.succ_mul] at this; omega
  have b2 : 8 * (s * x.n + 512 * t' + i) + j < 8 * (x.slots * x.n) := by
    have : (s + 1) * x.n ≤ x.slots * x.n := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at this; omega
  unfold InRange at hp
  have hA : (x.col + BitVec.ofNat 64 (8 * (s * x.n + 512 * t' + i)) + BitVec.ofNat 64 j).toNat =
      x.col.toNat + (8 * (s * x.n + 512 * t' + i) + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  have hB : (x.col + BitVec.ofNat 64 (8 * (s0 * x.n + 512 * t))).toNat =
      x.col.toNat + 8 * (s0 * x.n + 512 * t) := toNat_add_ofNat _ _ (by omega)
  rw [BitVec.toNat_sub, hA, hB] at hp
  have key : s0 * x.nBlocks + t = s * x.nBlocks + t' := by
    simp only [hn, Nat.mul_left_comm s0 512 x.nBlocks, Nat.mul_left_comm s 512 x.nBlocks]
      at hp b1 b2 hnw
    generalize s0 * x.nBlocks = A at hp b1 b2 ⊢
    generalize s * x.nBlocks = B at hp b1 b2 ⊢
    generalize x.slots * (512 * x.nBlocks) = C at hp b1 b2 hnw
    omega
  have := congrArg (· % x.nBlocks) key
  simp only [Nat.mul_comm s0, Nat.mul_comm s, Nat.mul_add_mod, Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt ht'] at this
  exact hne this.symm

/-- **A byte off the claim's stack, the column and the outer memory stays** at a cut from the head
on, as `Ok.wordsAtBase`. -/
theorem Ok.byteAtBase (hx : Ok x) {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs9)
    (hd : c.dirty = [(0, 0, 48), (4, 0, 1320)]) (h20 : g 20 = x.fr - 8#64)
    (hH : ∀ a, H g a → InRange x.col (8 * (x.slots * x.n)) a) {p : BitVec 64}
    (h1 : ¬ scratchRet x.m0 x.S p) (h2 : ¬ InRange x.col (8 * (x.slots * x.n)) p)
    (h3 : ¬ x.Out p) (h4 : (x.m0.dmem.get? p).isSome) :
    st.data.dmem.get? p = x.m0.dmem.get? p := by
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  refine hA.frame p fun h ↦ ?_
  rcases h with ⟨r, hr, b, sz, hb, hb1, hb2⟩ | h | h | h
  · rw [hd] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have : (c.regions g)[0]? = some (b, sz) := hb
      rw [Cut.regions_get, hrs] at this
      simp only [rs9, rs6, List.cons_append, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at this
      rw [← this.1, g17] at hb1 hb2
      exact h1 (hx.pushIn (lo := 0) (hi := 48) (by decide) hb1 hb2)
    · have : (c.regions g)[4]? = some (b, sz) := hb
      rw [Cut.regions_get, hrs] at this
      simp only [rs9, rs6] at this
      simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact h1 (hx.frameIn (b := b) (by rw [← this.1, h20]) (lo := 0) (hi := 1320) (by decide)
        hb1 hb2)
  · exact h2 (hH _ h)
  · exact h3 h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at h4
    cases h4

omit [Host] in
/-- A byte of a range is the range's base plus its offset. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    p = a + BitVec.ofNat 64 (p - a).toNat ∧ (p - a).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **The padding task by its contract**: from `c749`, `PadSpec` takes the machine to `c34` with
the task's block of the column the model's, or to a stop entry. -/
theorem pad_step (hx : Ok x) (hspec : PadSpec k x.S') {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c749 (P749 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g st' (rtRel x.σ0.own) ∨ AtStop st') st := by
  have hpre := padPre hx rfl hA
  obtain ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hrt, hcol, hdf⟩, hwr⟩ := hA.p
  have hws := hx.wordsAtBase hA rfl rfl f20 fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h
  have hst : st = ⟨st.data, Host.addrOf (k + 749)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (hspec st.data hpre).mono fun st' h ↦ h.imp (fun ⟨hpc, hpost⟩ ↦ ?_) id
  have hrsp : rspOf st.data = x.fr := by
    rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 4 8) rfl]
    show g 20 + BitVec.ofInt 64 8 = _
    rw [f20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  have hrsi : reg st.data .rsi = x.c := by
    rw [show reg st.data .rsi = _ from hA.m.regs .rsi (.var 26) rfl]
    exact f26
  have ht112 : frameWord st.data 112 = (g 25).toNat := by
    have h := (knownWord hA (w := ⟨4, 120, 8, .var 25⟩) (by simp [c749, base]) rfl).2
    rw [show (c749.envAt k g st.data).base 4 = g 20 from rfl, f20] at h
    refine Eq.trans ?_ h
    unfold frameWord
    rw [hrsp]
    congr 1
    rw [show (120 : Nat) = 112 + 8 from rfl, BitVec.ofNat_add,
      BitVec.add_comm (BitVec.ofNat 64 112), ← BitVec.add_assoc, BitVec.sub_add_cancel]
  obtain ⟨hrsp', hrbp', hdf', hcolw, hloop, hso, hkept⟩ := hpost x.c.toNat x.pd.toNat x.pad.toNat
    x.padLen x.cp.toNat x.col.toNat x.n x.slots
    (by simpa using hrsi) (by simpa using hws (x.c + 48#64, x.pd.toNat) (by simp [Ctx.ws, runWords]))
    (by simpa using hws (x.pd, x.pad.toNat) (by simp [Ctx.ws, runWords]))
    (by simpa using hws (x.pd + 8#64, x.padLen) (by simp [Ctx.ws, runWords]))
    (by simpa using hws (x.c + 40#64, x.cp.toNat) (by simp [Ctx.ws, runWords]))
    (by simpa using hws (x.cp, x.col.toNat) (by simp [Ctx.ws, runWords]))
    (by simpa using hws (x.cp + 8#64, x.n) (by simp [Ctx.ws, runWords]))
    (by simpa using hws (x.cp + 16#64, x.slots) (by simp [Ctx.ws, runWords]))
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ht112] at hcolw hso
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  have hlt0 : x.rsp0.toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hlo' : x.lo.toNat + x.S' + 8 ≤ x.fr.toNat - 8 := hfr.2.2.2
  have fr8 : x.fr.toNat + 1360 ≤ x.rsp0.toNat := hfr.2.1
  have hS8 : x.S' + 8 ≤ x.fr.toNat := by omega
  have hb : (x.fr - BitVec.ofNat 64 (padStack x.S')).toNat = x.fr.toNat - (x.S' + 8) := by
    unfold padStack
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : x.fr.toNat + 1312 ≤ 2 ^ 64 := by omega
  -- the bytes the padding task writes: in the claim's stack from `fr - S' - 8` to `fr + 1312`
  have fab : ∀ p, FrameAndBelow st.data (padStack x.S') p →
      x.fr.toNat - (x.S' + 8) ≤ p.toNat ∧ p.toNat < x.fr.toNat + 1312 := fun p hp ↦ by
    unfold FrameAndBelow at hp
    rw [hrsp] at hp
    have hnw : (x.fr - BitVec.ofNat 64 (padStack x.S')).toNat + (padStack x.S' + frameBytes) ≤
        2 ^ 64 := by
      rw [hb]
      have e : padStack x.S' + frameBytes = x.S' + 8 + 1312 := rfl
      rw [e]
      exact Nat.le_trans (Nat.le_of_eq (by omega)) hle
    have h := (inRange_iff hnw).mp hp
    rw [hb] at h
    have e : padStack x.S' + frameBytes = x.S' + 8 + 1312 := rfl
    rw [e] at h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [← Nat.add_assoc, Nat.sub_add_cancel hS8] at h2
    exact h2
  have fabS : ∀ p, FrameAndBelow st.data (padStack x.S') p → scratchRet x.m0 x.S p := fun p hp ↦
    hx.stackOf (by have := fab p hp; omega) (by have := fab p hp; omega)
  let LoopByte : BitVec 64 → Prop := fun p ↦
    ∃ o ∈ loopOffsets, ∃ i < 8, p = x.fr + BitVec.ofNat 64 o + BitVec.ofNat 64 i
  let W : BitVec 64 → Prop := fun p ↦
    (ColBlock x.col x.n x.slots (g 25).toNat p ∨ FrameAndBelow st.data (padStack x.S') p) ∧
      ¬ LoopByte p
  have frMapped : ∀ (d : MachineData), KeptOff x.σ0.own x.m0.dmem d.dmem → ∀ o ∈ loopOffsets,
      Mapped d.dmem (x.fr + BitVec.ofNat 64 o) 8 := fun d hd o ho i hi ↦ by
    have hol : o ≤ 152 := by simp [loopOffsets] at ho; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hd _ (hx.stackOff (hx.stackOf
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega))).1 (hx.stackMapped (hx.stackOf
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)))
  have hframe : SameOutside st.data.dmem st'.data.dmem W := fun p hp ↦ by
    by_cases hl : LoopByte p
    · obtain ⟨o, ho, i, hi, rfl⟩ := hl
      have he := hloop o ho
      unfold frameWord at he
      rw [hrsp', hrsp] at he
      exact byte_of_word_eq (frMapped _ hA.kept.off o ho)
        (frMapped _ (hA.kept.trans hkept).off o ho) he hi
    · exact hso p fun h ↦ hp ⟨h, hl⟩
  have tlt : (g 25).toNat < x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have notW_off : ∀ p, ¬ scratchRet x.m0 x.S p → ¬ InRange x.col (8 * (x.slots * x.n)) p →
      ¬ W p := fun p h1 h2 ⟨h, _⟩ ↦ h.elim (fun h ↦ h2 (hx.colBlock_in tlt h))
        (fun h ↦ h1 (fabS p h))
  have notW_push : ∀ j < 56, ¬ W (x.rsp0 - 48#64 + BitVec.ofNat 64 j) := fun j hj ⟨h, _⟩ ↦ by
    have hs := (hx.pushByte hj).2
    rcases h with h | h
    · exact (hx.colOff _ (hx.colBlock_in tlt h)).1 hs
    · have := fab _ h
      have e : (x.rsp0 - 48#64 + BitVec.ofNat 64 j).toNat = x.rsp0.toNat - 48 + j := by
        rw [toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
          BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      omega
  have g17 : g 17 = x.rsp0 - 48#64 := by
    have := hA.fixed.base
    simp only [Ctx.rsp0] at *
    rw [← this]; exact (BitVec.add_sub_cancel _ _).symm
  have g18 : g 18 = gotAddr "calloc" := hA.m.labels "calloc@GOTPCREL" 2 rfl
  have g19 : g 19 = gotAddr "free" := hA.m.labels "free@GOTPCREL" 3 rfl
  have notW_loop : ∀ o ∈ loopOffsets, ∀ i < 8,
      ¬ W (x.fr - 8#64 + BitVec.ofNat 64 (o + 8 + i)) := fun o ho i hi ⟨_, h⟩ ↦ h ⟨o, ho, i, hi, by
        rw [show o + 8 + i = 8 + (o + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc,
          BitVec.sub_add_cancel, BitVec.ofNat_add, BitVec.add_assoc]⟩
  have notW_got : ∀ l ∈ runtimeSyms, ∀ j < 8, ¬ W (gotAddr l + BitVec.ofNat 64 j) :=
    fun l hl j hj ↦ notW_off _ (fun h ↦ hx.gotOffStack hl hj h rfl)
      (fun h ↦ (hx.colOff _ h).2.2.1 l hl j hj (inRange_one.mpr rfl))
  have notW_word : ∀ q ∈ x.ws, ∀ j < 8, ¬ W (q.1 + BitVec.ofNat 64 j) := fun q hq j hj ↦
    notW_off _ (hx.wordByte hq hj).2.1 (hx.wordsCol q hq j hj)
  have notW_clos : ∀ j < 56, ¬ W (x.c + BitVec.ofNat 64 j) := fun j hj ↦ by
    obtain ⟨q, hq, i, hi, e⟩ := closureByte (x := x) hj
    rw [e]; exact notW_word q hq i hi
  refine At2.ofPiece (B := c34) (H' := H34 x) (P' := P34 x) hA hpc rfl rfl rfl (by decide)
    (fun a h ↦ by obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, h1, by omega, h3⟩)
    hkept hframe (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ ?_)
    (fun p hp ↦ by simp only [c34, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
                   rcases hp with rfl | rfl <;> rfl) (fun q hq ↦ ?_) (fun q hq ↦ ?_) rfl ?_
  · -- the writes: the task's block, the frame, the stack below it
    rcases ha.1 with h | h
    · exact .inr (.inl ⟨(g 25).toNat, ht.1, Nat.lt_succ_self _, h⟩)
    · have hf := fab a h
      by_cases h8 : x.fr.toNat - 8 ≤ a.toNat
      · refine .inl ⟨(4, 0, 1320), by decide, g 20, 1320, rfl, ?_, ?_⟩ <;>
          simp only [f20, BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
      · refine .inr (.inr (.inl (.inl ?_)))
        unfold InRange
        have e1 : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
          simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
        rw [e1, BitVec.toNat_sub]
        omega
  · simp only [c34, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf st'.data = _
      rw [hrsp']
      exact hA.m.regs .rsp _ rfl
    · show reg st'.data .rbp = _
      rw [hrbp']
      exact hA.m.regs .rbp _ rfl
  · have hmem : w ∈ c749.words := by
      show w ∈ (savedWords ++ gotWords2 ++ envWords ++ loopWords) ++ [_, _]
      have hw' : w ∈ (savedWords ++ gotWords2 ++ envWords ++ loopWords) ++ [_] := hw
      rcases List.mem_append.mp hw' with h | h
      · exact List.mem_append.mpr (.inl h)
      · exact List.mem_append.mpr (.inr (by simp at h ⊢; exact .inl h))
    refine ⟨hmem, ?_⟩
    simp only [c34, base, savedWords, gotWords2, envWords, loopWords,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have base0 : (c749.envAt k g st.data).base 0 = x.rsp0 - 48#64 := g17
    have base2 : (c749.envAt k g st.data).base 2 = gotAddr "calloc" := g18
    have base3 : (c749.envAt k g st.data).base 3 = gotAddr "free" := g19
    have base4 : (c749.envAt k g st.data).base 4 = x.fr - 8#64 := f20
    have base5 : (c749.envAt k g st.data).base 5 = x.c := f21
    have base8 : (c749.envAt k g st.data).base 8 = x.sl := f24
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, fun i hi ↦ ?_⟩ <;> dsimp only at hi ⊢
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base0]; exact notW_push _ (by omega)
    · rw [base2, Nat.zero_add]; exact notW_got _ (by decide) _ hi
    · rw [base3, Nat.zero_add]; exact notW_got _ (by decide) _ hi
    · rw [base5]; exact notW_clos _ (by omega)
    · rw [base5]; exact notW_clos _ (by omega)
    · rw [base5]; exact notW_clos _ (by omega)
    · rw [base8, Nat.zero_add]; exact notW_word _ sl_mem _ hi
    · rw [base4]; exact notW_loop 152 (by decide) i hi
    · rw [base4]; exact notW_loop 144 (by decide) i hi
    · rw [base4]; exact notW_loop 88 (by decide) i hi
    · rw [base4]; exact notW_loop 96 (by decide) i hi
    · rw [base4]; exact notW_loop 104 (by decide) i hi
    · rw [base4]; exact notW_loop 112 (by decide) i hi
  · simp only [c34, base, baseAliases, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show g 26 = g 21
      rw [f26, f21]
    all_goals rfl
  · simp only [c34, base, List.mem_singleton] at hq
    subst hq
    exact frameAlign_bv hx f20
  · have colByte : ∀ p, InRange x.col (8 * (x.slots * x.n)) p →
        ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 x.T x.tbs x.off x.lines p := fun p hp ↦ by
      refine ⟨(hx.colOff p hp).2.1, fun hu ↦ ?_, (hx.colOff p hp).2⟩
      obtain ⟨e, hj⟩ := eq_add_of_inRange hp
      have := hx.colMapped _ hj
      rw [← e] at this
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    refine ⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht,
      hrt.frame hkept hframe fun p ⟨hp, _⟩ ↦ hp.elim (fun h ↦ colByte p (hx.colBlock_in tlt h))
        fun h ↦ hx.stackOff (fabS p h), fun t' h1 h2 s' hs i hi ↦ ?_, hdf'⟩
    by_cases htt : t' = (g 25).toNat
    · subst htt
      have hpad := hcolw s' hs i hi
      -- the padding lanes' word at the cut is the entry's
      have hpw : WordAt st.data.dmem (x.pad + BitVec.ofNat 64 (8 * (512 * s' + i))) 8
          ((ProverAsm.Model.KeccakGkr.Witness.blockLanesInto x.shape.depth #[] none
            ⟨fun _ ↦ 0, fun _ ↦ 0⟩).col (s' * 512 + i)).toNat := by
        refine (hx.padVal s' hs i hi).of_agree fun j hj ↦ ?_
        have hin : InRange x.pad (8 * x.padLen)
            (x.pad + BitVec.ofNat 64 (8 * (512 * s' + i)) + BitVec.ofNat 64 j) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_add (by have := hx.padLen_eq; omega)
        have hoff := hx.padOff _ hin
        have hnc : ¬ InRange x.col (8 * (x.slots * x.n))
            (x.pad + BitVec.ofNat 64 (8 * (512 * s' + i)) + BitVec.ofNat 64 j) := fun hc ↦ by
          obtain ⟨e1, j1⟩ := eq_add_of_inRange hc
          obtain ⟨e2, j2⟩ := eq_add_of_inRange hin
          have hcp := hx.colPad
          have hnw1 := hx.colNoWrap
          have hnw2 := hx.padNoWrap
          unfold Apart at hcp
          unfold NoWrap at hnw1 hnw2
          have a1 := (inRange_iff hnw1).mp hc
          have a2 := (inRange_iff hnw2).mp hin
          omega
        refine hx.byteAtBase hA rfl rfl f20 (fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h)
          hoff.1 hnc ?_ ?_
        · rintro (h | h | ⟨t, -, ht', h⟩)
          · exact hoff.1 (hx.outLow h)
          · exact hoff.2.1 h
          · exact hnc (hx.colBlock_in (by have := hx.stopLe; omega) h)
        · obtain ⟨e, hj'⟩ := eq_add_of_inRange hin
          rw [e]
          exact hx.padMapped _ hj'
      rw [hpw.2] at hpad
      have hv := ProverAsm.Witness.X64.Tramp.pad_word (shape := x.shape) hx.valid
        (inputs := decodeInputs x.inp x.nInputs x.m0.dmem) (g := (g 25).toNat) (s := s') (i := i)
        (by rw [← hx.nBlocks_eq]; exact tlt)
        (by simp only [decodeInputs, Array.size_ofFn]; rw [← hx.written_eq]; exact hwr)
        (by rw [← hx.slots_eq]; exact hs) hi ⟨fun _ ↦ 0, fun _ ↦ 0⟩ (fun _ ↦ 0) 0 (fun _ ↦ 0)
      rw [hv, ← hx.n_eq, ← Nat.add_assoc] at hpad
      exact hpad
    · have hlt : t' < (g 25).toNat := by omega
      refine WordAt.of_sameOutside (hcol t' h1 hlt s' hs i hi) hframe fun j hj _ ⟨hw, _⟩ ↦ ?_
      rcases hw with hw | hw
      · exact hx.colBlock_disj tlt (by omega) htt hw hs hi hj rfl
      · exact (hx.colOff _ (hx.colWord_in (by omega) hs hi hj)).1 (fabS _ hw)

end

end

end ProverAsm.Witness.X64.Tramp.Run
