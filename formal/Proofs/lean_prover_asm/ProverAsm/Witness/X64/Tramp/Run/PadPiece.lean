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
    (hA : At2 k m0 fsz Out H c P g st) {w : Write} (hw : w ∈ c.words) (hn : w.n = 8) :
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
    (hA : At2 k x.m0 48 x.Out (Hh x) c749 (P749 x) g st) : PadPre S' st.data := by
  subst hS
  obtain ⟨⟨⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩, ht, hrt, hcol, hdf⟩, hwr⟩ := hA.p
  have hws := hx.wordsAtBase hA rfl rfl f20 fun a h ↦ hx.cols_in (Nat.le_of_lt ht.2.1) h
  obtain ⟨σ, hrtσ, -, -, hown⟩ := hrt
  have hk : Kept x.m0.dmem st.data.dmem := hA.kept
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
    refine ⟨by rw [hrsp]; exact hfr.1, by rw [hrsp]; exact fun i hi ↦ hk _ (hx.stackMapped (frS i hi)),
      by rw [hrsp]; unfold NoWrap frameBytes; omega⟩
  refine ⟨hrsi, w48, wpd, wpd8, w40, wcp, wcp8, wcp16, hFr, ?_, ?_, ?_, ?_,
    fun i hi ↦ hk _ (hx.colMapped i hi), hx.colNoWrap, fun i hi ↦ hk _ (hx.padMapped i hi),
    hx.padNoWrap, hx.colPad, ?_, ⟨fun l hl ↦ ?_, by simp⟩, ?_,
    hx.pdNoWrap, hx.cpNoWrap, ?_, ?_, ?_, hdf⟩
  · refine ⟨by rw [hrsp]; unfold padStack; omega, ?_⟩
    rw [hrsp]
    intro i hi
    exact hk _ (hx.stackMapped (below (x.S' + 8) (by omega) i hi))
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

end

end

end ProverAsm.Witness.X64.Tramp.Run
