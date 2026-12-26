module

public import ProverX64V3Clmul.Shim.Calls
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the drop loops' facts and their end

`LF`: the facts at the cuts of the two drop loops (the first after the proof's bytes are copied,
`st = false`; the second with a status, `st = true`), with the blocks `todo` still to give back.

- `dropped_final`: after the program's drop, the return (`Final`);
- `wfreed_step`: the program's drop (`ProgramDropSpec`);
- `done_step`: `free` of the witness's buffer.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- **The facts at the drop loops' cuts**: the runtime with the blocks `todo` to give back, the
direction flag clear, the witness's `Vec` (ghosts 21, 24, 25) and the program's bytes (100 to 126)
the run's, the output's words (66, 67) and the status (29, or `0` in the first loop) and the
buffer's bytes `W`'s. -/
structure LF [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (st : Bool) (todo : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rt : Rt c todo r.dh d.dmem
  df : d.df = false
  wptr : g 21 = BitVec.ofNat 64 r.wptr
  wlen : g 24 = BitVec.ofNat 64 r.wlen
  wcap : g 25 = BitVec.ofNat 64 r.wcap
  prog : ∀ i < 216, r.pbytes.getD i 0 = byteOf (g (100 + i / 8)) (i % 8)
  len : g 66 = BitVec.ofNat 64 (r.W C c x).length
  fpc : g 67 = BitVec.ofNat 64 (r.W C c x).faultPc
  lt : (r.W C c x).length < 2 ^ 64 ∧ (r.W C c x).faultPc < 2 ^ 64
  status : if st then (g 29).toNat % 2 ^ 32 = (r.W C c x).status else (r.W C c x).status = 0
  bytes : ∀ bs, (r.W C c x).bytes = some bs → bs.length ≤ c.cap ∧ BytesAt d.dmem c.buf bs

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **After the program's drop, the first loop**: the return, status `0`. -/
theorem dropped_final1 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) {g : Nat → BitVec 64}
    {st : MachineState} {todo : List HeapBlock}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lDropped L1 false) (LF C c x r false todo) g st (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) st := by
  refine At2.walk hp hA wDropped1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  refine exit_final he hr hA rfl rfl rfl (by decide) hm hA.p.df hpc (by heavy_decide) hA.p.len
    hA.p.fpc hA.p.lt ?_ fun bs h ↦ (hA.p.bytes bs h).2
  have hs := hA.p.status
  simp only [Bool.false_eq_true, ite_false] at hs
  rw [hs]
  show (st'.data.regs.get64 .rax).toNat % 2 ^ 32 = 0
  rw [hm.regs .rax (.lit 0) (by heavy_decide)]
  rfl

/-- **After the program's drop, the second loop**: the return, the status at `28(%rsp)`. -/
theorem dropped_final2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) {g : Nat → BitVec 64}
    {st : MachineState} {todo : List HeapBlock}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lDropped L2 true) (LF C c x r true todo) g st (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) st := by
  refine At2.walk hp hA wDropped2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  refine exit_final he hr hA rfl rfl rfl (by decide) hm hA.p.df hpc (by heavy_decide) hA.p.len
    hA.p.fpc hA.p.lt ?_ fun bs h ↦ (hA.p.bytes bs h).2
  have hs := hA.p.status
  simp only [ite_true] at hs
  rw [← hs]
  show (st'.data.regs.get64 .rax).toNat % 2 ^ 32 = _
  rw [hm.regs .rax (.un .trunc .W32 (.var 29)) (by heavy_decide)]
  show (ext .W32 (low .W32 (g 29))).toNat % 2 ^ 32 = _
  simp [ext, low, BitVec.toNat_setWidth]

/-- **The frame's known words**: the bytes at the frame's offset `off + i` of a cut whose words
are ghosts `g0, g0 + 1, …` from `off`. -/
theorem frame_words {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g s (rtRel c.σ₀.own))
    {off g0 n : Nat} (hw : ∀ w ∈ wordsOf off g0 n, w ∈ A.words) {i : Nat} (hi : i < 8 * n) :
    s.data.dmem.get? (c.base + BitVec.ofNat 64 (off + i)) =
      some (byteOf (g (g0 + i / 8)) (i % 8)) := by
  have hmem : (⟨0, off + 8 * (i / 8), 8, .var (g0 + i / 8)⟩ : Write) ∈ wordsOf off g0 n := by
    simp only [wordsOf, List.mem_map, List.mem_range]
    exact ⟨i / 8, by omega, rfl⟩
  have := hA.m.known _ (hw _ hmem) (i % 8) (by simp only; omega)
  have hb : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 hA0 hA.fixed s.data _)
  simp only at this
  rw [hb, show off + 8 * (i / 8) + i % 8 = off + i by omega] at this
  exact this

/-- **The program's bytes** at `416(%rsp)` of a cut of the drop loops, in a state that agrees with
it there. -/
theorem prog_at {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {todo : List HeapBlock} {st : Bool}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A (LF C c x r st todo) g s (rtRel c.σ₀.own)) (hr : RunOk PR c x r)
    (hw : ∀ w ∈ progW, w ∈ A.words) {d : DataMem}
    (hd : ∀ i < 216, d.get? (c.base + BitVec.ofNat 64 (424 + i)) =
      s.data.dmem.get? (c.base + BitVec.ofNat 64 (424 + i))) :
    BytesAt d (c.base + BitVec.ofNat 64 424) r.pbytes := by
  intro i hi
  rw [hr.pbytes] at hi
  rw [addr_add, hd i hi, frame_words hA0 hA hw (by omega), ← hA.p.prog i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hr.pbytes ▸ hi)]

omit [Host] in
/-- The program's words are every drop loop cut's. -/
theorem progW_lw (st : Bool) : ∀ w ∈ progW, w ∈ lw st := by
  cases st <;> decide

omit [Host] in
theorem progW_mk (st : Bool) {i : Nat} {regs : List (Reg64 × Sym)}
    {aliases : List (Sym × Nat × Int)} {extra : List (Nat × Nat)} {bounds : List (Sym × Nat)}
    {ret : Nat} : ∀ w ∈ progW, w ∈ (mk i regs (lw st) aliases extra bounds ret).words :=
  fun w hw ↦ List.mem_append_right _ (progW_lw st w hw)

/-- A leaf's register holding a frame pointer. -/
theorem leaf_ptr0 {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {g : Nat → BitVec 64} (hfx : Fixed c.m0 frameSize g) {d : MachineData} {S : SState}
    {d1 : MachineData} (hm : Match (A.envAt c.k g d) S d1) {r : Reg64} {o : Nat}
    (h : S.reg r = some (.ptr 0 (o : Int))) : d1.regs.get64 r = c.base + BitVec.ofNat 64 o := by
  rw [hm.regs r _ h]
  exact eval_ptr (base0 hA0 hfx d _) o

omit [Host] in
theorem apart_nat {R F S B J : Nat} (hb : B = R - F) (hr : F + S ≤ R)
    (hh : R - F - S + (S + F + 8) ≤ J ∨ J + 64 ≤ R - F - S) (hF : F = 912 := by rfl) :
    B + 424 + 216 ≤ J ∨ J + 64 ≤ B + 424 := by
  omega

/-- A byte of the stack, the callees' to the return address, is not fresh. -/
theorem stack_not_fresh (he : EntryHyp c x R) {a : BitVec 64}
    (h : InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) a) : ¬ c.Fresh a := by
  have := he.rsp
  have hs := stack_toNat he
  obtain ⟨j, hj, rfl⟩ := inRange_exists (by unfold NoWrap; omega) h
  obtain ⟨h1, h2⟩ := stack_byte he hj
  exact Ctx.not_fresh h1 h2

/-- The hint map drop's jump table is apart from the stack. -/
theorem hjt_stack (he : EntryHyp c x R) :
    (c.base - BitVec.ofNat 64 c.S).toNat + (c.S + frameSize + 8) ≤ c.hjt.toNat ∨
      c.hjt.toNat + 64 ≤ (c.base - BitVec.ofNat 64 c.S).toNat :=
  he.hintsJtApart _ objs_stack

/-- The hint map drop's jump table's bytes are held. -/
theorem hjt_held (he : EntryHyp c x R) {i : Nat} (hi : i < 64) :
    c.Held (c.hjt + BitVec.ofNat 64 i) := by
  have hap := hjt_stack he
  have hnw : NoWrap c.hjt 64 := he.hintsJt.2.1
  refine ⟨he.hintsJt.1 i hi, he.hintsJtOwn i hi, fun hB ↦ ?_⟩
  have := he.rsp
  have hs := stack_toNat he
  unfold Ctx.Below at hB
  unfold NoWrap at hnw
  rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega)] at hB
  rw [hs] at hap
  omega

/-- **The hint map drop's jump table's bytes** at a cut past `start`, after a leaf that writes the
frame's first `8` bytes, are the entry's. -/
theorem hjt_kept (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s1 : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own))
    (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) [(0, 0, 8)] a →
      s1.data.dmem.get? a = s.data.dmem.get? a) {i : Nat} (hi : i < 64) :
    s1.data.dmem.get? (c.hjt + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.hjt + BitVec.ofNat 64 i) := by
  have hap := hjt_stack he
  have hnw : NoWrap c.hjt 64 := he.hintsJt.2.1
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  unfold NoWrap at hnw
  have ht := toNat_add_ofNat c.hjt i (by omega)
  have hapB := he.hintsJtApart (c.buf, c.cap) (by simp [Ctx.objs])
  have hapO := he.hintsJtApart (c.outp, 32) (by simp [Ctx.objs])
  have hnwB : NoWrap c.buf c.cap := he.noWrap (c.buf, c.cap) (by simp [Ctx.objs])
  have hnwO : NoWrap c.outp 32 := he.noWrap (c.outp, 32) (by simp [Ctx.objs])
  unfold Apart at hapB hapO
  unfold NoWrap at hnwB hnwO
  simp only at hapB hapO
  rw [hsame _ fun ⟨q, hq, b', sz, hb', h1, h2⟩ ↦ by
    simp only [List.mem_singleton] at hq
    subst hq
    dsimp only at hb' h1 h2
    have h0 : (A.envAt c.k g s.data).regions[0]? = some (c.base, frameSize + 8) :=
      base0 hA0 hA.fixed s.data _
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    rw [hs] at hap
    omega]
  refine hA.frame _ fun h ↦ ?_
  rcases h with ⟨q, hq, b', sz, hb', h1, h2⟩ | h | (h | h | h) | h
  · rw [hdirty] at hq
    simp only [dirty0, List.mem_cons, List.mem_nil_iff, or_false] at hq
    have h0 : (A.envAt c.k g s.data).regions[0]? = some (c.base, frameSize + 8) :=
      base0 hA0 hA.fixed s.data _
    have hr2 : (A.envAt c.k g s.data).regions[2]? = some (c.outp, 32) := base2 hA2 hA.fixed s.data _
    rcases hq with rfl | rfl <;> dsimp only at hb' h1 h2
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      rw [hs] at hap
      omega
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      omega
  · exact h
  · exact he.hintsJtOwn i hi h
  · unfold Ctx.Below at h
    rw [inRange_iff (by rw [hs]; omega), hs] at h
    rw [hs] at hap
    omega
  · rw [inRange_iff (by omega)] at h
    omega
  · have : (c.m0.dmem.get? (c.hjt + BitVec.ofNat 64 i)).isSome := he.hintsJt.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- `HintsJtAt` in memory that agrees with it on the table's bytes. -/
theorem hintsJtAt_congr {d d' : DataMem} (h : HintsJtAt d)
    (hag : ∀ i < 64, d'.get? ((Kraken.label! hintsJtLabel).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! hintsJtLabel).toBitVec + BitVec.ofNat 64 i)) : HintsJtAt d' := by
  obtain ⟨hm, hnw, hj⟩ := h
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact hm i hi, hnw, fun j hjl ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := hj j hjl
  refine ⟨v, fun i hi ↦ ?_, hv⟩
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, hag _ (by omega), ← addr_add]
  exact hb i (by simpa using hi)

/-- **The program's drop**: from `lWfreed`'s leaf at the call of the drop glue, its contract
(`ProgramDropSpec`), to `lDropped`, the runtime with nothing left to give back. -/
theorem wfreed_call (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hdrop : ProgramDropSpec PR c.rt c.S) {L : LoopIdx} {st : Bool} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lWfreed L st) (LF C c x r st r.bl) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lWfreed L st).envAt c.k g s.data) S s1.data)
    (hpc : Stop.Ok ((lWfreed L st).envAt c.k g s.data) c.k s1 (.call dropProgramLabel L.dropped))
    (hdi : (lDropped L st).i = L.dropped)
    (hw : writesWithin S [(0, 0, 8)] = true) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hrdi : S.reg .rdi = some (.ptr 0 424))
    (hok : callOk2 [] [] [] (lWfreed L st) (lDropped L st) 6 S [(0, 0, 8)] [] [] = true)
    (hcv : ((lWfreed L st).dirty ++ [(0, 0, 8)] ++ []).all
      (covered [] (exOf [] []) (lWfreed L st) (lDropped L st)) = true) :
    Eventually (step1 Host.exe) (fun s2 ↦ ∃ g', At2 c.k c.m0 frameSize c.Out NoH (lDropped L st)
      (LF C c x r st []) g' s2 (rtRel c.σ₀.own)) s1 := by
  have hA0 : (lWfreed L st).rs[0]? = some (17, frameSize + 8) := rfl
  have hrs : (lWfreed L st).rs.take 6 = baseRs := rfl
  have hfs : frameSize = 912 := rfl
  have h0 : ((lWfreed L st).envAt c.k g s.data).regions[0]? = some (c.base, frameSize + 8) :=
    base0 hA0 hA.fixed s.data _
  obtain ⟨hrt1, hk1, hsame⟩ := leaf_rt he hrs hA hm hw (by rfl) hA.p.rt
  obtain ⟨σ, hn1, ht1⟩ := hrt1
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm hrsp
  have hrdi1 : reg s1.data .rdi = c.base + BitVec.ofNat 64 424 := leaf_ptr0 hA0 hA.fixed hm hrdi
  have hdf1 : s1.data.df = false := hm.df.trans hA.p.df
  -- Outside the call's return address the leaf keeps the cut's memory.
  have hkeep : ∀ i, 8 ≤ i → i < frameSize + 8 →
      s1.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun i h1 h2 ↦ hsame _ fun ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      dsimp only at hb hlo hhi
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have := he.rsp
      have hb := Ctx.base_toNat he
      rw [toNat_add_ofNat _ _ (by omega)] at hhi
      omega
  have hblive : ∀ b ∈ r.bl, b ∈ σ.live := fun b hb ↦ (ht1.2 b (by simpa using hb)).1
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hhap := hjt_stack he
  rw [hs] at hhap
  have hnwJ : NoWrap c.hjt 64 := he.hintsJt.2.1
  unfold NoWrap at hnwJ
  have hrdiT : (c.base + BitVec.ofNat 64 424).toNat = c.base.toNat + 424 :=
    toNat_add_ofNat _ _ (by omega)
  -- The frame's bytes from `424`, and the callees' stack with the return address, are the stack's.
  have hinS : ∀ a, (InRange (c.base + BitVec.ofNat 64 424) 216 a ∨ scratchRet s1.data c.S a) →
      InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) a := by
    intro a h
    rw [inRange_iff (by rw [hs]; omega), hs]
    rcases h with h | h
    · rw [inRange_iff (by rw [hrdiT]; omega), hrdiT] at h
      omega
    · unfold scratchRet at h
      rw [hrsp1, inRange_iff (by rw [hs]; omega), hs] at h
      omega
  have hpre : ProgramDropPre PR c.rt c.S σ r.program r.bl s1.data := by
    refine ⟨rtpre_of he hn1 hk1 hrsp1, hdf1, ?_, ht1.1, hblive, ?_,
      hintsJtAt_congr he.hintsJt fun i hi ↦ hjt_kept he rfl rfl rfl hA hsame hi, ?_, ?_,
      he.hintsJtGot, ?_⟩
    · rw [hrdi1]
      refine hr.programAt
        (prog_at hA0 hA hr (progW_mk st) fun i hi ↦ hkeep _ (by omega) (by omega))
        fun b hb i hi ↦ (ht1.2 b (by simpa using hb)).2.2.1 i hi
    · rw [hrdi1]
      intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact callerObj_frame he hn1 hk1 hrsp1 (by decide) (by decide) (by decide) _
          (List.mem_singleton_self _)
      · refine ⟨fun i hi ↦ hk1.getRt (he.hintsJtOwn i hi) (he.hintsJt.1 i hi), he.hintsJt.2.1,
          fun i hi ↦ ⟨fun h ↦ (hjt_held he hi).not_fresh (hn1.2.2.2 _ h), fun h ↦ ?_⟩⟩
        simp only at hi
        have := hinS _ (.inr h)
        rw [← Ctx.hjt.eq_1 c] at this
        rw [inRange_iff (by rw [hs]; omega), hs, toNat_add_ofNat c.hjt i (by omega)] at this
        omega
    · rw [hrdi1, ← Ctx.hjt.eq_1 c]
      unfold Apart
      rw [hrdiT]
      exact apart_nat hb he.rsp.1 hhap
    · rw [hrdi1]
      intro l hl i hi h
      exact he.gotApart _ objs_stack l hl i hi (hinS _ (.inl h))
    · intro b hb i hi
      have hf : c.Fresh (b.1 + BitVec.ofNat 64 i) := (ht1.2 b (by simpa using hb)).2.1 i hi
      rw [hrdi1]
      refine ⟨fun h ↦ stack_not_fresh he (hinS _ (.inl h)) hf, fun h ↦ ?_,
        fun h ↦ stack_not_fresh he (hinS _ (.inr h)) hf⟩
      rw [← Ctx.hjt.eq_1 c] at h
      obtain ⟨j, hj, he'⟩ := inRange_exists (show NoWrap c.hjt 64 from hnwJ) h
      exact (hjt_held he hj).not_fresh (he' ▸ hf)
  have hg' : ∀ d j, gC [] [] [] ((lWfreed L st).envAt c.k g s.data) d j = g j := fun _ _ ↦ rfl
  refine Eventually.mono (At2.call hA hm hpc (hdrop σ r.program r.bl) hpre hdi (σ := [])
    (res := []) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := Rc c σ (fun a ↦ ∃ b ∈ r.bl, InRange b.1 b.2 a) s1.data) hok ?_) fun s2 h ↦ ⟨_, h⟩
  intro s2 ⟨⟨σ', hpost⟩, hdf2⟩
  have hfreshG : ∀ a, (∃ b ∈ r.bl, InRange b.1 b.2 a) → c.Fresh a := fun a ⟨b, hb, hin⟩ ↦ by
    obtain ⟨hl, hf, -⟩ := ht1.2 b (by simpa using hb)
    obtain ⟨j, hj, rfl⟩ := inRange_exists (hn1.2.1.2.2 b hl).2.1 hin
    exact hf j hj
  refine ⟨callEff_rt_give he hrs rfl hA hpost hn1.2.2.2 hk1 hrsp1 (fun a h ↦ .inr h) hfreshG (fun _ h ↦ h)
      (fun r b n h6 hr ↦ absurd (regions_lt hr) (by simp [lWfreed, lAfter, mk, baseRs]; omega)),
    fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by simp [lDropped, lAfter, mk, baseRs]),
    fun _ hq ↦ (List.not_mem_nil hq).elim, fun _ hq ↦ (List.not_mem_nil hq).elim,
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv (h.elim id False.elim)),
    ?_⟩
  have hp := hA.p
  have hrtn := rtNow_post hpost hn1.2.2.2 hk1 fun a _ h _ _ ↦ hfreshG a h
  refine ⟨⟨σ', hrtn, List.nodup_nil, fun b hb ↦ by cases hb⟩, hdf2, hp.wptr, hp.wlen, hp.wcap,
    hp.prog, hp.len, hp.fpc, hp.lt, hp.status, fun bs hbs ↦ ?_⟩
  obtain ⟨hlen, hb⟩ := hp.bytes bs hbs
  refine ⟨hlen, buf_post he hpost hn1.2.2.2 hk1 hrsp1 (fun i hi hG ↦ ?_) hlen
    (buf_leaf he hrs hA.fixed (by rfl) hsame hlen hb)⟩
  exact (steady_buf' he hi).calm.1 (hfreshG _ hG)

/-- **The first loop's program drop**, then the return. -/
theorem wfreed_final1 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k)
    (hdrop : ProgramDropSpec PR c.rt c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lWfreed L1 false) (LF C c x r false r.bl) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  refine At2.walk hp hA wWfreed1 ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact (wfreed_call he hr hdrop hA hm hpc rfl (by heavy_decide) (by heavy_decide)
    (by heavy_decide) (by heavy_decide) (by heavy_decide)).bind fun _ ⟨_, h⟩ ↦
      dropped_final1 he hr hp h

/-- **The second loop's program drop**, then the return. -/
theorem wfreed_final2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k)
    (hdrop : ProgramDropSpec PR c.rt c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lWfreed L2 true) (LF C c x r true r.bl) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  refine At2.walk hp hA wWfreed2 ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact (wfreed_call he hr hdrop hA hm hpc rfl (by heavy_decide) (by heavy_decide)
    (by heavy_decide) (by heavy_decide) (by heavy_decide)).bind fun _ ⟨_, h⟩ ↦
      dropped_final2 he hr hp h

end

end

end ProverX64V3Clmul.Shim
