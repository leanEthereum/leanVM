module

public import ProverX64V3Clmul.Shim.Copy
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: the call of `cpu::prove`

`QCall`: the facts before the call (`callProve`): the run's blocks to give back as `start` left
them, the program's copy (ghosts `100` on), the witness's `Vec`, the public input's words (`60` on)
and the rate (`23`), the rate and the buffer checked. The helpers for `cpu::prove`'s precondition there (`prog_at'`,
`frame_field`, `witness_frame`, `callerObjs_frame`) and for `PF` past it (`word_eq`,
`resultAt_congr`, `resM13`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- **Before `cpu::prove`**: the run's blocks as `start` left them, the ghosts, the public input's
words, the rate below `2 ^ 32` and the buffer checked. -/
structure QCall [Kraken.Labels] (c : Ctx) (x : Input) (r : Run) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  rt : Rt c (r.elems 0 ++ r.wb ++ r.bl) r.dh d.dmem
  df : d.df = false
  gw : GW r 0 0 g
  rate : x.rho < 2 ^ 32
  g23 : g 23 = BitVec.ofNat 64 x.rho
  buf : ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0)
  outp : g 22 = c.outp
  pub : ∀ j < 6, (g (60 + j)).toNat = (publicInputWords x.input).getD j 0

/-- A mapped word is the word `wordOf` reads. -/
theorem word_eq {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (wordOf d a 8) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    LibcWitness.wordOf_eq_ofBytes]

/-- A word's bytes: `byteOf` of the word `wordOf` reads. -/
theorem byteOf_wordOf {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 (wordOf d a 8)) i) := by
  rw [← word_eq hmap]
  exact get?_of_word hmap hi

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The program's bytes** at `416(%rsp)` of a cut whose words include the program's, its ghosts
`GW`'s. -/
theorem prog_at' {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g s)
    (hr : RunOk PR c x r) {L F : Nat} (hgw : GW r L F g) (hw : ∀ w ∈ progW, w ∈ A.words) :
    BytesAt s.data.dmem (c.base + BitVec.ofNat 64 424) r.pbytes := by
  intro i hi
  rw [hr.pbytes] at hi
  rw [addr_add, frame_words hA0 hA hw (by omega), ← hgw.prog i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hr.pbytes ▸ hi)]

/-- **The frame's word** from the frame's offset `off + 8 j` of a cut whose words are ghosts
`g0, g0 + 1, …` from `off`: `fieldOf` reads the ghost. -/
theorem frame_field {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g s)
    {off g0 n : Nat} (hw : ∀ w ∈ wordsOf off g0 n, w ∈ A.words) {j : Nat} (hj : j < n) :
    fieldOf s.data.dmem (c.base + BitVec.ofNat 64 off) j = (g (g0 + j)).toNat := by
  have hb : ∀ i < 8, s.data.dmem.get? (c.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * j) +
      BitVec.ofNat 64 i) = some (byteOf (g (g0 + j)) i) := fun i hi ↦ by
    rw [addr_add, addr_add, frame_words hA0 hA hw (by omega)]
    congr 3 <;> omega
  unfold fieldOf
  have hw' := LibcWitness.wordAt_of_byteOf (d := s.data.dmem)
    (a := c.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * j)) (x := g (g0 + j))
    fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [hb i hi]
      simp
  exact hw'.2

/-- The witness's elements, as `start` left them, in memory that agrees on their bytes and blocks. -/
theorem witness_frame (hr : RunOk PR c x r) {d : DataMem}
    (hd : ∀ b ∈ r.elems 0 ++ r.wb, ∀ i < b.2,
      d.get? (b.1 + BitVec.ofNat 64 i) = r.dh.get? (b.1 + BitVec.ofNat 64 i)) :
    SliceAt 48 8 PR.witnessElem d r.wptr r.program.decoded.witness := by
  obtain ⟨h0, h8, hlen, hel⟩ := hr.witness
  refine ⟨h0, h8, hlen, fun i hi ↦ PR.witnessElem_frame (hel i hi) (fun t ht ↦ ?_) fun b hb t ht ↦ ?_⟩
  · have hi' : i < r.wlen := by rw [hr.wlen]; exact hi
    have hwb : r.wblk ∈ r.elems 0 ++ r.wb := by simp [Run.wb_eq (hr.wcap_ne hi')]
    obtain ⟨he, hlt⟩ := elem_in hr hi' ht
    have := hd _ hwb _ hlt
    rwa [show BitVec.ofNat 64 (r.wptr + 48 * i) = r.elem i by simp [Run.elem, BitVec.ofNat_add],
      he]
  · have hi' : i < r.wlen := by rw [hr.wlen]; exact hi
    refine hd b ?_ t ht
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simp [List.mem_range'_1]; omega, ?_⟩)
    rwa [show BitVec.ofNat 64 r.wptr + BitVec.ofNat 64 (48 * i) = BitVec.ofNat 64 (r.wptr + 48 * i)
      by simp [BitVec.ofNat_add]]

/-- **A list of the frame's ranges as a callee's objects.** -/
theorem callerObjs_frame (he : EntryHyp c x R) {σ : RtState} {d : MachineData}
    (hn : RtNow c σ d.dmem) (hk : Kept c.m0.dmem d.dmem) (hrsp : rspOf d = c.base)
    {L : List (BitVec 64 × Nat)}
    (hL : ∀ q ∈ L, ∃ o n, q = (c.base + BitVec.ofNat 64 o, n) ∧ 8 ≤ o ∧ 0 < n ∧ o + n ≤ frameSize + 8) :
    CallerObjs σ d c.S L := fun q hq ↦ by
  obtain ⟨o, n, rfl, h1, h2, h3⟩ := hL q hq
  exact callerObj_frame he hn hk hrsp h1 h2 h3 _ (List.mem_singleton_self _)

/-- `ResultAt` reads the result's first 13 words. -/
theorem resultAt_congr {T : Types} {pcOf : T.ExecError → Nat}
    {faultOf : T.ExecError → ProverAsm.Model.Execute.Fault} {f f' : Nat → Nat} {d : DataMem}
    {res : Except (ProveError T) (List UInt8)} {bl : List HeapBlock} (hf : ∀ k < 13, f' k = f k)
    (h : ResultAt pcOf faultOf f d res bl) : ResultAt pcOf faultOf f' d res bl := by
  match res, h with
  | .ok bs, h =>
    simp only [ResultAt] at h ⊢
    rwa [hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega)]
  | .error (.invalidRate _), h =>
    simp only [ResultAt] at h ⊢
    rwa [hf 0 (by omega)]
  | .error (.execution e), h =>
    simp only [ResultAt] at h ⊢
    rwa [hf 0 (by omega), hf 1 (by omega), hf 3 (by omega), hf 4 (by omega), hf 5 (by omega),
      hf 12 (by omega)]
  | .error (.unconstrainedReads _), h =>
    simp only [ResultAt] at h ⊢
    rwa [hf 0 (by omega), hf 1 (by omega), hf 2 (by omega)]
  | .error (.witnessOutOfRange _), h =>
    simp only [ResultAt] at h ⊢
    rwa [hf 0 (by omega)]
  | .error .grindFailed, h =>
    simp only [ResultAt] at h ⊢
    rwa [hf 0 (by omega)]

/-- The result's words as `cpu::prove`'s call's memory results. -/
def resM13 : List (Nat × Nat × Nat) := (List.range 13).map fun k ↦ (0, 48 + 8 * k, 70 + k)

theorem resM13_find {k : Nat} (hk : k < 13) :
    resM13.find? (fun q ↦ q.2.2 == 70 + k) = some (0, 48 + 8 * k, 70 + k) := by
  interval_cases k <;> rfl

theorem resM13_none {j : Nat} (hj : j < 70 ∨ 83 ≤ j) : resM13.find? (fun q ↦ q.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [resM13, List.mem_map, List.mem_range] at hq
  obtain ⟨k, hk, rfl⟩ := hq
  simp only [beq_iff_eq]
  omega

/-- A byte the runtime owned at `σ` or that was not data memory in `d`, the entry's data memory
kept until `d`, is fresh. -/
theorem fresh_of_new {σ : RtState} {d : DataMem} (hn : RtNow c σ d) (hk : Kept c.m0.dmem d)
    {a : BitVec 64} (h : σ.own a ∨ (d.get? a).isNone) : c.Fresh a := by
  rcases h with h | h
  · exact hn.2.2.2 a h
  · refine .inr ?_
    unfold Unm
    cases h0 : c.m0.dmem.get? a with
    | none => rfl
    | some _ =>
      have := hk a (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- **The blocks to give back after a call that hands out `bl`** (`Owned` since `d1`, the runtime
at `σ` then): `bl` then the old ones `old`, live at `σ'`, as in the memory `d2` after the call. -/
theorem todo_owned {σ σ' : RtState} {old bl : List HeapBlock} {dh : DataMem} {d1 : MachineData}
    {d2 : DataMem} (hn : RtNow c σ d1.dmem) (hk : Kept c.m0.dmem d1.dmem)
    (ht : TodoOk c σ old dh d1.dmem) (hO : Owned σ d1 σ' bl) (hold : ∀ b ∈ old, b ∈ σ'.live) :
    TodoOk c σ' (bl ++ old) d2 d2 := by
  refine ⟨List.nodup_append.mpr ⟨hO.1, ht.1, fun b hb b' hb' he ↦ ?_⟩, fun b hb ↦ ?_⟩
  · subst he
    obtain ⟨hpos, -, hnew⟩ := hO.2 b hb
    obtain ⟨hl, -, -⟩ := ht.2 b hb'
    rcases hnew 0 hpos with h | h
    · exact hn.2.1.1 b hl 0 hpos h
    · have := (hn.2.1.2.2 b hl).1 0 hpos
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨-, hl, hnew⟩ := hO.2 b hb
      exact ⟨hl, fun i hi ↦ fresh_of_new hn hk (hnew i hi), fun _ _ ↦ rfl⟩
    · exact ⟨hold b hb, (ht.2 b hb).2.1, fun _ _ ↦ rfl⟩

/-- A byte of the frame's range `n` bytes from `o` is held. -/
theorem frame_held (he : EntryHyp c x R) {o n : Nat} (hon : o + n ≤ frameSize + 8) {a : BitVec 64}
    (ha : InRange (c.base + BitVec.ofNat 64 o) n a) : c.Held a := by
  have := he.rsp
  have hbt := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  have hn : 0 < n := by
    unfold InRange at ha
    omega
  obtain ⟨j, hj, rfl⟩ := inRange_exists (by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega) ha
  rw [addr_add]
  exact held_frame he (by omega)

/-- **The call of `cpu::prove`**: from `callProve`, its contract (`CpuProveSpec`), to `afterProve`
with `PF` in the memory the call leaves (or an allocation failure), then the entry's end. -/
theorem prove_final (H : Hyp PR c x R r) (hcpu : CpuProveSpec PR C c.rt c.S x)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH callProve (QCall c x r) g s) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have he := H.he
  have hr := H.hr
  have hp := hA.p
  refine At2.walk H.hp hA wCallProve ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : callProve.rs[0]? = some (17, frameSize + 8) := rfl
  have hfs : frameSize = 912 := rfl
  obtain ⟨hrt1, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
    hp.rt
  obtain ⟨σ, hn1, ht1⟩ := hrt1
  have hb0 : (callProve.envAt c.k g s.data).regions[0]? = some (c.base, frameSize + 8) :=
    base0 hA0 hA.fixed s.data _
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 48 :=
    leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 424 :=
    leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hr8 : reg s1.data .r8 = c.base + BitVec.ofNat 64 376 :=
    leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdx : reg s1.data .rdx = g 21 := hm.regs .rdx (.var 21) (by heavy_decide)
  have hrcx : reg s1.data .rcx = g 24 := hm.regs .rcx (.var 24) (by heavy_decide)
  have hr9 : reg s1.data .r9 = g 23 := hm.regs .r9 (.var 23) (by heavy_decide)
  have hdf1 : s1.data.df = false := hm.df.trans hp.df
  -- The frame past the return address is the cut's.
  have hkeep : ∀ i, 8 ≤ i → i < frameSize + 8 →
      s1.data.dmem.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun i h1 h2 ↦ hsame _ fun ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      dsimp only at hb hlo hhi
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have := he.rsp
      have hbt := Ctx.base_toNat he
      rw [toNat_add_ofNat _ _ (by omega)] at hhi
      omega
  have hlive : ∀ b ∈ r.bl, b ∈ σ.live := fun b hb ↦ (ht1.2 b (by simp [hb])).1
  have hwlt : r.wlen < 2 ^ 63 := by have := hr.wcap; omega
  have hpre : CpuProvePre PR c.rt c.S σ x r.program r.bl x.rho s1.data := by
    have hfresh : ∀ b ∈ r.elems 0 ++ r.wb ++ r.bl, ∀ i < b.2,
        ¬ scratchRet s1.data c.S (b.1 + BitVec.ofNat 64 i) := fun b hb i hi h ↦ by
      -- The run's blocks are fresh, the call's stack is not.
      have hf := (ht1.2 b hb).2.1 i hi
      have := he.rsp
      have hs := stack_toNat he
      unfold scratchRet at h
      rw [hrsp1] at h
      obtain ⟨j, hj, hj'⟩ := inRange_exists (by unfold NoWrap; omega) h
      rw [hj'] at hf
      obtain ⟨h1, h2⟩ := stack_byte he (j := j) (by omega)
      exact Ctx.not_fresh h1 h2 hf
    refine ⟨rtpre_of he hn1 hk1 hrsp1, hdf1, ?_, hlive,
      fun b hb ↦ hfresh b (by simp [hb]), ?_,
      ⟨r.elems 0 ++ r.wb, fun d' hd' ↦ ?_, fun b hb ↦ hfresh b (List.mem_append_left _ hb)⟩, ?_,
      fun j hj ↦ ?_, ?_, ?_, ?_⟩
    · rw [hrsi]
      refine ⟨r.pbytes, hr.pbytes, fun i hi ↦ ?_, PR.progOf_frame hr.prog fun b hb i hi ↦
        (ht1.2 b (by simp [hb])).2.2 i hi⟩
      rw [addr_add, hkeep _ (by omega) (by rw [hr.pbytes] at hi; omega), ← addr_add]
      exact prog_at' hA0 hA hr hp.gw (fun w hw ↦ by simp [callProve, mk, hw]) i hi
    · rw [hrdx, hp.gw.wptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.wptrLt]
      exact witness_frame hr fun b hb i hi ↦ (ht1.2 b (List.mem_append_left _ hb)).2.2 i hi
    · rw [hrdx, hp.gw.wptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.wptrLt]
      exact witness_frame hr fun b hb i hi ↦
        (hd' b hb i hi).trans ((ht1.2 b (List.mem_append_left _ hb)).2.2 i hi)
    · rw [hrcx, hp.gw.wlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hr.wlen]
    · rw [hr8, ← hp.pub j hj, ← frame_field hA0 hA (off := 376) (g0 := 60) (n := 6)
        (fun w hw ↦ by simp [callProve, mk, hw]) hj]
      exact wordOf_congr fun i hi ↦ by
        rw [addr_add, addr_add, hkeep _ (by omega) (by omega)]
    · rw [hr9, hp.g23, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hp.rate; omega)]
    · rw [hrdi, hrsi, hr8]
      refine callerObjs_frame he hn1 hk1 hrsp1 fun q hq ↦ ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨48, 296, rfl, by decide, by decide, by decide⟩
      · exact ⟨424, 216, rfl, by decide, by decide, by decide⟩
      · exact ⟨376, 48, rfl, by decide, by decide, by decide⟩
    · -- The slot is the frame's, apart from the GOT slots.
      intro l hl i hi hin
      have := he.rsp
      have hbt := Ctx.base_toNat he
      have hs := stack_toNat he
      have hfs : frameSize = 912 := rfl
      rw [hrdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hin
      apply he.gotApart _ objs_stack l hl i hi
      dsimp only
      rw [inRange_iff (by omega), hs]
      omega
  -- The ghosts past the call: the result's words (`70` on), the others the cut's.
  have hg' : ∀ d j, (j < 70 ∨ 83 ≤ j) → gC [] [] resM13 (callProve.envAt c.k g s.data) d j = g j :=
    fun d j hj ↦ by
      simp only [gC, List.find?_nil, resM13_none hj]
      rfl
  have hscr : ∀ a, scratch s1.data c.S a → c.Below a := fun a h ↦ by
    unfold scratch at h
    rwa [hrsp1] at h
  refine Eventually.bind (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := CpuProvePre PR c.rt c.S σ x r.program r.bl x.rho)
    (Qc := CpuProvePostM C c.rt c.S σ x r.program x.rho) (hcpu σ r.program r.bl x.rho) hpre rfl
    (σ := []) (res := []) (resM := resM13) (p := 6) (lim := [(0, 0, 8)]) (clim := [(0, 48, 344)])
    (cp := []) (Rc := Rc c σ (fun _ ↦ False) s1.data) (B := afterProve)
    (P' := fun g' d ↦ ∃ dp rb, PF C c x r dp rb rb 0 0 g' d) (by heavy_decide) ?_) fun s2 h ↦ ?_
  · intro s2 hq
    obtain ⟨σ', ⟨hrp, hown'⟩, hdf2, hkl, bl, hres, hO⟩ := hq
    rw [hrdi] at hrp hres
    -- The slot's bytes are the frame's.
    have hslot : ∀ a, InRange (c.base + BitVec.ofNat 64 48) 296 a → c.Held a :=
      fun a h ↦ frame_held he (by decide) h
    have hto : TodoOk c σ' (r.elems 0 ++ r.wb ++ r.bl) r.dh s2.data.dmem :=
      todo_post he hn1 ht1 (W := InRange (c.base + BitVec.ofNat 64 48) 296)
        (hrp.2.2.2.1.mono fun a h ↦ by
          rcases h with h | h | h | h
          · exact .inl h
          · exact .inr (.inl (hscr a h))
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h)))
        (fun b hb ↦ hkl b (ht1.2 b hb).1)
        fun b hb i hi h ↦ (hslot _ h).not_fresh ((ht1.2 b hb).2.1 i hi)
    have hn2 : RtNow c σ' s2.data.dmem := rtNow_post hrp hn1.2.2.2 hk1 fun a ha _ hns hsome ↦ by
      rcases hown' a ha with h | h
      · exact absurd h hns
      · rw [Option.isNone_iff_eq_none.mp h] at hsome
        cases hsome
    have hk2 : Kept c.m0.dmem s2.data.dmem := hk1.trans hrp.1.2
    refine ⟨callEff_rt he rfl rfl hA hrp hn1.2.2.2 hk1 hrsp1 (G := fun _ ↦ False)
        (fun a h ↦ .inl ⟨(0, 48, 344), List.mem_singleton_self _, c.base, frameSize + 8, hb0, ?_⟩)
        (fun _ h ↦ h.elim) (fun r' b n h6 hr' ↦ absurd (regions_lt hr') (by
          show ¬ r' < 6
          omega)),
      fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by decide), fun q hq ↦ ?_,
      fun _ hq ↦ (List.not_mem_nil hq).elim,
      fun a h ↦ .inl (covered_all (ex := exOf [] resM13) (gC_gok _ _ _ _ _) (by heavy_decide)
        (h.elim id False.elim)),
      s2.data.dmem, bl, ⟨σ', hn2, todo_owned hn1 hk1 ht1 hO fun b hb ↦ (hto.2 b hb).1⟩, hdf2,
      hp.gw.mono (fun j hj ↦ hg' _ j (by omega)) ((hg' _ 66 (by omega)).trans hp.gw.len)
        ((hg' _ 67 (by omega)).trans hp.gw.fpc) hp.gw.lt,
      fun b hb i hi ↦ (hto.2 b hb).2.2 i hi, hp.rate, hp.buf, (hg' _ 22 (by omega)).trans hp.outp,
      resultAt_congr (fun k hk ↦ ?_) hres⟩
    · have := he.rsp
      have hbt := Ctx.base_toNat he
      have hnw : (c.base + BitVec.ofNat 64 48).toNat = c.base.toNat + 48 :=
        toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by omega), hnw] at h
      dsimp only
      omega
    · simp only [afterProve, mk, List.mem_singleton] at hq
      subst hq
      exact alias_outA rfl ((hg' _ 22 (by omega)).trans hp.outp)
        ((hg' _ _ (by decide)).trans (hA.fixed.regs .rsi))
    · -- The result's word `k`: ghost `70 + k`, read after the call.
      have hmap : Mapped s2.data.dmem (c.base + BitVec.ofNat 64 48 + BitVec.ofNat 64 (8 * k)) 8 :=
        fun i hi ↦ by
          rw [addr_add, addr_add]
          exact hk2 _ (held_frame he (by omega)).1
      simp only [resF, gC, List.find?_nil, resM13_find hk, Env.base_eq hb0]
      rw [show c.base + BitVec.ofNat 64 (48 + 8 * k) = c.base + BitVec.ofNat 64 48 +
        BitVec.ofNat 64 (8 * k) from (addr_add _ _ _).symm, word_eq hmap, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
      rfl
  · rcases h with h | h
    · obtain ⟨dp, rb, hp2⟩ := h.p
      exact post_final H { h with p := hp2 }
    · exact .done _ (.inr h)

end

end

end ProverX64V3Clmul.Shim
