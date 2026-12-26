module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Env
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Env
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Call

/-!
# `PolyEval::new`'s run in its frame

After the pushes, the function runs with RSP at `spOf m0`, `8` above the stack region's base
`stkBase m0`; `fw m0 o` is the frame's word at offset `o` from that base. `Fr σc d`: the run's
effect on the runtime since the entry, a `Frame` that writes only `Wr` (the stack below the entry's
RSP, `out`, and memory that was the runtime's or unmapped at the entry, `Fresh`). `In`: what holds
in the frame from `powers`' return on, `Fr` with RSP, the direction flag, the saved registers,
`powers`' vector at offsets 376 to 400 and its elements.

- `In.step`: `In` after a step whose writes are in `Wr` and miss what `In` holds (`Avoid`).
- `In.block`: a block's writes in the frame, as such a step (`okW`).
- `keep_bytes`, `keep_fw`, `keep_f192`: bytes a step does not write keep their values.
- `Fr.got`, `Fr.ret`, `Fr.not_own`: the GOT slots and the return address as at the entry, the
  stack not the runtime's.
- `run_fS`: a block of `Outer` from `fS` at a state in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.Powers ProverAsm.FieldE ProverX64V3Clmul.KeccakGkr.PolyEvalNew

@[expose] public section

/-- The frame's word at offset `o` from the stack region's base. -/
def fw (m0 : MachineData) (o : Nat) : BitVec 64 := stkBase m0 + BitVec.ofNat 64 o

/-- `n_bytes`. -/
abbrev nOf (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- What the run may write: the stack below the entry's RSP, `out`, and memory that was the
runtime's or unmapped at the entry. -/
def Wr [Kraken.Labels] (S : Nat) (σ : RtState) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 (Tb S) p ∨ InRange (reg m0 .rdi) 24 p ∨ Fresh σ m0 p

/-- The run from the entry `m0` to `d`, the runtime from `σ` to `σc`: memory changed only in `Wr`,
nothing given to the runtime. -/
abbrev Fr [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (σc : RtState)
    (d : MachineData) : Prop :=
  Frame rt σ σc (Wr S σ m0) (fun _ ↦ False) m0 d

/-- What a step leaves alone: `powers`' vector and the saved registers in the frame, and `powers`'
buffer. -/
def Avoid (m0 : MachineData) (pbuf p : BitVec 64) : Prop :=
  ¬ InRange (fw m0 376) 24 p ∧ ¬ InRange (fw m0 6544) 48 p ∧ ¬ InRange pbuf (192 * nOf m0) p

/-- The frame writes of a block that `In` allows: region 0, below offset 376 or from 400 to the
saved registers at 6544. -/
def okW (w : Write) : Bool :=
  w.r == 0 && (decide (w.off + w.n ≤ 376) || decide (400 ≤ w.off ∧ w.off + w.n ≤ 6544))

/-- **In the frame, past `powers`**, the runtime in state `σc`: `powers`' vector of `8 n` elements
(`s^j` in `E`) at `pbuf`, live and `Fresh` for `n > 0`. -/
structure In [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192) (m0 : MachineData)
    (pbuf : BitVec 64) (σc : RtState) (d : MachineData) : Prop where
  rsp : rspOf d = spOf m0
  df : d.df = false
  fr : Fr rt S σ m0 σc d
  saved : ∀ q ∈ savedAt, KeccakF.WordAt d.dmem (fw m0 q.2) (reg m0 q.1)
  pcap : KeccakF.WordAt d.dmem (fw m0 376) (BitVec.ofNat 64 (8 * nOf m0))
  pptr : KeccakF.WordAt d.dmem (fw m0 384) pbuf
  plen : KeccakF.WordAt d.dmem (fw m0 392) (BitVec.ofNat 64 (8 * nOf m0))
  pel : ∀ j < 8 * nOf m0, ∃ e : F192,
    F192At d.dmem (pbuf + BitVec.ofNat 64 (24 * j)) e ∧ e.toE = s.toE ^ j
  plive : 0 < nOf m0 → (pbuf, 192 * nOf m0) ∈ σc.live
  pfresh : 0 < nOf m0 → ∀ i < 192 * nOf m0, Fresh σ m0 (pbuf + BitVec.ofNat 64 i)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc : RtState} {s : F192} {m0 d d' : MachineData}

/-! ## Addresses -/

theorem PolyEvalPre.T' (P : PolyEvalPre rt S σ s m0) : S + 6752 ≤ (rspOf m0).toNat := P.T

theorem fw_toNat (P : PolyEvalPre rt S σ s m0) {o : Nat} (ho : o < 6600) :
    (fw m0 o).toNat = (rspOf m0).toNat - 6592 + o := by
  have := P.T'
  have := P.top
  rw [fw, toNat_add_of_lt (by rw [stkBase_toNat P]; omega), stkBase_toNat P]

omit [Kraken.Labels] in
theorem spOf_eq : spOf m0 = fw m0 8 := by
  unfold spOf fw stkBase
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem fw_add (o i : Nat) : fw m0 o + BitVec.ofNat 64 i = fw m0 (o + i) := by
  rw [fw, fw, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fw_scratchRet (P : PolyEvalPre rt S σ s m0) {o : Nat} (ho : o < 6600) :
    scratchRet m0 (Tb S) (fw m0 o) := by
  have := P.T'
  rw [scratchRet_iff P.T P.top, fw_toNat P ho]
  unfold Tb frameBytes powersFrame
  omega

theorem fw_scratch (P : PolyEvalPre rt S σ s m0) {o : Nat} (ho : o < 6592) :
    scratch m0 (Tb S) (fw m0 o) := by
  have := P.T'
  rw [scratch_iff P.T, fw_toNat P (by omega)]
  unfold Tb frameBytes powersFrame
  omega

/-- A byte of the entry's stack is not `Fresh`. -/
theorem not_fresh_stack (P : PolyEvalPre rt S σ s m0) {p : BitVec 64}
    (hp : scratchRet m0 (Tb S) p) : ¬ Fresh σ m0 p := by
  rintro (h | h)
  · exact P.rt.2.2.2.1 p hp h
  · unfold scratchRet at hp
    exact not_isNone_of_isSome (Mapped.of_inRange P.rt.1.2.2 hp) h

omit [Kraken.Labels] in
/-- A byte of an area of the precondition is not `Fresh`. -/
theorem not_fresh_area {T : Nat} {a p : BitVec 64} {n : Nat} (h : Area T σ m0 a n)
    (hp : InRange a n p) : ¬ Fresh σ m0 p := by
  rw [inRange_eq hp]
  rintro (h' | h')
  · exact h.2.2.2 _ hp h'
  · exact not_isNone_of_isSome (h.1 _ hp) h'

/-- What the runtime owns at the end of a run without gifts was the runtime's or unmapped. -/
theorem Frame.own_fresh {W : BitVec 64 → Prop} (hf : Frame rt σ σc W (fun _ ↦ False) m0 d)
    {p : BitVec 64} (h : σc.own p) : Fresh σ m0 p := by
  rcases hf.2.2.2.2.1 p h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

/-! ## The run's `Frame` -/

variable {pbuf : BitVec 64}

theorem Fr.rtAt (hf : Fr rt S σ m0 σc d) : RtAt rt σc d.dmem := ProverX64V3Clmul.KeccakGkr.Frame.rtAt hf

/-- The entry's stack is not the runtime's. -/
theorem Fr.not_own (P : PolyEvalPre rt S σ s m0) (hf : Fr rt S σ m0 σc d) {p : BitVec 64}
    (hp : scratchRet m0 (Tb S) p) : ¬ σc.own p :=
  fun h ↦ not_fresh_stack P hp (Frame.own_fresh hf h)

/-- The entry's stack holds no GOT slot. -/
theorem not_got (P : PolyEvalPre rt S σ s m0) {p : BitVec 64} (hp : scratchRet m0 (Tb S) p) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
  fun l hl i hi he ↦ P.rt.2.2.2.2.2 l hl i hi (he ▸ hp)

/-- The run after a step from `d`: its writes in `Wr`. -/
theorem Fr.step {σc' : RtState} {W' : BitVec 64 → Prop} (hf0 : Fr rt S σ m0 σc d)
    (hf : Frame rt σc σc' W' (fun _ ↦ False) d d') (hW : ∀ p, W' p → Wr S σ m0 p) :
    Fr rt S σ m0 σc' d' :=
  (hf0.trans hf).mono (fun p h ↦ h.elim id (hW p)) fun _ h ↦ h.elim id id

/-- A byte mapped at the entry, neither the runtime's nor in `Wr`, is as at the entry. -/
theorem Fr.get_eq (hf : Fr rt S σ m0 σc d) {p : BitVec 64} (ho : ¬ σ.own p)
    (hw : ¬ Wr S σ m0 p) (hm : (m0.dmem.get? p).isSome = true) :
    d.dmem.get? p = m0.dmem.get? p :=
  Frame.get_eq hf ho hw id hm

/-- **The GOT slots** hold their functions. -/
theorem Fr.got (P : PolyEvalPre rt S σ s m0) (hf : Fr rt S σ m0 σc d) : GotBytes d.dmem := by
  intro l hl i hi
  have hl' : l ∈ runtimeSyms := by
    simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
  have ho : ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) := (P.rt.2.2.2.2.1.1 l hl').2.2 i hi
  have hm := GotAt.mapped P.got hl i hi
  rw [hf.get_eq ho ?_ hm]
  · exact GotAt.byte P.got hl hi
  rintro (h | h | h)
  · refine P.rt.2.2.2.2.2 l hl' i hi ?_
    have := P.T
    rw [scratch_iff P.T] at h
    rw [scratchRet_iff P.T P.top]
    omega
  · exact P.outGot l hl' i hi h
  · rcases h with h | h
    · exact ho h
    · exact not_isNone_of_isSome hm h

/-- **The return address** as at the entry. -/
theorem Fr.ret (P : PolyEvalPre rt S σ s m0) (hf : Fr rt S σ m0 σc d) :
    ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := by
  intro j hj
  have := P.T'
  have := P.top
  have hR : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j :=
    toNat_add_of_lt (by omega)
  have hsr : scratchRet m0 (Tb S) (rspOf m0 + BitVec.ofNat 64 j) := by
    rw [scratchRet_iff P.T P.top, hR]
    omega
  refine hf.get_eq (fun h ↦ P.rt.2.2.2.1 _ hsr h) ?_ (by
    unfold scratchRet at hsr; exact Mapped.of_inRange P.rt.1.2.2 hsr)
  rintro (h | h | h)
  · rw [scratch_iff P.T, hR] at h
    omega
  · have ha := P.out.2.2.1
    have hnw := P.out.2.1
    unfold Apart at ha
    unfold NoWrap at hnw
    rw [Runtime.inRange_iff hnw, hR] at h
    have hT := P.T'
    unfold frameBytes powersFrame at ha
    rw [toNat_sub_of_le (by omega)] at ha
    omega
  · exact not_fresh_stack P hsr h

/-- The stack region below offset 6592 is the entry's scratch stack. -/
theorem stack_scratch (P : PolyEvalPre rt S σ s m0) {p : BitVec 64}
    (hp : InRange (stkBase m0) 6592 p) : scratch m0 (Tb S) p := by
  have hT := P.T'
  have htop := P.top
  have hsb := stkBase_toNat P
  rw [inRange_num hsb (by omega)] at hp
  rw [scratch_iff P.T]
  unfold Tb frameBytes powersFrame
  constructor <;> omega

theorem scratch_ret (P : PolyEvalPre rt S σ s m0) {p : BitVec 64} (hp : scratch m0 (Tb S) p) :
    scratchRet m0 (Tb S) p := by
  rw [scratch_iff P.T] at hp
  rw [scratchRet_iff P.T P.top]
  omega

/-- A frame byte is data memory where the entry's is kept. -/
theorem fw_mapped (P : PolyEvalPre rt S σ s m0) 
    (hk : KeptOff (fun p ↦ σ.own p ∨ False) m0.dmem d.dmem) {o : Nat} (ho : o < 6600) :
    (d.dmem.get? (fw m0 o)).isSome = true := by
  have := fw_scratchRet P ho
  unfold scratchRet at this
  exact hk _ (fun h ↦ h.elim (P.rt.2.2.2.1 _ this) id) (Mapped.of_inRange P.rt.1.2.2 this)

omit [Kraken.Labels] in
/-- An `F192` whose 24 bytes a change misses. -/
theorem F192At.of_same {d0 d1 : DataMem} {X : BitVec 64 → Prop} (hs : SameOutside d0 d1 X)
    {a : BitVec 64} {e : F192} (he : F192At d0 a e) (h : ∀ i < 24, ¬ X (a + BitVec.ofNat 64 i)) :
    F192At d1 a e := by
  have hw : ∀ o v, o + 8 ≤ 24 → KeccakF.WordAt d0 (a + BitVec.ofNat 64 o) v →
      KeccakF.WordAt d1 (a + BitVec.ofNat 64 o) v := fun o v ho hw ↦
    BytesAt.of_same hw fun i hi ↦ hs _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by simp at hi; omega))
  have h0 := hw 0 _ (by omega) (by simpa using he.1)
  simp only [BitVec.add_zero] at h0
  exact ⟨by simpa using h0, hw 8 _ (by omega) he.2.1, hw 16 _ (by omega) he.2.2⟩

/-! ## Bytes a step keeps -/

omit [Kraken.Labels] in
theorem add_ofNat_add' (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Bytes that a step neither writes nor finds the runtime's keep their values. -/
theorem keep_bytes {σc' : RtState} {W' : BitVec 64 → Prop}
    (hf : Frame rt σc σc' W' (fun _ ↦ False) d d') {a : BitVec 64} {bs : List UInt8}
    (hb : BytesAt d.dmem a bs)
    (h : ∀ i < bs.length, ¬ σc.own (a + BitVec.ofNat 64 i) ∧ ¬ W' (a + BitVec.ofNat 64 i)) :
    BytesAt d'.dmem a bs :=
  BytesAt.of_same hb fun i hi ↦ Frame.get_eq hf (h i hi).1 (h i hi).2 id (by rw [hb i hi]; rfl)

theorem keep_word {σc' : RtState} {W' : BitVec 64 → Prop}
    (hf : Frame rt σc σc' W' (fun _ ↦ False) d d') {a v : BitVec 64}
    (hb : KeccakF.WordAt d.dmem a v)
    (h : ∀ i < 8, ¬ σc.own (a + BitVec.ofNat 64 i) ∧ ¬ W' (a + BitVec.ofNat 64 i)) :
    KeccakF.WordAt d'.dmem a v :=
  keep_bytes hf hb fun i hi ↦ h i (by simpa using hi)

/-- An `F192`'s 24 bytes. -/
theorem keep_f192 {σc' : RtState} {W' : BitVec 64 → Prop}
    (hf : Frame rt σc σc' W' (fun _ ↦ False) d d') {a : BitVec 64} {e : F192}
    (he : F192At d.dmem a e)
    (h : ∀ i < 24, ¬ σc.own (a + BitVec.ofNat 64 i) ∧ ¬ W' (a + BitVec.ofNat 64 i)) :
    F192At d'.dmem a e := by
  refine ⟨keep_word hf he.1 fun i hi ↦ h i (by omega), keep_word hf he.2.1 fun i hi ↦ ?_,
    keep_word hf he.2.2 fun i hi ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add']
    exact h _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add']
    exact h _ (by omega)

/-- A byte of the frame is in a range of the frame. -/
theorem fw_in (P : PolyEvalPre rt S σ s m0) {a n o : Nat} (ha : a + n ≤ 6600) (h1 : a ≤ o)
    (h2 : o < a + n) : InRange (fw m0 a) n (fw m0 o) := by
  have := P.T'
  have := P.top
  rw [inRange_num (fw_toNat P (by omega)) (by omega), fw_toNat P (by omega)]
  omega

theorem fw_notin (P : PolyEvalPre rt S σ s m0) {a n o : Nat} (ha : a + n ≤ 6600) (hn : 0 < n)
    (ho : o < 6600) (h : o < a ∨ a + n ≤ o) : ¬ InRange (fw m0 a) n (fw m0 o) := by
  have := P.T'
  have := P.top
  rw [inRange_num (fw_toNat P (by omega)) (by omega), fw_toNat P ho]
  omega

/-- A frame word that a step neither writes nor finds the runtime's keeps its value. -/
theorem keep_fw (P : PolyEvalPre rt S σ s m0) {σc' : RtState} {W' : BitVec 64 → Prop}
    (hf0 : Fr rt S σ m0 σc d) (hf : Frame rt σc σc' W' (fun _ ↦ False) d d') {o : Nat}
    (ho : o + 8 ≤ 6600) (h : ∀ i < 8, ¬ W' (fw m0 (o + i))) {v : BitVec 64}
    (hw : KeccakF.WordAt d.dmem (fw m0 o) v) : KeccakF.WordAt d'.dmem (fw m0 o) v :=
  keep_word hf hw fun i hi ↦ by
    rw [fw_add]
    exact ⟨hf0.not_own P (fw_scratchRet P (by omega)), h i hi⟩

omit [Kraken.Labels] in
theorem savedAt_off : ∀ q ∈ savedAt, 6544 ≤ q.2 ∧ q.2 + 8 ≤ 6592 := by decide

/-- `powers`' buffer is less than `2^63` bytes. -/
theorem In.pbuf_lt (I : In rt S σ s m0 pbuf σc d) (hn : 0 < nOf m0) : 192 * nOf m0 < 2 ^ 63 :=
  (I.fr.2.2.1.2.2 _ (I.plive hn)).2.2.2.1

/-- A byte of `powers`' elements is in its buffer, not the runtime's. -/
theorem In.pel_byte (I : In rt S σ s m0 pbuf σc d) {j i : Nat} (hj : j < 8 * nOf m0) (hi : i < 24) :
    InRange pbuf (192 * nOf m0) (pbuf + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) ∧
      ¬ σc.own (pbuf + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) := by
  have hn : 0 < nOf m0 := by omega
  have hlt := I.pbuf_lt hn
  have hin : InRange pbuf (192 * nOf m0) (pbuf + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i) := by
    rw [add_ofNat_add']
    exact inRange_add (by omega) (by omega)
  exact ⟨hin, (Frame.live_off I.fr (I.plive hn) hin).1⟩

/-- **`In` after a step** whose writes are in `Wr` and avoid what `In` holds. -/
theorem In.step (P : PolyEvalPre rt S σ s m0) (I : In rt S σ s m0 pbuf σc d) {σc' : RtState}
    {W' : BitVec 64 → Prop} (hf : Frame rt σc σc' W' (fun _ ↦ False) d d')
    (hW : ∀ p, W' p → Wr S σ m0 p ∧ Avoid m0 pbuf p) (hrsp : rspOf d' = spOf m0)
    (hdf : d'.df = false) (hl : 0 < nOf m0 → (pbuf, 192 * nOf m0) ∈ σc'.live) :
    In rt S σ s m0 pbuf σc' d' := by
  refine ⟨hrsp, hdf, I.fr.step hf fun p h ↦ (hW p h).1, fun q hq ↦ ?_, ?_, ?_, ?_, fun j hj ↦ ?_,
    hl, I.pfresh⟩
  · have := savedAt_off q hq
    exact keep_fw P I.fr hf (by omega) (fun i hi h ↦ (hW _ h).2.2.1 (fw_in P (by decide)
      (by omega) (by omega))) (I.saved q hq)
  · exact keep_fw P I.fr hf (by decide) (fun i hi h ↦ (hW _ h).2.1 (fw_in P (by decide)
      (by omega) (by omega))) I.pcap
  · exact keep_fw P I.fr hf (by decide) (fun i hi h ↦ (hW _ h).2.1 (fw_in P (by decide)
      (by omega) (by omega))) I.pptr
  · exact keep_fw P I.fr hf (by decide) (fun i hi h ↦ (hW _ h).2.1 (fw_in P (by decide)
      (by omega) (by omega))) I.plen
  · obtain ⟨e, he, hv⟩ := I.pel j hj
    refine ⟨e, keep_f192 hf he fun i hi ↦ ?_, hv⟩
    obtain ⟨hin, ho⟩ := I.pel_byte hj hi
    exact ⟨ho, fun h ↦ (hW _ h).2.2.2 hin⟩

/-! ## What a step avoids -/

/-- A byte of the entry's stack is not in `powers`' buffer. -/
theorem In.not_pbuf (P : PolyEvalPre rt S σ s m0) (I : In rt S σ s m0 pbuf σc d) {p : BitVec 64}
    (hp : scratchRet m0 (Tb S) p) : ¬ InRange pbuf (192 * nOf m0) p := fun h ↦ by
  have hn : 0 < nOf m0 := by
    rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
    · unfold InRange at h; rw [h0] at h; omega
    · exact h0
  rw [inRange_eq h] at hp
  exact not_fresh_stack P hp (I.pfresh hn _ h)

/-- **A byte of the frame** below offset 376, or from 400 to 6544, is in `Wr` and avoids `In`. -/
theorem In.avoid_fw (P : PolyEvalPre rt S σ s m0) (I : In rt S σ s m0 pbuf σc d) {o : Nat}
    (ho : o < 376 ∨ (400 ≤ o ∧ o < 6544)) : Wr S σ m0 (fw m0 o) ∧ Avoid m0 pbuf (fw m0 o) :=
  ⟨.inl (fw_scratch P (by omega)), fw_notin P (by decide) (by decide) (by omega) (by omega),
    fw_notin P (by decide) (by decide) (by omega) (by omega), I.not_pbuf P (fw_scratchRet P (by omega))⟩

/-- **A byte below the frame** is in `Wr` and avoids `In`. -/
theorem In.avoid_below (P : PolyEvalPre rt S σ s m0) (I : In rt S σ s m0 pbuf σc d) {p : BitVec 64}
    (hp : scratch m0 (Tb S) p) (hlo : p.toNat < (stkBase m0).toNat) :
    Wr S σ m0 p ∧ Avoid m0 pbuf p := by
  have := P.T'
  have := P.top
  have hsb := stkBase_toNat P
  refine ⟨.inl hp, fun h ↦ ?_, fun h ↦ ?_, I.not_pbuf P ?_⟩
  · rw [inRange_num (fw_toNat P (by decide)) (by omega)] at h
    omega
  · rw [inRange_num (fw_toNat P (by decide)) (by omega)] at h
    omega
  · rw [scratch_iff P.T] at hp
    rw [scratchRet_iff P.T P.top]
    omega

/-! ## Blocks in the frame -/

theorem word_load {ret : BitVec 64} {o : Nat} {v : BitVec 64}
    (h : KeccakF.WordAt d.dmem (fw m0 o) v) : (fEnv m0 d ret).load 0 o 8 = v :=
  KeccakF.load_of_wordAt h

/-- A block's writes in the stack region below offset `6592`: memory as before outside it. -/
theorem same_stack {ret : BitVec 64} {S' : SState} (hm : Match (fEnv m0 d ret) S' d')
    (hwf : (fEnv m0 d ret).WF)
    (hall : S'.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 6592)) = true) :
    SameOutside d.dmem d'.dmem (InRange (stkBase m0) 6592) := by
  intro a ha
  refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ha ?_
  have hin := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hin
  obtain ⟨hr, hn⟩ := hin
  have hb0 : (fEnv m0 d ret).regions[0]? = some (stkBase m0, stackBytes) := rfl
  have hnw := hwf.noWrap 0 _ _ hb0
  rw [hr, hb0] at hb
  cases hb
  unfold stackBytes at hnw
  rw [Runtime.inRange_iff (by omega)]
  omega

/-- A frame word that no write of a block covers is kept. -/
theorem word_after {ret : BitVec 64} {S' : SState} (hm : Match (fEnv m0 d ret) S' d')
    (hwf : (fEnv m0 d ret).WF) {o : Nat} (ho : o + 8 ≤ 6600)
    (hall : S'.mem.all (fun w ↦ w.r == 0 && (decide (w.off + w.n ≤ o) || decide (o + 8 ≤ w.off)))
      = true) {v : BitVec 64} (h : KeccakF.WordAt d.dmem (fw m0 o) v) :
    KeccakF.WordAt d'.dmem (fw m0 o) v := by
  have hb0 : (fEnv m0 d ret).regions[0]? = some (stkBase m0, stackBytes) := rfl
  have hnw := hwf.noWrap 0 _ _ hb0
  unfold stackBytes at hnw
  refine BytesAt.of_same h fun i hi ↦ hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hin := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hr, hn⟩ := hin
  rw [hr, hb0] at hb
  cases hb
  rw [fw_add, fw, toNat_add_of_lt (by omega)] at h1 h2
  omega

/-- A byte a block's frame writes (`okW`) cover: a frame byte below offset 376 or from 400 to 6544. -/
theorem written_okW (P : PolyEvalPre rt S σ s m0) {ret : BitVec 64} {S' : SState}
    (hall : S'.mem.all okW = true) {p : BitVec 64} (hp : Written (fEnv m0 d ret) S' p) :
    ∃ o, (o < 376 ∨ (400 ≤ o ∧ o < 6544)) ∧ p = fw m0 o := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hp
  have hin := List.all_eq_true.mp hall w hw
  simp only [okW, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hr, hn⟩ := hin
  have hb0 : (fEnv m0 d ret).regions[0]? = some (stkBase m0, stackBytes) := rfl
  rw [hr, hb0] at hb
  cases hb
  have := P.T'
  have := P.top
  have hsb := stkBase_toNat P
  refine ⟨p.toNat - (stkBase m0).toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
  rw [fw_toNat P (by omega)]
  omega

/-- **A block's frame writes** (`okW`) as a step: the runtime's state kept, the writes in `Wr`,
avoiding `In`. -/
theorem In.block (P : PolyEvalPre rt S σ s m0) (I : In rt S σ s m0 pbuf σc d) {ret : BitVec 64}
    {S' : SState} (hm : Match (fEnv m0 d ret) S' d') (hall : S'.mem.all okW = true) :
    Frame rt σc σc (Written (fEnv m0 d ret) S') (fun _ ↦ False) d d' ∧
      ∀ p, Written (fEnv m0 d ret) S' p → Wr S σ m0 p ∧ Avoid m0 pbuf p := by
  have hwf := fEnv_wf (ret := ret) P I.fr.1
  have hst : ∀ p, Written (fEnv m0 d ret) S' p → scratchRet m0 (Tb S) p := fun p hp ↦ by
    obtain ⟨o, ho, rfl⟩ := written_okW P hall hp
    exact fw_scratchRet P (by omega)
  refine ⟨Frame.of_same I.fr.rtAt (hm.kept hwf) (hm.sameOutside hwf)
    (fun p hp ↦ I.fr.not_own P (hst p hp)) fun l hl i hi hp ↦ not_got P (hst _ hp) l hl i hi rfl,
    fun p hp ↦ ?_⟩
  obtain ⟨o, ho, rfl⟩ := written_okW P hall hp
  exact I.avoid_fw P ho

/-- **`In` after a block** whose frame writes are `okW`, RSP in the frame. -/
theorem In.after (P : PolyEvalPre rt S σ s m0) (I : In rt S σ s m0 pbuf σc d) {ret : BitVec 64}
    {S' : SState} (hm : Match (fEnv m0 d ret) S' d') (hall : S'.mem.all okW = true)
    (hrsp : rspOf d' = spOf m0) (hdf : d'.df = false) : In rt S σ s m0 pbuf σc d' :=
  let h := I.block P hm hall
  I.step P h.1 h.2 hrsp hdf I.plive

omit [Kraken.Labels] in
theorem stk_ofInt (o : Nat) : stkBase m0 + BitVec.ofInt 64 (o : Int) = fw m0 o := by
  rw [fw, BitVec.ofInt_natCast]

/-- The executor's `fS` describes a state in the frame. -/
theorem match_fS {ret : BitVec 64} (hrsp : rspOf d = spOf m0) (hg : GotBytes d.dmem) :
    Match (fEnv m0 d ret) fS d :=
  match_baseS (o := 8) (by decide) (by rw [hrsp]; unfold spOf; rfl) hg

/-- A register that a block leaves pointing into the frame. -/
theorem reg_fw {ret : BitVec 64} {S' : SState} (hm : Match (fEnv m0 d ret) S' d') {r : Reg64}
    {o : Nat} (h : S'.reg r = some (.ptr 0 (o : Int))) : reg d' r = fw m0 o := by
  rw [← stk_ofInt]
  exact hm.regs r _ h

/-- RSP in the frame after a block. -/
theorem rsp_fw8 {ret : BitVec 64} {S' : SState} (hm : Match (fEnv m0 d ret) S' d')
    (h : S'.reg .rsp = some (.ptr 0 8)) : rspOf d' = spOf m0 := by
  rw [spOf_eq]
  exact reg_fw (o := 8) hm h

/-- A frame word a block's last writes cover. -/
theorem word_write {ret : BitVec 64} {S' : SState} (hm : Match (fEnv m0 d ret) S' d') {o : Nat}
    (ho : o + 8 ≤ 6600) {v : Sym} (hf : ∀ i < 8, findWrite 0 (o + i) S'.mem = some (v, i)) :
    KeccakF.WordAt d'.dmem (fw m0 o) (v.eval (fEnv m0 d ret)) :=
  hm.bytesAt_write (b := stkBase m0) (sz := stackBytes) rfl (by unfold stackBytes; omega) hf


end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 d : MachineData}

/-- **A block from `fS`** at a state in the frame: its `Match` and exit, the direction flag kept. -/
theorem run_fS (hdk : DfKept) (P : PolyEvalPre rt S σ s m0) 
    (hk : KeptOff (fun p ↦ σ.own p ∨ False) m0.dmem d.dmem)
    (hrsp : rspOf d = spOf m0) (hg : GotBytes d.dmem) {b : List Directive} {kb : Nat}
    {S' : SState} {x : Exit} (hb : b.IsInfixAt Host.prog kb) (hx : exec b fS = some (S', x))
    {ret : BitVec 64} (hret : ∀ l, x = .call l → ret = (Host.addrOf (kb + b.length)).toBitVec)
    {R : MachineState → Prop}
    (cont : ∀ st', Match (fEnv m0 d ret) S' st'.data →
      PcOk (fEnv m0 d ret) x (Host.addrOf (kb + b.length)) st' → st'.data.df = d.df →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf kb⟩ :=
  df_then hdk (exec_then (R := fun st' ↦ Match (fEnv m0 d ret) S' st'.data ∧
      PcOk (fEnv m0 d ret) x (Host.addrOf (kb + b.length)) st') hb hx (fEnv_wf P hk)
    (fun l h ↦ hret l h) (match_fS hrsp hg) fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st' ⟨h1, h2⟩ h3 ↦ cont st' h1 h2 h3

/-- **A block from `fS` at a state `In` the frame**, at the block's address. -/
theorem In.run (hdk : DfKept) (P : PolyEvalPre rt S σ s m0) {pbuf : BitVec 64} {σc : RtState}
    {st : MachineState} (I : In rt S σ s m0 pbuf σc st.data) {b : List Directive} {kb : Nat}
    (hpc : st.pc = Host.addrOf kb) {S' : SState} {x : Exit} (hb : b.IsInfixAt Host.prog kb)
    (hx : exec b fS = some (S', x)) {ret : BitVec 64}
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (kb + b.length)).toBitVec)
    {R : MachineState → Prop}
    (cont : ∀ st', Match (fEnv m0 st.data ret) S' st'.data →
      PcOk (fEnv m0 st.data ret) x (Host.addrOf (kb + b.length)) st' → st'.data.df = false →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc I cont
  subst hpc
  exact run_fS hdk P I.fr.1 I.rsp (I.fr.got P) hb hx hret fun st' h1 h2 h3 ↦
    cont st' h1 h2 (h3.trans I.df)

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
