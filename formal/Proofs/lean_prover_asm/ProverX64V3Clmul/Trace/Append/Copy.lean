module

public import ProverX64V3Clmul.Trace.Append.Resize
public meta import ProverX64V3Clmul.Trace.Append.Resize

/-!
# `Rows::append`'s chunk pointers, in `RowSet::append` (x86-64)

After the resize (`Resize.lean`), a table's dispatch collects its chunks' pointers into `dst`
(`chunks.iter_mut().map(|c| c.as_mut_ptr()).collect()`): `malloc(8 · C)`, then chunk `c`'s pointer
(the word at `24 c + 8` of the chunks' buffer) to `dst[c]`. A table's dispatch (`Tab.seg`; in the
`SET` table's labels, from `.LBB507_230`, directive 55) copies them by an unrolled AVX loop of 16
(`.LBB507_244`, 113), one of 4 (`.LBB507_247`, 152), then one at a time (`.LBB507_248`, 162, the
loop `.LBB507_250`, 175) and 4 at a time (`.LBB507_253`, 190), to the job (`.LBB507_254`, 203).
The code is the same for the `MUL`, `SET`, `DEREF` and `JUMP` tables but for the label of `dst`'s
failed allocation (`Tab.lFail2`, the segment `Tab.fail2`); `Tab.CopyOk T` claims `T`'s walks.

The AVX loops' stores are, lane by lane, blends of 32-bit halves of one source word; `lane` folds
each back to its word, and `copyOk` checks every store of a walk is the source word it should be:
`copy_words` turns the check into the words written; `CState.step` is a walk's step of the copy.

**`copy_spec`**: from `ADone` (the resize's end), under `MallocSpec`, the machine reaches the job
with `dst` a live block of `8 C` bytes, chunk `c`'s pointer at `8 c` (`CDone`), or a stop.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
variable {T : Tab}

open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The stores' values -/

/-- A word's two 32-bit halves joined again, `(x & 0xffffffff) | ((x >> 32) << 32)`, folded to `x`. -/
def lane (s : Sym) : Sym :=
  match s with
  | .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32)) =>
    if x = y then lane x
    else .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32))
  | s => s

theorem halves_apply (a : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 a)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 a (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = a := by
  have h : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [BinOp.apply, UnOp.apply, h, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.setWidth_eq]
  by_cases h32 : i < 32 <;> simp [h32, BitVec.getLsbD_eq_getElem hi]
  rw [show 32 + (i - 32) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem lane_eval [Kraken.Labels] (env : Env) (s : Sym) : (lane s).eval env = s.eval env := by
  fun_induction lane s with
  | case1 x ih =>
    rw [ih]
    exact (halves_apply _).symm
  | case2 => rfl
  | case3 => rfl

/-- **The stores of a walk are the source words**: for `j < n`, the 8 bytes at `8 j` of region 2
are the word at `24 j + o` of region 1. -/
def copyOk (n o : Nat) (mem : List Write) : Bool :=
  (List.range n).all fun j ↦ (List.range 8).all fun t ↦
    match findWrite 2 (8 * j + t) mem with
    | some (v, t') => t' == t && lane v == .load 1 (24 * j + o) 8
    | none => false

/-! ## The walks -/

/-- The cuts: the loops' heads, `.LBB507_248`, the job. -/
def cutsC : List Nat := [113, 152, 162, 175, 190, 203]

/-- `dst`'s allocation: the frame, `malloc`'s GOT slot (region 1). -/
def dstS : SState := initRo [1] [176, 8] [(.rsp, .ptr 0 8)] [(gotLabel "malloc", 1)]

/-- `dst[i]`'s address, `rax + 8 i`. -/
def dstA (i : Reg64) : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg i) (.lit 8))

/-- YMM0's lanes, which the AVX loops' first `vinsertf128` reads. -/
def zmm0 : List (RegMm × List Sym) := [(.mm0, (List.range 8).map (.vreg .mm0 ·))]

/-- The loop of 16 (RDI the index): region 1 the 16 entries from `rsi - 288`, region 2 `dst`'s 16
words from `rax + 8 rdi`. -/
def v16S : SState := { initRo [1] [176, 368, 128] [(.rsp, .ptr 0 8)] [] []
  [(.reg .rsi, 1, 288), (dstA .rdi, 2, 0)] with vregs := zmm0 }

/-- The loop of 4 (RDX the index): region 1 the 4 entries from RSI, region 2 `dst`'s 4 words. -/
def v4S : SState := { initRo [1] [176, 80, 32] [(.rsp, .ptr 0 8)] [] []
  [(.reg .rsi, 1, 0), (dstA .rdx, 2, 0)] with vregs := zmm0 }

/-- The loop of 1 (RDX the index, R8 three times the step): region 1 the entry's pointer, region 2
`dst`'s word. -/
def s1S : SState := initRo [1] [176, 8, 8] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r8) (.lit 8)), 1, 0), (dstA .rdx, 2, 0)]

/-- The unrolled loop of 4 (RDX the index): region 1 the 4 entries from `rcx - 72`, region 2
`dst`'s 4 words. -/
def s4S : SState := initRo [1] [176, 80, 32] [(.rsp, .ptr 0 8)] [] [] [(.reg .rcx, 1, 72), (dstA .rdx, 2, 0)]

set_option Elab.async false

sym_leaves dstB := run setRsz (jumpTable setRsz) cutsC 55 dstS
sym_leaves dstPostB := run setRsz (jumpTable setRsz) cutsC 60 frS
sym_leaves v16B := run setRsz (jumpTable setRsz) cutsC 113 v16S
sym_leaves v4B := run setRsz (jumpTable setRsz) cutsC 152 v4S
sym_leaves remB := run setRsz (jumpTable setRsz) cutsC 162 frS
sym_leaves s1B := run setRsz (jumpTable setRsz) cutsC 175 s1S
sym_leaves s4B := run setRsz (jumpTable setRsz) cutsC 190 s4S
sym_leaves fail2B := run b863 (jumpTable b863) [] 0 frS

/-- After `dst`'s `malloc` for `T`: its failure, then by `C` and the overlap. -/
noncomputable def dstPostL (T : Tab) : List Leaf :=
  [dstPostB.L0.withStop (.out T.lFail2), dstPostB.L1, dstPostB.L2, dstPostB.L3, dstPostB.L4]

/-- **`T`'s walks of the copy**, the `SET` table's leaves but for the label of `dst`'s failed
allocation. -/
structure Tab.CopyOk (T : Tab) : Prop where
  dst : run T.seg (jumpTable T.seg) cutsC 55 dstS = some dstB
  dstPost : run T.seg (jumpTable T.seg) cutsC 60 frS = some (dstPostL T)
  v16 : run T.seg (jumpTable T.seg) cutsC 113 v16S = some v16B
  v4 : run T.seg (jumpTable T.seg) cutsC 152 v4S = some v4B
  rem : run T.seg (jumpTable T.seg) cutsC 162 frS = some remB
  s1 : run T.seg (jumpTable T.seg) cutsC 175 s1S = some s1B
  s4 : run T.seg (jumpTable T.seg) cutsC 190 s4S = some s4B
  fail2 : run T.fail2 (jumpTable T.fail2) [] 0 frS = some fail2B
  lFail2 : T.fail2[0]? = some (.label T.lFail2)

public section

/-! ## The stores -/

theorem copyOk_get {n o : Nat} {mem : List Write} (h : copyOk n o mem = true) {j t : Nat} (hj : j < n)
    (ht : t < 8) : ∃ v, findWrite 2 (8 * j + t) mem = some (v, t) ∧ lane v = .load 1 (24 * j + o) 8 := by
  unfold copyOk at h
  rw [List.all_eq_true] at h
  have h1 := h j (List.mem_range.mpr hj)
  rw [List.all_eq_true] at h1
  have h2 := h1 t (List.mem_range.mpr ht)
  split at h2
  · rename_i v t' hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, h3⟩ := h2
    exact ⟨v, hf, h3⟩
  · cases h2

/-- **The words a copying walk stored**: `j < n`, region 2's word `j` is region 1's at `24 j + o`. -/
theorem copy_words [Kraken.Labels] {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d)
    {n o : Nat} (hok : copyOk n o S'.mem = true) {b2 : BitVec 64} {sz : Nat}
    (hb2 : env.regions[2]? = some (b2, sz)) (hsz : 8 * n ≤ sz) {j : Nat} (hj : j < n) :
    WordAt d.dmem (b2 + BitVec.ofNat 64 (8 * j)) 8 (env.load 1 (24 * j + o) 8).toNat := by
  refine wordAt_of_bytesAt fun t ht ↦ ?_
  rw [List.length_map, List.length_range] at ht
  obtain ⟨v, hf, hv⟩ := copyOk_get hok hj ht
  have := hm.mem 2 b2 sz hb2 (8 * j + t) (by omega)
  unfold memByte at this
  rw [hf] at this
  rw [add_ofNat_add_ofNat, this, List.getElem_map, List.getElem_range]
  show some (byteOf (v.eval env) t) = _
  rw [← lane_eval env v, hv]
  rfl

/-! ## What the copy keeps -/

section
variable [Kraken.Labels]

/-- **The resize's state survives** a change of memory in bytes `D` of live blocks, none the
buffer's or, but the old buffer's, a block of the start's. -/
theorem AState.of_live {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {j len : Nat} {d d' : DataMem}
    (hs : AState rt S m0 K X σ hc cp j len d) (hy : RHyp S X.F K X.hb) (hk : Kept d d')
    {D : BitVec 64 → Prop} (hag : ∀ q, ¬ D q → d'.get? q = d.get? q)
    (hD : ∀ q, D q → InLive σ q ∧ ¬ InRegions (hc.block 24) q ∧
      ¬ (InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)) :
    AState rt S m0 K X σ hc cp j len d' := by
  have hcap := hs.cap63
  have hcC := hs.capC
  have hjl := hs.jle
  have hlow : ∀ q, low X.F S q → d'.get? q = d.get? q := fun q hq ↦
    hag q fun h ↦ (hs.rs.lowOk q hq).2.2 (hD q h).1
  have hhd : ∀ q, hdr X.hb q → d'.get? q = d.get? q := fun q hq ↦
    hag q fun h ↦ (hs.rs.hdrOk q hq).2.2 (hD q h).1
  have hbuf : ∀ q, InRegions (hc.block 24) q → d'.get? q = d.get? q := fun q hq ↦
    hag q fun h ↦ (hD q h).2.1 hq
  have hbw : ∀ {a v}, (∀ i < 8, InRegions (hc.block 24) (a + BitVec.ofNat 64 i)) →
      WordAt d a 8 v → WordAt d' a 8 v := fun ha hw ↦ hw.of_agree fun i hi ↦ hbuf _ (ha i hi)
  have hhw : ∀ {a v}, (∀ i < 8, hdr X.hb (a + BitVec.ofNat 64 i)) → WordAt d a 8 v → WordAt d' a 8 v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ hhd _ (ha i hi)
  have hHd : ∀ {o i : Nat}, o + i < 24 → hdr X.hb (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ by unfold hdr; rw [add_ofNat_add_ofNat]; exact inRange_off0 h (by decide)
  have e80 : X.hb + 16#64 = X.hb + BitVec.ofNat 64 16 := rfl
  have e72 : X.hb + 8#64 = X.hb + BitVec.ofNat 64 8 := rfl
  refine ⟨hs.rs.of_agree hy hk fun q h1 h2 h3 ↦ hag q fun h ↦ h3 (hD q h).1,
    fun q hq ↦ (hlow q (hy.frame.low_of_frame (frame_of_inRange hy.frame hq))).trans (hs.frame q hq),
    ⟨hhw (fun i hi ↦ by simpa only [add_ofNat_zero] using hHd (o := 0) (i := i) (by omega)) hs.vec.1,
      hhw (fun i hi ↦ by rw [e72]; exact hHd (by omega)) hs.vec.2⟩,
    hhw (fun i hi ↦ by rw [e80]; exact hHd (by omega)) hs.len, hs.capC, hs.jle, hs.cap63,
    fun b hb ↦ ⟨(hs.live b hb).1, fun i hi ↦ hk _ ((hs.live b hb).2.1 i hi), (hs.live b hb).2.2⟩,
    hs.old, fun c hcj ↦ hbw (fun i hi ↦ ?_) (hs.ptrs c hcj),
    fun c h0 hcj ↦ ⟨hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).1, hbw (fun i hi ↦ ?_) (hs.fresh c h0 hcj).2⟩,
    hs.chunks, fun q h1 h2 ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [← add_ofNat_zero (centry hc.ptr c), add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by omega) (by omega) hcap
  · obtain ⟨h3, h4, h5⟩ := hs.fixed q h1 h2
    exact ⟨h3, h4, (hag q fun h ↦ (hD q h).2.2 ⟨h1, h2⟩).trans h5⟩

/-- **The copy's state**, `i` pointers copied: the resize done (`C` chunks of pointers `cp`), `dst` a
live block of `8 C` bytes at `p`, none of them the buffer's or, but the old buffer's, a block of
the start's; `dst[c] = cp c` for `c < i`. -/
structure CState (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (p : BitVec 64) (i : Nat) (d : DataMem) :
    Prop where
  ast : AState rt S m0 K X σ hc cp (chunksOf X.E) (chunksOf X.E) d
  dst : (p, 8 * chunksOf X.E) ∈ σ.live
  dstOk : ∀ q, InRange p (8 * chunksOf X.E) q → ¬ InRegions (hc.block 24) q ∧
    ¬ (InLive X.σ0 q ∧ ¬ InRegions (X.hc0.block 24) q)
  copied : ∀ c < i, WordAt d (p + BitVec.ofNat 64 (8 * c)) 8 (cp c).toNat

theorem CState.noWrap {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i : Nat} {d : DataMem}
    (h : CState rt S m0 K X σ hc cp p i d) :
    Mapped d p (8 * chunksOf X.E) ∧ NoWrap p (8 * chunksOf X.E) ∧ p ≠ 0 :=
  let h' := h.ast.rs.rt.2.1.2.2 _ h.dst
  ⟨h'.1, h'.2.1, h'.2.2.1⟩

/-- A copying walk's regions: the frame, `n` entries' pointers from entry `i` (read only), `dst`'s
words `i` to `i + n`. -/
def copyRegions (F : BitVec 64) (buf p : BitVec 64) (i n : Nat) : List (BitVec 64 × Nat) :=
  [(F - 8#64, 176), (centry buf i + 8#64, 24 * n - 16), (p + BitVec.ofNat 64 (8 * i), 8 * n)]

/-- **A copying walk's environment is well formed.** -/
theorem copy_wf {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i n : Nat} {d : MachineData}
    (hy : RHyp S X.F K X.hb) (h : CState rt S m0 K X σ hc cp p i d.dmem) (hn : 0 < n)
    (hin : i + n ≤ chunksOf X.E) :
    ({ Env.ofMachine d (copyRegions X.F hc.ptr p i n) with roRegions := [1] } : Env).WFRo := by
  have hF := hy.frame
  have hs := h.ast
  have hcap := hs.cap63
  have hcC := hs.capC
  set C := chunksOf X.E
  have hcne : hc.cap ≠ 0 := cap_ne (show 0 < hc.cap.toNat by omega)
  obtain ⟨hbl, hbm, hbnw⟩ := buf_live hs.live hcne
  obtain ⟨hdm, hdnw, -⟩ := h.noWrap
  unfold NoWrap at hbnw hdnw
  have hsrc : (centry hc.ptr i + 8#64).toNat = hc.ptr.toNat + 24 * i + 8 := by
    unfold centry
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat,
      toNat_add_ofNat _ _ (by omega), Nat.add_assoc]
  have hdst : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  -- The source's bytes are the buffer's, the destination's `dst`'s.
  have hsb : ∀ t < 24 * n - 16, InRegions (hc.block 24) (centry hc.ptr i + 8#64 + BitVec.ofNat 64 t) :=
    fun t ht ↦ ⟨(hc.ptr, 24 * hc.cap.toNat), by simp only [VecHdr.block, hcne, ↓reduceIte,
      List.mem_singleton], by
        unfold InRange
        unfold centry
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
          toNat_add_ofNat_sub _ (by omega)]
        omega⟩
  have hdb : ∀ t < 8 * n, InRange p (8 * C) (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) := fun t ht ↦ by
    unfold InRange
    rw [add_ofNat_add_ofNat, toNat_add_ofNat_sub _ (by omega)]
    omega
  have hdl : ∀ t < 8 * n, InLive σ (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t) := fun t ht ↦
    ⟨_, h.dst, hdb t ht⟩
  refine Env.wf_of_ro ⟨⟨fun t ht ↦ (hs.rs.lowOk _ (hF.frame_low ht)).1, hF.noWrap⟩,
    ⟨fun t ht ↦ (inLive_of_block hs.live (hsb t ht)).mapped hs.rs.rt.2.1, by
      unfold NoWrap; rw [hsrc]; omega⟩,
    ⟨fun t ht ↦ (hdl t ht).mapped hs.rs.rt.2.1, by unfold NoWrap; rw [hdst]; omega⟩, trivial⟩ ?_
  intro r r' b b' m m' hr hne h1 h2
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hr02 : r = 0 ∨ r = 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  have hfd : Apart (X.F - 8#64) 176 (p + BitVec.ofNat 64 (8 * i)) (8 * n) :=
    hF.apart (by omega) fun t ht hl ↦ (hs.rs.lowOk _ hl).2.2 (hdl t ht)
  have hfs : Apart (X.F - 8#64) 176 (centry hc.ptr i + 8#64) (24 * n - 16) :=
    hF.apart (by omega) fun t ht hl ↦ (hs.rs.lowOk _ hl).2.2
      (inLive_of_block hs.live (hsb t ht))
  have hds : Apart (p + BitVec.ofNat 64 (8 * i)) (8 * n) (centry hc.ptr i + 8#64) (24 * n - 16) :=
    apart_of_not_inRange (by omega) (by omega) fun t ht hin ↦ by
      have hq := hsb t ht
      rw [addr_of_sub (p + BitVec.ofNat 64 (8 * i)) (centry hc.ptr i + 8#64 + BitVec.ofNat 64 t)] at hq
      exact (h.dstOk _ (hdb _ hin)).1 hq
  rcases hr02 with rfl | rfl <;> cases h1
  · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact hfs
    · exact hfd
  · rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h2
    · exact apart_symm hfd
    · exact hds

/-- **A copying walk's step**: after a walk from the copy's state at `i` whose stores, region 2's only,
are the `n` source words (`copyOk n 0`), the state at `i + n`. -/
theorem CState.step {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i n : Nat} {d d' : MachineData}
    (hy : RHyp S X.F K X.hb) (h : CState rt S m0 K X σ hc cp p i d.dmem) (hn : 0 < n)
    (hin : i + n ≤ chunksOf X.E) {S' : SState}
    (hm : Match { Env.ofMachine d (copyRegions X.F hc.ptr p i n) with roRegions := [1] } S' d')
    (hwi : writesIn [2] S' = true) (hok : copyOk n 0 S'.mem = true) :
    CState rt S m0 K X σ hc cp p (i + n) d'.dmem := by
  have hwf := copy_wf hy h hn hin
  set env : Env := { Env.ofMachine d (copyRegions X.F hc.ptr p i n) with roRegions := [1] }
  have hs := h.ast
  have hcap := hs.cap63
  have hcC := hs.capC
  set C := chunksOf X.E
  obtain ⟨hdm, hdnw, -⟩ := h.noWrap
  unfold NoWrap at hdnw
  have hdst : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have hag : ∀ q, ¬ InRange (p + BitVec.ofNat 64 (8 * i)) (8 * n) q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq ↦ get?_of_unwritten hm hwf (rs := [2]) hwi fun r hr b sz hb hin' ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin'
  have hsub : ∀ q, InRange (p + BitVec.ofNat 64 (8 * i)) (8 * n) q → InRange p (8 * C) q := fun q hq ↦ by
    rw [inRange_iff (by omega), hdst] at hq
    rw [inRange_iff (by omega)]
    omega
  refine ⟨hs.of_live hy (hm.kept_ro hwf) hag fun q hq ↦ ⟨⟨_, h.dst, hsub q hq⟩, h.dstOk q (hsub q hq)⟩,
    h.dst, h.dstOk, fun c hc' ↦ ?_⟩
  by_cases hci : c < i
  · refine (h.copied c hci).of_agree fun t ht ↦ hag _ fun hin' ↦ ?_
    rw [inRange_iff (by omega), hdst, add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega)] at hin'
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, c = i + j := ⟨c - i, by omega⟩
    have hw := copy_words hm hok (b2 := p + BitVec.ofNat 64 (8 * i)) rfl (Nat.le_refl _) (j := j) (by omega)
    rw [add_ofNat_add_ofNat, ← Nat.mul_add, Nat.add_zero] at hw
    have hsrc := hs.ptrs (i + j) (by omega)
    rwa [eval_load (v := (cp (i + j)).toNat) (by
      show WordAt d.dmem (centry hc.ptr i + 8#64 + BitVec.ofNat 64 (24 * j)) 8 _
      have e : centry hc.ptr i + 8#64 + BitVec.ofNat 64 (24 * j) = centry hc.ptr (i + j) + 8#64 := by
        unfold centry
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
          add_ofNat_add_ofNat]
        congr 2
        omega
      rw [e]
      exact hsrc), ofNat_toNat'] at hw

end

end


/-! ## The loops' arithmetic -/

public section

/-- The last block of `k` (16 or 4) the vector loops leave: `C mod k`, or `k`. -/
def lastBlk (k C : Nat) : Nat := if C % k = 0 then k else C % k

/-- Where a vector loop of `k` stops. -/
def stopAt (k C : Nat) : Nat := C - lastBlk k C

theorem lastBlk_pos {k C : Nat} (hk : 0 < k) : 0 < lastBlk k C := by
  unfold lastBlk; split <;> omega

theorem lastBlk_le {k C : Nat} (hk : 0 < k) : lastBlk k C ≤ k := by
  unfold lastBlk; split <;> have := Nat.mod_lt C hk <;> omega

theorem stopAt_mod {k C : Nat} : stopAt k C % k = 0 := by
  unfold stopAt lastBlk
  split
  · rename_i h; exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [h, Nat.mod_self])
  · rename_i h; rw [Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_mod])]

theorem stopAt_lt {k C : Nat} (hk : 0 < k) (hC : 0 < C) : stopAt k C < C := by
  have := lastBlk_pos (C := C) hk
  unfold stopAt
  omega

theorem trunc_and_apply {C k : Nat} (hC : C < 2 ^ 64) (hk : k ≤ 32) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 C)) (BitVec.ofNat 64 (2 ^ k - 1)) =
      BitVec.ofNat 64 (C % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
  have h1 : (2 ^ k - 1) % 2 ^ 64 % 2 ^ 32 = 2 ^ k - 1 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hC,
    Nat.mod_eq_of_lt (show C % 2 ^ 32 < 2 ^ 64 by omega), Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]

theorem eq32_apply {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, NativeRustcX64.Sym.low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

theorem ult32_apply {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, NativeRustcX64.Sym.low, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Width.bits]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- The vector loop's last block as the code computes it, `(C & (k - 1)) ≠ 0 ? C & (k - 1) : k`. -/
theorem lastBlk_eval [Kraken.Labels] {env : Env} {r : Sym} {C j : Nat} (hC : C < 2 ^ 64) (hj : 1 ≤ j)
    (hj5 : j ≤ 4) (hr : r.eval env = BitVec.ofNat 64 C) :
    (Sym.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 r) (.lit (2 ^ j - 1))) (.lit 0)))
      (.bin .and .W32 (.un .trunc .W32 r) (.lit (2 ^ j - 1))) (.lit (2 ^ j))).eval env =
      BitVec.ofNat 64 (lastBlk (2 ^ j) C) := by
  have hk : j ≤ 32 := by omega
  have hm : C % 2 ^ j < 2 ^ 32 := by
    have := Nat.mod_lt C (show 0 < 2 ^ j by positivity)
    have : 2 ^ j ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    omega
  show (if !CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (r.eval env))
    (BitVec.ofNat 64 (2 ^ j - 1))) (BitVec.ofNat 64 0) then _ else _) = _
  rw [hr, trunc_and_apply hC hk, eq32_apply hm (by decide)]
  unfold lastBlk
  by_cases h0 : C % 2 ^ j = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte]
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (r.eval env)) (BitVec.ofNat 64 (2 ^ j - 1)) = _
    rw [hr, trunc_and_apply hC hk]

/-- The remainder `(C - i) & 3` the code computes in 32 bits. -/
theorem rem4_apply {C i : Nat} (hi : i ≤ C) (hC : C < 2 ^ 64) :
    BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 C))
      (BitVec.ofNat 64 i)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 ((C - i) % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem sub_wrap_apply {C i : Nat} (hi : i < C) (hC : C < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 C) = BitVec.ofNat 64 (2 ^ 64 - (C - i)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `rcx - C` above `-4`, unsigned: fewer than 4 left. -/
theorem ja4_apply {C i : Nat} (hi : i < C) (hC : C < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 C))
      (BitVec.ofNat 64 18446744073709551612) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 C))
        (BitVec.ofNat 64 18446744073709551612)) = decide (C - i < 4) := by
  rw [sub_wrap_apply hi hC, ult_apply (by omega) (by norm_num), eq_apply (by omega) (by norm_num)]
  by_cases h : C - i < 4 <;> simp [h] <;> omega

end

/-! ## The loops' heads -/

public section
variable [Host]

/-- At directive `j` of the copy, `i` pointers copied: the copy's state; RSP the frame, RAX `dst`, R13
the chunks, RBP the buffer, R12 the TLS word; `R` the rest. -/
def CHead (k j : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i : Nat) (R : BitVec 64 → MachineData → Prop) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ ∃ σ hc cp, CState rt S m0 K X σ hc cp p i st.data.dmem ∧
    reg st.data .rsp = X.F ∧ st.data.df = false ∧ reg st.data .rax = p ∧
    reg st.data .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg st.data .rbp = hc.ptr ∧
    reg st.data .r12 = X.tls ∧ R hc.ptr st.data

/-- The loop of 16 at `i`. -/
def C113 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i % 16 = 0 ∧ i + 16 ≤ stopAt 16 (chunksOf X.E) ∧ CHead k 113 rt S m0 K X p i (fun buf d ↦
    reg d .rdi = BitVec.ofNat 64 i ∧ reg d .rsi = centry buf i + BitVec.ofNat 64 296 ∧
    reg d .rcx = BitVec.ofNat 64 (stopAt 16 (chunksOf X.E)) ∧
    reg d .rdx = BitVec.ofNat 64 (lastBlk 16 (chunksOf X.E))) st

/-- The loop of 4 at `i`. -/
def C152 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i % 4 = 0 ∧ i + 4 ≤ stopAt 4 (chunksOf X.E) ∧ CHead k 152 rt S m0 K X p i (fun buf d ↦
    reg d .rdx = BitVec.ofNat 64 i ∧ reg d .rsi = centry buf i + 8#64 ∧
    reg d .rcx = BitVec.ofNat 64 (stopAt 4 (chunksOf X.E))) st

/-- `.LBB507_248` at `i`. -/
def C162 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i < chunksOf X.E ∧ CHead k 162 rt S m0 K X p i (fun _ d ↦ reg d .rcx = BitVec.ofNat 64 i) st

/-- The loop of 1 from `i0`, `t` done. -/
def C175 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i0 t : Nat) (st : MachineState) : Prop :=
  i0 < chunksOf X.E ∧ t < (chunksOf X.E - i0) % 4 ∧ CHead k 175 rt S m0 K X p (i0 + t) (fun buf d ↦
    reg d .rsi = centry buf i0 + 8#64 ∧ reg d .r8 = BitVec.ofNat 64 (3 * t) ∧
    reg d .rdi = BitVec.ofNat 64 (3 * ((chunksOf X.E - i0) % 4)) ∧
    reg d .rdx = BitVec.ofNat 64 (i0 + t) ∧ reg d .rcx = BitVec.ofNat 64 i0) st

/-- The unrolled loop of 4 at `i`. -/
def C190 (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  i < chunksOf X.E ∧ (chunksOf X.E - i) % 4 = 0 ∧ CHead k 190 rt S m0 K X p i (fun buf d ↦
    reg d .rdx = BitVec.ofNat 64 i ∧ reg d .rcx = centry buf i + BitVec.ofNat 64 80) st

/-- **The pointers copied**, at the job (`.LBB507_254`). -/
def CDone (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (K : BitVec 64 → Prop) (X : RCtx)
    (p : BitVec 64) (st : MachineState) : Prop :=
  CHead k 203 rt S m0 K X p (chunksOf X.E) (fun _ _ ↦ True) st

end

/-! ## A loop's step -/

public section
variable [Kraken.Labels]

/-- A copying walk's environment. -/
abbrev copyEnv (d : MachineData) (F buf p : BitVec 64) (i n : Nat) : Env :=
  { Env.ofMachine d (copyRegions F buf p i n) with roRegions := [1] }

omit [Kraken.Labels] in
theorem copyEnv_base1 (d : MachineData) (F buf p : BitVec 64) (i n : Nat) :
    (copyEnv d F buf p i n).base 1 = centry buf i + 8#64 := rfl

omit [Kraken.Labels] in
theorem copyEnv_base2 (d : MachineData) (F buf p : BitVec 64) (i n : Nat) :
    (copyEnv d F buf p i n).base 2 = p + BitVec.ofNat 64 (8 * i) := rfl

/-- `dst[i]`'s address as the code computes it. -/
theorem dstA_eval {env : Env} {r : Reg64} {p : BitVec 64} {i : Nat} (hp : env.regs .rax = p)
    (hi : env.regs r = BitVec.ofNat 64 i) : (dstA r).eval env = p + BitVec.ofNat 64 (8 * i) + BitVec.ofInt 64 0 := by
  show BinOp.apply .add .W64 (env.regs .rax) (BinOp.apply .mul .W64 (env.regs r) (BitVec.ofNat 64 8)) = _
  rw [hp, hi, mul_apply, add_apply, add_ofInt_zero, Nat.mul_comm]

omit [Kraken.Labels] in
theorem centry_add (buf : BitVec 64) (i a b : Nat) (h : a = b + 8) :
    centry buf i + BitVec.ofNat 64 a = centry buf i + 8#64 + BitVec.ofInt 64 b := by
  subst h
  rw [show BitVec.ofInt 64 (b : Int) = BitVec.ofNat 64 b by simp, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    add_ofNat_add_ofNat, Nat.add_comm]

omit [Kraken.Labels] in
theorem centry_shift (buf : BitVec 64) (i j a : Nat) :
    centry buf i + BitVec.ofNat 64 (24 * j + a) = centry buf (i + j) + BitVec.ofNat 64 a := by
  unfold centry
  rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat]
  congr 2
  omega

/-- The common part of a copying walk's leaf: the state at `i + n`, the registers kept. -/
theorem copy_leaf {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i n : Nat} {d d' : MachineData}
    (hy : RHyp S X.F K X.hb) (h : CState rt S m0 K X σ hc cp p i d.dmem) (hn : 0 < n)
    (hin : i + n ≤ chunksOf X.E) (hdf : d.df = false) {S' : SState}
    (hm : Match (copyEnv d X.F hc.ptr p i n) S' d') (hwi : writesIn [2] S' = true)
    (hok : copyOk n 0 S'.mem = true) (hsp : S'.reg .rsp = some (.ptr 0 8))
    (hk : ∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) :
    CState rt S m0 K X σ hc cp p (i + n) d'.dmem ∧ reg d' .rsp = X.F ∧ d'.df = false ∧
      ∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], reg d' r = reg d r :=
  ⟨h.step hy hn hin hm hwi hok, (hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf,
    fun r hr ↦ hm.regs r _ (hk r hr)⟩

end

/-! ## The walks' steps -/

public section

theorem centry_reg (buf : BitVec 64) (n c : Nat) :
    buf + BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 c) = centry buf n + BitVec.ofNat 64 c := by
  rw [mul_apply, add_ofNat_apply, mul_apply, add_ofNat_apply]
  unfold centry
  rw [add_ofNat_add_ofNat]
  congr 2
  omega

theorem centry_inc (buf : BitVec 64) (i j a : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * j)) (centry buf i + BitVec.ofNat 64 a) =
      centry buf (i + j) + BitVec.ofNat 64 a := by
  rw [add_apply, BitVec.add_comm, ← centry_shift]
  unfold centry
  rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
  congr 2
  omega

theorem centry_sym [Kraken.Labels] {env : Env} {buf : BitVec 64} {r : Reg64} {n : Nat} (c : Nat)
    (hb : env.regs .rbp = buf) (hn : env.regs r = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.reg .rbp) (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.reg r)
      (.bin .mul .W64 (.reg r) (.lit 2))) (.lit 8)) (.lit c))).eval env = centry buf n + BitVec.ofNat 64 c := by
  show BinOp.apply .add .W64 (env.regs .rbp) (BinOp.apply .add .W64 (BinOp.apply .mul .W64
    (BinOp.apply .add .W64 (env.regs r) (BinOp.apply .mul .W64 (env.regs r) (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 8)) (BitVec.ofNat 64 c)) = _
  rw [hb, hn, add_apply, centry_reg]

theorem centry_symx [Kraken.Labels] {env : Env} {buf : BitVec 64} {x : Sym} {n : Nat} (c : Nat)
    (hb : env.regs .rbp = buf) (hn : x.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.reg .rbp) (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 x
      (.bin .mul .W64 x (.lit 2))) (.lit 8)) (.lit c))).eval env = centry buf n + BitVec.ofNat 64 c := by
  show BinOp.apply .add .W64 (env.regs .rbp) (BinOp.apply .add .W64 (BinOp.apply .mul .W64
    (BinOp.apply .add .W64 (x.eval env) (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 2)))
    (BitVec.ofNat 64 8)) (BitVec.ofNat 64 c)) = _
  rw [hb, hn, add_apply, centry_reg]

/-- Where a vector loop of `2^j` stops, as the code computes it. -/
theorem stopAt_eval [Kraken.Labels] {env : Env} {r : Sym} {C j : Nat} (hC : C < 2 ^ 64) (hj : 1 ≤ j)
    (hj5 : j ≤ 4) (hle : lastBlk (2 ^ j) C ≤ C) (hr : r.eval env = BitVec.ofNat 64 C) :
    (Sym.bin .sub .W64 r (.ite (.not (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 r) (.lit (2 ^ j - 1)))
      (.lit 0))) (.bin .and .W32 (.un .trunc .W32 r) (.lit (2 ^ j - 1))) (.lit (2 ^ j)))).eval env =
      BitVec.ofNat 64 (stopAt (2 ^ j) C) := by
  show BinOp.apply .sub .W64 (r.eval env) (Sym.eval env (.ite _ _ _)) = _
  rw [lastBlk_eval hC hj hj5 hr, hr, sub_ofNat_apply hle hC]
  rfl

theorem zmm0_ok [Kraken.Labels] {m : MachineData} {regions : List (BitVec 64 × Nat)} {ro : List Nat} :
    ∀ r ls, vlookup r zmm0 = some ls →
      VecOk ({ Env.ofMachine m regions with roRegions := ro } : Env) ls (m.zmms.get512 r) := by
  intro r ls h
  unfold zmm0 vlookup at h
  split at h
  · rename_i hr
    cases h
    subst hr
    intro j hj
    have h512 : AvxWidth.W512.bits = 512 := rfl
    rw [h512] at hj
    have hj8 : j < 8 := by omega
    interval_cases j <;> rfl
  · simp [vlookup] at h

theorem lt64_of_cs {rt : Runtime} {S : Nat} {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {p : BitVec 64} {i : Nat} {d : DataMem}
    [Kraken.Labels] (h : CState rt S m0 K X σ hc cp p i d) : chunksOf X.E < 2 ^ 62 := by
  have := h.ast.capC; have := h.ast.cap63; omega

section
variable [Host]

/-- **The loop of 16**: to its next step, or past it to `.LBB507_248` or the loop of 4. -/
theorem v16_spec {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i : Nat}
    {st : MachineState} (h : C113 k rt S m0 K X p i st) :
    Eventually (step1 Host.exe) (fun st' ↦ C113 k rt S m0 K X p (i + 16) st' ∨
      C162 k rt S m0 K X p (stopAt 16 (chunksOf X.E)) st' ∨
      C152 k rt S m0 K X p (stopAt 16 (chunksOf X.E)) st') st := by
  obtain ⟨hi16, hle, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrdi, hrsi, hrcx, hrdx⟩ := h
  have hC62 := lt64_of_cs hcs
  have hlb := lastBlk_le (k := 16) (C := chunksOf X.E) (by omega)
  have hlb0 := lastBlk_pos (k := 16) (C := chunksOf X.E) (by omega)
  have hsm := stopAt_mod (k := 16) (C := chunksOf X.E)
  have hsC : stopAt 16 (chunksOf X.E) + lastBlk 16 (chunksOf X.E) = (chunksOf X.E) := by
    have := hle; unfold stopAt at this ⊢; omega
  have hwf := copy_wf (n := 16) hy hcs (by omega) (by omega)
  set env := copyEnv st.data X.F hc.ptr p i 16
  have hb0 := match_ofMachine_ro (m := st.data) (regions := copyRegions X.F hc.ptr p i 16) (ro := [1])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [176, 368, 128]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := [(.reg .rsi, 1, 288), (dstA .rdi, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨by show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
    trivial trivial
    ⟨by show reg st.data .rsi = centry hc.ptr i + 8#64 + BitVec.ofInt 64 288
        rw [hrsi, centry_add _ _ _ _ rfl]; rfl,
      dstA_eval hrax hrdi, trivial⟩
  have hm0 : Match env v16S st.data := { hb0 with vregs := zmm0_ok }
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 16) (.reg .rdi)))).eval env =
      !decide (stopAt 16 (chunksOf X.E) = i + 16) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .rcx) (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (reg st.data .rdi))) = _
    rw [hrcx, hrdi, add_ofNat_apply, eq_apply (by omega) (by omega), Nat.add_comm 16]
  have hcB : (SBool.cmp .ult .W32 (.reg .rdx) (.lit 5)).eval env = decide (lastBlk 16 (chunksOf X.E) < 5) := by
    show CmpOp.apply .ult .W32 (reg st.data .rdx) (BitVec.ofNat 64 5) = _
    rw [hrdx, ult32_apply (by omega) (by decide)]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 16 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i + 16) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = X.tls := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) (by omega) hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  refine walk_then hp hC.v16 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : stopAt 16 (chunksOf X.E) ≠ i + 16 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inl ⟨by omega, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7, ?_, ?_,
      (hm'.regs .rcx _ rfl).trans hrcx, (hm'.regs .rdx _ rfl).trans hrdx⟩)
    · refine (hm'.regs .rdi _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rdi) = _
      rw [hrdi, add_ofNat_apply, Nat.add_comm]
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * 16)) (reg st.data .rsi) = _
      rw [hrsi, centry_inc]
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have he : stopAt 16 (chunksOf X.E) = i + 16 := by simpa using hc2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inr (.inl ⟨by omega, rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rcx _ rfl).trans hrcx⟩))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have hb5 : ¬ lastBlk 16 (chunksOf X.E) < 5 := by simpa using hc1
    have he : stopAt 16 (chunksOf X.E) = i + 16 := by simpa using hc2
    have h4m := stopAt_mod (k := 4) (C := chunksOf X.E)
    have h4b := lastBlk_le (k := 4) (C := chunksOf X.E) (by omega)
    have h4c : stopAt 4 (chunksOf X.E) + lastBlk 4 (chunksOf X.E) = (chunksOf X.E) := by unfold stopAt; omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inr (.inr ⟨by omega, by omega, rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7,
      ?_, ?_, ?_⟩))
    · exact (hm'.regs .rdx _ rfl).trans hrcx
    · exact (hm'.regs .rsi _ rfl).trans (centry_sym 8 hrbp hrcx)
    · exact (hm'.regs .rcx _ rfl).trans (stopAt_eval (j := 2) (by omega) (by omega) (by omega)
        (by have := lastBlk_le (k := 2 ^ 2) (C := chunksOf X.E) (by omega); omega) hr13)


/-- **The loop of 4**: to its next step, or past it to `.LBB507_248`. -/
theorem v4_spec {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i : Nat}
    {st : MachineState} (h : C152 k rt S m0 K X p i st) :
    Eventually (step1 Host.exe) (fun st' ↦ C152 k rt S m0 K X p (i + 4) st' ∨
      C162 k rt S m0 K X p (stopAt 4 (chunksOf X.E)) st') st := by
  obtain ⟨hi4, hle, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrdx, hrsi, hrcx⟩ := h
  have hC62 := lt64_of_cs hcs
  have hsm := stopAt_mod (k := 4) (C := chunksOf X.E)
  have hsC : stopAt 4 (chunksOf X.E) < chunksOf X.E := by
    have := lastBlk_pos (k := 4) (C := chunksOf X.E) (by omega)
    have := hle; unfold stopAt at this ⊢; omega
  have hwf := copy_wf (n := 4) hy hcs (by omega) (by omega)
  set env := copyEnv st.data X.F hc.ptr p i 4
  have hb0 := match_ofMachine_ro (m := st.data) (regions := copyRegions X.F hc.ptr p i 4) (ro := [1])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [176, 80, 32]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
    (bounds := []) (aliases := [(.reg .rsi, 1, 0), (dstA .rdx, 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨by show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
    trivial trivial
    ⟨by show reg st.data .rsi = centry hc.ptr i + 8#64 + BitVec.ofInt 64 0
        rw [hrsi, add_ofInt_zero],
      dstA_eval hrax hrdx, trivial⟩
  have hm0 : Match env v4S st.data := { hb0 with vregs := zmm0_ok }
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 4) (.reg .rdx)))).eval env =
      !decide (stopAt 4 (chunksOf X.E) = i + 4) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .rcx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg st.data .rdx))) = _
    rw [hrcx, hrdx, add_ofNat_apply, eq_apply (by omega) (by omega), Nat.add_comm 4]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 4 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i + 4) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧
        reg d .r12 = X.tls := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) (by omega) hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  refine walk_then hp hC.v4 hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : stopAt 4 (chunksOf X.E) ≠ i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inl ⟨by omega, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7, ?_, ?_,
      (hm'.regs .rcx _ rfl).trans hrcx⟩)
    · refine (hm'.regs .rdx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rdx) = _
      rw [hrdx, add_ofNat_apply, Nat.add_comm]
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * 4)) (reg st.data .rsi) = _
      rw [hrsi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, centry_inc]
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have he : stopAt 4 (chunksOf X.E) = i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inr ⟨hsC, rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rcx _ rfl).trans hrcx⟩)

/-- **The unrolled loop of 4**: to its next step, or past the last to the job. -/
theorem s4_spec {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i : Nat}
    {st : MachineState} (h : C190 k rt S m0 K X p i st) :
    Eventually (step1 Host.exe) (fun st' ↦ C190 k rt S m0 K X p (i + 4) st' ∨
      CDone k rt S m0 K X p st') st := by
  obtain ⟨hiC, h4, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrdx, hrcx⟩ := h
  have hC62 := lt64_of_cs hcs
  have hin : i + 4 ≤ chunksOf X.E := by omega
  have hwf := copy_wf (n := 4) hy hcs (by omega) hin
  set env := copyEnv st.data X.F hc.ptr p i 4
  have hm0 : Match env s4S st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
      trivial trivial
      ⟨by show reg st.data .rcx = centry hc.ptr i + 8#64 + BitVec.ofInt 64 72
          rw [hrcx, centry_add _ _ _ _ rfl]; rfl,
        dstA_eval hrax hrdx, trivial⟩
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .r13) (.bin .add .W64 (.lit 4) (.reg .rdx)))).eval env =
      !decide (chunksOf X.E = i + 4) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .r13) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg st.data .rdx))) = _
    rw [hr13, hrdx, add_ofNat_apply, eq_apply (by omega) (by omega), Nat.add_comm 4]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 4 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i + 4) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧
        reg d .r12 = X.tls := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) hin hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  refine walk_then hp hC.s4 hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : chunksOf X.E ≠ i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inl ⟨by omega, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7, ?_, ?_⟩)
    · refine (hm'.regs .rdx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rdx) = _
      rw [hrdx, add_ofNat_apply, Nat.add_comm]
    · refine (hm'.regs .rcx _ rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (24 * 4)) (reg st.data .rcx) = _
      rw [hrcx, centry_inc]
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have he : chunksOf X.E = i + 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    exact .done _ (.inr ⟨rfl, σ, hc, cp, he ▸ g1, g2, g3, g4, g5, g6, g7, trivial⟩)


/-- **`.LBB507_248`**: the pointers left modulo 4 one at a time, or none, to the unrolled loop. -/
theorem rem_spec {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i : Nat}
    {st : MachineState} (h : C162 k rt S m0 K X p i st) :
    Eventually (step1 Host.exe) (fun st' ↦ C190 k rt S m0 K X p i st' ∨
      C175 k rt S m0 K X p i 0 st') st := by
  obtain ⟨hiC, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrcx⟩ := h
  have hC62 := lt64_of_cs hcs
  have hF := hy.frame
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun t ht ↦ (hcs.ast.rs.lowOk _ (hF.frame_low ht)).1, hF.noWrap⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hrem : (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (reg st.data .r13))
      (reg st.data .rcx)) (BitVec.ofNat 64 3)) = BitVec.ofNat 64 ((chunksOf X.E - i) % 4) := by
    rw [hr13, hrcx, rem4_apply (by omega) (by omega)]
  have hc0 : (SBool.cmp .eq .W32 (.bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.reg .r13)) (.reg .rcx))
      (.lit 3)) (.lit 0)).eval env = decide ((chunksOf X.E - i) % 4 = 0) := by
    show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32
      (reg st.data .r13)) (reg st.data .rcx)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = _
    rw [hrem, eq32_apply (by omega) (by decide)]
  have hja : ((SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not).eval env =
      decide (chunksOf X.E - i < 4) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg st.data .rcx) (reg st.data .r13))
      (BitVec.ofNat 64 18446744073709551612) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .rcx) (reg st.data .r13))
        (BitVec.ofNat 64 18446744073709551612)) = _
    rw [hrcx, hr13, ja4_apply hiC (by omega)]
  have hkeep : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] →
      S'.reg .rsp = some (.ptr 0 8) → (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p i d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧ reg d .rax = p ∧
        reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧ reg d .r12 = X.tls := by
    intro S' d hm hmem hsp hk
    have hdm : d.dmem = st.data.dmem := hm.dmem_eq hwf hmem
    exact ⟨hdm ▸ hcs, (hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf,
      (hm.regs _ _ (hk .rax (by simp))).trans hrax, (hm.regs _ _ (hk .r13 (by simp))).trans hr13,
      (hm.regs _ _ (hk .rbp (by simp))).trans hrbp, (hm.regs _ _ (hk .r12 (by simp))).trans hr12⟩
  refine walk_then hp hC.rem hwf.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, hc2, -⟩, -⟩
    rw [hja] at hc1
    rw [hc0] at hc2
    simp only [decide_eq_true_eq] at hc1 hc2
    omega
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc0] at hc2
    simp only [decide_eq_true_eq] at hc2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hkeep hm' rfl rfl (by decide)
    exact .done _ (.inl ⟨hiC, hc2, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rdx _ rfl).trans hrcx, (hm'.regs .rcx _ rfl).trans (centry_sym 80 hrbp hrcx)⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc0] at hc1
    simp only [decide_eq_false_iff_not] at hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hkeep hm' rfl rfl (by decide)
    refine .done _ (.inr ⟨hiC, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rsi _ rfl).trans (centry_sym 8 hrbp hrcx), (hm'.regs .r8 _ rfl).trans rfl, ?_,
      (hm'.regs .rdx _ rfl).trans hrcx, (hm'.regs .rcx _ rfl).trans hrcx⟩)
    refine (hm'.regs .rdi _ rfl).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32
      (reg st.data .r13)) (reg st.data .rcx)) (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64
      (BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (reg st.data .r13))
      (reg st.data .rcx)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
    rw [hrem, mul_apply, add_ofNat_apply]
    congr 1
    omega

/-- **The loop of 1**: to its next step, or past the last to the job or the unrolled loop. -/
theorem s1_spec {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i0 t : Nat}
    {st : MachineState} (h : C175 k rt S m0 K X p i0 t st) :
    Eventually (step1 Host.exe) (fun st' ↦ C175 k rt S m0 K X p i0 (t + 1) st' ∨
      CDone k rt S m0 K X p st' ∨
      C190 k rt S m0 K X p (i0 + (chunksOf X.E - i0) % 4) st') st := by
  obtain ⟨hiC, ht, hpc, σ, hc, cp, hcs, hrsp, hdf, hrax, hr13, hrbp, hr12, hrsi, hr8, hrdi, hrdx, hrcx⟩ := h
  have hC62 := lt64_of_cs hcs
  have hin : i0 + t + 1 ≤ chunksOf X.E := by omega
  have hwf := copy_wf (n := 1) hy hcs (by omega) hin
  set env := copyEnv st.data X.F hc.ptr p (i0 + t) 1
  have hm0 : Match env s1S st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8; rw [hrsp, fb_add8], trivial⟩
      trivial trivial
      ⟨by
          show BinOp.apply .add .W64 (reg st.data .rsi) (BinOp.apply .mul .W64 (reg st.data .r8)
            (BitVec.ofNat 64 8)) = centry hc.ptr (i0 + t) + 8#64 + BitVec.ofInt 64 0
          rw [hrsi, hr8, mul_apply, add_apply, add_ofInt_zero, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            add_ofNat_add_ofNat, show 8 + 3 * t * 8 = 24 * t + 8 by omega, centry_shift],
        dstA_eval hrax hrdx, trivial⟩
  have hcA : (SBool.not (.cmp .eq .W64 (.reg .rdi) (.bin .add .W64 (.lit 3) (.reg .r8)))).eval env =
      !decide (t + 1 = (chunksOf X.E - i0) % 4) := by
    show (!CmpOp.apply .eq .W64 (reg st.data .rdi) (BinOp.apply .add .W64 (BitVec.ofNat 64 3)
      (reg st.data .r8))) = _
    rw [hrdi, hr8, add_ofNat_apply, eq_apply (by omega) (by omega)]
    by_cases h : t + 1 = (chunksOf X.E - i0) % 4 <;> simp [h] <;> omega
  have hja : ((SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not.and
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r13)) (.lit 18446744073709551612)).not).eval env =
      decide (chunksOf X.E - i0 < 4) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (reg st.data .rcx) (reg st.data .r13))
      (BitVec.ofNat 64 18446744073709551612) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .rcx) (reg st.data .r13))
        (BitVec.ofNat 64 18446744073709551612)) = _
    rw [hrcx, hr13, ja4_apply hiC (by omega)]
  have leaf : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      copyOk 1 0 S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) →
      CState rt S m0 K X σ hc cp p (i0 + t + 1) d.dmem ∧ reg d .rsp = X.F ∧ d.df = false ∧
        reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧ reg d .rbp = hc.ptr ∧
        reg d .r12 = X.tls := by
    intro S' d hm hwi hok hsp hk
    obtain ⟨h1, h2, h3, h4⟩ := copy_leaf hy hcs (by omega) hin hdf hm hwi hok hsp hk
    exact ⟨h1, h2, h3, (h4 _ (by simp)).trans hrax, (h4 _ (by simp)).trans hr13,
      (h4 _ (by simp)).trans hrbp, (h4 _ (by simp)).trans hr12⟩
  have hrdx1 : (Sym.bin .add .W64 (.reg .rdx) (.lit 1)).eval env = BitVec.ofNat 64 (i0 + t + 1) := by
    show BinOp.apply .add .W64 (reg st.data .rdx) (BitVec.ofNat 64 1) = _
    rw [hrdx, add_ofNat_apply]
  refine walk_then hp hC.s1 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc1
    have hne : t + 1 ≠ (chunksOf X.E - i0) % 4 := by simpa using hc1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inl ⟨hiC, by omega, rfl, σ, hc, cp, g1, g2, g3, g4, g5, g6, g7,
      (hm'.regs .rsi _ rfl).trans hrsi, ?_, (hm'.regs .rdi _ rfl).trans hrdi,
      (hm'.regs .rdx _ rfl).trans hrdx1, (hm'.regs .rcx _ rfl).trans hrcx⟩)
    refine (hm'.regs .r8 _ rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 3) (reg st.data .r8) = _
    rw [hr8, add_ofNat_apply]
    congr 1
    omega
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hja] at hc1
    rw [hcA] at hc2
    simp only [decide_eq_true_eq] at hc1
    have he : t + 1 = (chunksOf X.E - i0) % 4 := by simpa using hc2
    have hall : i0 + t + 1 = chunksOf X.E := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    exact .done _ (.inr (.inl ⟨rfl, σ, hc, cp, hall ▸ g1, g2, g3, g4, g5, g6, g7, trivial⟩))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hja] at hc1
    rw [hcA] at hc2
    simp only [decide_eq_false_iff_not] at hc1
    have he : t + 1 = (chunksOf X.E - i0) % 4 := by simpa using hc2
    have hall : i0 + t + 1 = i0 + (chunksOf X.E - i0) % 4 := by omega
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := leaf hm' (by decide) (by decide) rfl (by decide)
    refine .done _ (.inr (.inr ⟨by omega, by omega, rfl, σ, hc, cp, hall ▸ g1, g2, g3, g4, g5, g6, g7,
      ?_, ?_⟩))
    · rw [← hall]; exact (hm'.regs .rdx _ rfl).trans hrdx1
    · rw [← hall]; exact (hm'.regs .rcx _ rfl).trans (centry_symx 80 hrbp hrdx1)


/-- `raw_vec::handle_error`'s block (`.LBB507_698`) reaches the stop, RSP the frame's. -/
theorem fail_stop2 (hC : T.CopyOk) {k : Nat} (hp : Placed T.fail2 k) {F : BitVec 64}
    {st : MachineState} (hpc : st.pc = Kraken.label! T.lFail2) (hrsp : reg st.data .rsp = F)
    (hmap : Mapped st.data.dmem (F - 8#64) 176) (hnw : NoWrap (F - 8#64) 176) :
    Eventually (step1 Host.exe) AtStop st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 4)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hpc0 : st.pc = Host.addrOf (k + 0) := hpc.trans (hp.label hC.lFail2)
  refine walk_then hp hC.fail2 hwf.toWFRo ⟨rfl, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro st' ⟨-, -, hpc', -⟩
  exact .done _ ⟨_, by simp [stopEntries], hpc'⟩

/-- **`dst`'s allocation** (`.LBB507_230`): `malloc(8 C)`, then by `C` and the overlap of `dst` with
the buffer to the loop of 16, of 4, or `.LBB507_248`; or, the allocation failing, a stop. -/
theorem dst_spec {k k3 : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) (hp3 : Placed T.fail2 k3) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) {st : MachineState} (h : ADone k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ p, C113 k rt S m0 K X p 0 st' ∨ C152 k rt S m0 K X p 0 st' ∨
      C162 k rt S m0 K X p 0 st' ∨ AtStop st') st := by
  obtain ⟨hpc, hC0, σ, hc, cp, hs, hrsp, hdf, hrbp, hr13, hr12⟩ := h
  have hF := hy.frame
  have hC62 : chunksOf X.E < 2 ^ 59 := by have := hs.capC; have := hs.cap63; omega
  have hgm := hs.rs.rt.2.2.1 "malloc" (by simp [runtimeSyms])
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 60)).toBitVec with roRegions := [1] }
  have hfm : Mapped st.data.dmem (X.F - 8#64) 176 := fun t ht ↦ (hs.rs.lowOk _ (hF.frame_low ht)).1
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hF.noWrap⟩, ⟨hgm.1.1, hgm.2.1⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    have hr1 : r' = 1 := by omega
    subst hr1
    cases h1
    cases h2
    exact hF.apart (by decide) fun t ht ↦ hy.got _ (by simp [runtimeSyms]) t ht
  have hm0 : Match env dstS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  refine walk_then hp hC.dst hwf ⟨rfl, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro st1 hl1
  have hm1 := hl1.1
  have hld : env.load 1 0 8 = (Kraken.label! "malloc").toBitVec := by
    rw [eval_load (by rw [show env.base 1 = gotAddr "malloc" from rfl, add_ofNat_zero]; exact hgm.1),
      ofNat_toNat']
  have hrsp1 : rspOf st1.data = X.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : st1.data.df = false := hm1.df.trans hdf
  have hd1 : ∀ q, ¬ low X.F S q ∨ InRange X.F 168 q → st1.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    by_cases hin : InRange (X.F - 8#64) 176 q
    · rcases hq with hq | hq
      · exact absurd (hF.low_of_frame hin) hq
      · have hfb := hF.fb
        have hhi := hF.hi
        have hlo := hF.lo
        have hi8 : 8 ≤ (q - (X.F - 8#64)).toNat ∧ (q - (X.F - 8#64)).toNat < 176 := by
          rw [inRange_iff (by omega)] at hq
          have h2 := hin
          rw [inRange_iff (by omega)] at h2
          unfold InRange at hin
          rw [BitVec.toNat_sub] at hin ⊢
          omega
        have := hm1.mem 0 _ 176 rfl _ hi8.2
        unfold memByte at this
        rw [show findWrite 0 (q - (X.F - 8#64)).toNat dstB.S0.mem = none by
          rw [show dstB.S0.mem = [⟨0, 0, 8, .retAddr⟩] from rfl]
          simp only [findWrite]
          split
          · omega
          · rfl, ← addr_of_sub] at this
        exact this
    · refine get?_of_unwritten hm1 hwf (rs := [0]) (by decide) fun r hr b sz hb hin' ↦ ?_
      rw [List.mem_singleton] at hr
      subst hr
      cases hb
      exact hin hin'
  have hs1 := hs.of_low hy (hm1.kept_ro hwf) hd1
  have hrdi : (reg st1.data .rdi).toNat = 8 * chunksOf X.E := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ rfl]
    show (BinOp.apply .mul .W64 (reg st.data .r13) (BitVec.ofNat 64 8)).toNat = _
    rw [hr13, mul_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hk1 : ∀ r ∈ [Reg64.rbp, .r13, .r12], reg st1.data r = reg st.data r := fun r hr ↦
    hm1.regs r (.reg r) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)
  have ht : Int64.ofBitVec ((Sym.load 1 0 8).eval env) = Kraken.label! "malloc" := by
    show Int64.ofBitVec (env.load 1 0 8) = _
    rw [hld]
    rfl
  refine callAt_leaf (env := env) hl1.2.2 (l := "malloc") ht (hmal σ) ⟨hs1.rs.rtPre hy hrsp1, by rw [hrdi]; omega, hdf1⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
  obtain ⟨⟨σ', ha⟩, hdf2⟩ := hq
  have hsv : Saved st1.data st2.data := ha.1.1
  obtain ⟨hs2, hnew⟩ := hs1.malloc hy hrsp1 ha
  rw [hrdi] at hnew
  set p := reg st2.data .rax with hpdef
  have hrsp2' : reg st2.data .rsp = X.F := by
    show rspOf st2.data = X.F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hk2 : ∀ r ∈ [Reg64.rbp, .r13, .r12], reg st2.data r = reg st.data r :=
    fun r hr ↦ (hsv.1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)).trans (hk1 r hr)
  let env2 : Env := Env.ofMachine st2.data [(X.F - 8#64, 176)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨fun t ht ↦ (hs2.rs.lowOk _ (hF.frame_low ht)).1, hF.noWrap⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm2 : Match env2 frS st2.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st2.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp2', fb_add8]
  have hr13' : reg st2.data .r13 = BitVec.ofNat 64 (chunksOf X.E) := (hk2 .r13 (by simp)).trans hr13
  have hrbp' : reg st2.data .rbp = hc.ptr := (hk2 .rbp (by simp)).trans hrbp
  have hr12' : reg st2.data .r12 = X.tls := (hk2 .r12 (by simp)).trans hr12
  have hA : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 = decide (p = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 p p) (BitVec.ofNat 64 0) = _
    rw [and_self_apply, eq_zero_apply]
  have h17 : (SBool.not (.cmp .ult .W64 (.reg .r13) (.lit 17))).eval env2 = !decide (chunksOf X.E < 17) := by
    show (!CmpOp.apply .ult .W64 (reg st2.data .r13) (BitVec.ofNat 64 17)) = _
    rw [hr13', ult_apply (by omega) (by decide)]
  have h5 : (SBool.cmp .ult .W64 (.reg .r13) (.lit 5)).eval env2 = decide (chunksOf X.E < 5) := by
    show CmpOp.apply .ult .W64 (reg st2.data .r13) (BitVec.ofNat 64 5) = _
    rw [hr13', ult_apply (by omega) (by decide)]
  -- The copy's state, nothing copied.
  have hcs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d → S'.mem = [] → p ≠ 0 →
      CState rt S m0 K X σ' hc cp p 0 d.dmem := by
    intro S' d hm hmem hp0
    obtain ⟨hpl, hpn⟩ := hnew hp0
    have hdm : d.dmem = st2.data.dmem := hm.dmem_eq hwf2 hmem
    rw [hdm]
    have hcap := hs1.cap63
    have hcC := hs1.capC
    refine ⟨hs2, hpl, fun q hq ↦ ?_, fun c hc' ↦ absurd hc' (by omega)⟩
    have hq' := (hpn (q - p).toNat hq).2.2.2
    rw [← addr_of_sub p q] at hq'
    refine ⟨fun hb ↦ hq' (inLive_of_block hs1.live hb), fun ⟨h1, h2⟩ ↦ hq' (hs1.fixed q h1 h2).1⟩
  have hregs : ∀ {S' : SState} {d : MachineData}, Match env2 S' d →
      (∀ r ∈ [Reg64.rax, .r13, .rbp, .r12], S'.reg r = some (.reg r)) → S'.reg .rsp = some (.ptr 0 8) →
      reg d .rsp = X.F ∧ d.df = false ∧ reg d .rax = p ∧ reg d .r13 = BitVec.ofNat 64 (chunksOf X.E) ∧
        reg d .rbp = hc.ptr ∧ reg d .r12 = X.tls := fun hm hk hsp ↦
    ⟨(hm.regs .rsp _ hsp).trans (fb_add8 X.F), hm.df.trans hdf2, hm.regs _ _ (hk .rax (by simp)),
      (hm.regs _ _ (hk .r13 (by simp))).trans hr13', (hm.regs _ _ (hk .rbp (by simp))).trans hrbp',
      (hm.regs _ _ (hk .r12 (by simp))).trans hr12'⟩
  refine walk_then hp hC.dstPost hwf2.toWFRo ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc2 hm2
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- `malloc` failed.
    rintro st3 ⟨hm3, ⟨hc1, -⟩, hpc3⟩
    exact Eventually.mono (fail_stop2 hC hp3 hpc3 ((hm3.regs .rsp _ rfl).trans (fb_add8 X.F))
      (fun t ht ↦ hm3.kept hwf2 _ (hwf2.mapped 0 _ _ rfl t ht)) hF.noWrap) fun st h ↦ ⟨p, .inr (.inr (.inr h))⟩
  · rintro ⟨d, pc⟩ ⟨hm3, ⟨-, hc0, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by decide) rfl
    exact .done _ ⟨p, .inr (.inr (.inl ⟨hC0, rfl, σ', hc, cp, hcs hm3 rfl hp0, g1, g2, g3, g4, g5, g6,
      hm3.regs .rcx (.lit 0) rfl⟩))⟩
  · rintro ⟨d, pc⟩ ⟨hm3, ⟨hc17, -, -, hc0, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [h17] at hc17
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    have hge : 17 ≤ chunksOf X.E := by simpa using hc17
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by decide) rfl
    have hsm := stopAt_mod (k := 16) (C := chunksOf X.E)
    have hlb := lastBlk_le (k := 16) (C := chunksOf X.E) (by omega)
    refine .done _ ⟨p, .inl ⟨rfl, by unfold stopAt at hsm ⊢; omega, rfl, σ', hc, cp, hcs hm3 rfl hp0,
      g1, g2, g3, g4, g5, g6, hm3.regs .rdi (.lit 0) rfl, ?_, ?_, ?_⟩⟩
    · refine (hm3.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg st2.data .rbp) (BitVec.ofNat 64 296) = _
      rw [hrbp', add_apply]
      unfold centry
      rw [add_ofNat_zero]
    · exact (hm3.regs .rcx _ rfl).trans (stopAt_eval (j := 4) (by omega) (by omega) (by omega)
        (by have := lastBlk_le (k := 2 ^ 4) (C := chunksOf X.E) (by omega); omega) hr13')
    · exact (hm3.regs .rdx _ rfl).trans (lastBlk_eval (j := 4) (by omega) (by omega) (by omega) hr13')
  · rintro ⟨d, pc⟩ ⟨hm3, ⟨hc17, -, hc5, hc0, -⟩, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    rw [h5] at hc5
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    have hge : 5 ≤ chunksOf X.E := by simpa using hc5
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by decide) rfl
    have hsm := stopAt_mod (k := 4) (C := chunksOf X.E)
    have hlb := lastBlk_le (k := 4) (C := chunksOf X.E) (by omega)
    refine .done _ ⟨p, .inr (.inl ⟨rfl, by unfold stopAt at hsm ⊢; omega, rfl, σ', hc, cp, hcs hm3 rfl hp0,
      g1, g2, g3, g4, g5, g6, hm3.regs .rdx (.lit 0) rfl, ?_, ?_⟩)⟩
    · refine (hm3.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg st2.data .rbp) (BitVec.ofNat 64 8) = _
      rw [hrbp', add_apply]
      unfold centry
      rw [add_ofNat_zero]
    · exact (hm3.regs .rcx _ rfl).trans (stopAt_eval (j := 2) (by omega) (by omega) (by omega)
        (by have := lastBlk_le (k := 2 ^ 2) (C := chunksOf X.E) (by omega); omega) hr13')
  · rintro ⟨d, pc⟩ ⟨hm3, hcs3, hpc3⟩
    simp only [Stop.Ok] at hpc3
    subst hpc3
    have hc0 := hcs3.2.2.1
    dsimp only at hc0
    rw [hA] at hc0
    have hp0 : p ≠ 0 := by simpa using hc0
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hregs hm3 (by decide) rfl
    exact .done _ ⟨p, .inr (.inr (.inl ⟨hC0, rfl, σ', hc, cp, hcs hm3 rfl hp0, g1, g2, g3, g4, g5, g6,
      hm3.regs .rcx (.lit 0) rfl⟩))⟩


/-! ## The loops -/

/-- The unrolled loop of 4, from `i`: to the job. -/
theorem s4_loop {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} :
    ∀ n i, chunksOf X.E - i = n → ∀ st, C190 k rt S m0 K X p i st →
      Eventually (step1 Host.exe) (CDone k rt S m0 K X p) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn st h
    refine Eventually.bind (s4_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · exact ih _ (by have := h.1; have := h1.1; omega) (i + 4) rfl st1 h1
    · exact .done _ h1

/-- The loop of 1, from `i0`, `t` done: to the job or the unrolled loop. -/
theorem s1_loop {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i0 : Nat} :
    ∀ n t, (chunksOf X.E - i0) % 4 - t = n → ∀ st, C175 k rt S m0 K X p i0 t st →
      Eventually (step1 Host.exe) (fun st' ↦ CDone k rt S m0 K X p st' ∨
        C190 k rt S m0 K X p (i0 + (chunksOf X.E - i0) % 4) st') st := by
  intro n
  induction n with
  | zero => intro t hn st h; exact absurd h.2.1 (by omega)
  | succ n ih =>
    intro t hn st h
    refine Eventually.bind (s1_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih (t + 1) (by omega) st1 h1
    · exact .done _ (.inl h1)
    · exact .done _ (.inr h1)

/-- The loop of 4, from `i`: to `.LBB507_248`. -/
theorem v4_loop {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} :
    ∀ n i, stopAt 4 (chunksOf X.E) - i = n → ∀ st, C152 k rt S m0 K X p i st →
      Eventually (step1 Host.exe) (C162 k rt S m0 K X p (stopAt 4 (chunksOf X.E))) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn st h
    refine Eventually.bind (v4_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · exact ih _ (by have := h.2.1; omega) (i + 4) rfl st1 h1
    · exact .done _ h1

/-- The loop of 16, from `i`: to `.LBB507_248` or the loop of 4. -/
theorem v16_loop {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} :
    ∀ n i, stopAt 16 (chunksOf X.E) - i = n → ∀ st, C113 k rt S m0 K X p i st →
      Eventually (step1 Host.exe) (fun st' ↦ C162 k rt S m0 K X p (stopAt 16 (chunksOf X.E)) st' ∨
        C152 k rt S m0 K X p (stopAt 16 (chunksOf X.E)) st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn st h
    refine Eventually.bind (v16_spec hC hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by have := h.2.1; omega) (i + 16) rfl st1 h1
    · exact .done _ (.inl h1)
    · exact .done _ (.inr h1)

/-- From `.LBB507_248` at `i`: to the job. -/
theorem rem_done {k : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {K : BitVec 64 → Prop} {X : RCtx} (hy : RHyp S X.F K X.hb) {p : BitVec 64} {i : Nat}
    {st : MachineState} (h : C162 k rt S m0 K X p i st) :
    Eventually (step1 Host.exe) (CDone k rt S m0 K X p) st := by
  refine Eventually.bind (rem_spec hC hp hy h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · exact s4_loop hC hp hy _ i rfl st1 h1
  · refine Eventually.bind (s1_loop hC hp hy _ 0 rfl st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact .done _ h2
    · exact s4_loop hC hp hy _ _ rfl st2 h2

/-- **The chunks' pointers collected into `dst`** (the `SET` dispatch's, from `.LBB507_230`): `dst`
a live block of `8 C` bytes holding chunk `c`'s pointer at `8 c`, at the job (`CDone`); or a stop
(`dst`'s allocation failing). -/
theorem copy_spec {k k3 : Nat} (hC : T.CopyOk) (hp : Placed T.seg k) (hp3 : Placed T.fail2 k3) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) {m0 : MachineData} {K : BitVec 64 → Prop} {X : RCtx}
    (hy : RHyp S X.F K X.hb) {st : MachineState} (h : ADone k rt S m0 K X st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ p, CDone k rt S m0 K X p st') ∨ AtStop st') st := by
  refine Eventually.bind (dst_spec hC hp hp3 hmal hy h) fun st1 ⟨p, h1⟩ ↦ ?_
  have lift : ∀ st', CDone k rt S m0 K X p st' → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ p, CDone k rt S m0 K X p st') ∨ AtStop st') st' := fun st' h' ↦ .done _ (.inl ⟨p, h'⟩)
  rcases h1 with h1 | h1 | h1 | h1
  · refine Eventually.bind (v16_loop hC hp hy _ 0 rfl st1 h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact Eventually.bind (rem_done hC hp hy h2) lift
    · exact Eventually.bind (v4_loop hC hp hy _ _ rfl st2 h2) fun st3 h3 ↦
        Eventually.bind (rem_done hC hp hy h3) lift
  · exact Eventually.bind (v4_loop hC hp hy _ 0 rfl st1 h1) fun st3 h3 ↦
      Eventually.bind (rem_done hC hp hy h3) lift
  · exact Eventually.bind (rem_done hC hp hy h1) lift
  · exact .done _ (.inr h1)

end

end

end

end ProverX64V3Clmul.Trace.Append
