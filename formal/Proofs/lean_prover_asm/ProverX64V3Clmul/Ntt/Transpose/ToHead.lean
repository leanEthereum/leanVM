module

public import ProverX64V3Clmul.Ntt.Transpose.TlsCall
public import ProverAsm.Witness.X64.Tramp.Pad
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: from `c15` to the task loop's head

`c15_head`: from `c15` (after `__tls_get_addr`) the walks through `c16` and `c17` reach the task
loop's head at the first tile `lo`, with the closure's words, the captures and the dispatcher's
`SCRATCH` cell as regions (`HG`), nothing written yet (`Ph`), and the runtime as `RtStep` from the
entry has it with the scratches as they were (`RtNow`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (BytesAt.of_same)
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one)
open ProverAsm.Witness.X64.Tramp (Mapped.append)

@[expose] public section

/-- The regions the closure only reads: the message, the `tls_index`, the closure's words and the
captures. -/
def roRegions [Kraken.Labels] (x : Ctx) : List (BitVec 64 × Nat) := (tlmRegions x.c x.a).tail

/-- The bytes the closure only reads hold in `d` what they held at the entry. -/
def MemOk [Kraken.Labels] (x : Ctx) (d : DataMem) : Prop :=
  ∀ q ∈ roRegions x, ∀ p, InRange q.1 q.2 p → (x.m0.dmem.get? p).isSome → d.get? p = x.m0.dmem.get? p

/-- At `c16`: RAX's ghost the dispatcher's block, ghost `20` the closure, ghost `29` the cell. -/
def P16 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 42 = x.tbs 0 ∧ g 20 = x.c.cl ∧ g 29 = x.cell ∧ MemOk x d.dmem ∧ RtKept x d.dmem ∧ d.df = false

/-- At `c17`: and the closure's words, ghost `41` the cell's `Vec`. -/
def P17 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 20 = x.c.cl ∧ g 21 = x.c.fp ∧ g 22 = x.c.view ∧ g 29 = x.cell ∧ g 41 = x.cell + 8#64 ∧
    MemOk x d.dmem ∧ RtKept x d.dmem ∧ d.df = false

/-- The ghosts of the head's regions from the closure on, and the tile (ghost `30`) `x.t`. -/
def HG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  g 20 = x.c.cl ∧ g 21 = x.c.fp ∧ g 22 = x.c.view ∧ g 23 = x.c.cap ∧ g 29 = x.cell ∧
    g 41 = x.cell + 8#64 ∧ (g 30).toNat = x.t

/-- The runtime and the scratches as the pool's `RtStep` has them from the entry, worker `0`'s
holding some lines, the runtime owning only outer memory or what was not data memory at the
entry; the hole left alone. -/
def RtNow [Kraken.Labels] (x : Ctx) (d : MachineData) : Prop :=
  ∃ σ l, RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ (Function.update x.lines 0 l) x.m0 d ∧
    (∀ p, σ.own p → x.Out p ∨ Unm x.m0 p) ∧ x.HoleIn d.dmem

/-- The tiles `[lo, t)` in the output. -/
def Done [Kraken.Labels] (x : Ctx) (t : Nat) (d : DataMem) : Prop :=
  ∀ t', (reg x.m0 .rsi).toNat ≤ t' → t' < t → ∀ i < x.c.chunk,
    BytesAt d (x.c.outAddr t' i) (x.c.tileBytes x.m0.dmem t' i)

/-- The heap part: the tiles `[lo, t)` of the output, and what was not data memory at the entry
(the scratch's lines may be there, and an edge writes them as an edge writes the heap part). -/
def Hh [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  (∃ t, (reg x.m0 .rsi).toNat ≤ t ∧ t < (g 30).toNat ∧ InRange (x.c.outAddr t 0) (8 * x.c.chunk) p) ∨
    Unm x.m0 p

/-- **At the task loop's head**: the regions' ghosts, the tile `t` (ghost `30`) in `[lo, hi)`, the
tiles before it done, the bytes the closure only reads as at the entry, the runtime (`RtNow`), the
direction flag clear. -/
def Ph [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  HG x g ∧ (reg x.m0 .rsi).toNat ≤ (g 30).toNat ∧ (g 30).toNat < (reg x.m0 .rdx).toNat ∧
    Done x (g 30).toNat d.dmem ∧ MemOk x d.dmem ∧ RtNow x d ∧ d.df = false

/-- **The bytes a step may change** without touching the regions of `TlmPre`: the call's stack,
the outer memory, what was not data memory at the entry, and the workers' scratches. -/
def Foot [Kraken.Labels] (x : Ctx) (p : BitVec 64) : Prop :=
  scratchRet x.m0 x.n p ∨ x.Out p ∨ Unm x.m0 p ∨
    ∃ i < x.T, InScratch (scratchCell (x.tbs i) x.off) (x.lines i) p

end

public section

/-! ## Bytes and ranges -/

theorem inRange_off {a : BitVec 64} {n o i : Nat} (hn : n ≤ 2 ^ 64) (h : o + i < n) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

theorem mapped_of_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hq : InRange a n q) : (d.get? q).isSome := by
  have := h _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem mapped8 {d : DataMem} {a w : BitVec 64} (h : KeccakF.WordAt d a w) : Mapped d a 8 :=
  fun i hi ↦ by rw [h i (by simpa using hi)]; rfl

/-- A region the closure only reads stays data memory. -/
theorem Ok.roKept [Kraken.Labels] {x : Ctx} (hx : Ok x) {a : BitVec 64} {n : Nat} (hq : (a, n) ∈ roRegions x)
    (hma : Mapped x.m0.dmem a n) {d : DataMem} (hk : KeptRel (rtRel x.Rel) x.m0.dmem d) : Mapped d a n :=
  fun i hi ↦ by
    have hc := hx.regions _ (List.mem_of_mem_tail hq) _ (inRange_self hi)
    exact hk.getRt (not_rel hc.2.1 (hc.2.2.2 0 hx.tlsT)) (hma i hi)

/-- Lines with a byte are not empty. -/
theorem lines_pos {l : BitVec 64 × Nat} {p : BitVec 64} (h : InRange (lineBlock l).1 (lineBlock l).2 p) : 0 < l.2 := by
  rcases Nat.eq_zero_or_pos l.2 with h' | h'
  · unfold InRange lineBlock at h; simp only [h', Nat.mul_zero] at h; omega
  · exact h'

/-- A region's lookup in a cut. -/
theorem regions_some {c : Cut2} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) : ∃ q, c.rs[r]? = some q ∧ b = g q.1 ∧ n = q.2 := by
  rw [Cut.regions_get] at hb
  cases hq : c.rs[r]? with
  | none => rw [hq] at hb; cases hb
  | some q =>
    rw [hq] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨q, rfl, hb.1.symm, hb.2.symm⟩

theorem cl_mem {x : Ctx} [Kraken.Labels] : (x.c.cl, 16) ∈ roRegions x := by
  simp [roRegions, tlmRegions, TCapture.reads]
theorem fp_mem {x : Ctx} [Kraken.Labels] : (x.c.fp, 8) ∈ roRegions x := by
  simp [roRegions, tlmRegions, TCapture.reads]
theorem view_mem {x : Ctx} [Kraken.Labels] : (x.c.view, 24) ∈ roRegions x := by
  simp [roRegions, tlmRegions, TCapture.reads]
theorem cap_mem {x : Ctx} [Kraken.Labels] : (x.c.cap, 56) ∈ roRegions x := by
  simp [roRegions, tlmRegions, TCapture.reads]

end

public section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.noWrapR (hx : Ok x) : ∀ r ∈ tlmRegions x.c x.a, NoWrap r.1 r.2 :=
  hx.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.tls (hx : Ok x) : TlsScratch x.σ0 x.T x.tbs x.off x.lines x.m0.dmem := hx.2.2.2.1

theorem Ok.tlsAt (hx : Ok x) : TlsAt x.m0.dmem x.off := hx.2.2.2.2.1

/-- A byte of the call's stack is data memory at the entry. -/
theorem Ok.stackMapped (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) :
    (x.m0.dmem.get? p).isSome :=
  mapped_of_inRange hx.stack.2.2 hp

/-- The memory the closure only reads, as at the entry, under a change of memory on the call's
stack, in the dispatcher's scratch, the outer memory and what was unmapped. -/
theorem Ok.memOk (hx : Ok x) {d : DataMem} {R : BitVec 64 → Prop} (hs : SameOutside x.m0.dmem d R)
    (hR : ∀ a, R a → scratchRet x.m0 x.n a ∨ InScratch x.cell (x.lines 0) a ∨ x.Out a ∨ Unm x.m0 a) :
    MemOk x d := fun q hq p hp hm ↦ hs p fun h ↦ by
  have hc := hx.regions q (List.mem_of_mem_tail hq) p hp
  rcases hR p h with h | h | h | h
  · exact hc.1 h
  · exact hc.2.2.2 0 hx.tlsT h
  · exact not_out hc.1 hc.2.1 (hc.2.2.2 0 hx.tlsT) h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- A byte of a region of `TlmPre` that was data memory at the entry is no step's (`Foot`). -/
theorem Ok.notFoot (hx : Ok x) {r : BitVec 64 × Nat} (hr : r ∈ tlmRegions x.c x.a) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) (hm : (x.m0.dmem.get? p).isSome) : ¬ Foot x p := by
  have hc := hx.regions r hr p hp
  rintro (h | h | h | ⟨i, hi, h⟩)
  · exact hc.1 h
  · exact not_out hc.1 hc.2.1 (hc.2.2.2 0 hx.tlsT) h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · exact hc.2.2.2 i hi h

/-- `MemOk` under a change of memory in a step's bytes (`Foot`). -/
theorem MemOk.trans (hx : Ok x) {d d' : DataMem} (h : MemOk x d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ a, W a → Foot x a) : MemOk x d' :=
  fun q hq p hp hm ↦ (hs p fun hw ↦ hx.notFoot (List.mem_of_mem_tail hq) hp hm (hW p hw)).trans
    (h q hq p hp hm)

/-- A word of a region the closure only reads, as at the entry. -/
theorem MemOk.word (hx : Ok x) {d : DataMem} (h : MemOk x d) {q : BitVec 64 × Nat} (hq : q ∈ roRegions x)
    {o : Nat} (ho : o + 8 ≤ q.2) {a w : BitVec 64} (ha : q.1 + BitVec.ofNat 64 o = a)
    (hw : KeccakF.WordAt x.m0.dmem a w) : KeccakF.WordAt d a w := by
  subst ha
  have hn : q.2 ≤ 2 ^ 64 := by have := hx.noWrapR q (List.mem_of_mem_tail hq); unfold NoWrap at this; omega
  refine BytesAt.of_same hw fun i hi ↦ ?_
  have hi' : i < 8 := by simpa using hi
  exact h q hq _ (inRange_off hn (by omega)) (by rw [hw i hi]; rfl)

/-- The runtime as at `c15`, under a change of memory on the call's stack. -/
theorem RtKept.of_same (hx : Ok x) {d d' : DataMem} (h : RtKept x d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : ∀ a, W a → scratchRet x.m0 x.n a) :
    RtKept x d' := by
  obtain ⟨σ, hrt, hl, ho, hth, hh⟩ := h
  refine ⟨σ, ⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun hw ↦ ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi hw ↦ hx.gotOffStack hl hi (hW _ hw)⟩, hl, ho, hth,
    hh.frame hs fun a h ↦ .inl (hx.stackMapped (hW a h))⟩
  rcases ho p hp with h | h
  · exact hx.stackNotOwn (hW p hw) h
  · unfold Unm at h
    have := hx.stackMapped (hW p hw)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The runtime at the head**: from `c15`'s, the scratches kept. -/
theorem Ok.rtNow (hx : Ok x) {d : MachineData} (hrk : RtKept x d.dmem)
    (hk : KeptRel (rtRel x.Rel) x.m0.dmem d.dmem) {R : BitVec 64 → Prop} (hs : SameOutside x.m0.dmem d.dmem R)
    (hR : ∀ a, R a → scratchRet x.m0 x.n a ∨ x.Out a ∨ Unm x.m0 a) : RtNow x d := by
  obtain ⟨σ, hrt, hl, ho, hth, hh⟩ := hrk
  refine ⟨σ, x.lines 0, ?_, fun p hp ↦ (ho p hp).elim (fun h ↦ .inl (.inr (.inl h))) .inr, hh⟩
  rw [Function.update_eq_self]
  have hts := hx.tls
  have hcell : ∀ i < x.T, ∀ j < scratchCellBytes,
      InRange (scratchCell (x.tbs i) x.off) scratchCellBytes
        (scratchCell (x.tbs i) x.off + BitVec.ofNat 64 j) := fun i _ j hj ↦ by
    rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    simp only [scratchCellBytes] at hj ⊢
    omega
  -- A cell and a thread's words are none of what the calls may release: the lines are a live block.
  have hoff : ∀ i < x.T, ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p ∨ ThreadWord x.tbs i p →
      ¬ x.σ0.own p ∧ ¬ x.Rel p := fun i hi p hp ↦ by
    have ho : ¬ x.σ0.own p := hp.elim (fun h ↦ ((hts i hi).2.2.2.1 p h).1) fun h ↦ ((hts i hi).2.2.2.2.2.1 p h).2.1
    exact ⟨ho, fun h ↦ h.elim ho fun h ↦ (hts i hi).2.2.2.2.2.2 p hp _ ((hts 0 hx.tlsT).2.1 (lines_pos h)) h⟩
  refine ⟨hrt, fun i hi ↦ ⟨(hts i hi).1.of_inScratch
      (fun q hq hm ↦ hq.elim (fun h ↦ hk.getRt (hoff i hi q (.inl h)).2 hm) fun h ↦
        mapped_of_inRange (hrt.2.1.2.2 _ (by rw [hl]; exact (hts i hi).2.1 (lines_pos h))).1 h)
      hs fun j hj hm h ↦ ?_,
    fun h ↦ by rw [hl]; exact (hts i hi).2.1 h, (hts i hi).2.2.1,
    fun p hp ↦ ⟨fun hown ↦ ?_, ((hts i hi).2.2.2.1 p hp).2⟩, by rw [hth.1]; exact (hts i hi).2.2.2.2.1,
    fun p hp ↦ ⟨hk.getRt (hoff i hi p (.inr hp)).2 ((hts i hi).2.2.2.2.2.1 p hp).1, fun hown ↦ ?_,
      ((hts i hi).2.2.2.2.2.1 p hp).2.2⟩, by rw [hl]; exact (hts i hi).2.2.2.2.2.2⟩,
    fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun b hb _ ↦ by rw [hl]; exact hb,
    fun p hp ↦ (ho p hp).elim .inl fun h ↦ .inr (.inl h), fun b hb hn ↦ absurd (by rw [← hl]; exact hb) hn, hth⟩
  · have hin := hcell i hi j hj
    rcases hR _ h with h | (h | h | h) | h
    · exact hx.scratchOff i hi _ (.inl hin) h
    · exact hx.scratchOff i hi _ (.inl hin) (outLow h)
    · exact ((hts i hi).2.2.2.1 _ hin).1 h
    · by_cases hi0 : i = 0
      · subst hi0
        exact ((hts 0 hi).2.2.2.1 _ hin).2 h
      · exact (hts i hi).2.2.1 0 hx.tlsT hi0 _ (.inl hin) (.inr h)
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
  · rcases ho p hown with h | h
    · exact ((hts i hi).2.2.2.1 p hp).1 h
    · unfold Unm at h
      have := mapped_of_inRange (hts i hi).1.2.2.2.2.2.2.2.2.1 hp
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · rcases ho p hown with h | h
    · exact (hoff i hi p (.inr hp)).1 h
    · unfold Unm at h
      have := ((hts i hi).2.2.2.2.2.1 p hp).1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

end

public section
variable [Host] {k : Nat} {x : Ctx}

theorem g17_eq {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out H c P g st (rtRel x.Rel)) : g 17 = x.fb := by
  have := hA.fixed.base
  show g 17 = rspOf x.m0 - 176#64
  rw [← this]
  exact (BitVec.add_sub_cancel _ _).symm

/-- The prologue's cuts write only the frame: what the closure only reads is as at the entry. -/
theorem Ok.memOk_pro (hx : Ok x) {c : Cut2} (hd : c.dirty = [(0, 0, 176)])
    (h0 : c.rs[0]? = some (17, 184)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 176 x.Out NoH c P g st (rtRel x.Rel)) :
    MemOk x st.data.dmem :=
  hx.memOk hA.frame fun a h ↦ by
    rcases h with h | h | h | h
    · rw [hd] at h
      exact .inl (hx.frameLim h0 (g17_eq hA) (by decide) h).1
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **A new region the closure only reads**, at a cut whose regions that are not read-only have
bytes on the call's stack or in the dispatcher's scratch. -/
theorem Ok.freshRo (hx : Ok x) {B : Cut2} {g' : Nat → BitVec 64} {d : DataMem} {r : Nat}
    {b : BitVec 64} {n : Nat} (hq : (b, n) ∈ roRegions x) (hn : 0 < n) (hro : r ∈ B.ro)
    (hborn : r ∉ B.born) (hmap : Mapped d b n)
    (hrw : ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → r2 ∉ B.ro →
      0 < n2 ∧ ∀ j < n2, scratchRet x.m0 x.n (b2 + BitVec.ofNat 64 j) ∨
        InScratch x.cell (x.lines 0) (b2 + BitVec.ofNat 64 j)) {m0 : MachineData} :
    Mapped d b n ∧ NoWrap b n ∧
    (∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2) ∧
    (r ∉ B.born → ∀ i < n, ¬x.Out (b + BitVec.ofNat 64 i)) ∧
    (r ∈ B.born → ∀ i < n, x.Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
  have hq' := List.mem_of_mem_tail hq
  refine ⟨hmap, hx.noWrapR _ hq', fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ i hi ↦ ?_,
    fun h ↦ absurd h hborn⟩
  · obtain ⟨hn2, hw⟩ := hrw r2 b2 n2 hne hb2 (hro2.resolve_left (not_not_intro hro))
    refine apart_of_ne hn hn2 fun i hi j hj e ↦ ?_
    have hc := hx.regions _ hq' _ (inRange_self hi)
    rcases hw j hj with h | h
    · exact hc.1 (by rw [e]; exact h)
    · exact hc.2.2.2 0 hx.tlsT (by rw [e]; exact h)
  · have hc := hx.regions _ hq' _ (inRange_self hi)
    exact not_out hc.1 hc.2.1 (hc.2.2.2 0 hx.tlsT)

/-- The frame's bytes are on the call's stack. -/
theorem Ok.frameRet (hx : Ok x) : 0 < 184 ∧ ∀ j < 184, scratchRet x.m0 x.n (x.fb + BitVec.ofNat 64 j) ∨
    InScratch x.cell (x.lines 0) (x.fb + BitVec.ofNat 64 j) :=
  ⟨by decide, fun _ hj ↦ .inl (hx.frameByte hj).2.1⟩

/-- `SCRATCH`'s cell: the dispatcher's block of thread-local storage plus `@DTPOFF`. -/
theorem cell_eq (hx : Ok x) {tb : BitVec 64} (htb : tb = x.tbs 0) :
    tb + (Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec = x.cell := by
  rw [htb, show scratchLbl = scratchSym from rfl, ← hx.tlsAt.2.2.2]
  rfl

/-- **`c15` to `c16`**: the cell's address. -/
theorem c15_c16 (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out NoH c15 (P15 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out NoH c16 (P16 x) g' st' (rtRel x.Rel)) st := by
  obtain ⟨g42, g20, hrt, hdf⟩ := hA.p
  have hmo := hx.memOk_pro rfl rfl hA
  refine At2.walk hp hA w15 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st' ⟨hm, _, hpc⟩
  refine .done _ ⟨gOf [(29, .bin .add .W64 (.var 42) dtpS)] (c15.envAt k g st.data), ?_⟩
  have hok := w15_0
  have hwi : writesWithin w15.S0 [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  let env := c15.envAt k g st.data
  have e17 : gOf [(29, .bin .add .W64 (.var 42) dtpS)] env 17 = x.fb := (g17_eq hA : g 17 = x.fb)
  have e20 : gOf [(29, .bin .add .W64 (.var 42) dtpS)] env 20 = x.c.cl := g20
  have e29 : gOf [(29, .bin .add .W64 (.var 42) dtpS)] env 29 = x.cell := by
    show g 42 + (Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec = _
    exact cell_eq hx g42
  have hmap := hx.capture
  refine hA.next (S := w15.S0) (B := c16) (σ := [(29, .bin .add .W64 (.var 42) dtpS)]) (p := 4)
    (lim := []) hm hpc hok ?_ ?_ (fun q hq ↦ by simp [c16, pro] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w15_cov (fun _ h ↦ h))
    ⟨g42, g20, e29, hmo.trans hx hW fun _ ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil,
      hrt.of_same hx hk hW fun _ ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil, hm.df.trans hdf⟩
  · intro r hr b n hb
    obtain ⟨q, hq, rfl, rfl⟩ := regions_some hb
    rcases r with _ | _ | _ | _ | _ | r
    iterate 4 exact absurd hr (by decide)
    · simp only [c16, pro, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      dsimp only
      rw [e20]
      refine hx.freshRo cl_mem (by decide) (by decide) (by decide)
        (hx.roKept cl_mem (Mapped.append (mapped8 hmap.2.1) (mapped8 hmap.2.2.1)) (hA.kept.trans hk))
        fun r2 b2 n2 hne hb2 hro2 ↦ ?_
      obtain ⟨q2, hq2, rfl, rfl⟩ := regions_some hb2
      rcases r2 with _ | _ | _ | _ | _ | r2
      · simp only [c16, pro, rs0, List.cons_append, List.getElem?_cons_zero,
          Option.some.injEq] at hq2
        subst hq2
        dsimp only
        rw [e17]
        exact hx.frameRet
      iterate 4 exact absurd (by decide) hro2
      · simp [c16, pro, rs0] at hq2
    · simp [c16, pro, rs0] at hq
  · intro q hq
    simp only [c16, pro, List.mem_singleton] at hq
    subst hq
    rw [Env.base_eq (b := gOf [(29, .bin .add .W64 (.var 42) dtpS)] env 20) (n := 16) rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

/-- A word of a region at a cut, as the environment loads it. -/
theorem load_at {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    {o : Nat} {a w : BitVec 64} (ha : b + BitVec.ofNat 64 o = a) (h : KeccakF.WordAt env.mem0 a w) :
    (Sym.load r o 8).eval env = w :=
  KeccakF.load_of_wordAt (by rw [Env.base_eq hb, ha]; exact h)

omit [Host] in
/-- A region's base, as an alias at offset `0` states it. -/
theorem base_at {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) :
    b = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **`c16` to `c17`**: the closure's words, the cell's `Vec`. -/
theorem c16_c17 (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out NoH c16 (P16 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out NoH c17 (P17 x) g' st' (rtRel x.Rel)) st := by
  obtain ⟨g42, g20, g29, hmo, hrt, hdf⟩ := hA.p
  refine At2.walk hp hA w16 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st' ⟨hm, _, hpc⟩
  let σ : List (Nat × Sym) := [(21, .load 4 0 8), (22, .load 4 8 8), (41, v41S)]
  let env := c16.envAt k g st.data
  refine .done _ ⟨gOf σ env, ?_⟩
  have hok := w16_0
  have hwi : writesWithin w16.S0 [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hmap := hx.capture
  have hmo' := hmo.trans hx hW fun _ ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have e17 : gOf σ env 17 = x.fb := (g17_eq hA : g 17 = x.fb)
  have e20 : gOf σ env 20 = x.c.cl := g20
  have e29 : gOf σ env 29 = x.cell := g29
  have e21 : gOf σ env 21 = x.c.fp :=
    load_at (env := env) (b := g 20) (n := 16) rfl (by rw [g20]; exact BitVec.add_zero _)
      (hmo.word hx cl_mem (o := 0) (by simp) (BitVec.add_zero _) hmap.2.1)
  have e22 : gOf σ env 22 = x.c.view :=
    load_at (env := env) (b := g 20) (n := 16) rfl (by rw [g20])
      (hmo.word hx cl_mem (o := 8) (by simp) rfl hmap.2.2.1)
  have e41 : gOf σ env 41 = x.cell + 8#64 := by
    show g 42 + ((Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec + BitVec.ofInt 64 8) = _
    rw [← BitVec.add_assoc, cell_eq hx g42]
    rfl
  have hk' := hA.kept.trans hk
  refine hA.next (S := w16.S0) (B := c17) (σ := σ) (p := 5) (lim := []) hm hpc hok ?_ ?_
    (fun q hq ↦ by simp [c17, pro] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w16_cov (fun _ h ↦ h))
    ⟨e20, e21, e22, e29, e41, hmo', hrt.of_same hx hk hW fun _ ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil,
      hm.df.trans hdf⟩
  · intro r hr b n hb
    obtain ⟨q, hq, rfl, rfl⟩ := regions_some hb
    have hrw : ∀ r2 b2 n2, r2 ≠ r → (c17.regions (gOf σ env))[r2]? = some (b2, n2) → r2 ∉ c17.ro →
        0 < n2 ∧ ∀ j < n2, scratchRet x.m0 x.n (b2 + BitVec.ofNat 64 j) ∨
          InScratch x.cell (x.lines 0) (b2 + BitVec.ofNat 64 j) := fun r2 b2 n2 _ hb2 hro2 ↦ by
      obtain ⟨q2, hq2, rfl, rfl⟩ := regions_some hb2
      rcases r2 with _ | _ | _ | _ | _ | _ | _ | r2
      · simp [c17, pro, rs0] at hq2
        subst hq2
        dsimp only
        rw [e17]
        exact hx.frameRet
      iterate 6 exact absurd (by decide) hro2
      · simp [c17, pro, rs0] at hq2
    rcases r with _ | _ | _ | _ | _ | _ | _ | r
    iterate 5 exact absurd hr (by decide)
    · simp [c17, pro, rs0] at hq
      subst hq
      dsimp only
      rw [e21]
      exact hx.freshRo fp_mem (by decide) (by decide) (by decide)
        (hx.roKept fp_mem (mapped8 hmap.2.2.2.1) hk') hrw
    · simp [c17, pro, rs0] at hq
      subst hq
      dsimp only
      rw [e22]
      exact hx.freshRo view_mem (by decide) (by decide) (by decide)
        (hx.roKept view_mem (Mapped.append (Mapped.append (mapped8 hmap.2.2.2.2.1) (mapped8 hmap.2.2.2.2.2.1))
          (mapped8 hmap.2.2.2.2.2.2.1)) hk') hrw
    · simp [c17, pro, rs0] at hq
  · have hmo'' : MemOk x st'.data.dmem := hmo'
    have hb4 : (c17.envAt k (gOf σ env) st'.data).regions[4]? = some (x.c.cl, 16) := by
      show some (gOf σ env 20, 16) = _; rw [e20]
    have hb5 : (c17.envAt k (gOf σ env) st'.data).regions[5]? = some (x.c.fp, 8) := by
      show some (gOf σ env 21, 8) = _; rw [e21]
    have hb6 : (c17.envAt k (gOf σ env) st'.data).regions[6]? = some (x.c.view, 24) := by
      show some (gOf σ env 22, 24) = _; rw [e22]
    intro q hq
    simp only [c17, pro, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · show gOf σ env 20 = _; rw [e20]; exact base_at hb4
    · show gOf σ env 21 = _; rw [e21]; exact base_at hb5
    · show gOf σ env 22 = _; rw [e22]; exact base_at hb6
    · rw [load_at hb4 (BitVec.add_zero _) (hmo''.word hx cl_mem (o := 0) (by simp) (BitVec.add_zero _)
        hmap.2.1)]
      exact base_at hb5
    · rw [load_at hb4 rfl (hmo''.word hx cl_mem (o := 8) (by simp) rfl hmap.2.2.1)]
      exact base_at hb6

/-- A byte of a region the closure only reads is in no byte of the dispatcher's scratch. -/
theorem Ok.roNot (hx : Ok x) {q : BitVec 64 × Nat} (hq : q ∈ roRegions x) {j : Nat} (hj : j < q.2) :
    ¬ InScratch x.cell (x.lines 0) (q.1 + BitVec.ofNat 64 j) :=
  (hx.regions q (List.mem_of_mem_tail hq) _ (inRange_self hj)).2.2.2 0 hx.tlsT

/-- **The head's regions are data memory at the entry**, at a cut whose first nine regions are the
head's. -/
theorem Ok.mappedH (hx : Ok x) {c : Cut2} (hc : c.rs.take 9 = rsH) {g : Nat → BitVec 64}
    (hHG : HG x g) (e17 : g 17 = x.fb) (e5 : g 5 = x.a) (e18 : g 18 = gotAddr "memcpy")
    (e19 : g 19 = gotAddr "memset") {r : Nat} (hr : r < 9) {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) : Mapped x.m0.dmem b n := by
  obtain ⟨h20, h21, h22, h23, h29, -⟩ := hHG
  have hmap := hx.capture
  rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc] at hb
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals simp only [rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  · obtain ⟨rfl, rfl⟩ := hb; rw [e17]; exact hx.frameMapped
  · obtain ⟨rfl, rfl⟩ := hb; rw [e5]; exact mapped8 hmap.1
  · obtain ⟨rfl, rfl⟩ := hb; rw [e18]; exact (hx.got.1 _ memcpy_mem).1.1
  · obtain ⟨rfl, rfl⟩ := hb; rw [e19]; exact (hx.got.1 _ memset_mem).1.1
  · obtain ⟨rfl, rfl⟩ := hb; rw [h20]; exact Mapped.append (mapped8 hmap.2.1) (mapped8 hmap.2.2.1)
  · obtain ⟨rfl, rfl⟩ := hb; rw [h21]; exact mapped8 hmap.2.2.2.1
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h22]
    exact Mapped.append (Mapped.append (mapped8 hmap.2.2.2.2.1) (mapped8 hmap.2.2.2.2.2.1))
      (mapped8 hmap.2.2.2.2.2.2.1)
  · obtain ⟨rfl, rfl⟩ := hb
    rw [h23]
    exact Mapped.append (Mapped.append (Mapped.append (Mapped.append (Mapped.append
      (Mapped.append (mapped8 hmap.2.2.2.2.2.2.2.1) (mapped8 hmap.2.2.2.2.2.2.2.2.1))
      (mapped8 hmap.2.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.1))
      (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · obtain ⟨rfl, rfl⟩ := hb; rw [h29]; exact (hx.tls 0 hx.tlsT).1.2.2.2.2.2.2.2.2.1
  · omega

/-- **The aliases of the head's regions** (`aliasesH`) at a cut whose first nine regions are the
head's. -/
theorem aliasesH_eval (hx : Ok x) {c : Cut2} (hc : c.rs.take 9 = rsH) {g : Nat → BitVec 64}
    {d : MachineData} (hHG : HG x g) (hmo : MemOk x d.dmem) : ∀ q ∈ aliasesH,
      q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨h20, h21, h22, h23, h29, h41, -⟩ := hHG
  have hmap := hx.capture
  have hr : ∀ r, r < 9 → (c.envAt k g d).regions[r]? = (rsH[r]?).map fun p ↦ (g p.1, p.2) :=
    fun r hr ↦ by
      show (c.regions g)[r]? = _
      rw [Cut.regions_get, ← hc, List.getElem?_take_of_lt hr]
  have hb4 : (c.envAt k g d).regions[4]? = some (x.c.cl, 16) := by
    rw [hr 4 (by decide), ← h20]; rfl
  have hb5 : (c.envAt k g d).regions[5]? = some (x.c.fp, 8) := by
    rw [hr 5 (by decide), ← h21]; rfl
  have hb6 : (c.envAt k g d).regions[6]? = some (x.c.view, 24) := by
    rw [hr 6 (by decide), ← h22]; rfl
  have hb7 : (c.envAt k g d).regions[7]? = some (x.c.cap, 56) := by
    rw [hr 7 (by decide), ← h23]; rfl
  have hb8 : (c.envAt k g d).regions[8]? = some (x.cell, 40) := by
    rw [hr 8 (by decide), ← h29]; rfl
  intro q hq
  simp only [aliasesH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show g 20 = _; rw [h20]; exact base_at hb4
  · show g 21 = _; rw [h21]; exact base_at hb5
  · show g 22 = _; rw [h22]; exact base_at hb6
  · show g 23 = _; rw [h23]; exact base_at hb7
  · show g 29 = _; rw [h29]; exact base_at hb8
  · show g 41 = _; rw [h41, Env.base_eq hb8]; rfl
  · rw [load_at hb4 (BitVec.add_zero _) (hmo.word hx cl_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.1)]
    exact base_at hb5
  · rw [load_at hb4 rfl (hmo.word hx cl_mem (o := 8) (by simp) rfl hmap.2.2.1)]
    exact base_at hb6
  · rw [load_at hb5 (BitVec.add_zero _) (hmo.word hx fp_mem (o := 0) (by simp) (BitVec.add_zero _)
      hmap.2.2.2.1)]
    exact base_at hb7

/-- **`c17` to the task loop's head**, at the first tile: the captures and the cell become regions. -/
theorem c17_head (hp : Placed code k) (hx : Ok x)
    (hlt : (reg x.m0 .rsi).toNat < (reg x.m0 .rdx).toNat) (ht : x.t = (reg x.m0 .rsi).toNat) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out NoH c17 (P17 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) head (Ph x) g' st' (rtRel x.Rel)) st := by
  obtain ⟨g20, g21, g22, g29, g41, hmo, hrt, hdf⟩ := hA.p
  refine At2.walk hp hA w17 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  intro st' ⟨hm, _, hpc⟩
  let σ : List (Nat × Sym) := [(23, .load 5 0 8), (30, .var 4)]
  let env := c17.envAt k g st.data
  refine .done _ ⟨gOf σ env, ?_⟩
  have hok := w17_0
  have hwi : writesWithin w17.S0 [(0, 8, 88)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hWs : ∀ a, InLim env [(0, 8, 88)] a → scratchRet x.m0 x.n a := fun a h ↦
    (hx.frameLim (c := c17) rfl (g17_eq hA) (by decide) h).1
  have hmap := hx.capture
  have hmo' := hmo.trans hx hW fun a h ↦ .inl (hWs a h)
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hts := hx.tls 0 hx.tlsT
  have e17 : gOf σ env 17 = x.fb := (g17_eq hA : g 17 = x.fb)
  have e5 : gOf σ env 5 = x.a := hA.fixed.regs .rdi
  have e18 : gOf σ env 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : gOf σ env 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have e20 : gOf σ env 20 = x.c.cl := g20
  have e21 : gOf σ env 21 = x.c.fp := g21
  have e22 : gOf σ env 22 = x.c.view := g22
  have e29 : gOf σ env 29 = x.cell := g29
  have e41 : gOf σ env 41 = x.cell + 8#64 := g41
  have e23 : gOf σ env 23 = x.c.cap :=
    load_at (env := env) (b := g 21) (n := 8) rfl (by rw [g21]; exact BitVec.add_zero _)
      (hmo.word hx fp_mem (o := 0) (by simp) (BitVec.add_zero _) hmap.2.2.2.1)
  have e30 : gOf σ env 30 = reg x.m0 .rsi := hA.fixed.regs .rsi
  -- The memory at the head, from the entry: the frame, the outer memory, what was unmapped.
  have hs := hA.frame.trans hW
  have hR : ∀ a, ((InLim env c17.dirty a ∨ NoH g a ∨ x.Out a ∨ Unm x.m0 a) ∨
      InLim env [(0, 8, 88)] a) → scratchRet x.m0 x.n a ∨ x.Out a ∨ Unm x.m0 a := fun a h ↦ by
    rcases h with (h | h | h | h) | h
    · exact .inl (hx.frameLim (c := c17) rfl (g17_eq hA) (by decide) h).1
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (hWs a h)
  have hP : Ph x (gOf σ env) st'.data := by
    refine ⟨⟨e20, e21, e22, e23, e29, e41, by rw [e30, ht]⟩, by rw [e30], by rw [e30]; exact hlt, ?_, hmo',
      hx.rtNow (hrt.of_same hx hk hW hWs) hk' hs hR, hm.df.trans hdf⟩
    intro t h1 h2
    rw [e30] at h2
    omega
  refine hA.next (S := w17.S0) (B := head) (σ := σ) (p := 7) (lim := [(0, 8, 88)]) hm hpc hok ?_ ?_
    (fun q hq ↦ by simp [head] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w17_cov (H' := Hh x (gOf σ env)) fun _ h ↦ h.elim) hP
  · intro r hr b n hb
    obtain ⟨q, hq, rfl, rfl⟩ := regions_some hb
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r
    iterate 7 exact absurd hr (by decide)
    · -- the captures
      simp [head, rsH, rs0] at hq
      subst hq
      dsimp only
      rw [e23]
      refine hx.freshRo cap_mem (by decide) (by decide) (by decide)
        (hx.roKept cap_mem (Mapped.append (Mapped.append (Mapped.append (Mapped.append (Mapped.append
          (Mapped.append (mapped8 hmap.2.2.2.2.2.2.2.1) (mapped8 hmap.2.2.2.2.2.2.2.2.1))
          (mapped8 hmap.2.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.1))
          (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.1)) (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.1))
          (mapped8 hmap.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) hk')
        fun r2 b2 n2 _ hb2 hro2 ↦ ?_
      obtain ⟨q2, hq2, rfl, rfl⟩ := regions_some hb2
      rcases r2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | r2
      · simp [head, rsH, rs0] at hq2
        subst hq2
        dsimp only
        rw [e17]
        exact hx.frameRet
      iterate 7 exact absurd (by decide) hro2
      · simp [head, rsH, rs0] at hq2
        subst hq2
        dsimp only
        rw [e29]
        exact ⟨by decide, fun j hj ↦ .inr (.inl (inRange_self hj))⟩
      · simp [head, rsH, rs0] at hq2
    · -- the dispatcher's `SCRATCH` cell
      simp [head, rsH, rs0] at hq
      subst hq
      dsimp only
      rw [e29]
      have cellApart : ∀ b2 n2, 0 < n2 →
          (∀ j < n2, ¬ InScratch x.cell (x.lines 0) (b2 + BitVec.ofNat 64 j)) → Apart x.cell 40 b2 n2 :=
        fun b2 n2 hn2 h ↦ apart_of_ne (by decide) hn2 fun i hi j hj e ↦
          h j hj (by rw [← e]; exact .inl (inRange_self hi))
      refine ⟨fun i hi ↦ hk'.getRt (fun h ↦ h.elim (hts.2.2.2.1 _ (inRange_self hi)).1
          (hts.2.2.2.1 _ (inRange_self hi)).2) (hts.1.2.2.2.2.2.2.2.2.1 i hi), hts.1.2.2.2.2.2.2.2.2.2,
        fun r2 b2 n2 hne hb2 _ ↦ ?_,
        fun _ i hi ho ↦ ?_, fun h ↦ absurd h (by decide)⟩
      · obtain ⟨q2, hq2, rfl, rfl⟩ := regions_some hb2
        rcases r2 with _ | _ | _ | _ | _ | _ | _ | _ | _ | r2 <;>
          simp [head, rsH, rs0] at hq2 <;> subst hq2
        · rw [e17]
          exact cellApart _ _ (by decide) fun j hj hs ↦
            hx.scratchOff 0 hx.tlsT _ hs (hx.frameByte hj).2.1
        · rw [e5]
          exact cellApart _ _ (by decide) fun j hj hs ↦ (hx.aByte hj).2.2.2 0 hx.tlsT hs
        · rw [e18]
          exact cellApart _ _ (by decide) fun j hj hs ↦
            (hx.linesOff _ hs).2 _ memcpy_mem j hj (inRange_one.mpr rfl)
        · rw [e19]
          exact cellApart _ _ (by decide) fun j hj hs ↦
            (hx.linesOff _ hs).2 _ memset_mem j hj (inRange_one.mpr rfl)
        · rw [e20]
          exact cellApart _ _ (by decide) fun j hj ↦ hx.roNot cl_mem hj
        · rw [e21]
          exact cellApart _ _ (by decide) fun j hj ↦ hx.roNot fp_mem hj
        · rw [e22]
          exact cellApart _ _ (by decide) fun j hj ↦ hx.roNot view_mem hj
        · rw [e23]
          exact cellApart _ _ (by decide) fun j hj ↦ hx.roNot cap_mem hj
        · exact absurd rfl hne
      · have hin : InRange x.cell scratchCellBytes (x.cell + BitVec.ofNat 64 i) := inRange_self hi
        rcases ho with h | h | h
        · exact hx.scratchOff 0 hx.tlsT _ (.inl hin) (outLow h)
        · exact (hts.2.2.2.1 _ hin).1 h
        · exact (hts.2.2.2.1 _ hin).2 h
    · simp [head, rsH, rs0] at hq
  · exact aliasesH_eval (c := head) hx rfl ⟨e20, e21, e22, e23, e29, e41, by rw [e30, ht]⟩ hmo'

end

end ProverX64V3Clmul.Ntt.Transpose
