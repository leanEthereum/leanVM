module

public import ProverAsm.Commit.X64.Keep.JStep
public import ProverAsm.Commit.X64.Keep.Layout

/-!
# `commit_keeping`'s windows: the Merkle sink's clauses at `transform`'s call

`sinkReady`: `J` (`JInst` with the Merkle model `merkleModelX`) at `transform`'s call gives the sink's clauses
(`SinkReady`) for the Merkle sink's job with `MerklePre`, the job's bytes `merkleBytes` (the builder's header
words, in its frame slot `1344(%rsp)`, and its nodes and counters, in its regions), and the heap `merkleHeap`, the
flags' block once allocated.

The job's bytes are of two kinds, and each kind misses what the clauses keep them from:

- a frame byte (`slot_byte`) is protected (`Prot`): not on the callee's stack, which is below the frame; none of
  the runtime's, of its GOT slots or of a scratch; apart from the other frame slots and the start's regions
  (`RegionsApart`), not in a block handed out along the fragment (the window's buffer, the table's), and not a
  byte a dispatch reads (`FragmentFrame`'s `SharedApart`);
- a byte of the builder's blocks (`blk_byte`) is of a live block made of what the runtime could change at the
  start (`BlocksOk`): so it is no protected byte (the callee's stack, the frame, the start's regions, a byte a
  dispatch reads), no scratch cell, off the scratches' lines and apart from the window's buffer and the table's.

A byte a dispatch shares (`DispatchShared` and `GLOBAL_PANIC_COUNT`) is one it reads (`shared_reads`), at the start
too: the pool's memory only shrinks along the fragment (`DispatchRt`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

theorem eq_of_inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  simp only [InRange] at h
  bv_omega

/-- `transform`'s regions at `commit_keeping`'s call (`TransformPre`'s) are `callRegions`. -/
theorem callRegions_eq [Kraken.Labels] (m0 : MachineData) (msg : List K) (b w : Nat) (buf ev tb : BitVec 64) :
    (keepArgs m0 msg b w buf).regions (frameAt m0 480) (frameAt m0 1712) ev tb ++
      ProverAsm.Statement.tableRegions transformTables = callRegions m0 msg buf (8 * winWords m0 b) ev tb :=
  List.append_assoc _ _ _

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-! ## The bytes a dispatch reads -/

/-- **What a dispatch shares is what it reads**, at the start: the panic count and the statics by their
addresses, the pool's memory because it only shrinks along the fragment. -/
theorem shared_reads {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (h : InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨ DispatchShared pool wp T cell d.dmem q) :
    DispatchReads pool wp T cell m0.dmem q := by
  rcases h with h | h | h | h | h
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl (hrt.2.2.2.1 q h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- What the runtime could change at the start is no byte a dispatch reads. -/
theorem rtMem_not_reads (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hm : RtMem σ0 T sc.lines m0.dmem q) (hq : DispatchReads pool wp T cell m0.dmem q) : False := by
  have hR := h.2.2.1.reads hq
  exact rtMem_not_prot hm ⟨hR.2.1, poolReads_mapped h.2.2.2.2.1 (.inl hq),
    fun ⟨r', hr', hin⟩ ↦ hR.2.2.2 ⟨r', List.mem_append_left _ hr', hin⟩⟩

/-- A frame byte is no byte a dispatch reads. -/
theorem frame_not_reads (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hp : Fragment.InFrag m0 2888 q) (hq : DispatchReads pool wp T cell m0.dmem q) : False :=
  (h.2.2.1.reads hq).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hp⟩

/-! ## The job's bytes -/

/-- A byte off the runtime's memory, its GOT slots and the scratches is off the runtime (`OffRt`). -/
theorem offRt_of {σ : RtState} {lines : Nat → BitVec 64 × Nat} {q : BitVec 64} (ho : ¬ σ.own q)
    (hg : GotApart q 1) (hs : ¬ InRegions ({ sc with lines := lines }.regions T) q) :
    OffRt σ T sc.tbs sc.off lines q :=
  ⟨ho, hg, fun i hi hin ↦ hs (hin.elim
    (fun hc ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩)
    fun hl ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩)⟩

/-- The builder's slot is above a callee's stack, entered at the frame's base. -/
theorem slot_not_scratchRet (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {q : BitVec 64}
    (hq : InRange (frameAt m0 1344) 328 q) : ¬ scratchRet d Sr q := fun hs ↦ by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have e : (frameAt m0 1344).toNat = (rspOf m0).toNat + 1344 := toNat_add_ofNat _ _ (by omega)
  unfold scratchRet at hs
  rw [inRange_iff (by rw [hsub']; omega), hsub'] at hs
  rw [inRange_iff (by rw [e]; omega), e] at hq
  omega

/-- **A byte of the builder's slot** at `transform`'s call: not on the callee's stack, off the runtime, in none of
the call's regions and the scratches, and no byte a dispatch reads. -/
theorem slot_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {buf ev tb : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d)
    (hft : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d) {q : BitVec 64}
    (hq : InRange (frameAt m0 1344) 328 q) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (callRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
      ¬ DispatchReads pool wp T cell m0.dmem q := by
  have hF := h.2.2.1
  have hS : 8 ≤ S := by omega
  have hfr : Fragment.InFrag m0 2888 q := hF.inFrag_slot (by decide) hq
  have hP := prot_frame h hS hfr
  have hslot : ∀ {o k : Nat}, 0 < k → o + k ≤ 1344 ∨ 1672 ≤ o → o + k ≤ 2888 →
      ¬ InRange (frameAt m0 o) k q := fun hk hap hok hin ↦
    not_both_of_apart (apart_slots h hk (by decide) hok (by decide) (by omega)) (noWrap_slot h hk hok)
      (noWrap_slot h (by decide) (by decide)) hin hq
  have hrs : ∀ r ∈ rsK m0 msg, ¬ InRange r.1 r.2 q := fun r hr hin ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
    exact hap q (slot_loc h (o' := 1344) (n' := 328) (by decide) le_rfl le_rfl (by decide) (by decide) hq)
      ⟨r, hr, hin⟩
  refine ⟨slot_not_scratchRet h hSr hd hq,
    offRt_of (hP.not_own hrt) (GotApart.sub hF.gotApart fun x hx ↦ by rw [eq_of_inRange_one hx]; exact hfr)
      (hP.not_scratch hrt), ?_, frame_not_reads h hfr⟩
  rintro ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [callRegions, nttRegions, List.cons_append, List.nil_append, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
    · exact hslot (o := 480) (k := 48) (by decide) (.inl (by decide)) (by decide) hin
    · exact hslot (o := 320) (k := windowBytes) (by decide) (.inl (by decide)) (by decide) hin
    · exact hP.not_fresh hfb hin
    · exact hslot (o := 240) (k := 32) (by decide) (.inl (by decide)) (by decide) hin
    · exact hrs _ ((start_sub m0 msg).subset List.mem_cons_self) hin
    · exact hslot (o := 1712) (k := nttBytes) (by decide) (.inr (by decide)) (by decide) hin
    · exact hP.not_fresh (hft _ List.mem_cons_self (pos_of_inRange hin)) hin
    · exact hP.not_fresh (hft _ (List.mem_cons_of_mem _ List.mem_cons_self) (pos_of_inRange hin)) hin
    · exact hrs _ ((start_sub m0 msg).subset (List.mem_cons_of_mem _ hr)) hin
  · exact hP.not_scratch hrt ⟨r, hr, hin⟩

/-- **A byte of one of the builder's blocks** at `transform`'s call, the block live, made of what the runtime could
change at the start, off the scratches' lines and apart from the window's buffer and the table's: not on the
callee's stack, off the runtime, in none of the call's regions and the scratches, and no byte a dispatch reads. -/
theorem blk_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    (hla : LiveApart σ d.dmem) {buf ev tb : BitVec 64} {n : Nat}
    (hnwo : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, 0 < o.2 → NoWrap o.1 o.2)
    {r : BitVec 64 × Nat} (hrl : r ∈ σ.live) (hrm : ∀ a, InRange r.1 r.2 a → RtMem σ0 T sc.lines m0.dmem a)
    (hoff : OffLines T lines r) (hap : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, 0 < o.2 → Apart r.1 r.2 o.1 o.2)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (callRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
      ¬ DispatchReads pool wp T cell m0.dmem q := by
  have hF := h.2.2.1
  have hS : 8 ≤ S := by omega
  have hm := hrm q hq
  have hslot : ∀ {o k : Nat}, o + k ≤ 2888 → ¬ InRange (frameAt m0 o) k q := fun hok hin ↦
    rtMem_not_prot hm (prot_frame h hS (hF.inFrag_slot hok hin))
  have hos : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, ¬ InRange o.1 o.2 q := fun o ho hin ↦
    not_both_of_apart (hap o ho (pos_of_inRange hin)) (hla.2.2 r hrl).2.1 (hnwo o ho (pos_of_inRange hin)) hq hin
  have hsc : ¬ InRegions ({ sc with lines := lines }.regions T) q := fun ⟨r', hr', hin⟩ ↦ by
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact cell_not_rtMem h (List.mem_range.mp hi) hin hm
    · rw [List.mem_singleton.mp hr'] at hin
      exact hoff i (List.mem_range.mp hi) q hin hq
  refine ⟨fun hs ↦ ?_, offRt_of (live_not_own hla hrl hq)
      (GotApart.sub (hrt.1.2.2.2.1 r hrl) fun x hx ↦ by rw [eq_of_inRange_one hx]; exact hq) hsc, ?_,
    rtMem_not_reads h hm⟩
  · obtain ⟨h1, h2⟩ := callee_old h hSr hd hs
    exact rtMem_not_prot hm ⟨h1, h2, hF.2.2.2.2.2.2 q (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd hs)⟩
  rintro ⟨r', hr', hin⟩
  rcases List.mem_append.mp hr' with hr' | hr'
  · simp only [callRegions, nttRegions, List.cons_append, List.nil_append, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr'
    · exact hslot (o := 480) (k := 48) (by decide) hin
    · exact hslot (o := 320) (k := windowBytes) (by decide) hin
    · exact hos _ List.mem_cons_self hin
    · exact hslot (o := 240) (k := 32) (by decide) hin
    · exact rtMem_not_prot hm ((regP_msg h hSr hrt hd).2.2 q hin).1
    · exact hslot (o := 1712) (k := nttBytes) (by decide) hin
    · exact hos _ (List.mem_cons_of_mem _ List.mem_cons_self) hin
    · exact hos _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hin
    · exact rtMem_not_prot hm ((regP_table h hSr hrt hd hr').2.2 q hin).1
  · exact hsc ⟨r', hr', hin⟩

/-! ## The sink's clauses -/

/-- **`J` at `transform`'s call gives the Merkle sink's clauses** (`SinkReady`), for the Merkle sink's job at the
builder's slot `1344(%rsp)` with `MerklePre` (windows of `2^(h - b - pin.b)` tasks, the blocks' rows `blk`, as
`transform` hands them, `hblk`), its nodes at `pin.np` and counters at `uptr` laid out apart (`Layout`), the
scratch cells the dispatch's (`keepFree`), the flags placed at the window's buffer `pin.buf` inside `Arena`, which is of the memory the runtime
could change at the start (`hA`), rows of `8 · rwOf m0` bytes (`hrb`); the job's bytes `merkleBytes`, its heap
`merkleHeap`; `J`'s model part `merkleModelX`. -/
theorem sinkReady (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {cx : Ctx} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {Arena : BitVec 64 → Prop}
    {lanes : Nat} {pin : JPins} {X : Nat → Builder → (Nat → Bool) → Prop} {blk : Nat → List K}
    (hL : MerkleInst.Layout (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc))
    (hfa : NoWrap pin.buf cx.G0 ∧ ∀ i < cx.G0, Arena (pin.buf + BitVec.ofNat 64 i))
    (hA : ∀ q, Arena q → RtMem σ0 T sc.lines m0.dmem q) (hrb : lh.rowBytes = 8 * rwOf m0)
    (hh : codeLogOf m0 = cx.sh.h) (hN : N = 2 ^ cx.sh.h) (h1 : 1 ≤ cx.sh.h) (hrw : 0 < rwOf m0)
    (hk : ∀ b w buf, (keepArgs m0 msg b w buf).blockLog T = cx.sh.b) (hbb : cx.sh.b + pin.b ≤ cx.sh.h)
    (hpb : pin.b ≤ 1) (hups : pin.ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < pin.ups.length), uptr j = pin.ups[j])
    (hblk : ∀ f, blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
      (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0))) f = blk f) :
    SinkReady rt Sr σ0 T pool wp cell sc m0 msg
      (merkleJob (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena (keepFree T sc)
        (merkleEff cx (frameAt m0 1344) pin.np uptr N cut Arena pin.buf)
        (MerklePre cx (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
          blk))
      (merkleBytes (frameAt m0 1344) pin.np uptr N cut) (merkleHeap (frameAt m0 1344))
      (JInst σ0 T sc lanes m0 (merkleModelX cx (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena (keepFree T sc)
        (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (2 ^ pin.b) X) pin) := by
  intro b w buf ev tb σ lines d hb1 hw0 hwb hrsp hrt hfb hlb hft hJ
  obtain ⟨hos, hnwo, ⟨hla, -, -, -⟩, st, fp, done, -, -, hO, ⟨x, hR, hI, rfl, rfl, hq, hst, -⟩, -⟩ := hJ
  -- the pins: the window's buffer and the by-halves flag
  have hos' : (buf, 8 * winWords m0 b) :: tableBlocks m0 ev tb =
      (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 pin.ev pin.tb := hos
  obtain ⟨rfl, hww⟩ := Prod.mk.inj (List.cons.inj hos').1
  obtain rfl : b = pin.b := winWords_inj hb1 hpb (hh ▸ h1) hrw (Nat.eq_of_mul_eq_mul_left (by decide) hww)
  -- the job's bytes
  have hJb : ∀ q, merkleBytes (frameAt m0 1344) pin.np uptr N cut q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (callRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q ∧
        ¬ DispatchReads pool wp T cell m0.dmem q := by
    rintro q (hw | hb)
    · exact slot_byte h hSr hrt hrsp hfb hft (hdrW_slot hw)
    · obtain ⟨r, hr, hrq⟩ := inBuilder_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr hb
      obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr)
        (pos_of_inRange hrq)
      exact blk_byte h hSr hrt hrsp hla hnwo hrl hrm hoff hap hrq
  -- a builder's byte is made of what the runtime could change at the start
  have hBm : ∀ q, InBuilder pin.np uptr N cut q → RtMem σ0 T sc.lines m0.dmem q := fun q hb ↦ by
    obtain ⟨r, hr, hrq⟩ := inBuilder_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr hb
    exact (hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr) (pos_of_inRange hrq)).2.2.1 q hrq
  -- the window's tasks: `W` of them from task `W · (w - 1)`, blocks of `B` rows
  obtain ⟨B0x, Cx, Bx, φx, hrunx⟩ := hR.2.2.2.2.2
  have hcb : cut ≤ cx.sh.b := by
    have := hR.1.cut_eq; have := hrunx.inv.cut; have := cx.sh.c_le_b; omega
  have hlv : mbLeaves (frameAt m0 1344) d.dmem = 2 ^ cx.sh.h := (inv_leaves hI).trans hN
  have hc0 : 0 < 2 ^ cx.sh.b := Nat.two_pow_pos _
  have htw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
  have hwr : (keepArgs m0 msg pin.b w pin.buf).windowRows = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [hh, ← Nat.pow_add]; congr 1; omega
  have hG : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b = cx.G0 := by
    show _ = 2 ^ (cx.sh.h - cx.sh.b)
    rw [← Nat.pow_add]; congr 1; omega
  have hwG : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * w ≤ cx.G0 := hG ▸ Nat.mul_le_mul_left _ hwb
  rw [Nat.sub_sub_self hwb] at hst
  have hww1 : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + 2 ^ (cx.sh.h - cx.sh.b - pin.b) =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * w := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hfirst : (keepArgs m0 msg pin.b w pin.buf).firstRow =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) * 2 ^ cx.sh.b := by
    show (keepArgs m0 msg pin.b w pin.buf).windowRows * (w - 1) = _
    rw [hwr, Nat.mul_right_comm]
  have hwt : (keepArgs m0 msg pin.b w pin.buf).windowRows / 2 ^ cx.sh.b = 2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
    rw [hwr, Nat.mul_div_cancel _ hc0]
  -- a row of the window: its task is at its first step
  have hat : ∀ f, f < (keepArgs m0 msg pin.b w pin.buf).firstRow + (keepArgs m0 msg pin.b w pin.buf).windowRows →
      f / 2 ^ cx.sh.b < cx.G0 ∧ MerkleInst.AtStart (x.2 (f / 2 ^ cx.sh.b)) := fun f hf ↦ by
    rw [hfirst, hwr, ← Nat.add_mul, hww1] at hf
    have := (Nat.div_lt_iff_lt_mul hc0).mpr hf
    exact ⟨by omega, (hst _ (by omega)).mpr this⟩
  simp only [SinkClauses, hk pin.b w pin.buf]
  refine ⟨⟨hI, fun f _ f2 hd ↦ ((merkleDone_iff_at hL hR hlv f).mp hd).2 (hat f f2).2, fun i hi ↦ ?_⟩,
    fun q hs hj ↦ (hJb q hj).1 hs, fun i hi hj ↦ ?_, fun i hi ↦ ?_,
    fun q hq hj ↦ (hJb q hj).2.2.2 (shared_reads hrt hq), ?_, merkleHeap_reads fun _ h ↦ .inl h, ?_⟩
  · -- each block's `Pre`
    rw [hwt] at hi
    refine ⟨hblk _, d.dmem, x, hR, ?_, fun t _ ↦ hq t⟩
    rw [row_div hfirst i]
    exact (hst _ (by omega)).mpr (by omega)
  · -- the window's words
    have hnw := hfb.2.2.2.1
    unfold NoWrap at hnw
    exact (hJb _ hj).2.2.1 ⟨(pin.buf, 8 * winWords m0 pin.b),
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      inRange_add _ hi (by omega)⟩
  · -- each block fits
    rw [hwt] at hi
    show MerkleFits _ _ _ _ _
    refine ⟨?_, ?_, ?_, fun ho ↦ ?_, fun _ ↦ by rw [inv_cut hI]; exact hcb⟩
    · show 8 * (2 ^ cx.sh.b * rwOf m0) = _
      rw [inv_rows hI, hrb, Nat.mul_left_comm]
    · rw [hfirst]; exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    · have hle : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + i + 1 ≤ cx.G0 := by omega
      have e : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) * 2 ^ cx.sh.b + i * 2 ^ cx.sh.b + 2 ^ cx.sh.b =
          (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + i + 1) * 2 ^ cx.sh.b := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [hlv, hfirst, e, ← G0_mul cx]
      exact Nat.mul_le_mul_right _ hle
    · have hlen : flagsLen (frameAt m0 1344) d.dmem = cx.G0 :=
        (MerkleInst.len_word hL.hdr hR ((MerkleInst.onceDone_iff hL.hdr hR).mp ho)).2
      rw [hlen, hlv, ← G0_mul cx, Nat.mul_div_cancel _ hc0]
  · -- the calls are admissible
    have hcell : ∀ i < 8, ¬ MerkleInst.Hdr (frameAt m0 1344) (cell + BitVec.ofNat 64 i) ∧
        ¬ InBuilder pin.np uptr N cut (cell + BitVec.ofNat 64 i) ∧ ¬ Arena (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hc : DispatchReads pool wp T cell m0.dmem (cell + BitVec.ofNat 64 i) :=
        .inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
      exact ⟨fun ⟨o, ho, e⟩ ↦ frame_not_reads h (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide)
        (by rw [e]; exact ProverAsm.Runtime.inRange_add ho)) hc, fun hb ↦ (hJb _ (.inr hb)).2.2.2 hc,
        fun ha ↦ rtMem_not_reads h (hA _ ha) hc⟩
    have hadm := merkle_sinkAdmissible (units := pin.up) (lh := lh) (tabs := []) (blk := blk)
      (blkR := blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
        (keepArgs m0 msg pin.b w pin.buf).lane)
      σ T { sc with lines := lines } cell (keepArgs m0 msg pin.b w pin.buf) cx.sh.b
      (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (merkleBytes (frameAt m0 1344) pin.np uptr N cut) (merkleHeap (frameAt m0 1344))
      ((keepArgs m0 msg pin.b w pin.buf).regions (frameAt m0 480) (frameAt m0 1712) ev tb ++
        ProverAsm.Statement.tableRegions transformTables ++ { sc with lines := lines }.regions T) hL
      (fun q hb hf ↦ by obtain ⟨j, hj, hc⟩ := hf; exact cell_not_rtMem h hj hc (hBm q hb))
      (fun q ha hf ↦ by obtain ⟨j, hj, hc⟩ := hf; exact cell_not_rtMem h hj hc (hA q ha)) hfa hN rfl hfirst hwt
      htw0 (Nat.dvd_mul_right _ _) (fun q hq ↦ ⟨hq, by rw [callRegions_eq]; exact (hJb q hq).2.2.1⟩)
      (fun q hq ↦ (hJb q hq).2.1)
      (fun e q hB _ ↦ ⟨_, mem_merkleHeap hB.1, hB.2⟩) hcell
    rw [hwt]
    exact hadm
  · -- the job's heap: the flags' block, a block of the builder's
    have hS : ∀ b' ∈ merkleHeap (frameAt m0 1344) d.dmem, b' ∈ σ.live ∧ ∀ q, InRange b'.1 b'.2 q →
        OffRt σ T sc.tbs sc.off lines q ∧ ¬ scratchRet d Sr q := fun b' hb' ↦ by
      unfold merkleHeap at hb'
      split at hb'
      · rename_i ho
        rw [List.mem_singleton.mp hb']
        have ho' : OnceDone (frameAt m0 1344) d.dmem := ho
        have hlen : flagsLen (frameAt m0 1344) d.dmem = cx.G0 :=
          (MerkleInst.len_word hL.hdr hR ((MerkleInst.onceDone_iff hL.hdr hR).mp ho')).2
        have hfo : flagsOf (frameAt m0 1344) d.dmem =
            some (flagsPtr (frameAt m0 1344) d.dmem, flagsLen (frameAt m0 1344) d.dmem) := by
          unfold flagsOf; exact ite_eq_left ho'
        have hmem : (flagsPtr (frameAt m0 1344) d.dmem, flagsLen (frameAt m0 1344) d.dmem) ∈
            (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem) x.1).tail := by
          rw [regions_tail, hfo]; exact List.mem_append_right _ (List.mem_singleton_self _)
        obtain ⟨hrl, -, hrm, hoff, hap⟩ :=
          hO.2 _ hmem (by show 0 < flagsLen _ _; rw [hlen]; exact Nat.two_pow_pos _)
        exact ⟨hrl, fun q hq ↦ let hb := blk_byte (msg := msg) h hSr hrt hrsp hla hnwo hrl hrm hoff hap hq
          ⟨hb.2.1, hb.1⟩⟩
      · exact absurd hb' List.not_mem_nil
    exact ⟨fun b' hb' ↦ ⟨(hS b' hb').1, fun q hq ↦ ((hS b' hb').2 q hq).1⟩,
      fun b' hb' q hq ↦ ((hS b' hb').2 q hq).2⟩

#guard_axioms sinkReady

end

end

end ProverAsm.Commit.X64.Keep
