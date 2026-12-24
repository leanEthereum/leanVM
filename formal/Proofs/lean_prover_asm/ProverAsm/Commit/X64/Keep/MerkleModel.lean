module

public import ProverAsm.Commit.X64.Keep.JStep
public import ProverAsm.Commit.X64.Keep.Ctx
public import ProverAsm.Commit.X64.Keep.Layout

/-!
# `commit_keeping`'s windows: the model's part of `J` with the Merkle sink

`keepModel cx … pin` is the model's part of `J` at the blocks `pin` for the Merkle sink's context `cx`
(`KeepCtx`): `merkleModelX` at the builder's slot `1344(%rsp)` over `pin`'s buffers, the flags' bytes
`keepArena`, the scratch cells (`keepFree`), `2^b` windows of `2^(h - k - b)` tasks, and
the caller's facts `keepX` (the windows' blocks absorbed in order).

- `keepX_step`: one window on, its blocks absorbed (`sinkStep`'s `hX`).
- `keepModel_start`: it holds at the pins' entry (`PinStart`), of `new`'s builder, no block begun
  (`rep_of_builderAt`, `inv0_of_pin`).
- `keepModel_frame`, `keepModel_regions`: it reads only the builder (`ModelFrame`), whose nodes and counters
  lie in its regions (`sinkFoot`'s `hIB`).
- `flags_of_pin`, `keepArena_rt`, `read_off_F`: the sink's side conditions at the pins: the flags' `G0` bytes at
  a gap of unmapped bytes at the pins' entry (`FlagsGap`) are in `keepArena`, which is of the memory the runtime
  could change at the start and off the table's blocks; the bytes `Out` reads the places at are none the
  invariant reads.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

/-- **The model's part of `J`** at the blocks `pin`, the Merkle sink's context `cx`, `T` workers, the scratches
`sc`, the batch width `lanes`. -/
abbrev keepModel [Kraken.Labels] (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) : JModel :=
  merkleModelX cx (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
    (builder0 lanes m0).cut (builder0 lanes m0).leaves [] (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (2 ^ pin.b) (keepX T lanes m0 msg pin)

section
variable [Kraken.Labels] {cx : Ctx} {T lanes : Nat} {m0 : MachineData} {msg : List K} {pin : JPins}

/-- **One window on**: the window `w`'s blocks `bs` (`Blocks` of `transform`'s call) absorbed in turn after the
windows before, their tasks done, the block log and the by-halves flag within the codeword's log. -/
theorem keepX_step (hcx : KeepCtx cx T lanes m0 msg) (hbb : keepLog T m0 + pin.b ≤ codeLogOf m0) :
    ∀ w bs st done, 0 < w → w ≤ 2 ^ pin.b → keepX T lanes m0 msg pin (2 ^ pin.b - w) st done →
      Blocks (keepArgs m0 msg pin.b w pin.buf).firstRow (keepArgs m0 msg pin.b w pin.buf).windowRows
        ((keepArgs m0 msg pin.b w pin.buf).blockLog T) bs →
      keepX T lanes m0 msg pin (2 ^ pin.b - w + 1)
        (Builder.absorbAll cx.π cx.sh.b cx.rows (bs.map (· / 2 ^ cx.sh.b)) st)
        (fun g ↦ done g || decide (g ∈ bs.map (· / 2 ^ cx.sh.b))) := by
  rw [hcx.hπ, hcx.hb, hcx.hrows]
  intro w bs st done hw0 hwb hX hbl
  obtain ⟨-, order, hperm, rfl, hdone⟩ := hX
  have hw := window_tasks (h := codeLogOf m0) (pb := pin.b) (w := w) hbb hbl
  refine ⟨by omega, order ++ bs.map (· / 2 ^ keepLog T m0), ?_, (Builder.absorbAll_append _ _ _ _ _).symm,
    fun g => by simp [hdone]⟩
  have e1 : 2 ^ pin.b - (2 ^ pin.b - w) = w := by omega
  have e2 : 2 ^ pin.b - (2 ^ pin.b - w + 1) = w - 1 := by omega
  rw [e1] at hperm
  rw [e2]
  generalize 2 ^ (codeLogOf m0 - keepLog T m0 - pin.b) = M at hperm hw ⊢
  refine (List.perm_append_comm.trans (hw.append hperm)).trans (List.Perm.of_eq ?_)
  have e3 : M * (w - 1) + M = M * w := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw0]
  rw [← e3, List.range'_append_1, show M + M * (2 ^ pin.b - w) = M * (2 ^ pin.b - w + 1) by
    rw [Nat.mul_succ, Nat.add_comm]]

omit [Kraken.Labels] in
/-- The invariant's bytes are none of those `Out` reads the places at (`F`): the header's but its `OnceLock`,
and the units' slices and the tables, regions apart from the header. -/
theorem read_off_F {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem}
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q := by
  have hnwp : NoWrap p mbBytes := hI.2.2.2.2.1 _ List.mem_cons_self
  have hnwu : NoWrap units (16 * (Nat.log2 N + 1)) :=
    hI.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hap : Apart p mbBytes units (16 * (Nat.log2 N + 1)) :=
    (List.pairwise_cons.mp hI.2.2.2.2.2).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro q hF hr
  rcases hr with ⟨i, hi, hno, rfl⟩ | ⟨j, hj, hu⟩ | ⟨t, ht, hr⟩
  · simp only [MerkleInst.F, InRange, mbFlagsLen] at hF
    simp only [mbBytes] at hi
    simp only [mbFlagsPtr, mbOnce] at hno
    have := p.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hF
    omega
  · have hq : InRange p mbBytes q :=
      ProverAsm.Runtime.InRange.of_off hnwp (show mbFlagsLen + 12 ≤ mbBytes by decide) hF
    exact not_inRange_both hap hnwp hnwu hq (ProverAsm.Runtime.InRange.of_off hnwu (by omega) hu)
  · have hq : InRange p mbBytes q :=
      ProverAsm.Runtime.InRange.of_off hnwp (show mbFlagsLen + 12 ≤ mbBytes by decide) hF
    have hmem : (t.1, t.2.length) ∈ (merkleRegions p base units uptr N cut tabs).tail :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ht)))
    exact not_inRange_both ((List.pairwise_cons.mp hI.2.2.2.2.2).1 _ hmem) hnwp
      (hI.2.2.2.2.1 _ (List.mem_of_mem_tail hmem)) hq hr

/-- The counters' boxes are as many as the levels, `uptr j` level `j`'s. -/
theorem ups_of_pin {rt : Runtime} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches} {d : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    pin.ups.length = Nat.log2 (2 ^ codeLogOf m0) + 1 ∧
      ∀ j (hj : j < pin.ups.length), (fun j => pin.ups.getD j 0) j = pin.ups[j] := by
  obtain ⟨-, -, ⟨hB, -, -⟩, -⟩ := hps
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hups, -⟩ := hB
  exact ⟨hups, fun j hj => by simp [List.getD_eq_getElem?_getD, hj]⟩

/-- **The model's part reads only the builder** (`ModelFrame`), at pins with an entry. -/
theorem keepModel_frame {rt : Runtime} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
    {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    ModelFrame (frameAt m0 1344) pin.np pin.up pin.ups (keepModel cx σ0 T sc lanes m0 msg pin) :=
  merkleModelX_frame ⟨_, rfl⟩ (ups_of_pin hps).1 (ups_of_pin hps).2

/-- **The builder's nodes and counters lie in its regions** in every state the model's part allows
(`sinkFoot`'s `hIB`). -/
theorem keepModel_regions {rt : Runtime} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
    {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    ∀ i st done d fp, keepModel cx σ0 T sc lanes m0 msg pin i st fp done d →
      BuilderAt d (frameAt m0 1344) lanes st pin.np pin.up pin.ups fp →
      ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
        ∃ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st).tail, InRange r.1 r.2 q := by
  rintro i st done d fp ⟨⟨x, hR, hI, rfl, -⟩, -⟩ - q hq
  obtain ⟨r, hr, hrq⟩ := inBuilder_common hI ⟨_, rfl⟩ hR.1.numLeaves_eq hR.1.cut_eq (ups_of_pin hps).1
    (ups_of_pin hps).2 hq
  exact ⟨r, by rw [regions_tail]; exact List.mem_append_left _ hr, hrq⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {cx : Ctx} {pin : JPins} {σ : RtState} {d : MachineData}

/-- The by-halves flag is `0` or `1`, and the block log and it fit the codeword's log. -/
theorem b_of_pin (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    pin.b ≤ 1 ∧ keepLog T m0 + pin.b ≤ codeLogOf m0 :=
  ⟨by rcases hps.2.2.2.2.2.2.2.2.1 with e | ⟨e, -⟩ <;> omega, keepLog_add_b h hps.2.2.2.2.2.2.2.2.1⟩

/-- The codeword's log is at least `1`, a row of a word or more. -/
theorem log_rw_pos (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    1 ≤ codeLogOf m0 ∧ 0 < rwOf m0 := by
  obtain ⟨e, -, hρ, h8, -⟩ := plan_vals h
  omega

/-- **The flags' `G0` bytes at a gap of the pins' entry are in `keepArena`**: unmapped there, they were unmapped
at the start, and are none of the builder's blocks, the table's or the window's buffer, which are mapped there. -/
theorem flags_of_pin (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) {a : BitVec 64}
    (hg : FlagsGap cx.G0 d.dmem a) :
    NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i) := by
  obtain ⟨-, hk, ⟨-, hfr, -⟩, -, -, -, hbuf, htab, -⟩ := hps
  refine ⟨hg.1, fun i hi => ⟨.inr (.inl (unm_of_kept hk (hg.2 i hi))), fun ⟨r, hr, hq⟩ => ?_⟩⟩
  have hm : (d.dmem.get? (a + BitVec.ofNat 64 i)).isSome := by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact (hfr r hr (pos_of_inRange hq)).mapped hq
      · exact (htab r hr (pos_of_inRange hq)).2.mapped hq
    · obtain rfl := List.mem_singleton.mp hr
      exact hbuf.mapped hq
  rw [Option.isNone_iff_eq_none.mp (hg.2 i hi)] at hm
  cases hm

omit [Host] in
/-- **The flags' bytes were what the runtime could change at the start**, and are off the table's blocks. -/
theorem keepArena_rt :
    ∀ q, keepArena σ0 T sc lanes m0 pin q →
      RtMem σ0 T sc.lines m0.dmem q ∧ ¬ InRegions (tableBlocks m0 pin.ev pin.tb) q := fun _ hq =>
  ⟨hq.1, fun ⟨r, hr, hrq⟩ => hq.2 ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hrq⟩⟩

/-- **The model's part at the pins' entry**: memory there represents `new`'s builder with no block begun, from
itself (`rep_of_builderAt`, a run of `new`'s builder: `Ctx.pre_new`), and meets the sink's invariant
(`inv0_of_pin`); the flags not allocated, every task of the tree at its first step. -/
theorem keepModel_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hcx : KeepCtx cx T lanes m0 msg) (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    keepModel cx σ0 T sc lanes m0 msg pin 0 (builder0 lanes m0) none (fun _ => false) d.dmem := by
  have hB := hps.2.2.1.1
  have hI := inv0_of_pin h hS hps
  have hrun : ∃ B0 C B φ, cx.Run (builder0 lanes m0, cx.pcsOf fun _ ↦ false) B0 C B φ := by
    obtain ⟨B0, φ, hr⟩ := Ctx.pre_new (cx := cx) (rwOf m0) (nLanesOf m0) 64
      (by rw [hcx.hh, hcx.hl, hcx.hc]; rfl) (hcx.hlh.trans rfl)
    rw [hcx.hh, hcx.hl, ← pcsOf_false] at hr
    exact ⟨B0, _, B0, φ, hr⟩
  have hR := rep_of_builderAt (cx := cx) (first := 0) hI hB (ups_of_pin hps).2 hrun
  have hst : ∀ t < cx.G0, AtStart ((cx.pcsOf fun _ ↦ false) t) := fun t ht => (atStart_pcsOf _ ht).mpr rfl
  have hq : ∀ t, AtStart ((cx.pcsOf fun _ ↦ false) t) ∨ (cx.pcsOf fun _ ↦ false) t = .done := fun t => by
    by_cases ht : t < cx.G0
    · exact .inl (hst t ht)
    · exact .inr (show cx.pcsOf (fun _ ↦ false) t = .done from ite_eq_left (.inr (Nat.not_lt.mp ht)))
  have hl0 : canonLs (cx.pcsOf fun _ ↦ false) = l0 := funext fun c => funext fun t => canonLs_none (hq t) c
  have hnd : ¬ OnceDone (frameAt m0 1344) d.dmem := fun ho =>
    let ⟨t, ht, hs⟩ := (onceDone_iff (layout_of_pin h hS hps).hdr hR).mp ho
    hs (hst t ht)
  have htw : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b = cx.G0 := by
    have := (b_of_pin h hps).2
    show _ = 2 ^ (cx.sh.h - cx.sh.b)
    rw [← Nat.pow_add, hcx.hh, hcx.hb,
      show codeLogOf m0 - keepLog T m0 - pin.b + pin.b = codeLogOf m0 - keepLog T m0 by omega]
  refine ⟨⟨(builder0 lanes m0, cx.pcsOf fun _ ↦ false), hl0 ▸ hR, hI, rfl, ?_, hq, fun t ht => ?_,
    fun t ht => ?_⟩, keepX_zero⟩
  · unfold flagsOf
    rw [ite_eq_right hnd]
  · rw [Nat.sub_zero, htw]
    exact ⟨fun _ => ht, fun _ => hst t ht⟩
  · exact ⟨fun e => absurd e Bool.false_ne_true, fun hn => absurd (hst t ht) hn⟩

end

#guard_axioms keepX_step
#guard_axioms read_off_F
#guard_axioms keepModel_frame
#guard_axioms keepModel_regions
#guard_axioms flags_of_pin
#guard_axioms keepArena_rt
#guard_axioms keepModel_start

end

end ProverAsm.Commit.X64.Keep
