module

public import ProverAsm.Bus.X64.Products.E.Facts
public import ProverAsm.Bus.X64.Products.R.Cuts
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Bus.X64.Products.Step

/-!
# `gkr::prove_products_with`: what `R`'s cuts carry

- `Rest`: what remains of `productsA`'s run on the transcript, from a sponge, after the bytes sent
  so far; `Rest.start` at the entry, `Rest.send` and `Rest.sample` across a step of the script.
  `productsA` is the two roots' sends (`root`), then `afterRoots` (`productsA_eq`).
- `PsAt`: the `ProverState` at the entry's RDX holding that run: the sponge, the entry's proof and
  the bytes, the entry's openings, the proof's block the entry's or one handed out during the call
  (`Handed`, as `PsPost` has it at the return).
- `PR`: what every cut from `rt` (`.LBB384_148`, directive 1207) on carries: `Base`, `D`, `IN_TASK`'s
  address (ghost 41), at the runtime's `σ` the live blocks the call may not take kept, the pool ready,
  the three clones of the `ones`, the transcript (`PsAt`, `Rest`) and the three trees' layers
  (`LayersAt`, ghosts `120 + 3 t` on); `PRt`, `rt`'s, with the transcript as at the entry.
- `PR.stack`: `PR` across writes to the stack (the frame, the local area, the return slot), its
  ghosts kept: every byte it reads is the runtime's at the entry, not data memory then, an
  argument's, the round constants' or in a block handed out during the call (`new_not_stack`,
  `regions_not_stack`).
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

@[expose] public section

/-! ## The transcript's run -/

/-- **What remains of `productsA`'s run**: the script `k` from the sponge `sp`, the bytes `bytes`
sent before it. -/
def Rest (a : ProductsArgs) (k : Script (List E × List E)) (sp : Sponge) (bytes : List UInt8) :
    Prop :=
  transcriptRun (productsA a.D a.P) a.ps.sponge =
    (transcriptRun k sp).map fun q => (q.1, q.2.1, bytes ++ q.2.2)

theorem Rest.start (a : ProductsArgs) : Rest a (productsA a.D a.P) a.ps.sponge [] := by
  unfold Rest
  cases transcriptRun (productsA a.D a.P) a.ps.sponge <;> rfl

theorem Rest.send {a : ProductsArgs} {x : E} {k : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} (h : Rest a (.send x k) sp bytes) :
    Rest a k (ProverAsm.Statement.Transcript.observed sp x) (bytes ++ x.toBytes) := by
  unfold Rest at h ⊢
  rw [h]
  show ((transcriptRun k (ProverAsm.Statement.Transcript.observed sp x)).map _).map _ = _
  cases transcriptRun k (ProverAsm.Statement.Transcript.observed sp x) <;> simp

theorem Rest.sample {a : ProductsArgs} {k : E → Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} (h : Rest a (.sample k) sp bytes) :
    Rest a (k (ProverAsm.Statement.Transcript.sampled sp).1) (ProverAsm.Statement.Transcript.sampled sp).2 bytes := h

/-- Tree `t`'s root: the first entry of its top layer. -/
def root (a : ProductsArgs) (t : Fin 3) : E := ((treeLayers a.D (a.P t)).getD a.D #[]).getD 0 0

/-- `productsA` after the two roots: the layers' walk from the roots. -/
def afterRoots (a : ProductsArgs) : Script (List E × List E) :=
  ((gkrLayersA (treeLayers a.D (a.P 0)) (treeLayers a.D (a.P 1)) (treeLayers a.D (a.P 2)) a.D
      ⟨[root a 0, root a 0, root a 2], []⟩).bind fun s => .ret (root a 2, s.point, s.values)).bind
    fun g => .ret g.2

/-- `productsA`: the roots of trees 0 and 2 sent, then `afterRoots`. -/
theorem productsA_eq (a : ProductsArgs) :
    productsA a.D a.P = .send (root a 0) (.send (root a 2) (afterRoots a)) := rfl

/-! ## The `ProverState` -/

/-- **The `ProverState`** at `ps` holding the run so far: the sponge `sp`, the entry's proof and then
`bytes`, the entry's openings; its proof's block the entry's or one handed out during the call
from the runtime's memory, unmapped memory or what the call may free. -/
def PsAt [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches)
    (a : ProductsArgs) (σ : RtState) (ps : BitVec 64) (sp : Sponge) (bytes : List UInt8)
    (d : MachineData) : Prop :=
  ∃ pv, TranscriptTier.ProverStateAt σ d.dmem ps sp (a.ps.proof ++ bytes) a.ps.openings
      { a.ps.heap with proof := pv } ∧
    (pv.block 1 = a.ps.proofBlock ∨ ∀ b ∈ pv.block 1, Handed S σ0 σ (a.freed T sc) m0 d b.1 b.2) ∧
    TranscriptTier.RcAt d.dmem

/-! ## The facts -/

/-- **At a cut from `rt` on**, the transcript the sponge `sp` after the bytes `bytes`, `k` left of
`productsA`, the `ProverState` holding the sponge `held` (`sp`, or within a send the sponge whose
`observed` is `sp`'s): `Base`, `D` (ghost 26) below `64`, `IN_TASK`'s address (ghost 41) the dispatcher's; at
the runtime's `σ` the live blocks kept but those the call may take (the `Leaves`', the proof's, the
scratches' lines), the pool ready, the three clones of the `ones`, the `ProverState` (`PsAt`), and
tree `t`'s layers (ghosts `120 + 3 t`, `121 + 3 t`, `122 + 3 t`: cap, pointer, length) those of
the product tree of its leaves. -/
structure PR [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (k : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  task : g taskG = sc.tbs 0 + dtpoff
  rest : Rest a k sp bytes
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolReady σ T pool wp cell sc d.dmem ∧
    (∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d ∧
    ∀ t : Fin 3, LayersAt σ0 m0 a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val)) (g (122 + 3 * t.val))
      (treeLayers a.D (a.P t))

/-- **At `rt`**, `R`'s entry (`BL`'s exit): `PR` with the transcript as at the entry. -/
abbrev PRt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) : (Nat → BitVec 64) → MachineData → Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (productsA a.D a.P) a.ps.sponge [] a.ps.sponge

/-! ## Across writes to the stack -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

open ProverAsm.Transcript.X64Tier (BytesAt.keep FsAt.keep VecHdrAt.keep BytesVecAt.keep BlocksLive.keep)

/-- **A byte the runtime owned at the entry, or not data memory then**, is off the stack. -/
theorem new_not_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (h : σ0.own x ∨ Unm m0 x) : ¬scratchRet m0 S x := by
  intro hsr
  have hst := pre_stack hpre
  rcases h with h | h
  · exact (pre_rt hpre).2.2.2.1 x hsr h
  · obtain ⟨h1, h2⟩ := (scratchRet_iff hst).mp hsr
    have hm : (m0.dmem.get? x).isSome := by
      simpa using stack_mapped hst (b := x) (n := 1) h1 (by omega) 0 (by omega)
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

omit [Host] in
theorem UsizeAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {x : BitVec 64} {n : Nat} (h : UsizeAt d x n)
    (hs : SameOutside d d' R) (hR : ∀ i < 8, ¬R (x + BitVec.ofNat 64 i)) : UsizeAt d' x n :=
  ⟨h.1, BytesAt.keep h.2 hs fun i hi => hR i (by
    simpa only [toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] using hi)⟩

omit [Host] in
theorem esBytes_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, LayoutTables.E_toBytes_length, ih, List.length_cons]
    omega

omit [Host] in
theorem EsAt.keep {d d' : DataMem} {R : BitVec 64 → Prop} {x : BitVec 64} {xs : List E} (h : EsAt d x xs)
    (hs : SameOutside d d' R) (hR : ∀ i < 24 * xs.length, ¬R (x + BitVec.ofNat 64 i)) : EsAt d' x xs :=
  ⟨h.1, BytesAt.keep h.2 hs fun i hi => hR i (by rwa [esBytes_length] at hi)⟩

omit [Host] in
/-- The `taken` blocks are arguments' regions. -/
theorem taken_regions {x : BitVec 64} {b : BitVec 64 × Nat} (hb : b ∈ a.taken) (hx : InRange b.1 b.2 x) :
    InRegions (a.regions m0) x :=
  ⟨b, by simp only [ProductsArgs.regions, List.mem_append]; exact .inr hb, hx⟩

omit [Host] in
/-- **A layer across writes** that miss the bytes the runtime owned at the entry or that were not
data memory then (`hN`), the arguments' (`hA`) and the layer's `Vec` (`hx`). -/
theorem LayerAt.keep {σ : RtState} {d d' : MachineData} {x : BitVec 64} {l : List E}
    (h : LayerAt σ0 m0 a σ d x l) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hN : ∀ y, σ0.own y ∨ Unm m0 y → ¬R y)
    (hA : ∀ y, InRegions (a.regions m0) y → ¬R y) (hx : ∀ i < 24, ¬R (x + BitVec.ofNat 64 i)) :
    LayerAt σ0 m0 a σ d' x l := by
  obtain ⟨cap, q, h0, h8, h16, hle, hes, hblk⟩ := h
  refine ⟨cap, q, UsizeAt.keep h0 hs fun i hi => hx i (by omega),
    UsizeAt.keep h8 hs fun i hi => by rw [off, addr_add]; exact hx _ (by omega),
    UsizeAt.keep h16 hs fun i hi => by rw [off, addr_add]; exact hx _ (by omega), hle,
    EsAt.keep hes hs fun i hi => ?_,
    hblk.imp_right fun h => ⟨h.1, h.2.imp_left fun h => h.kept hk⟩⟩
  rcases hblk with hc | ⟨-, hn | ht⟩
  · subst hc; omega
  · exact hN _ (hn.2.2 i (by omega)).1
  · exact hA _ (taken_regions ht (inRange_add_self (by omega)))

omit [Host] in
/-- **A tree's layers across writes** as `LayerAt.keep`'s. -/
theorem LayersAt.keep {σ : RtState} {d d' : MachineData} {cap p len : BitVec 64} {ls : List (Array E)}
    (h : LayersAt σ0 m0 a σ d cap p len ls) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hN : ∀ y, σ0.own y ∨ Unm m0 y → ¬R y)
    (hA : ∀ y, InRegions (a.regions m0) y → ¬R y) : LayersAt σ0 m0 a σ d' cap p len ls := by
  obtain ⟨hl, hc, hlive, hnew, hj⟩ := h
  refine ⟨hl, hc, hlive, hnew.kept hk, fun j hjl => LayerAt.keep (hj j hjl) hs hk hN hA fun i hi => ?_⟩
  rw [off, addr_add]
  exact hN _ (hnew.2.2 _ (by omega)).1

/-- **A clone of the `ones` across writes** that miss the bytes the runtime owned at the entry or
that were not data memory then. -/
theorem CloneOk.keep {σ : RtState} {d d' : MachineData} {b : BitVec 64} {ones : List (Nat × Nat)}
    (h : E.CloneOk σ0 m0 σ d b ones) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hN : ∀ y, σ0.own y ∨ Unm m0 y → ¬R y) : E.CloneOk σ0 m0 σ d' b ones := by
  refine h.imp_right fun ⟨hne, hlive, hnew, hnw, hr⟩ => ⟨hne, hlive, hnew.kept hk, hnw, fun i hi => ?_⟩
  obtain ⟨u0, u8⟩ := hr i hi
  exact ⟨UsizeAt.keep u0 hs fun j hj => by rw [off, addr_add]; exact hN _ (hnew.2.2 _ (by omega)).1,
    UsizeAt.keep u8 hs fun j hj => by rw [off, addr_add]; exact hN _ (hnew.2.2 _ (by omega)).1⟩

omit [Host] in
/-- A `Vec`'s bytes: in its block, if any. -/
theorem vec_byte {hv : TranscriptTier.VecHdr} {size len i : Nat} (hle : len ≤ hv.cap.toNat) (hi : i < size * len) :
    ∃ b ∈ hv.block size, InRange b.1 b.2 (hv.ptr + BitVec.ofNat 64 i) := by
  unfold TranscriptTier.VecHdr.block
  split
  · next h => rw [h] at hle; simp at hle; subst hle; omega
  · exact ⟨_, List.mem_singleton_self _, inRange_add_self (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))⟩

/-- **The `ProverState` across writes to the stack.** -/
theorem PsAt.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x) :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d' := by
  obtain ⟨pv, ⟨hfs, hpf, hoh, hob, hsl, hslots, hdj⟩, hprov, hrcAt⟩ := h
  have hA : ∀ y, InRegions (a.regions m0) y → ¬R y := fun y hy hr => regions_not_stack hpre hy (hR y hr)
  have hreg : ∀ b ∈ a.ps.regions (reg m0 .rdx), ∀ y, InRange b.1 b.2 y → ¬R y := fun b hb y hy =>
    hA y ⟨b, by simp only [ProductsArgs.regions, List.mem_append]; exact .inl (.inr hb), hy⟩
  have hps : ∀ i < TranscriptTier.psSize, ¬R (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi =>
    hreg _ (List.mem_cons_self ..) _ (inRange_add_self hi)
  have hheap : ∀ b ∈ a.ps.heap.blocks, ∀ y, InRange b.1 b.2 y → ¬R y := fun b hb =>
    hreg b (List.mem_cons_of_mem _ hb)
  have hsz : TranscriptTier.psSize = 288 := rfl
  have hvs : TranscriptTier.vecSize = 24 := rfl
  refine ⟨pv, ⟨FsAt.keep hfs hs fun i hi => hps i (Nat.lt_of_lt_of_le hi (by decide)), BytesVecAt.keep hpf hk hs
      (fun i hi => by rw [addr_add]; exact hps _ (by show 240 + i < 288; omega)) fun i hi => ?_,
    VecHdrAt.keep hoh hs (fun i hi => by rw [addr_add]; exact hps _ (by show 264 + i < 288; omega)),
    BlocksLive.keep hob hk, hsl,
    fun i hi hsi => BytesVecAt.keep (hslots i hi hsi) hk hs (fun j hj => ?_) fun j hj => ?_, hdj⟩,
    hprov.imp_right fun h b hb => ?_, BytesAt.keep hrcAt hs fun i hi hr => regionsRc_not_stack hpre
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), inRange_add_self hi⟩ (hR _ hr)⟩
  · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := (a.ps.proof ++ bytes).length) (i := i) hpf.1.2.2.2 (by omega)
    rcases hprov with he | hh
    · rw [he] at hb
      exact hheap b (List.mem_append_left _ (List.mem_append_left _ hb)) _ hx
    · intro hr
      have e : b.1 + BitVec.ofNat 64 (pv.ptr + BitVec.ofNat 64 i - b.1).toNat = pv.ptr + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have := ((hh b hb).2.2 _ hx).2.2
      rw [e] at this
      exact this (hR _ hr)
  · rw [addr_add]
    have hlt : i < a.ps.heap.openings.cap.toNat := Nat.lt_of_lt_of_le hi hoh.2.2.2
    obtain ⟨b, hb, hx⟩ := vec_byte (size := TranscriptTier.vecSize) (len := i + 1) hlt (by
      show TranscriptTier.vecSize * i + j < TranscriptTier.vecSize * (i + 1)
      rw [hvs] at *; omega)
    exact hheap b (List.mem_append_left _ (List.mem_append_right _ hb)) _ hx
  · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := a.ps.openings[i].length) (i := j) (hslots i hi hsi).1.2.2.2 (by omega)
    exact hheap b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hsi, hb⟩)) _ hx
  · obtain ⟨hm, hnw, hb'⟩ := h b hb
    exact ⟨fun i hi => hk _ (hm i hi), hnw, hb'⟩

/-- **`PR` across writes to the stack**, under ghosts `g'` that keep `PR`'s: `Base` given. -/
theorem PR.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g' d' := by
  have hN : ∀ y, σ0.own y ∨ Unm m0 y → ¬R y := fun y hy hr => new_not_stack hpre hy (hR y hr)
  have hA : ∀ y, InRegions (a.regions m0) y → ¬R y := fun y hy hr => regions_not_stack hpre hy (hR y hr)
  obtain ⟨σ, hrt, hlive, hpool, hcl, hps, hly⟩ := h.rt
  refine ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task, h.rest,
    σ, rtAt_stack hpre hrt hs hk hR, hlive, Products.PoolReady.stack hpre hpool hk hs hR, fun t => ?_, PsAt.stack hpre hps hs hk hR,
    fun t => ?_⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    exact CloneOk.keep (hcl t) hs hk hN
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr ⟨by omega, by omega⟩))), hg (121 + 3 * t.val) (.inr (.inr (.inr ⟨by omega, by omega⟩))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr ⟨by omega, by omega⟩)))]
    exact LayersAt.keep (hly t) hs hk hN hA

end

end

end ProverAsm.Bus.X64.Products.R
