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
  address (ghost 41), at the runtime's `σ` the live blocks the call may not take kept, the pool ready (`PoolNow`),
  the three clones of the `ones`, the transcript (`PsAt`, `Rest`) and the three trees' layers
  (`LayersAt`, ghosts `120 + 3 t` on); `PRt`, `rt`'s, with the transcript as at the entry.
- `RootsAt`, `LanesAt`: the roots in memory (at `R.hd2`), their lanes as ghosts (from `R.cp` on).
- `PR.frame`: `PR` across writes to the stack and to arguments' bytes in no block the call may free,
  its ghosts kept, the run and the `ProverState` after them given: every other byte it reads is memory
  a call may change at the entry (`regions_not_rtMem`), a `Leaves`' block's, a GOT slot's or one
  `PoolReady` reads (`PoolFoot.not_regions`); `PR.stack`, across writes to the stack.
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
scratches' lines), the pool ready with the scratches' lines now (`PoolNow`), the three clones of
the `ones`, the `ProverState` (`PsAt`), and
tree `t`'s layers (ghosts `120 + 3 t`, `121 + 3 t`, `122 + 3 t`: cap, pointer, length) the stored
layers of the product tree of its leaves (`LayersOf`). -/
structure PR [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (k : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  task : g taskG = sc.tbs 0 + dtpoff
  rest : Rest a k sp bytes
  rt : ∃ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d ∧
    (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d.dmem ∧
    (∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d ∧
    ∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls ∧ LayersOf a.D (a.P t) ls

/-- **At `rt`**, `R`'s entry (`BL`'s exit): `PR` with the transcript as at the entry. -/
abbrev PRt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) : (Nat → BitVec 64) → MachineData → Prop :=
  PR rt S σ0 m0 T pool wp cell dtpoff sc a (productsA a.D a.P) a.ps.sponge [] a.ps.sponge

/-- **The roots in memory** (at `R.hd2`): tree `t`'s at ghost `132 + t`. -/
def RootsAt (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ t : Fin 3, EsAt d.dmem (g (132 + t.val)) [root a t]

/-- **The roots' lanes** (from `R.cp` on): limb `j` of tree `t`'s root at ghost `135 + 3 t + j`. -/
def LanesAt (a : ProductsArgs) (g : Nat → BitVec 64) : Prop :=
  ∀ t j : Fin 3, g (135 + 3 * t.val + j.val) = ((root a t).limb j).lane.toBitVec

/-! ## Across writes to the stack -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

open ProverAsm.Transcript.X64Tier (BytesAt.keep FsAt.keep VecHdrAt.keep BytesVecAt.keep BlocksLive.keep)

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
/-- **A layer across writes** that miss memory a call may change at the entry (`hN`), the blocks it
may free (`hA`) and the layer's `Vec` (`hx`). -/
theorem LayerAt.keep {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d d' : MachineData} {x : BitVec 64}
    {l : List E} (h : LayerAt σ0 m0 T lines a σ d x l) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hN : ∀ y, RtMem σ0 T lines m0.dmem y → ¬R y)
    (hA : ∀ y, InRegions (freedB a) y → ¬R y) (hx : ∀ i < 24, ¬R (x + BitVec.ofNat 64 i)) :
    LayerAt σ0 m0 T lines a σ d' x l := by
  obtain ⟨cap, q, h0, h8, h16, hle, hes, hblk⟩ := h
  refine ⟨cap, q, UsizeAt.keep h0 hs fun i hi => hx i (by omega),
    UsizeAt.keep h8 hs fun i hi => by rw [off, addr_add]; exact hx _ (by omega),
    UsizeAt.keep h16 hs fun i hi => by rw [off, addr_add]; exact hx _ (by omega), hle,
    EsAt.keep hes hs fun i hi => ?_,
    hblk.imp_right fun h => ⟨h.1, h.2.imp_left fun h => h.kept hk⟩⟩
  rcases hblk with hc | ⟨-, hn | ht⟩
  · subst hc; omega
  · exact (hn.2.2 i (by omega)).1.elim (hN _) (hA _)
  · exact hA _ ⟨_, List.mem_append_left _ ht, inRange_add_self (by omega)⟩

omit [Host] in
/-- **A tree's layers across writes** as `LayerAt.keep`'s. -/
theorem LayersAt.keep {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d d' : MachineData} {cap p len : BitVec 64}
    {ls : List (Array E)} (h : LayersAt σ0 m0 T lines a σ d cap p len ls) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hN : ∀ y, RtMem σ0 T lines m0.dmem y → ¬R y)
    (hA : ∀ y, InRegions (freedB a) y → ¬R y) : LayersAt σ0 m0 T lines a σ d' cap p len ls := by
  obtain ⟨hl, hc, hlive, hnew, hj⟩ := h
  refine ⟨hl, hc, hlive, hnew.kept hk, fun j hjl => LayerAt.keep (hj j hjl) hs hk hN hA fun i hi => ?_⟩
  rw [off, addr_add]
  exact (hnew.2.2 _ (by omega)).1.elim (hN _) (hA _)

/-- **A layer across a runtime call** (`RtPost`, the runtime from `σ` to `σ'`, the caller giving it
`G`) entered at `d1` from the local area's base (RSP `l - 8`, `Sr` bytes of stack): its `Vec`'s 24
bytes off the call's footprint and `G` (`hx`); its buffer, a live block, kept live and off `G`
(`hblk`); the runtime's memory before and after the call apart from the live blocks (`LiveApart`),
the callee's stack off the heap. -/
theorem LayerAt.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {x : BitVec 64} {ls : List E} (h : LayerAt σ0 m0 T sc.lines a σ d1 x ls)
    (hla : LiveApart σ d1.dmem) {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2)
    (hx : ∀ i < 24, ¬RtFoot σ Sr d1 (x + BitVec.ofNat 64 i) ∧ ¬G (x + BitVec.ofNat 64 i))
    (hblk : ∀ cap q, UsizeAt d1.dmem x cap → UsizeAt d1.dmem (off x 8) q.toNat → cap ≠ 0 →
      (q, 24 * cap) ∈ σ.live → (q, 24 * cap) ∈ σ'.live ∧ ∀ i < 24 * cap, ¬G (q + BitVec.ofNat 64 i)) :
    LayerAt σ0 m0 T sc.lines a σ' d2 x ls := by
  obtain ⟨hsv, -, hla', hso, -, -⟩ := hpost
  have hk : Kept d1.dmem d2.dmem := hsv.2
  obtain ⟨cap, q, h0, h8, h16, hle, hes, hb⟩ := h
  have hR : ∀ y, ¬RtFoot σ Sr d1 y → ¬G y →
      ¬(σ.own y ∨ scratch d1 Sr y ∨ G y ∨ (d1.dmem.get? y).isNone) := fun y h1 h2 hr => by
    rcases hr with hr | hr | hr | hr
    · exact h1 (.inl hr)
    · exact h1 (.inr (.inl hr))
    · exact h2 hr
    · exact h1 (.inr (.inr hr))
  have hxw : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ i < 8, ¬(σ.own (off x o + BitVec.ofNat 64 i) ∨
      scratch d1 Sr (off x o + BitVec.ofNat 64 i) ∨ G (off x o + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (off x o + BitVec.ofNat 64 i)).isNone) := fun ho i hi => by
    rw [off, addr_add]
    exact hR _ (hx _ (by omega)).1 (hx _ (by omega)).2
  refine ⟨cap, q, UsizeAt.keep h0 hso fun i hi => hR _ (hx i (by omega)).1 (hx i (by omega)).2,
    UsizeAt.keep h8 hso (hxw (by decide)), UsizeAt.keep h16 hso (hxw (by decide)), hle,
    EsAt.keep hes hso fun i hi => ?_, ?_⟩
  · rcases hb with hc | ⟨hlv, hn⟩
    · subst hc; omega
    have hc : cap ≠ 0 := by omega
    have hi' : i < 24 * cap := Nat.lt_of_lt_of_le hi (by omega)
    have hheap : RtMem σ0 T sc.lines m0.dmem (q + BitVec.ofNat 64 i) ∨
        InRegions (freedB a) (q + BitVec.ofNat 64 i) :=
      hn.elim (fun hn => (hn.2.2 i hi').1) fun ht => .inr ⟨_, List.mem_append_left _ ht, inRange_add_self hi'⟩
    rintro (hr | hr | hr | hr)
    · exact hla.1 _ hlv i hi' hr
    · exact rtMemT_not_stack hpre hheap
        (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _))).1
    · exact (hblk cap q h0 h8 hc hlv).2 i hi' hr
    · have := (hla.2.2 _ hlv).1 i hi'
      rw [Option.isNone_iff_eq_none.mp hr] at this
      cases this
  · rcases hb with hc | ⟨hlv, hn⟩
    · exact .inl hc
    by_cases hc : cap = 0
    · exact .inl hc
    have hlv' := (hblk cap q h0 h8 hc hlv).1
    exact .inr ⟨hlv', hn.imp_left fun hn =>
      ⟨fun i hi => hk _ (hn.1 i hi), hn.2.1, fun i hi => ⟨(hn.2.2 i hi).1, hla'.1 _ hlv' i hi⟩⟩⟩

/-- **An argument's byte** is no memory a call may change at the entry. -/
theorem regions_not_rtMem (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions (a.regions m0) x) (h : RtMem σ0 T sc.lines m0.dmem x) : False := by
  rcases h with h | h | h
  · exact regions_not_own hpre hx h
  · have hm := regionsRc_mapped hpre (let ⟨r, hr, hxr⟩ := hx; ⟨r, List.mem_append_left _ hr, hxr⟩)
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · obtain ⟨r, hr, hxr⟩ := hx
    exact line_not_regions hpre (line_blocks h) hr hxr

/-- **An argument's byte** is none `PoolReady` reads. -/
theorem PoolFoot.not_regions (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {q : BitVec 64} (hx : InRegions (a.regions m0) q) (hf : PoolFoot T pool wp cell sc q) : False := by
  obtain ⟨r, hr, hxr⟩ := hx
  have hrs : r ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have sh : DispatchReads pool wp T cell m0.dmem q → False := fun hd =>
    (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 q hd).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _ hrs), hxr⟩
  rcases hf with h | h | (h | h | h) | h | ⟨i, hi, h⟩
  · exact sh (.inl (.inl h))
  · exact sh (.inl (.inr (.inl h)))
  · exact sh (.inr (.inl h))
  · exact sh (.inr (.inr (.inl h)))
  · exact sh (.inr (.inr (.inr (.inr h))))
  · exact sh (.inr (.inr (.inr (.inl h))))
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩ ⟨r, List.mem_append_left _ hrs, hxr⟩

omit [Host] in
/-- **The pool ready now across writes** that keep data memory and miss `PoolReady`'s bytes. -/
theorem PoolNow.keep [Kraken.Labels] {taken : List (BitVec 64 × Nat)} {σ : RtState} {d d' : DataMem}
    (h : Products.PoolNow σ0 m0 σ T pool wp cell sc taken d) (hk : Kept d d') {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q) :
    Products.PoolNow σ0 m0 σ T pool wp cell sc taken d' :=
  let ⟨lines, hr, hl⟩ := h
  ⟨lines, PoolReady.keep hr hk hs hR (fun i hi h0 => (hr.2.2.2 i hi).2.1 h0) fun _ _ _ _ h => h, hl⟩

omit [Host] in
/-- A `Vec`'s bytes: in its block, if any. -/
theorem vec_byte {hv : TranscriptTier.VecHdr} {size len i : Nat} (hle : len ≤ hv.cap.toNat) (hi : i < size * len) :
    ∃ b ∈ hv.block size, InRange b.1 b.2 (hv.ptr + BitVec.ofNat 64 i) := by
  unfold TranscriptTier.VecHdr.block
  split
  · next h => rw [h] at hle; simp at hle; subst hle; omega
  · exact ⟨_, List.mem_singleton_self _, inRange_add_self (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))⟩

omit [Host] in
/-- The `ProverState`'s region among the arguments'. -/
theorem ps_mem : (reg m0 .rdx, TranscriptTier.psSize) ∈ a.regions m0 := by
  simp [ProductsArgs.regions, PsArgs.regions]

/-- **The `ProverState`'s region** (at the entry's RDX): apart from the `Leaves`, none of the
blocks the call may free. -/
theorem ps_apart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) :
    Apart (reg m0 .rdx) 288 (reg m0 .rsi) 288 ∧
      ∀ i < 288, ¬InRegions (freedB a) (reg m0 .rdx + BitVec.ofNat 64 i) := by
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hPa := List.pairwise_append.mp hP
  have hPb := List.pairwise_append.mp hPa.1
  have hPc := List.pairwise_cons.mp hPb.2.1
  have hps := ps_mem (m0 := m0) (a := a)
  refine ⟨?_, fun i hi ⟨y, hy, hx⟩ => ?_⟩
  · have := hPb.2.2 (reg m0 .rsi, 3 * leavesBytes) (by simp) _ (List.mem_cons_self ..)
    unfold Apart at this ⊢
    unfold leavesBytes at this
    exact this.symm
  · have hap : Apart (reg m0 .rdx) TranscriptTier.psSize y.1 y.2 := by
      simp only [freedB, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hPa.2.2 _ (List.mem_append_right _ (List.mem_cons_self ..)) y hy
      · exact hPc.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
    exact not_both (region_ok hpre hps).1 (region_ok hpre (freed_mem hy)).1 hap (inRange_add_self hi) hx

omit [Host] in
/-- A byte `i ≥ n` past `a` is not among the `n` from `a`. -/
theorem not_inRange_past {a : BitVec 64} {n i : Nat} (hi : n ≤ i) (h2 : i < 2 ^ 64) :
    ¬InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  omega

/-- **The `ProverState` across writes to the stack and to its sponge's 240 bytes**, holding the sponge
`sp'` after them. -/
theorem PsAt.frame (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp sp' : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRange (reg m0 .rdx) 240 x) (hfs : TranscriptTier.FsAt d'.dmem (reg m0 .rdx) sp') :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp' bytes d' := by
  obtain ⟨pv, ⟨-, hpf, hoh, hob, hsl, hslots, hdj⟩, hprov, hrcAt⟩ := h
  have hps := ps_mem (m0 := m0) (a := a)
  have hnw : NoWrap (reg m0 .rdx) 288 := (region_ok hpre hps).1
  have hsz : TranscriptTier.psSize = 288 := rfl
  have hvs : TranscriptTier.vecSize = 24 := rfl
  /- the bytes from 240 on: off the stack, past the sponge -/
  have hpsR : ∀ i, 240 ≤ i → i < 288 → ¬R (reg m0 .rdx + BitVec.ofNat 64 i) := fun i h1 h2 hr =>
    (hR _ hr).elim (regions_not_stack hpre ⟨_, hps, inRange_add_self h2⟩)
      (not_inRange_past h1 (by unfold NoWrap at hnw; omega))
  /- a block's bytes: the entry's blocks' off the stack, the blocks' now apart from the `ProverState` -/
  have hstk : ∀ b ∈ a.ps.heap.blocks, ∀ y, InRange b.1 b.2 y → ¬scratchRet m0 S y := fun b hb y hy =>
    regions_not_stack hpre ⟨b, by
      simp only [ProductsArgs.regions, List.mem_append]
      exact .inl (.inr (List.mem_cons_of_mem _ hb)), hy⟩
  have hsp : ∀ b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, ∀ y, InRange b.1 b.2 y →
      ¬InRange (reg m0 .rdx) 240 y := fun b hb y hy h =>
    not_both hnw (hdj.1 b (List.mem_cons_of_mem _ hb)) ((List.pairwise_cons.mp hdj.2).1 b hb)
      (show _ < 288 from Nat.lt_of_lt_of_le h (by decide)) hy
  have hheap : ∀ b ∈ a.ps.heap.blocks, b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks →
      ∀ y, InRange b.1 b.2 y → ¬R y := fun b hb hb' y hy hr =>
    (hR y hr).elim (hstk b hb y hy) (hsp b hb' y hy)
  refine ⟨pv, ⟨hfs, BytesVecAt.keep hpf hk hs
      (fun i hi => by rw [addr_add]; exact hpsR _ (by show 240 ≤ 240 + i; omega) (by show 240 + i < 288; omega)) fun i hi => ?_,
    VecHdrAt.keep hoh hs (fun i hi => by rw [addr_add]; exact hpsR _ (by show 240 ≤ 264 + i; omega) (by show 264 + i < 288; omega)),
    BlocksLive.keep hob hk, hsl,
    fun i hi hsi => BytesVecAt.keep (hslots i hi hsi) hk hs (fun j hj => ?_) fun j hj => ?_, hdj⟩,
    hprov.imp_right fun h b hb => ?_, BytesAt.keep hrcAt hs fun i hi hr => ?_⟩
  · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := (a.ps.proof ++ bytes).length) (i := i) hpf.1.2.2.2 (by omega)
    have hb' : b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks :=
      List.mem_append_left _ (List.mem_append_left _ hb)
    intro hr
    refine (hR _ hr).elim ?_ (hsp b hb' _ hx)
    rcases hprov with he | hh
    · rw [he] at hb
      exact hstk b (List.mem_append_left _ (List.mem_append_left _ hb)) _ hx
    · have e : b.1 + BitVec.ofNat 64 (pv.ptr + BitVec.ofNat 64 i - b.1).toNat = pv.ptr + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have := (hh b hb).2.2 _ hx
      rw [e] at this
      exact this.2.2
  · rw [addr_add]
    have hlt : i < a.ps.heap.openings.cap.toNat := Nat.lt_of_lt_of_le hi hoh.2.2.2
    obtain ⟨b, hb, hx⟩ := vec_byte (size := TranscriptTier.vecSize) (len := i + 1) hlt (by
      show TranscriptTier.vecSize * i + j < TranscriptTier.vecSize * (i + 1)
      rw [hvs] at *; omega)
    exact hheap b (List.mem_append_left _ (List.mem_append_right _ hb))
      (List.mem_append_left _ (List.mem_append_right _ hb)) _ hx
  · obtain ⟨b, hb, hx⟩ := vec_byte (size := 1) (len := a.ps.openings[i].length) (i := j) (hslots i hi hsi).1.2.2.2 (by omega)
    exact hheap b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hsi, hb⟩))
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hsi, hb⟩)) _ hx
  · obtain ⟨hm, hnw', hb'⟩ := h b hb
    exact ⟨fun i hi => hk _ (hm i hi), hnw', hb'⟩
  · have hx : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), inRange_add_self hi⟩
    rcases hR _ hr with h | h
    · exact regionsRc_not_stack hpre hx h
    · have hP := (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).2.2 _
        (show _ ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tlsIndex] from
          List.mem_append_left _ (List.mem_append_left _ hps)) _ (List.mem_singleton_self _)
      obtain ⟨⟨hnwr, -⟩, -, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _
        (List.mem_append_right _ (List.mem_singleton_self (TranscriptTier.rcAddr, TranscriptTier.rcSize)))
      exact not_both hnw hnwr hP (show _ < 288 from Nat.lt_of_lt_of_le h (by decide)) (inRange_add_self hi)

/-- **The `ProverState` across writes to the stack.** -/
theorem PsAt.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {sp : Sponge} {bytes : List UInt8} (h : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x) :
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d' :=
  let ⟨_, ⟨hfs, _⟩, _⟩ := h
  h.frame hpre hs hk (fun x hr => .inl (hR x hr)) (FsAt.keep hfs hs fun i hi hr =>
    regions_not_stack hpre ⟨_, ps_mem, inRange_add_self (Nat.lt_of_lt_of_le hi (by show 240 ≤ 288; decide))⟩ (hR _ hr))

/-- **`PR` across writes to the stack and to arguments' bytes** in no block the call may free (`freedB`), under
ghosts `g'` that keep `PR`'s: `Base`, the run (`Rest`) and the `ProverState` after the writes given. -/
theorem PR.frame (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x ∨ InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x)
    (hrest : Rest a k' sp' bytes')
    (hps : ∀ σ, PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d') :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k' sp' bytes' held' g' d' := by
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬R y := fun y hy hr =>
    (hR y hr).elim (rtMem_not_stack hpre hy) fun h => regions_not_rtMem hpre h.1 hy
  have hF : ∀ y, InRegions (freedB a) y → ¬R y := fun y hy hr =>
    (hR y hr).elim (regions_not_stack hpre (freed_regions hy)) fun h => h.2 hy
  obtain ⟨σ, hrt, hlive, hpool, hcl, hpsAt, hly⟩ := h.rt
  have hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' :=
    hrt.frame hs hk (fun x hx ho => (hrt.2.2 x ho).elim (hN x · hx) (hF x · hx)) fun l hl i hi hr => (hR _ hr).elim
      ((pre_rt hpre).2.2.2.2.2 l hl i hi) fun h => let ⟨r, hr, hxr⟩ := h.1; (region_ok hpre hr).2 l hl i hi hxr
  refine ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task, hrest,
    σ, hrt', hlive, PoolNow.keep hpool hk hs fun q hr hf => (hR q hr).elim
      (fun h => PoolFoot.not_stack hpre h hf) fun h => PoolFoot.not_regions hpre h.1 hf,
    fun t => ?_, hps σ hpsAt, fun t => ?_⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    exact (hcl t).keep hk hs (fun x hx _ _ hr => hN x (hx.imp_right .inl) hr) (fun _ h => h) hrt'.2.1.1.1
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr ⟨by omega, by omega⟩))), hg (121 + 3 * t.val) (.inr (.inr (.inr ⟨by omega, by omega⟩))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr ⟨by omega, by omega⟩)))]
    obtain ⟨ls, hl, hof⟩ := hly t
    exact ⟨ls, LayersAt.keep hl hs hk hN hF, hof⟩

/-- **`PR` across writes to the stack**, under ghosts `g'` that keep `PR`'s: `Base` given. -/
theorem PR.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d)
    (hb : Base m0 g' d') (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, R x → scratchRet m0 S x) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g' d' :=
  h.frame hpre hb hg hs hk (fun x hr => .inl (hR x hr)) h.rest fun _ hps => PsAt.stack hpre hps hs hk hR

end

end

end ProverAsm.Bus.X64.Products.R
