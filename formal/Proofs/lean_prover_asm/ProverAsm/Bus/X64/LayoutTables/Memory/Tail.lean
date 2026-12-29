module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Facts
public import ProverAsm.Bus.X64.LayoutTables.BytesOf
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild
import Elf.X64.Sym.Cfg.RtPost

/-!
# The tail of a `Flushes` method

Each of `Flushes`' methods ends in the same way: a call appends one row to `push` and one to `pull`, then the method
frees what it still owns, and returns with `RowsPost`. The arguments of that contract are `Rw`. From the call on, the
runtime's state at the entry is taken with the blocks that the method may give back (`give`, `Rw.X`): the two old
buffers and the blocks moved in. A cut of the tail holds the frame alone (`FrameCut`); its facts are `Tail`: the
`Flushes` with its new rows, and the blocks `Bl` that the method still owns, with a fact `X` of them.

- `Tail.step`, `Tail.leaf`: the facts across a change of memory.
- `tail_call`: a call that frees some of `Bl`.
- `tail_exit`: the return, with `RowsPost`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk)
open ProverAsm.Bus.X64.LayoutTables.Tables (live_pairwise)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-! ## Regions -/

/-- A byte of a region apart from another is not the other's. -/
theorem not_in_of_apart {b b' : BitVec 64} {n n' : Nat} (hap : Apart b n b' n') (hnw : NoWrap b n)
    (hnw' : NoWrap b' n') {i : Nat} (hi : i < n) : ¬InRange b' n' (b + BitVec.ofNat 64 i) := fun h => by
  unfold NoWrap at hnw hnw'
  unfold Apart at hap
  rw [inRange_iff hnw', toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- **Counts of a list of blocks pairwise apart**, none empty, each a member of `M`: each at most `M`'s. -/
theorem count_le_of_apart {L M : List (BitVec 64 × Nat)} (hp : L.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hpos : ∀ x ∈ L, 0 < x.2) (hsub : ∀ x ∈ L, x ∈ M) (b : BitVec 64 × Nat) : L.count b ≤ M.count b := by
  have hnd : L.Nodup := hp.imp_of_mem fun {x y} hx _ h he => by
    subst he
    have := hpos x hx
    unfold Apart at h
    omega
  by_cases hb : b ∈ L
  · have h1 := List.nodup_iff_count_le_one.mp hnd b
    have h2 := List.count_pos_iff.mpr (hsub b hb)
    omega
  · rw [List.count_eq_zero.mpr hb]
    exact Nat.zero_le _

/-- **The runtime's state `σ0` with the blocks `bs` given to it.** -/
def give (σ0 : RtState) (bs : List (BitVec 64 × Nat)) : RtState :=
  { σ0 with own := fun a => σ0.own a ∨ InRegions bs a, live := bs.foldl List.erase σ0.live }

/-- `give`'s live blocks: the others. -/
theorem give_live {σ0 : RtState} {bs : List (BitVec 64 × Nat)} (h : ∀ b, bs.count b ≤ σ0.live.count b) :
    σ0.live.Perm (bs ++ (give σ0 bs).live) :=
  List.perm_iff_count.mpr fun b => by
    rw [List.count_append, show (give σ0 bs).live = bs.foldl List.erase σ0.live from rfl, count_foldl_erase]
    have := h b
    omega

/-! ## The method's arguments -/

/-- `RowsPost`'s arguments: the `Flushes`' address, its two buffers and their rows' numbers, the two rows that the
method appends, and the blocks of the forms moved in. -/
structure Rw where
  a : BitVec 64
  bP : Buf
  bL : Buf
  lP : Nat
  lL : Nat
  push : List FormRs
  pull : List FormRs
  gone : List (BitVec 64 × Nat)

/-- The `Flushes`' two old buffers. -/
abbrev Rw.old (R : Rw) : List (BitVec 64 × Nat) := R.bP.block 24 ++ R.bL.block 24

/-- The entry's state with every block that the method may give back. -/
abbrev Rw.X (R : Rw) (σ0 : RtState) : RtState := give σ0 (R.old ++ R.gone)

/-- The region that only the callee writes: the `Flushes`. -/
abbrev Rw.xs (R : Rw) : List (BitVec 64 × Nat) := [(R.a, 48)]

/-- **The arguments at the entry `m0`**: the `Flushes` with its two buffers; its 48 bytes and the blocks data memory,
off the stack and none of the runtime's, the blocks live and none empty; all of them pairwise apart. -/
structure Rw.Ok [Kraken.Labels] (R : Rw) (σ0 : RtState) (S : Nat) (m0 : MachineData) : Prop where
  hdrP : VecHdrAt m0.dmem R.a R.bP R.lP
  hdrL : VecHdrAt m0.dmem (off R.a 24) R.bL R.lL
  capP : 24 * R.bP.cap < 2 ^ 63
  capL : 24 * R.bL.cap < 2 ^ 63
  self : LabOk σ0 S m0 (R.a, 48)
  got : GotApart R.a 48
  live : ∀ x ∈ R.old ++ R.gone, x ∈ σ0.live
  blk : ∀ x ∈ R.old ++ R.gone, LabOk σ0 S m0 x
  pos : ∀ x ∈ R.old ++ R.gone, 0 < x.2
  pw : ((R.a, 48) :: (R.old ++ R.gone)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2
  slot : ∀ i < 8, Mine R.xs (R.X σ0) S m0 (gotAddr "free" + BitVec.ofNat 64 i)

/-- The frame's bytes, the return address's among them. -/
abbrev InFr (F : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := InRange (frB F m0) (F + 8) a

/-- A cut that holds the frame alone, or the frame and `free`'s GOT slot. -/
structure FrameCut (F : Nat) (c : Cut2) : Prop where
  rs : c.rs = [(17, F + 8)] ∨ c.rs = [(17, F + 8), (19, 8)] ∧ c.labels.lookup (gotLabel "free") = some 1
  born : c.born = []
  al : c.aliases = []
  bd : c.bounds = []

section
variable [Host] {rt : Runtime} {S Sr F : Nat} {σ0 : RtState} {m0 : MachineData} {R : Rw}

/-- **A byte of a region off the stack** (`LabOk`): data memory, none of the runtime's, off the stack. -/
theorem labOk_byte (hC : Ctx F S [] σ0 m0) {r : BitVec 64 × Nat} (h : LabOk σ0 S m0 r) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : Mine [] σ0 S m0 p := by
  obtain ⟨hmap, hoff, hown⟩ := h
  rw [inRange_iff hoff.1] at hp
  obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
  exact mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil) hi

/-- **A byte of a block that the method may give back.** -/
theorem Rw.Ok.blk_byte (h : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) {p : BitVec 64}
    (hp : InRegions (R.old ++ R.gone) p) : Mine [] σ0 S m0 p ∧ ¬InRange R.a 48 p := by
  obtain ⟨x, hx, hin⟩ := hp
  refine ⟨labOk_byte hC (h.blk x hx) hin, fun h' => ?_⟩
  exact Tables.apart_ne (x := (R.a, 48)) (y := x) ((List.pairwise_cons.mp h.pw).1 x hx) h.self.2.1.1
    (h.blk x hx).2.1.1 h' hin

/-- **A byte of the `Flushes`.** -/
theorem Rw.Ok.self_byte (h : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) {p : BitVec 64} (hp : InRange R.a 48 p) :
    Mine [] σ0 S m0 p ∧ ¬InRegions (R.old ++ R.gone) p :=
  ⟨labOk_byte hC h.self hp, fun h' => (h.blk_byte hC h').2 hp⟩

/-- A byte that the function only reads is one for `σX` too, unless it is a block's that the method may give back. -/
theorem Rw.Ok.self_mine (h : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) {p : BitVec 64} (hp : InRange R.a 48 p) :
    Mine [] (R.X σ0) S m0 p := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h.self_byte hC hp
  exact ⟨h1, fun ho => ho.elim h2 h5, h3, h4⟩

/-- **The entry's live blocks**: those the method may give back, then the others. -/
theorem Rw.Ok.perm (h : R.Ok σ0 S m0) : σ0.live.Perm (R.old ++ R.gone ++ (R.X σ0).live) :=
  give_live (count_le_of_apart (List.pairwise_cons.mp h.pw).2 h.pos h.live)

/-- The frame's context for `Rw.X`, with no region that only a callee writes. -/
theorem Rw.Ok.ctx0 (h : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) : Ctx F S [] (R.X σ0) m0 :=
  ⟨hC.stk, fun p hs ho => ho.elim (hC.own p hs) fun ho => (h.blk_byte hC ho).1.2.2.1 hs, hC.got, hC.hS,
    fun _ h => (not_inRegions_nil h).elim⟩

/-- **The tail's context.** -/
theorem Rw.Ok.ctx (h : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) : Ctx F S R.xs (R.X σ0) m0 :=
  ⟨hC.stk, (h.ctx0 hC).own, hC.got, hC.hS, fun a ⟨r, hr, hin⟩ => by
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨h1, h2, h3, -⟩ := h.self_mine hC hin
    exact ⟨h1, h2, h3⟩⟩

/-- The frame does not wrap. -/
theorem frame_nw (hC : Ctx F S [] σ0 m0) : NoWrap (frB F m0) (F + 8) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  unfold NoWrap
  rw [rsp_sub (by omega)]
  omega

/-- A frame byte's index. -/
theorem fr_cases (hC : Ctx F S [] σ0 m0) {a : BitVec 64} (h : InFr F m0 a) :
    ∃ j < F + 8, a = frB F m0 + BitVec.ofNat 64 j := by
  rw [InFr, inRange_iff (frame_nw hC)] at h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h.1 h.2
  exact ⟨j, hj, rfl⟩

/-- A frame byte is on the stack, none of the runtime's, data memory at the entry. -/
theorem fr_facts (hC : Ctx F S [] σ0 m0) {a : BitVec 64} (h : InFr F m0 a) :
    scratchRet m0 S a ∧ ¬σ0.own a ∧ (m0.dmem.get? a).isSome := by
  obtain ⟨j, hj, rfl⟩ := fr_cases hC h
  obtain ⟨h1, h2, -⟩ := frame_byte hC hj
  exact ⟨frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2, h2, h1⟩

/-- A byte that the function only reads is not the frame's. -/
theorem fr_not_mine (hC : Ctx F S [] σ0 m0) {a : BitVec 64} (hm : Mine [] σ0 S m0 a) : ¬InFr F m0 a := fun h =>
  hm.2.2.1 (fr_facts hC h).1

/-- A byte of a leaf's writes to the frame. -/
theorem inLim_fr (hC : Ctx F S [] σ0 m0) {env : Env} (hb : env.regions[0]? = some (frB F m0, F + 8))
    {a : BitVec 64} (h : InLim env [(0, 0, F)] a) : InFr F m0 a := by
  obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  simp only at hb' h1 h2
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [InFr, inRange_iff (frame_nw hC)]
  omega

/-! ## The facts -/

/-- **The facts at a cut of the tail**, the runtime at `σ`: the `Flushes` at `R.a` with the buffers `bP'` and `bL'`,
the old rows' bytes and the new rows (`sP`, `sL`); the live blocks the new buffers and the rows' blocks, the blocks
`Bl` that the method still owns, and the entry's others; where each of these blocks comes from; the fact `X`. -/
structure Tail (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (R : Rw) (bP' bL' : Buf) (sP sL : FormsShape)
    (Bl : List (BitVec 64 × Nat)) (X : MachineData → Prop) (σ : RtState) (d : MachineData) : Prop where
  rt : RtOk rt (R.X σ0) m0 σ d
  df : d.df = false
  hdrP : VecHdrAt d.dmem R.a bP' (R.lP + 1)
  hdrL : VecHdrAt d.dmem (off R.a 24) bL' (R.lL + 1)
  capP : 24 * bP'.cap < 2 ^ 63
  capL : 24 * bL'.cap < 2 ^ 63
  oldP : BytesAt d.dmem bP'.ptr (bytesOf m0.dmem R.bP.ptr (24 * R.lP))
  oldL : BytesAt d.dmem bL'.ptr (bytesOf m0.dmem R.bL.ptr (24 * R.lL))
  rowP : FormsAt d.dmem (off bP'.ptr (24 * R.lP)) R.push sP
  rowL : FormsAt d.dmem (off bL'.ptr (24 * R.lL)) R.pull sL
  live : σ.live.Perm ((bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)) ++ Bl ++ (R.X σ0).live)
  srcP : bP' = R.bP ∨ ∀ x ∈ bP'.block 24, ∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨
    Unm m0 (x.1 + BitVec.ofNat 64 i) ∨ InRegions (R.old ++ R.gone) (x.1 + BitVec.ofNat 64 i)
  srcL : bL' = R.bL ∨ ∀ x ∈ bL'.block 24, ∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨
    Unm m0 (x.1 + BitVec.ofNat 64 i) ∨ InRegions (R.old ++ R.gone) (x.1 + BitVec.ofNat 64 i)
  srcF : ∀ x ∈ sP.blocks ++ sL.blocks, ∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨
    Unm m0 (x.1 + BitVec.ofNat 64 i) ∨ InRegions R.gone (x.1 + BitVec.ofNat 64 i)
  srcB : ∀ x ∈ Bl, ∀ i < x.2, (R.X σ0).own (x.1 + BitVec.ofNat 64 i) ∨ Unm m0 (x.1 + BitVec.ofNat 64 i)
  p : X d

/-- `Tail` as a cut's fact. -/
def TailP (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (R : Rw) (Bl : List (BitVec 64 × Nat))
    (X : MachineData → Prop) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => ∃ bP' bL' sP sL σ, Tail rt σ0 m0 R bP' bL' sP sL Bl X σ d

/-- **A cut of the tail**: the outer memory with the `Flushes`; the runtime's state at the entry `Rw.X`. -/
abbrev AtTail (k F S : Nat) (σ0 : RtState) (m0 : MachineData) (R : Rw) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 F (Out F R.xs (R.X σ0) S m0) (Hp (R.X σ0) m0) c P g st (rtRel (R.X σ0).own)

variable {bP' bL' : Buf} {sP sL : FormsShape} {Bl Bl' : List (BitVec 64 × Nat)} {X X' : MachineData → Prop}
  {σ σ' : RtState} {d d' : MachineData}

/-- **Each block of the tail is new** (`NewBlk`) for the state `Rw.X`. -/
theorem Tail.newBlk (h : Tail rt σ0 m0 R bP' bL' sP sL Bl X σ d) :
    ∀ x ∈ (bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)) ++ Bl, NewBlk (R.X σ0) m0 σ d x.1 x.2 :=
  fun x hx => by
    have hl : x ∈ σ.live := h.live.mem_iff.mpr (List.mem_append_left _ hx)
    obtain ⟨hown, -, hmap⟩ := h.rt.rtAt.2.1
    refine ⟨(hmap x hl).1, (hmap x hl).2.1, fun i hi => ⟨?_, hown x hl i hi⟩⟩
    have old : ∀ {b : Buf}, (∀ y ∈ b.block 24, y ∈ R.old) → x ∈ b.block 24 →
        (R.X σ0).own (x.1 + BitVec.ofNat 64 i) := fun hs hx =>
      .inr ⟨x, List.mem_append_left _ (hs x hx), inRange_add hi⟩
    have src : ∀ {p : BitVec 64}, σ0.own p ∨ Unm m0 p ∨ InRegions (R.old ++ R.gone) p →
        (R.X σ0).own p ∨ Unm m0 p := fun hp => by
      rcases hp with hp | hp | hp
      exacts [.inl (.inl hp), .inr hp, .inl (.inr hp)]
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rcases h.srcP with rfl | hP
          · exact .inl (old (fun y hy => List.mem_append_left _ hy) hx)
          · exact src (hP x hx i hi)
        · rcases h.srcL with rfl | hL
          · exact .inl (old (fun y hy => List.mem_append_right _ hy) hx)
          · exact src (hL x hx i hi)
      · rcases h.srcF x hx i hi with hp | hp | ⟨y, hy, hp⟩
        exacts [.inl (.inl hp), .inr hp, .inl (.inr ⟨y, List.mem_append_right _ hy, hp⟩)]
    · exact h.srcB x hx i hi

/-- **The tail's blocks are pairwise apart.** -/
theorem Tail.pairwise (h : Tail rt σ0 m0 R bP' bL' sP sL Bl X σ d) :
    ((bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)) ++ Bl).Pairwise fun b b' =>
      Apart b.1 b.2 b'.1 b'.2 :=
  live_pairwise h.rt h.live

omit [Host] in
/-- A byte of a `Vec<Form>`'s element after `l` others, in its buffer. -/
theorem inBuf {d : DataMem} {a : BitVec 64} {b : Buf} {l : Nat} (hv : VecHdrAt d a b (l + 1)) {i : Nat}
    (hi : i < 24 * (l + 1)) : InRegions (b.block 24) (b.ptr + BitVec.ofNat 64 i) := by
  have hle : l + 1 ≤ b.cap := hv.2.2.2.1
  exact ⟨(b.ptr, 24 * b.cap), by simp [Buf.block, show b.cap ≠ 0 by omega], inRange_add (by omega)⟩

/-- **The facts across a change of memory** that keeps the `Flushes`, the new buffers and the rows' blocks. -/
theorem Tail.step (h : Tail rt σ0 m0 R bP' bL' sP sL Bl X σ d) (hrt : RtOk rt (R.X σ0) m0 σ' d') (hdf : d'.df = false)
    (hself : Same d.dmem d'.dmem R.a R.a 48)
    (hag : Agree d.dmem d'.dmem (bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)))
    (hl : σ'.live.Perm ((bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)) ++ Bl' ++ (R.X σ0).live))
    (hB : ∀ x ∈ Bl', x ∈ Bl) (hX : X' d') : Tail rt σ0 m0 R bP' bL' sP sL Bl' X' σ' d' := by
  have hlen : ∀ (dd : DataMem) (a : BitVec 64) (n : Nat), (NativeRustcX64.bytesOf dd a n).length = n := by
    simp [NativeRustcX64.bytesOf]
  have hbuf : ∀ {a : BitVec 64} {b : Buf} {l : Nat}, VecHdrAt d.dmem a b (l + 1) →
      (∀ x ∈ b.block 24, x ∈ bP'.block 24 ++ bL'.block 24) → ∀ i < 24 * (l + 1),
      d'.dmem.get? (b.ptr + BitVec.ofNat 64 i) = d.dmem.get? (b.ptr + BitVec.ofNat 64 i) := fun hv hs i hi => by
    obtain ⟨x, hx, hin⟩ := inBuf hv hi
    exact hag _ ⟨x, List.mem_append_left _ (hs x hx), hin⟩
  have hbyt : ∀ {a : BitVec 64} {b : Buf} {l : Nat} {q : BitVec 64}, VecHdrAt d.dmem a b (l + 1) →
      (∀ x ∈ b.block 24, x ∈ bP'.block 24 ++ bL'.block 24) →
      BytesAt d.dmem b.ptr (NativeRustcX64.bytesOf m0.dmem q (24 * l)) →
      BytesAt d'.dmem b.ptr (NativeRustcX64.bytesOf m0.dmem q (24 * l)) := fun hv hs hb i hi => by
    rw [hlen] at hi
    exact (hbuf hv hs i (by omega)).trans (hb i (by rw [hlen]; exact hi))
  have hrow : ∀ {a : BitVec 64} {b : Buf} {l : Nat} {fs : List FormRs} {s : FormsShape},
      VecHdrAt d.dmem a b (l + 1) → (∀ x ∈ b.block 24, x ∈ bP'.block 24 ++ bL'.block 24) →
      (∀ x ∈ s.blocks, x ∈ sP.blocks ++ sL.blocks) → FormsAt d.dmem (off b.ptr (24 * l)) fs s →
      FormsAt d'.dmem (off b.ptr (24 * l)) fs s := fun {_ _ l _ _} hv hs hs' hf =>
    FormsAt.move hf (fun i hi => by
      have := hbuf hv hs (24 * l + i) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact this) fun p ⟨x, hx, hin⟩ => hag p ⟨x, List.mem_append_right _ (hs' x hx), hin⟩
  have hPs : ∀ x ∈ bP'.block 24, x ∈ bP'.block 24 ++ bL'.block 24 := fun x hx => List.mem_append_left _ hx
  have hLs : ∀ x ∈ bL'.block 24, x ∈ bP'.block 24 ++ bL'.block 24 := fun x hx => List.mem_append_right _ hx
  exact ⟨hrt, hdf, VecHdrAt.move h.hdrP (hself.head (by omega)), VecHdrAt.move h.hdrL (hself.sub (by omega)),
    h.capP, h.capL, hbyt h.hdrP hPs h.oldP, hbyt h.hdrL hLs h.oldL,
    hrow h.hdrP hPs (fun x hx => List.mem_append_left _ hx) h.rowP,
    hrow h.hdrL hLs (fun x hx => List.mem_append_right _ hx) h.rowL, hl, h.srcP, h.srcL, h.srcF,
    fun x hx => h.srcB x (hB x hx), hX⟩

/-- **The facts across a leaf that writes the frame alone.** -/
theorem Tail.leaf (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (h : Tail rt σ0 m0 R bP' bL' sP sL Bl X σ d)
    (hs : SameOutside d.dmem d'.dmem (InFr F m0)) (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d')
    (hdf : d'.df = d.df) (hX : X' d') : Tail rt σ0 m0 R bP' bL' sP sL Bl X' σ d' := by
  have hC0 := hO.ctx0 hC
  refine h.step (h.rt.frame hs hk hh (fun a ha => ?_) fun l hl i hi hf => ?_) (hdf.trans h.df) (fun i hi => ?_)
    (fun p hp => hs p fun hf => ?_) h.live (fun _ h => h) hX
  · obtain ⟨j, hj, rfl⟩ := fr_cases hC0 ha
    exact frame_not_own hC0 h.rt (frame_in hC0 hj).1 (frame_in hC0 hj).2
  · obtain ⟨j, hj, he⟩ := fr_cases hC0 hf
    exact frame_not_got hC0 hj hl hi he.symm
  · exact hs _ (fr_not_mine hC0 (hO.self_mine hC (inRange_add hi)))
  · obtain ⟨j, hj, rfl⟩ := fr_cases hC0 hf
    exact frame_not_new hC0 h.newBlk hj (hp.imp fun x hx => ⟨List.mem_append_left _ hx.1, hx.2⟩)

/-! ## A call that frees blocks -/

/-- A call's effect that frees the blocks `gn`. -/
def FreeQ (rt : Runtime) (Sr : Nat) (σ : RtState) (gn : List (BitVec 64 × Nat)) (d1 d2 : MachineData) : Prop :=
  ∃ σ', RtPostFree rt Sr σ σ' (InRegions gn) d1 d2 ∧ σ.live.Perm (gn ++ σ'.live) ∧ d2.df = false ∧ HoleKept d1 d2

variable {k : Nat}

omit [Host] in
theorem FrameCut.len {c : Cut2} (h : FrameCut F c) : c.rs.length ≤ 2 := by
  rcases h.rs with h | ⟨h, -⟩ <;> rw [h] <;> simp

omit [Host] in
/-- **`free`'s GOT slot is the function's to read**, whatever live blocks `bs` the runtime is given back. -/
theorem got_mine [Kraken.Labels] (hR : RtPre rt S σ0 m0) {xs bs : List (BitVec 64 × Nat)} (hbs : ∀ x ∈ bs, x ∈ σ0.live)
    (hxs : ∀ x ∈ xs, GotApart x.1 x.2) {i : Nat} (hi : i < 8) :
    Mine xs (give σ0 bs) S m0 (gotAddr "free" + BitVec.ofNat 64 i) := by
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨-, -, hown⟩ := hR.2.2.2.2.1.1 _ hl
  refine ⟨by rw [GotSlots.byte hR.2.2.2.2.1 hl hi]; rfl, fun h => h.elim (hown i hi) fun ⟨x, hx, hin⟩ => ?_,
    fun h => hR.2.2.2.2.2 _ hl i hi h, fun ⟨x, hx, hin⟩ => hxs x hx _ hl i hi hin⟩
  exact hR.2.2.2.2.1.2.1 x (hbs x hx) _ hl i hi hin

/-- The frame's base is ghost 17. -/
theorem at17 {c : Cut2} {Ot : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 F Ot Hh c P g st rel) : g 17 = frB F m0 := by
  show g 17 = rspOf m0 - BitVec.ofNat 64 F
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- A frame cut's regions: the frame, or bytes that are the function's to read. -/
theorem FrameCut.region {c : Cut2} (h : FrameCut F c) {Ot : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 F Ot Hh c P g st rel)
    {xs : List (BitVec 64 × Nat)} {σ : RtState} (hs : ∀ i < 8, Mine xs σ S m0 (gotAddr "free" + BitVec.ofNat 64 i))
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = frB F m0 ∧ n = F + 8) ∨
      (0 < r ∧ 0 < n ∧ (∀ i < n, Mine xs σ S m0 (b + BitVec.ofNat 64 i))) := by
  have h17 : g 17 = frB F m0 := at17 hA
  have hb' := hb
  rw [Cut.regions_get] at hb'
  rcases h.rs with hr | ⟨hr, hl⟩
  · rw [hr] at hb'
    match r, hb' with
    | 0, hb' =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      exact .inl ⟨rfl, hb'.1.symm.trans h17, hb'.2.symm⟩
    | r + 1, hb' => simp at hb'
  · rw [hr] at hb'
    match r, hb' with
    | 0, hb' =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      exact .inl ⟨rfl, hb'.1.symm.trans h17, hb'.2.symm⟩
    | 1, hb' =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have h1 := hA.m.labels (gotLabel "free") 1 hl
      rw [Env.base_eq (env := c.envAt k g st.data) (b := g 19) (n := 8) hb] at h1
      rw [h1]
      exact .inr ⟨Nat.one_pos, by decide, hs⟩
    | r + 2, hb' => simp at hb'

/-- **A frame cut's regions**, as a cut's of two regions. -/
theorem FrameCut.std {c : Cut2} (h : FrameCut F c) {Ot : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 F Ot Hh c P g st rel)
    {xs : List (BitVec 64 × Nat)} {σ : RtState}
    (hs : ∀ i < 8, Mine xs σ S m0 (gotAddr "free" + BitVec.ofNat 64 i)) : StdCut F 2 [] xs σ S m0 c g := by
  refine ⟨?_, fun i b n h0 _ hb => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · have h17 : g 17 = frB F m0 := at17 hA
    rw [Cut.regions_get]
    rcases h.rs with hr | ⟨hr, -⟩ <;> rw [hr] <;> exact congrArg (fun b => some (b, F + 8)) h17
  · rcases h.region hA hs hb with ⟨rfl, -⟩ | ⟨-, hn, hm⟩
    · exact absurd h0 (Nat.lt_irrefl 0)
    · exact ⟨hn, hA.wf.noWrap i b n hb, hm⟩

/-- **A call that frees the blocks `gn`**, from a cut `A` of the tail to `B`: the leaf before it writes the frame
alone; the method then owns `Bl'`. -/
theorem tail_call {l : Label} (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2}
    (hAc : FrameCut F A) (hBc : FrameCut F B) {p : Nat} (hBp : B.rs.length ≤ p)
    {gn : List (BitVec 64 × Nat)} {X1 : MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtTail k F S σ0 m0 R A (TailP rt σ0 m0 R Bl X) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hBl : Bl.Perm (gn ++ Bl'))
    (hX1 : X st.data → Agree st.data.dmem st1.data.dmem Bl → X1 st1.data)
    (hspec : ∀ σ, (∀ x ∈ Bl, x ∈ σ.live ∧ NewBlk (R.X σ0) m0 σ st1.data x.1 x.2) →
      (Bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) → RtOk rt (R.X σ0) m0 σ st1.data → RtPre rt Sr σ st1.data →
      KeptRel (rtRel (R.X σ0).own) m0.dmem st1.data.dmem → rspOf st1.data = frB F m0 → st1.data.df = false →
      X1 st1.data → Spec (Kraken.label! l) (fun m => m = st1.data) (FreeQ rt Sr σ gn))
    (hX' : ∀ d2 : MachineData, X1 st1.data → Agree st1.data.dmem d2.dmem Bl' →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtTail k F S σ0 m0 R B (TailP rt σ0 m0 R Bl' X') g' st2) st1 := by
  have hC0 := hO.ctx0 hC
  have hCx := hO.ctx hC
  have h17 : g 17 = frB F m0 := base17 hA
  have hstd : StdCut F 2 [] R.xs (R.X σ0) S m0 A g := hAc.std hA hO.slot
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InFr F m0) :=
    (hm.sameOutside_within hA.wf (callOk2_within hok)).mono fun a ha => inLim_fr hC0 hb0 ha
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel (R.X σ0).own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = frB F m0 := (hm.regs .rsp _ hrsp).trans ((hstd.ptr 0).trans (BitVec.add_zero _))
  obtain ⟨bP', bL', sP, sL, σ, hT0⟩ := hA.p
  have hagB : Agree st.data.dmem st1.data.dmem Bl := fun p hp => hs1 p fun hf => by
    obtain ⟨j, hj, rfl⟩ := fr_cases hC0 hf
    exact frame_not_new hC0 hT0.newBlk hj (hp.imp fun x hx => ⟨List.mem_append_right _ hx.1, hx.2⟩)
  have hT := hT0.leaf hO hC hs1 hk1 (holeKept_of_match hm hA.wf rfl) hm.df (hX1 hT0.p hagB)
  have hnb := hT.newBlk
  have hpw := hT.pairwise
  have hlv : ∀ x ∈ Bl, x ∈ σ.live := fun x hx =>
    hT.live.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hx))
  have hgB : ∀ x ∈ gn, x ∈ Bl := fun x hx => hBl.mem_iff.mpr (List.mem_append_left _ hx)
  have hnbg : ∀ x ∈ gn, NewBlk (R.X σ0) m0 σ st1.data x.1 x.2 := fun x hx =>
    hnb x (List.mem_append_right _ (hgB x hx))
  -- the kept blocks and those freed
  let K := (bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)) ++ Bl'
  have hKp : ((bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks)) ++ Bl).Perm (gn ++ K) :=
    List.perm_iff_count.mpr fun a => by
      have := hBl.count_eq a
      simp only [K, List.count_append] at this ⊢
      omega
  have hpw' : (gn ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    (hKp.pairwise_iff fun {_ _} h => Tables.apart_symm h).mp hpw
  have hnbK : ∀ x ∈ K, NewBlk (R.X σ0) m0 σ st1.data x.1 x.2 := fun x hx =>
    hnb x (hKp.mem_iff.mpr (List.mem_append_right _ hx))
  have hgK : ∀ {p}, InRegions gn p → ¬InRegions K p := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    Tables.apart_ne ((List.pairwise_append.mp hpw').2.2 x hx y hy) (hnbg x hx).2.1 (hnbK y hy).2.1 hxa hya
  refine Eventually.mono (At2.call hA hm hpc (hspec σ (fun x hx => ⟨hlv x hx, hnb x (List.mem_append_right _ hx)⟩)
    (List.pairwise_append.mp hpw).2.1 hT.rt (callee_rtPre_rt hCx hSr hrsp1 hk0 hT.rt) hk0 hrsp1 hT.df hT.p) rfl rfl
    (σ := []) (res := []) (resM := []) (p := p) (lim := [(0, 0, F)]) (clim := []) (cp := []) (H' := Hp (R.X σ0) m0)
    (P' := TailP rt σ0 m0 R Bl' X') hok
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions gn a ∨ (st1.data.dmem.get? a).isNone) ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨σ', hpost, hlive, hdf2, hhk⟩
  -- a byte that the call leaves alone
  have keep : ∀ p, ¬σ.own p → ¬scratch st1.data Sr p → ¬InRegions gn p → (st1.data.dmem.get? p).isSome →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p h1 h2 h3 h4 => hpost.frame p fun h => by
    rcases h with h | h | h | h
    exacts [h1 h, h2 h, h3 h, by rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4]
  have hagK : Agree st1.data.dmem st2.data.dmem K := fun p hp => by
    obtain ⟨-, h1, h2, h3⟩ := newBlk_byte hC0 hnbK hp
    exact keep p h1 (fun h => h2 (callee_out hCx hSr hrsp1 h).2.2) (fun h => hgK h hp) h3
  have hfrm : Same st1.data.dmem st2.data.dmem (frB F m0) (frB F m0) (F + 8) := fun j hj =>
    keep _ (frame_not_own hC0 hT.rt (frame_in hC0 hj).1 (frame_in hC0 hj).2) (frame_scratch hC0 hSr hrsp1 hj)
      (frame_not_new hC0 hnbg hj) (hk0.getRt (frame_byte hC0 hj).2.1 (frame_byte hC0 hj).1)
  have hself : Same st1.data.dmem st2.data.dmem R.a R.a 48 := fun i hi => by
    have hmn := hO.self_mine hC (p := R.a + BitVec.ofNat 64 i) (inRange_add hi)
    exact keep _ (mine_not_own hT.rt hmn) (fun h => hmn.2.2.1 (callee_out hCx hSr hrsp1 h).2.2)
      (mine_not_new hnbg hmn) (hk0.getRt hmn.2.1 hmn.1)
  have hrt2 : RtOk rt (R.X σ0) m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hT.rt.hole.trans hhk, hpost.threads.1.trans hT.rt.threads.1,
      hpost.threads.2.trans hT.rt.threads.2⟩
    rcases hpost.owns a h with h' | h' | h'
    · exact hT.rt.own a h'
    · exact hk0.isNoneRt h'
    · exact (newBlk_byte hC0 hnbg h').1
  refine ⟨CallEff.of_rt_free hpost hk0 hT.rt.own (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hCx hSr hrsp1 h).1) (fun a h => (newBlk_byte hC0 hnbg h).1)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    nofun, fresh2_none hBp, (by rw [hBc.al]; nofun), (by rw [hBc.bd]; nofun),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv h))
      (fun h => .inr (.inl h)), bP', bL', sP, sL, σ', ?_⟩
  · rcases hAc.region hA hO.slot hr with ⟨-, rfl, rfl⟩ | ⟨-, -, hmn⟩
    · rcases h with h | h | h
      exacts [frame_not_own hC0 hT.rt (frame_in hC0 hi).1 (frame_in hC0 hi).2 h, frame_scratch hC0 hSr hrsp1 hi h,
        frame_not_new hC0 hnbg hi h]
    · have hmn := hmn i hi
      rcases h with h | h | h
      exacts [mine_not_own hT.rt hmn h, hmn.2.2.1 (callee_out hCx hSr hrsp1 h).2.2,
        mine_not_new hnbg ⟨hmn.1, hmn.2.1, hmn.2.2.1, not_inRegions_nil⟩ h]
  · refine hT.step hrt2 hdf2 hself (hagK.mono fun x hx => List.mem_append_left _ hx) ?_
      (fun x hx => hBl.mem_iff.mpr (List.mem_append_right _ hx))
      (hX' st2.data hT.p (hagK.mono fun x hx => List.mem_append_right _ hx) hfrm)
    refine List.perm_iff_count.mpr fun a => ?_
    have h1 := hlive.count_eq a
    have h2 := hT.live.count_eq a
    have h3 := hBl.count_eq a
    simp only [List.count_append] at h1 h2 h3 ⊢
    omega

/-! ## The return -/

/-- **The return**, from a cut where the method owns no more blocks: `RowsPost`. -/
theorem tail_exit (hO : R.Ok σ0 S m0) (hC : Ctx F S [] σ0 m0) {A : Cut2} (hAc : FrameCut F A) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtTail k F S σ0 m0 R A (TailP rt σ0 m0 R [] X) g st) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) (hok : exitOk F A.toCut Sy a [(0, 0, F)] = true)
    (hex : ExOk F [] A [(0, 0, F)] = true) (hw : writesWithin Sy [(0, 0, F)] = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RowsPost rt S σ0 R.a R.bP R.bL R.lP R.lL R.push R.pull R.gone m0 st'.data := by
  have hC0 := hO.ctx0 hC
  have hCx := hO.ctx hC
  have hstd : StdCut F 2 [] R.xs (R.X σ0) S m0 A g := hAc.std hA hO.slot
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hok
  obtain ⟨bP', bL', sP, sL, σ, hT0⟩ := hA.p
  have hT := hT0.leaf hO hC ((hm.sameOutside_within hA.wf hw).mono fun a ha => inLim_fr hC0 hb0 ha)
    (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl) hm.df (X' := fun _ => True) trivial
  have hframe := exit_frame hCx hA hstd (R := fun _ => False) (fun i hi => nomatch hi) hex e4
  have hnb := hT.newBlk
  have hlive : ∀ x ∈ bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++ sL.blocks), x ∈ σ.live := fun x hx =>
    hT.live.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hx))
  have hnd : ∀ {x : BitVec 64 × Nat} {G : BitVec 64 → Prop}, x ∈ bP'.block 24 ++ bL'.block 24 ++ (sP.blocks ++
      sL.blocks) → (∀ i < x.2, σ0.own (x.1 + BitVec.ofNat 64 i) ∨ Unm m0 (x.1 + BitVec.ofNat 64 i) ∨
        G (x.1 + BitVec.ofNat 64 i)) → Handed S σ0 σ G m0 st'.data x.1 x.2 := fun {x G} hx hs => by
    have h := hnb x (List.mem_append_left _ hx)
    exact ⟨h.1, h.2.1, fun i hi => ⟨hs i hi, (h.2.2 i hi).2, newBlk_not_stack hC0 h hi⟩⟩
  refine ⟨e1, e2, σ, bP', bL', sP, sL, ⟨saved_rt _ e3 fun p h => h, hT.rt.rtAt.1, hT.rt.rtAt.2.1,
    hframe.mono fun p hp => ?_, fun p hp => ?_, hT.rt.rtAt.2.2, hT.rt.threads⟩, hT.hdrP, hT.hdrL, hT.capP, hT.capL,
    hT.oldP, hT.oldL, hT.rowP, hT.rowL, fun x hx => ?_, ?_,
    hT.srcP.imp_right fun h x hx => hnd (List.mem_append_left _ (List.mem_append_left _ hx)) (h x hx),
    hT.srcL.imp_right fun h x hx => hnd (List.mem_append_left _ (List.mem_append_right _ hx)) (h x hx),
    fun x hx => hnd (List.mem_append_right _ hx) (hT.srcF x hx),
    (List.pairwise_append.mp (List.pairwise_append.mp hT.pairwise).1).2.1, fun p ⟨r, hr, hp⟩ => ?_, hT.df,
    hT.rt.hole⟩
  · rcases hp with hp | hp | hp | hp | hp
    · exact hp.imp id fun hp => .inr (.inl (.inr hp))
    · exact .inr (.inl hp)
    · exact hp.elim
    · obtain ⟨r, hr, hin⟩ := hp
      rw [List.mem_singleton] at hr
      subst hr
      exact .inr (.inr (.inl (.inl hin)))
    · exact .inr (.inr (.inr hp))
  · rcases hT.rt.own p hp with h | h
    · exact h.imp id fun h => .inr (.inr h)
    · exact .inr (.inl h)
  · have h := hnb x (List.mem_append_left _ (List.mem_append_left _ hx))
    exact ⟨hlive x (List.mem_append_left _ hx), h.1, h.2.1⟩
  · refine SwapLive.of_count (fun b => ?_) (count_le_of_apart (List.pairwise_cons.mp hO.pw).2 hO.pos hO.live)
    have h1 := hO.perm.count_eq b
    have h2 := hT.live.count_eq b
    simp only [List.count_append, List.count_nil] at h1 h2 ⊢
    omega
  · rw [List.mem_singleton] at hr
    subst hr
    exact mine_not_own hT.rt (hO.self_mine hC hp)

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
