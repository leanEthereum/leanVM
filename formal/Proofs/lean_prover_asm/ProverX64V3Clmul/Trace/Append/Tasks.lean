module

public import ProverX64V3Clmul.Trace.Append.Seg
public import ProverX64V3Clmul.Trace.Common
public import Bridge.ProverAsm.Statement.RawVec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Seg

/-!
# `Rows::append`'s tasks, in `RowSet::append` (x86-64)

The first loop of a table's dispatch builds `append`'s tasks: for each part, for each of its
table's source chunks, the 32-byte task (the chunk's `Vec`, the part's offsets and their count, the
row the chunk goes to) pushed on the tasks' `Vec` (in the frame at `F + 56`), `grow_one` growing it
when it is full; `end`, at `F + 16`, the row after the last.

The `SET` dispatch's loop (`setSeg`, from `.LBB507_213`): the entry (directive 0), the parts' loop
(`.LBB507_216`, 17), the chunks' loop head (`.LBB507_219`, 47: the push's capacity check, a call
of `grow_one` returning to 53) and body (`.LBB507_218`, 33), to `.LBB507_222` (55). Each block runs
by a walk (`sym_walk`) with the frame as region 0, from the return slot of a call at `F - 8`.

The parts are `Parts`: `P` parts at `pp`, each a `RowSet` `rs p`, its offsets `op p` and their
count `ol p`; the table's chunks of part `p`, `nc p` chunk `Vec`s at `cp p`, chunk `c` of `cl p c`
rows (`PartsAt`, the table's `Rows` at offset `fo` of a `RowSet`). Task `(p, c)` is the
`idx p c`-th, and its rows start at `start + rowsBefore p c` (`EntryAt`).

What the loop keeps (`LoopRt`): the runtime's state, the tasks' block live, the frame and
`grow_one`'s stack (`low`) data memory the runtime does not own and apart from the block, and the
bytes `K` (the parts, which the caller keeps) as at the dispatch's entry.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-! ## The parts -/

/-- The parts `RowSet::append` appends: `P` parts at `pp` (24 bytes each: the `RowSet`, the
offsets' pointer and count), part `p`'s `RowSet` at `rs p`, its offsets at `op p`, `ol p` of them;
the table's `Rows` of part `p`: `nc p` chunk `Vec`s at `cp p`, chunk `c` of `cl p c` rows. -/
structure Parts where
  pp : BitVec 64
  P : Nat
  rs : Nat → BitVec 64
  op : Nat → BitVec 64
  ol : Nat → Nat
  cp : Nat → BitVec 64
  nc : Nat → Nat
  cl : Nat → Nat → Nat

/-- Part `p`'s entry. -/
def Parts.ent (Q : Parts) (p : Nat) : BitVec 64 := Q.pp + BitVec.ofNat 64 (24 * p)

/-- Chunk `c`'s `Vec` of part `p`. -/
def Parts.vec (Q : Parts) (p c : Nat) : BitVec 64 := Q.cp p + BitVec.ofNat 64 (24 * c)

/-- The chunks of the parts before `p`. -/
def Parts.chunksBefore (Q : Parts) (p : Nat) : Nat := ((List.range p).map Q.nc).sum

/-- Task `(p, c)`'s index. -/
def Parts.idx (Q : Parts) (p c : Nat) : Nat := Q.chunksBefore p + c

/-- Part `p`'s rows. -/
def Parts.partRows (Q : Parts) (p : Nat) : Nat := ((List.range (Q.nc p)).map (Q.cl p)).sum

/-- The rows before chunk `c` of part `p`. -/
def Parts.rowsBefore (Q : Parts) (p c : Nat) : Nat :=
  ((List.range p).map Q.partRows).sum + ((List.range c).map (Q.cl p)).sum

/-- The parts as memory holds them, the table's `Rows` at offset `fo` of a `RowSet`: its chunks'
`Vec` (capacity, pointer, length), then its length. -/
structure PartsAt (fo : Nat) (Q : Parts) (d : DataMem) : Prop where
  rs : ∀ p < Q.P, WordAt d (Q.ent p) 8 (Q.rs p).toNat
  op : ∀ p < Q.P, WordAt d (Q.ent p + 8#64) 8 (Q.op p).toNat
  ol : ∀ p < Q.P, WordAt d (Q.ent p + 16#64) 8 (Q.ol p)
  cp : ∀ p < Q.P, WordAt d (Q.rs p + BitVec.ofNat 64 (fo + 8)) 8 (Q.cp p).toNat
  nc : ∀ p < Q.P, WordAt d (Q.rs p + BitVec.ofNat 64 (fo + 16)) 8 (Q.nc p)
  cl : ∀ p < Q.P, ∀ c < Q.nc p, WordAt d (Q.vec p c + 16#64) 8 (Q.cl p c)

/-- The parts' words do not wrap around, and the counts fit: the parts' entries end below `2^64`,
and so do the tasks' bytes and the rows. -/
structure PartsFit (fo : Nat) (Q : Parts) (start : Nat) : Prop where
  ent : NoWrap Q.pp (24 * Q.P + 8)
  rs : ∀ p < Q.P, NoWrap (Q.rs p + BitVec.ofNat 64 (fo + 8)) 16
  vec : ∀ p < Q.P, NoWrap (Q.cp p) (24 * Q.nc p + 8)
  tasks : 32 * Q.chunksBefore Q.P < 2 ^ 62
  rows : start + Q.rowsBefore Q.P 0 < 2 ^ 64

/-- Task `(p, c)`'s entry in the tasks' buffer at `tp`. -/
def EntryAt (d : DataMem) (tp : BitVec 64) (Q : Parts) (start p c : Nat) : Prop :=
  WordAt d (tp + BitVec.ofNat 64 (32 * Q.idx p c)) 8 (Q.vec p c).toNat ∧
    WordAt d (tp + BitVec.ofNat 64 (32 * Q.idx p c + 8)) 8 (Q.op p).toNat ∧
    WordAt d (tp + BitVec.ofNat 64 (32 * Q.idx p c + 16)) 8 (Q.ol p) ∧
    WordAt d (tp + BitVec.ofNat 64 (32 * Q.idx p c + 24)) 8 (start + Q.rowsBefore p c)

/-- The tasks before chunk `c` of part `p` in the buffer at `tp`. -/
def DoneAt (d : DataMem) (tp : BitVec 64) (Q : Parts) (start p c : Nat) : Prop :=
  ∀ p' c', c' < Q.nc p' → (p' < p ∨ (p' = p ∧ c' < c)) → EntryAt d tp Q start p' c'

/-! ## The frame and the runtime -/

/-- A word of the frame `F`. -/
def slot (F : BitVec 64) (o : Nat) : BitVec 64 := F + BitVec.ofNat 64 o

/-- The frame's bytes (the walks' region 0, from the return slot at `F - 8`) and `grow_one`'s
stack of `S` bytes below the slot. -/
def low (F : BitVec 64) (S : Nat) : BitVec 64 → Prop := InRange (F - BitVec.ofNat 64 (S + 8)) (S + 184)

/-- `q` is in a live heap block. -/
def InLive (σ : RtState) (q : BitVec 64) : Prop := ∃ b ∈ σ.live, InRange b.1 b.2 q

variable [Kraken.Labels]

/-- **What the tasks' loop keeps**, the runtime at `σ`, the tasks' `Vec` `h` (of 32-byte tasks):
the runtime's state, the block live and below `2^63` bytes; the frame and `grow_one`'s stack data
memory that the runtime does not own, apart from the block and from every live block; the bytes `K`
as at the entry `m0`, not the runtime's and apart from the block; `m0`'s data memory kept; the bytes
`Z` in no live block; the blocks `B` live. -/
structure LoopRt (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64) (K : BitVec 64 → Prop)
    (Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (σ : RtState) (h : VecHdr) (d : DataMem) :
    Prop where
  rt : RtAt rt σ d
  live : BlocksLive σ d (h.block 32)
  cap : 32 * h.cap.toNat < 2 ^ 63
  lowOk : ∀ q, low F S q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions (h.block 32) q
  keep : ∀ q, K q → d.get? q = m0.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InRegions (h.block 32) q
  kept : Kept m0.dmem d
  lowLive : ∀ q, low F S q → ¬ InLive σ q
  zLive : ∀ q, Z q → ¬ InLive σ q
  bLive : ∀ b ∈ B, b ∈ σ.live

end

/-! ## The walks -/

/-- The cuts: the parts' loop, the chunks' body and head, after `grow_one`, the end. -/
def cutsT : List Nat := [17, 33, 47, 53, 55]

/-- The entry: region 0 the frame, region 1 the table's `Rows`'s length (RBX the `RowSet`). -/
def entS : SState := initRo [1] [176, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-88))]

/-- A part: region 0 the frame, region 1 the part's entry (R14), region 2 the table's chunks'
pointer and count in the part's `RowSet` (from the entry's first word). -/
def outS : SState := initRo [1, 2] [176, 24, 16] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [] []
  [(.load 1 0 8, 2, -72)]

/-- The chunks' head, and after `grow_one`: the frame. -/
def headS : SState := init [176] [(.rsp, .ptr 0 8)]

/-- The chunks' body: region 0 the frame, region 1 the task's 32 bytes (RAX + R15 - 24), region 2
the chunk's length (R12 its `Vec`). -/
def bodyS : SState := initRo [2] [176, 32, 8] [(.rsp, .ptr 0 8), (.r12, .ptr 2 (-16))] [] []
  [(.bin .add .W64 (.reg .rax) (.reg .r15), 1, 24)]

set_option Elab.async false

sym_walk wEnt := run setSeg (jumpTable setSeg) cutsT 0 entS
sym_walk wOut := run setSeg (jumpTable setSeg) cutsT 17 outS
sym_walk wHead := run setSeg (jumpTable setSeg) cutsT 47 headS
sym_walk wPost := run setSeg (jumpTable setSeg) cutsT 53 headS
sym_walk wBody := run setSeg (jumpTable setSeg) cutsT 33 bodyS

public section

/-! ## The parts' counts -/

namespace Parts

variable (Q : Parts)

theorem chunksBefore_succ (p : Nat) : Q.chunksBefore (p + 1) = Q.chunksBefore p + Q.nc p := by
  simp [chunksBefore, List.range_succ, List.sum_append]

theorem idx_succ (p c : Nat) : Q.idx p (c + 1) = Q.idx p c + 1 := by
  simp [idx, Nat.add_assoc]

theorem idx_last (p : Nat) : Q.idx p (Q.nc p) = Q.idx (p + 1) 0 := by
  simp [idx, chunksBefore_succ]

theorem rowsBefore_succ (p c : Nat) : Q.rowsBefore p (c + 1) = Q.rowsBefore p c + Q.cl p c := by
  simp [rowsBefore, List.range_succ, List.sum_append, Nat.add_assoc]

theorem rowsBefore_last (p : Nat) : Q.rowsBefore p (Q.nc p) = Q.rowsBefore (p + 1) 0 := by
  simp [rowsBefore, partRows, List.range_succ, List.sum_append]

theorem chunksBefore_mono {p p' : Nat} (h : p ≤ p') : Q.chunksBefore p ≤ Q.chunksBefore p' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [chunksBefore_succ]; omega

theorem rowsBefore_succ0 (p : Nat) : Q.rowsBefore (p + 1) 0 = Q.rowsBefore p 0 + Q.partRows p := by
  simp [rowsBefore, List.range_succ, List.sum_append]

theorem rowsBefore_mono0 {p p' : Nat} (h : p ≤ p') : Q.rowsBefore p 0 ≤ Q.rowsBefore p' 0 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rowsBefore_succ0]; omega

theorem rowsBefore_mono {p c c' : Nat} (h : c ≤ c') : Q.rowsBefore p c ≤ Q.rowsBefore p c' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rowsBefore_succ]; omega

/-- A task's index is below the tasks' count. -/
theorem idx_lt {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) : Q.idx p c < Q.chunksBefore Q.P := by
  have := Q.chunksBefore_mono (show p + 1 ≤ Q.P from hp)
  rw [chunksBefore_succ] at this
  unfold idx
  omega

/-- A chunk's rows end before the parts' rows do. -/
theorem rowsBefore_succ_le {p c : Nat} (hp : p < Q.P) (hc : c < Q.nc p) :
    Q.rowsBefore p (c + 1) ≤ Q.rowsBefore Q.P 0 := by
  have h1 := Q.rowsBefore_mono (p := p) (show c + 1 ≤ Q.nc p from hc)
  have h2 := Q.rowsBefore_mono0 (show p + 1 ≤ Q.P from hp)
  rw [rowsBefore_last] at h1
  omega

end Parts

/-- The bytes of the parts that the loop reads. -/
def PartsBytes (fo : Nat) (Q : Parts) (q : BitVec 64) : Prop :=
  (∃ p < Q.P, InRange (Q.ent p) 24 q) ∨ (∃ p < Q.P, InRange (Q.rs p + BitVec.ofNat 64 (fo + 8)) 16 q) ∨
    ∃ p < Q.P, ∃ c < Q.nc p, InRange (Q.vec p c + 16#64) 8 q

theorem inRange_off {a : BitVec 64} {o n i : Nat} (h : o + i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [add_ofNat_add_ofNat, toNat_add_ofNat_sub _ (by omega)]
  exact h

theorem inRange_off0 {a : BitVec 64} {n i : Nat} (h : i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [toNat_add_ofNat_sub _ (by omega)]
  exact h

/-- The parts' words survive a change of memory that keeps their bytes. -/
theorem PartsAt.of_agree {fo : Nat} {Q : Parts} {d d' : DataMem} (h : PartsAt fo Q d)
    (hag : ∀ q, PartsBytes fo Q q → d'.get? q = d.get? q) : PartsAt fo Q d' where
  rs p hp := (h.rs p hp).of_agree fun i hi ↦
    hag _ (.inl ⟨p, hp, inRange_off0 (by omega) (by decide)⟩)
  op p hp := (h.op p hp).of_agree fun i hi ↦
    hag _ (.inl ⟨p, hp, inRange_off (by omega) (by decide)⟩)
  ol p hp := (h.ol p hp).of_agree fun i hi ↦
    hag _ (.inl ⟨p, hp, inRange_off (by omega) (by decide)⟩)
  cp p hp := (h.cp p hp).of_agree fun i hi ↦
    hag _ (.inr (.inl ⟨p, hp, inRange_off0 (by omega) (by decide)⟩))
  nc p hp := (h.nc p hp).of_agree fun i hi ↦ by
    have e : Q.rs p + BitVec.ofNat 64 (fo + 16) + BitVec.ofNat 64 i =
        Q.rs p + BitVec.ofNat 64 (fo + 8) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i := by
      rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
      congr 2
      omega
    rw [e]
    exact hag _ (.inr (.inl ⟨p, hp, inRange_off (by omega) (by decide)⟩))
  cl p hp c hc := (h.cl p hp c hc).of_agree fun i hi ↦
    hag _ (.inr (.inr ⟨p, hp, c, hc, inRange_off0 (by omega) (by decide)⟩))

/-! ## What the loop keeps -/

theorem inRegions_block {h : VecHdr} {q : BitVec 64} (hq : InRegions (h.block 32) q) :
    h.cap ≠ 0 ∧ InRange h.ptr (32 * h.cap.toNat) q := by
  obtain ⟨r, hr, hin⟩ := hq
  unfold VecHdr.block at hr
  split at hr
  · cases hr
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨‹_›, hin⟩

theorem addr_of_sub (a q : BitVec 64) : q = a + BitVec.ofNat 64 (q - a).toNat := by
  rw [ofNat_toNat', BitVec.add_comm, BitVec.sub_add_cancel]

/-- A live block holds no byte the runtime owns. -/
theorem not_own_of_live {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ σ.own q := by
  rw [addr_of_sub b.1 q]
  exact hl.1 b hb _ hq

/-- A live block's bytes are not the runtime's. -/
theorem InLive.not_own {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {q : BitVec 64}
    (h : InLive σ q) : ¬ σ.own q := by
  obtain ⟨b, hb, hin⟩ := h
  exact not_own_of_live hl hb hin

/-- A live block's bytes are data memory. -/
theorem InLive.mapped {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {q : BitVec 64}
    (h : InLive σ q) : (d.get? q).isSome := by
  obtain ⟨b, hb, hin⟩ := h
  rw [addr_of_sub b.1 q]
  exact (hl.2.2 b hb).1 _ hin

theorem mem_of_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {b : α} :
    ∀ {bs l : List α}, b ∈ bs.foldl List.erase l → b ∈ l
  | [], _, h => h
  | _ :: _, _, h => List.mem_of_mem_erase (mem_of_foldl_erase h)

theorem mem_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {b : α} :
    ∀ {bs l : List α}, b ∈ l → b ∉ bs → b ∈ bs.foldl List.erase l
  | [], _, h, _ => h
  | b' :: bs, l, h, hn => mem_foldl_erase (bs := bs) (l := l.erase b')
      ((List.mem_erase_of_ne fun e ↦ hn (by rw [e]; exact List.mem_cons_self)).mpr h)
      fun h' ↦ hn (List.mem_cons_of_mem _ h')

theorem InLive.mono {σ σ' : RtState} (h : ∀ b ∈ σ.live, b ∈ σ'.live) {q : BitVec 64}
    (hq : InLive σ q) : InLive σ' q := by
  obtain ⟨b, hb, hin⟩ := hq
  exact ⟨b, h b hb, hin⟩

/-- **What the loop keeps survives** a change of memory outside the frame, `grow_one`'s stack and
the tasks' block that keeps data memory mapped. -/
theorem LoopRt.of_agree [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {σ : RtState} {h : VecHdr} {d d' : DataMem}
    (hl : LoopRt rt S m0 F K Z B σ h d) (hk : Kept d d')
    (hgot : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 184)) (hKl : ∀ q, K q → ¬ low F S q)
    (hag : ∀ q, ¬ low F S q → ¬ InRegions (h.block 32) q → d'.get? q = d.get? q) :
    LoopRt rt S m0 F K Z B σ h d' := by
  obtain ⟨⟨hinv, hla, hgs⟩, hlive, hcap, hlow, hkeep, hkept, hll, hzl, hbl⟩ := hl
  have hown : ∀ q, σ.own q → d'.get? q = d.get? q := fun q hq ↦
    hag q (fun hq' ↦ (hlow q hq').2.1 hq) fun hb ↦ by
      obtain ⟨b, hb', hin⟩ := hb
      exact not_own_of_live hla (hlive b hb').1 hin hq
  refine ⟨⟨rt.inv_frame σ d d' hinv hown, ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, ⟨fun l hl ↦ ?_, hgs.2⟩⟩,
    fun b hb ↦ ?_, hcap, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ hk q (hkept q hq), hll, hzl, hbl⟩
  · obtain ⟨h1, h2, h3⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩
  · obtain ⟨hw, hnw, hno⟩ := hgs.1 l hl
    refine ⟨hw.of_agree fun i hi ↦ hag _ (hgot l hl i hi) fun hb ↦ ?_, hnw, hno⟩
    obtain ⟨b, hb', hin⟩ := hb
    exact hgs.2.1 b (hlive b hb').1 l hl i hi hin
  · obtain ⟨h1, h2, h3⟩ := hlive b hb
    exact ⟨h1, fun i hi ↦ hk _ (h2 i hi), h3⟩
  · obtain ⟨h1, h2, h3⟩ := hlow q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hkeep q hq
    exact ⟨(hag q (hKl q hq) h3).trans h1, h2, h3⟩

theorem addr32 (tp : BitVec 64) (t o i : Nat) :
    tp + BitVec.ofNat 64 (32 * t + o) + BitVec.ofNat 64 i = tp + BitVec.ofNat 64 (32 * t + (o + i)) := by
  rw [add_ofNat_add_ofNat, Nat.add_assoc]

/-- The tasks survive a change of memory that keeps their bytes. -/
theorem DoneAt.of_agree {d d' : DataMem} {tp : BitVec 64} {Q : Parts} {start p c : Nat}
    (h : DoneAt d tp Q start p c)
    (hag : ∀ p' c', c' < Q.nc p' → (p' < p ∨ (p' = p ∧ c' < c)) → ∀ j < 32,
      d'.get? (tp + BitVec.ofNat 64 (32 * Q.idx p' c' + j)) =
        d.get? (tp + BitVec.ofNat 64 (32 * Q.idx p' c' + j))) :
    DoneAt d' tp Q start p c := by
  intro p' c' hc hb
  obtain ⟨h0, h8, h16, h24⟩ := h p' c' hc hb
  have hw : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d (tp + BitVec.ofNat 64 (32 * Q.idx p' c' + o)) 8 v →
      WordAt d' (tp + BitVec.ofNat 64 (32 * Q.idx p' c' + o)) 8 v := fun ho hv ↦
    hv.of_agree fun i hi ↦ by rw [addr32]; exact hag p' c' hc hb _ (by omega)
  refine ⟨?_, hw (by omega) h8, hw (by omega) h16, hw (by omega) h24⟩
  have := hw (o := 0) (by omega) (by rw [Nat.add_zero]; exact h0)
  rwa [Nat.add_zero] at this

/-! ## The frame's words -/

theorem slot_eq (F : BitVec 64) (o : Nat) : F - 8#64 + BitVec.ofNat 64 (o + 8) = slot F o := by
  unfold slot
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_comm, BitVec.sub_add_cancel]

theorem slot_add (F : BitVec 64) (o i : Nat) :
    F - 8#64 + BitVec.ofNat 64 (o + 8 + i) = slot F o + BitVec.ofNat 64 i := by
  rw [show o + 8 + i = (o + i) + 8 by omega, slot_eq]
  unfold slot
  rw [add_ofNat_add_ofNat]

/-- A frame word a walk wrote. -/
theorem frame_write [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {F : BitVec 64} (hb : env.regions[0]? = some (F - 8#64, 176)) {o : Nat} (ho : o + 16 ≤ 176)
    {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = some (v, i)) :
    WordAt m.dmem (slot F o) 8 (v.eval env).toNat := by
  have := hm.bytesAt_write hb (by omega) hw
  rw [slot_eq] at this
  exact wordAt_of_bytesAt this

/-- A frame word a walk left. -/
theorem frame_keep [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {F : BitVec 64} (hb : env.regions[0]? = some (F - 8#64, 176)) {o : Nat} (ho : o + 16 ≤ 176)
    (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = none) {v : Nat}
    (h0 : WordAt env.mem0 (slot F o) 8 v) : WordAt m.dmem (slot F o) 8 v :=
  h0.of_agree fun i hi ↦ by
    have := hm.mem 0 _ 176 hb (o + 8 + i) (by omega)
    unfold memByte at this
    rw [hw i hi, slot_add] at this
    exact this

/-- A frame word, read. -/
theorem frame_load [Kraken.Labels] {env : Env} {F : BitVec 64} (hb : env.base 0 = F - 8#64) {o off v : Nat}
    (hoff : off = o + 8) (h : WordAt env.mem0 (slot F o) 8 v) :
    env.load 0 off 8 = BitVec.ofNat 64 v :=
  eval_load (by rw [hb, hoff, slot_eq]; exact h)

/-! ## The frame's arithmetic -/

/-- The frame `F`'s place: `grow_one`'s stack of `S` bytes and its return slot below it, the frame's
176 bytes from the slot not wrapping around. -/
structure FrameFit (S : Nat) (F : BitVec 64) : Prop where
  lo : S + 8 ≤ F.toNat
  hi : F.toNat + 176 ≤ 2 ^ 64

theorem FrameFit.fb {S : Nat} {F : BitVec 64} (h : FrameFit S F) : (F - 8#64).toNat = F.toNat - 8 := by
  have := h.lo
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem FrameFit.lowBase {S : Nat} {F : BitVec 64} (h : FrameFit S F) :
    (F - BitVec.ofNat 64 (S + 8)).toNat = F.toNat - (S + 8) := by
  have h1 := h.lo
  have h2 := h.hi
  have h3 := F.isLt
  have h4 : (S + 8) % 2 ^ 64 = S + 8 := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h4]
  omega

/-- The frame's bytes are `low`. -/
theorem FrameFit.low_of_frame {S : Nat} {F : BitVec 64} (h : FrameFit S F) {q : BitVec 64}
    (hq : InRange (F - 8#64) 176 q) : low F S q := by
  have h1 := h.fb
  have h2 := h.lowBase
  have hh := h.hi
  have hl := h.lo
  rw [inRange_iff (by omega)] at hq
  unfold low
  rw [inRange_iff (by omega)]
  omega

theorem FrameFit.frame_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {i : Nat} (hi : i < 176) :
    low F S (F - 8#64 + BitVec.ofNat 64 i) :=
  h.low_of_frame (inRange_off0 hi (by decide))

theorem FrameFit.noWrap {S : Nat} {F : BitVec 64} (h : FrameFit S F) : NoWrap (F - 8#64) 176 := by
  have h1 := h.fb
  have h2 := h.hi
  have h3 := h.lo
  unfold NoWrap
  omega

/-- A run of bytes none of which is `low` is apart from the frame. -/
theorem FrameFit.apart {S : Nat} {F : BitVec 64} (h : FrameFit S F) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hb : ∀ i < n, ¬ low F S (b + BitVec.ofNat 64 i)) : Apart (F - 8#64) 176 b n :=
  apart_of_not_inRange (by decide) hn fun i hi hin ↦ hb i hi (h.low_of_frame hin)

theorem FrameFit.slot_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {o i : Nat} (ho : o + i < 168) :
    low F S (slot F o + BitVec.ofNat 64 i) := by
  rw [← slot_add]
  exact h.frame_low (by omega)

/-- The frame's region in the walks' environments is data memory, from what the loop keeps. -/
theorem LoopRt.frameMapped [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {σ : RtState} {h : VecHdr} {d : DataMem} (hl : LoopRt rt S m0 F K Z B σ h d)
    (hF : FrameFit S F) : Mapped d (F - 8#64) 176 := fun _ hi ↦ (hl.lowOk _ (hF.frame_low hi)).1

/-! ## The cuts -/

/-- What the loop's proof takes about the dispatch's entry `m0`: the frame's place, the runtime's
GOT slots apart from the frame and `grow_one`'s stack, the parts in memory and fitting, their bytes
among the kept bytes `K`, which are data memory and apart from the frame; the bytes `Z` and the
blocks `B`'s bytes (each block nonempty) kept. -/
structure THyp [Kraken.Labels] (S : Nat) (m0 : MachineData) (F : BitVec 64) (K : BitVec 64 → Prop)
    (Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) : Prop where
  frame : FrameFit S F
  got : GotApart (F - BitVec.ofNat 64 (S + 8)) (S + 184)
  parts : PartsAt 64 Q m0.dmem
  fit : PartsFit 64 Q start
  keepParts : ∀ q, PartsBytes 64 Q q → K q
  keepLow : ∀ q, K q → ¬ low F S q
  keepMapped : ∀ q, K q → (m0.dmem.get? q).isSome
  zKeep : ∀ q, Z q → K q
  bKeep : ∀ b ∈ B, 0 < b.2 ∧ ∀ i < b.2, K (b.1 + BitVec.ofNat 64 i)

/-- The frame's words at a cut: RSP `F`, the direction flag clear, the tasks' `Vec` (`h`, `n` tasks),
`end`, the parts' end. -/
structure TFrame (Q : Parts) (F : BitVec 64) (h : VecHdr) (n endv : Nat) (m : MachineData) : Prop where
  rsp : reg m .rsp = F
  df : m.df = false
  cap : WordAt m.dmem (slot F 56) 8 h.cap.toNat
  ptr : WordAt m.dmem (slot F 64) 8 h.ptr.toNat
  wn : WordAt m.dmem (slot F 72) 8 n
  wend : WordAt m.dmem (slot F 16) 8 endv
  last : WordAt m.dmem (slot F 128) 8 (Q.ent Q.P).toNat
  le : n ≤ h.cap.toNat

/-- The chunks' loop's registers and part word, at chunk `c` of part `p`. -/
structure TRegs (Q : Parts) (F : BitVec 64) (h : VecHdr) (p c : Nat) (m : MachineData) : Prop where
  rax : reg m .rax = h.ptr
  rbp : reg m .rbp = BitVec.ofNat 64 (Q.idx p c)
  r15 : reg m .r15 = BitVec.ofNat 64 (32 * Q.idx p c + 24)
  rbx : reg m .rbx = Q.op p
  r14 : reg m .r14 = BitVec.ofNat 64 (Q.ol p)
  r12 : reg m .r12 = Q.vec p c
  r13 : reg m .r13 = Q.vec p (Q.nc p)
  part : WordAt m.dmem (slot F 24) 8 (Q.ent p).toNat

section
variable [Host]

/-- The dispatch's entry (`.LBB507_213`): RBX the `RowSet`, whose table's length at `sf + 88` is
`start`, R14 the parts, the frame's parts' count and end; the runtime at some `σ`, no tasks'
block yet. -/
def TEntry (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (sf : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 0) ∧ reg st.data .rsp = F ∧ reg st.data .rbx = sf ∧
    reg st.data .r14 = Q.pp ∧ st.data.df = false ∧ WordAt st.data.dmem (sf + 88#64) 8 start ∧
    NoWrap (sf + 88#64) 8 ∧ (∀ i < 8, ¬ low F S (sf + 88#64 + BitVec.ofNat 64 i)) ∧
    WordAt st.data.dmem (slot F 152) 8 Q.P ∧ WordAt st.data.dmem (slot F 128) 8 (Q.ent Q.P).toNat ∧
    ∃ σ, LoopRt rt S m0 F K Z B σ ⟨0#64, 8#64⟩ st.data.dmem

/-- Part `p`'s head (`.LBB507_216`). -/
def TOut (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start p : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 17) ∧ p < Q.P ∧ ∃ σ h, LoopRt rt S m0 F K Z B σ h st.data.dmem ∧
    TFrame Q F h (Q.idx p 0) (start + Q.rowsBefore p 0) st.data ∧ reg st.data .rax = h.ptr ∧
    reg st.data .rbp = BitVec.ofNat 64 (Q.idx p 0) ∧ reg st.data .r14 = Q.ent p ∧
    DoneAt st.data.dmem h.ptr Q start p 0

/-- Chunk `c` of part `p`, at the push's capacity check (`.LBB507_219`). -/
def THead (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start p c : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 47) ∧ p < Q.P ∧ c < Q.nc p ∧ ∃ σ h, LoopRt rt S m0 F K Z B σ h st.data.dmem ∧
    TFrame Q F h (Q.idx p c) (start + Q.rowsBefore p c) st.data ∧ TRegs Q F h p c st.data ∧
    DoneAt st.data.dmem h.ptr Q start p c

/-- Chunk `c` of part `p`, with room for its task (`.LBB507_218`). -/
def TBody (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start p c : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 33) ∧ p < Q.P ∧ c < Q.nc p ∧ ∃ σ h, LoopRt rt S m0 F K Z B σ h st.data.dmem ∧
    TFrame Q F h (Q.idx p c) (start + Q.rowsBefore p c) st.data ∧ TRegs Q F h p c st.data ∧
    DoneAt st.data.dmem h.ptr Q start p c ∧ Q.idx p c < h.cap.toNat

/-- The tasks built (`.LBB507_222`). -/
def TEnd (k : Nat) (rt : Runtime) (S : Nat) (m0 : MachineData) (F : BitVec 64)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (Q : Parts) (start : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 55) ∧ ∃ σ h, LoopRt rt S m0 F K Z B σ h st.data.dmem ∧
    TFrame Q F h (Q.idx Q.P 0) (start + Q.rowsBefore Q.P 0) st.data ∧
    DoneAt st.data.dmem h.ptr Q start Q.P 0

end

theorem THyp.partsAt [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64}
    {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start) {σ : RtState}
    {h : VecHdr} {d : DataMem} (hl : LoopRt rt S m0 F K Z B σ h d) : PartsAt 64 Q d :=
  hy.parts.of_agree fun q hq ↦ (hl.keep q (hy.keepParts q hq)).1

/-- What the loop keeps, after a walk that writes only the frame. -/
theorem LoopRt.after_frame [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    {σ : RtState} {h : VecHdr} {env : Env} {S' : SState} {m' : MachineData}
    (hl : LoopRt rt S m0 F K Z B σ h env.mem0) (hm' : Match env S' m') (hwf : env.WFRo)
    (hb : env.regions[0]? = some (F - 8#64, 176)) (hwi : writesIn [0] S' = true) :
    LoopRt rt S m0 F K Z B σ h m'.dmem :=
  hl.of_agree (hm'.kept_ro hwf) hy.got hy.keepLow fun q hq _ ↦
    get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb] at hb'
      cases hb'
      exact hq (hy.frame.low_of_frame hin)

theorem fb_add8 (F : BitVec 64) : F - 8#64 + BitVec.ofInt 64 8 = F := by
  rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel]

theorem DoneAt.zero {d : DataMem} {tp : BitVec 64} {Q : Parts} {start : Nat} :
    DoneAt d tp Q start 0 0 := fun _ _ _ hb ↦ by omega

section
variable [Host]

/-- **The entry**: to the parts' loop, or with no parts to the end, the tasks' `Vec` empty. -/
theorem entry_spec {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    {sf : BitVec 64} {st : MachineState} (h : TEntry k rt S m0 F K Z B Q start sf st) :
    Eventually (step1 Host.exe) (fun st' ↦ TOut k rt S m0 F K Z B Q start 0 st' ∨
      TEnd k rt S m0 F K Z B Q start st') st := by
  obtain ⟨hpc, hrsp, hrbx, hr14, hdf, hstart, hnw, hsl, hP, hlast, σ, hl⟩ := h
  have hF := hy.frame
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (sf + 88#64, 8)] with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hl.frameMapped hF, hF.noWrap⟩,
      ⟨hstart.1, hnw⟩, trivial⟩ ?_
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
    exact hF.apart (by decide) hsl
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hstart' : env.load 1 0 8 = BitVec.ofNat 64 start :=
    eval_load (by rw [show env.base 1 = sf + 88#64 from rfl, add_ofNat_zero]; exact hstart)
  have hP' : env.load 0 160 8 = BitVec.ofNat 64 Q.P := frame_load rfl rfl hP
  have hP64 : Q.P < 2 ^ 64 := lt_of_wordAt hP
  have hs64 : start < 2 ^ 64 := lt_of_wordAt hstart
  have hm0 : Match env entS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .rbx = sf + 88#64 + BitVec.ofInt 64 (-88)
      rw [hrbx, BitVec.add_assoc, show 88#64 + BitVec.ofInt 64 (-88) = 0#64 by decide, BitVec.add_zero]
  have hc : (SBool.cmp .eq .W64 (.load 0 160 8) (.lit 0)).eval env = decide (Q.P = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hP', show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, eq_apply hP64 (by decide)]
  have hfr : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      S'.reg .rsp = some (.ptr 0 8) →
      (∀ i < 8, findWrite 0 (64 + i) S'.mem = some (.lit 0, i)) →
      (∀ i < 8, findWrite 0 (72 + i) S'.mem = some (.lit 8, i)) →
      (∀ i < 8, findWrite 0 (80 + i) S'.mem = some (.lit 0, i)) →
      (∀ i < 8, findWrite 0 (24 + i) S'.mem = some (.load 1 0 8, i)) →
      (∀ i < 8, findWrite 0 (136 + i) S'.mem = none) →
      LoopRt rt S m0 F K Z B σ ⟨0#64, 8#64⟩ d.dmem ∧
        TFrame Q F ⟨0#64, 8#64⟩ 0 start d := by
    intro S' d hm' hwi hsp h64 h72 h80 h24 h136
    refine ⟨LoopRt.after_frame hy hl hm' hwf hb0 hwi, (hm'.regs .rsp _ hsp).trans (fb_add8 F),
      hm'.df.trans hdf, frame_write hm' hb0 (by omega) h64, frame_write hm' hb0 (by omega) h72,
      ?_, ?_, frame_keep hm' hb0 (by omega) h136 hlast, Nat.le_refl _⟩
    · have := frame_write hm' hb0 (o := 72) (by omega) h80
      exact this
    · have := frame_write hm' hb0 (o := 16) (by omega) h24
      rw [show (Sym.load 1 0 8).eval env = _ from hstart', BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hs64] at this
      exact this
  refine walk_then hp wEnt hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- No parts: the end.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have hP0 : Q.P = 0 := of_decide_eq_true hc1
    obtain ⟨hl', hfr'⟩ := hfr hm' (by decide) rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
    refine .done _ (.inr ⟨rfl, σ, _, hl', ?_, ?_⟩)
    · have e1 : Q.idx Q.P 0 = 0 := by simp [Parts.idx, Parts.chunksBefore, hP0]
      have e2 : Q.rowsBefore Q.P 0 = 0 := by simp [Parts.rowsBefore, hP0]
      rw [e1, e2, Nat.add_zero]
      exact hfr'
    · intro p' c' _ hb
      omega
  · -- The parts' loop.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have hP0 : Q.P ≠ 0 := of_decide_eq_false hc1
    obtain ⟨hl', hfr'⟩ := hfr hm' (by decide) rfl (by decide) (by decide) (by decide) (by decide)
      (by decide)
    refine .done _ (.inl ⟨rfl, by omega, σ, _, hl', ?_, ?_, ?_, ?_, DoneAt.zero⟩)
    · have e1 : Q.idx 0 0 = 0 := rfl
      have e2 : Q.rowsBefore 0 0 = 0 := rfl
      rw [e1, e2, Nat.add_zero]
      exact hfr'
    · exact hm'.regs .rax (.lit 8) rfl
    · exact hm'.regs .rbp (.lit 0) rfl
    · refine (hm'.regs .r14 (.reg .r14) rfl).trans ?_
      show reg st.data .r14 = _
      rw [hr14]
      simp [Parts.ent]

end

/-! ## The parts' loop -/

theorem mapped24 {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8)
    (h2 : Mapped d (a + 16#64) 8) : Mapped d a 24 :=
  mapped_append (n' := 8) (mapped16 h0 h1) h2

theorem Parts.ent_toNat {Q : Parts} {fo start : Nat} (hf : PartsFit fo Q start) {p : Nat} (hp : p ≤ Q.P) :
    (Q.ent p).toNat = Q.pp.toNat + 24 * p := by
  have := hf.ent
  unfold NoWrap at this
  unfold Parts.ent
  rw [toNat_add_ofNat _ _ (by omega)]

theorem Parts.ent_noWrap {Q : Parts} {fo start : Nat} (hf : PartsFit fo Q start) {p : Nat} (hp : p < Q.P) :
    NoWrap (Q.ent p) 24 := by
  have := hf.ent
  unfold NoWrap at this ⊢
  rw [Q.ent_toNat hf (by omega)]
  omega

theorem Parts.ent_succ (Q : Parts) (p : Nat) : Q.ent p + BitVec.ofInt 64 24 = Q.ent (p + 1) := by
  unfold Parts.ent
  rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 by decide, add_ofNat_add_ofNat, Nat.mul_succ]

theorem Parts.ent_eq_last {Q : Parts} {fo start : Nat} (hf : PartsFit fo Q start) {p : Nat} (hp : p < Q.P) :
    (Q.ent (p + 1) = Q.ent Q.P) ↔ p + 1 = Q.P := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [Q.ent_toNat hf (by omega), Q.ent_toNat hf (Nat.le_refl _)] at this
    omega
  · intro h
    rw [h]

theorem r15_eq {n : Nat} (hn : 32 * n + 24 < 2 ^ 64) :
    BinOp.apply .or .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5))
      (BitVec.ofNat 64 24) = BitVec.ofNat 64 (32 * n + 24) := by
  rw [shl_apply _ _ (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ 5 * n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 24 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt hn, show 2 ^ 5 * n = n <<< 5 by rw [Nat.shiftLeft_eq, Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide), Nat.shiftLeft_eq]
  omega

theorem DoneAt.next_part {d : DataMem} {tp : BitVec 64} {Q : Parts} {start p : Nat}
    (h : DoneAt d tp Q start p (Q.nc p)) : DoneAt d tp Q start (p + 1) 0 := by
  intro p' c' hc hb
  refine h p' c' hc ?_
  rcases hb with hb | ⟨-, hb⟩
  · rcases Nat.lt_or_ge p' p with h' | h'
    · exact .inl h'
    · have e : p' = p := by omega
      subst e
      exact .inr ⟨rfl, hc⟩
  · omega

theorem Parts.idx_lt_of_before (Q : Parts) {p c p' c' : Nat} (hc : c' < Q.nc p')
    (hb : p' < p ∨ (p' = p ∧ c' < c)) : Q.idx p' c' < Q.idx p c := by
  rcases hb with hb | ⟨rfl, hb⟩
  · have := Q.chunksBefore_mono (show p' + 1 ≤ p from hb)
    rw [chunksBefore_succ] at this
    unfold idx
    omega
  · unfold idx
    omega

/-- A task's bytes are in the tasks' block. -/
theorem entry_inBlock {h : VecHdr} {t j : Nat} (ht : t < h.cap.toNat) (hj : j < 32)
    (hcap : 32 * h.cap.toNat < 2 ^ 63) :
    InRegions (h.block 32) (h.ptr + BitVec.ofNat 64 (32 * t + j)) := by
  have h0 : h.cap ≠ 0 := fun e ↦ by rw [e] at ht; simp at ht
  refine ⟨(h.ptr, 32 * h.cap.toNat), by simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton], ?_⟩
  unfold InRange
  rw [toNat_add_ofNat_sub _ (by omega)]
  omega

/-- The tasks survive a walk that writes only the frame. -/
theorem DoneAt.after_frame [Kraken.Labels] {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start p c : Nat}
    (hy : THyp S m0 F K Z B Q start) {σ : RtState} {h : VecHdr} {env : Env} {S' : SState}
    {m' : MachineData} (hd : DoneAt env.mem0 h.ptr Q start p c)
    (hl : LoopRt rt S m0 F K Z B σ h env.mem0) (hle : Q.idx p c ≤ h.cap.toNat) (hm' : Match env S' m')
    (hwf : env.WFRo) (hb : env.regions[0]? = some (F - 8#64, 176)) (hwi : writesIn [0] S' = true) :
    DoneAt m'.dmem h.ptr Q start p c :=
  hd.of_agree fun p' c' hc hbf j hj ↦ get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin ↦ by
    rw [List.mem_singleton] at hr
    subst hr
    rw [hb] at hb'
    cases hb'
    have hlt := Q.idx_lt_of_before hc hbf
    exact (hl.lowOk _ (hy.frame.low_of_frame hin)).2.2 (entry_inBlock (by omega) hj hl.cap)

theorem DoneAt.next_chunk {d : DataMem} {tp : BitVec 64} {Q : Parts} {start p c : Nat}
    (h : DoneAt d tp Q start p c) (he : EntryAt d tp Q start p c) : DoneAt d tp Q start p (c + 1) := by
  intro p' c' hc hb
  rcases hb with hb | ⟨rfl, hb⟩
  · exact h p' c' hc (.inl hb)
  · rcases Nat.lt_or_ge c' c with h' | h'
    · exact h p' c' hc (.inr ⟨rfl, h'⟩)
    · have : c' = c := by omega
      subst this
      exact he

section
variable [Host]

theorem out_spec {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    {p : Nat} {st : MachineState} (h : TOut k rt S m0 F K Z B Q start p st) :
    Eventually (step1 Host.exe) (fun st' ↦ (if p + 1 = Q.P then TEnd k rt S m0 F K Z B Q start st'
      else TOut k rt S m0 F K Z B Q start (p + 1) st') ∨ THead k rt S m0 F K Z B Q start p 0 st') st := by
  obtain ⟨hpc, hpP, σ, hv, hl, hfr, hrax, hrbp, hr14, hdone⟩ := h
  have hF := hy.frame
  have hf := hy.fit
  have hQ := hy.partsAt hl
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (Q.ent p, 24),
    (Q.rs p + BitVec.ofNat 64 (64 + 8), 16)] with roRegions := [1, 2] }
  have hnc' : Q.rs p + BitVec.ofNat 64 (64 + 8) + 8#64 = Q.rs p + BitVec.ofNat 64 (64 + 16) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
  have hkl : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, PartsBytes 64 Q (a + BitVec.ofNat 64 i)) →
      ∀ i < n, ¬ low F S (a + BitVec.ofNat 64 i) := fun ha i hi ↦
    hy.keepLow _ (hy.keepParts _ (ha i hi))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hl.frameMapped hF, hF.noWrap⟩,
      ⟨mapped24 (hQ.rs p hpP).1 (hQ.op p hpP).1 (hQ.ol p hpP).1, Q.ent_noWrap hf hpP⟩,
      ⟨mapped16 (hQ.cp p hpP).1 (by rw [hnc']; exact (hQ.nc p hpP).1), hf.rs p hpP⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    cases h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    · exact hF.apart (by decide) (hkl fun i hi ↦ .inl ⟨p, hpP, inRange_off0 hi (by decide)⟩)
    · exact hF.apart (by decide) (hkl fun i hi ↦ .inr (.inl ⟨p, hpP, inRange_off0 hi (by decide)⟩))
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hb1 : env.base 1 = Q.ent p := rfl
  have hb2 : env.base 2 = Q.rs p + BitVec.ofNat 64 (64 + 8) := rfl
  have hrs : env.load 1 0 8 = Q.rs p := by
    rw [eval_load (v := (Q.rs p).toNat) (by rw [hb1, add_ofNat_zero]; exact hQ.rs p hpP), ofNat_toNat']
  have hop : env.load 1 8 8 = Q.op p := by
    rw [eval_load (v := (Q.op p).toNat) (by rw [hb1]; exact hQ.op p hpP), ofNat_toNat']
  have hol : env.load 1 16 8 = BitVec.ofNat 64 (Q.ol p) := eval_load (by rw [hb1]; exact hQ.ol p hpP)
  have hcp : env.load 2 0 8 = Q.cp p := by
    rw [eval_load (v := (Q.cp p).toNat) (by rw [hb2, add_ofNat_zero]; exact hQ.cp p hpP), ofNat_toNat']
  have hnc : env.load 2 8 8 = BitVec.ofNat 64 (Q.nc p) :=
    eval_load (by rw [hb2, show BitVec.ofNat 64 8 = 8#64 from rfl, hnc']; exact hQ.nc p hpP)
  have hnc64 : Q.nc p < 2 ^ 64 := lt_of_wordAt (hQ.nc p hpP)
  have hlast : env.load 0 136 8 = Q.ent Q.P := by
    rw [frame_load rfl rfl hfr.last, ofNat_toNat']
  have hm0 : Match env outS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hfr.rsp, fb_add8]
    · show reg st.data .r14 = Q.ent p + BitVec.ofInt 64 0
      rw [hr14, add_ofInt_zero]
    · show env.load 1 0 8 = Q.rs p + BitVec.ofNat 64 (64 + 8) + BitVec.ofInt 64 (-72)
      rw [hrs, BitVec.add_assoc, show BitVec.ofNat 64 (64 + 8) + BitVec.ofInt 64 (-72) = 0#64 by decide,
        BitVec.add_zero]
  have hcz : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)).eval env =
      decide (Q.nc p = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [hnc]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact eq_apply hnc64 (by decide)
  have hcl : (SBool.cmp .eq .W64 (.ptr 1 24) (.load 0 136 8)).eval env = decide (p + 1 = Q.P) := by
    simp only [SBool.eval, Sym.eval]
    rw [hb1, hlast, Q.ent_succ]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact Q.ent_eq_last hf hpP
  -- After the part's head: the part's word written, the rest of the frame as it was.
  have hfr0 : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      S'.reg .rsp = some (.ptr 0 8) →
      (∀ i < 8, findWrite 0 (32 + i) S'.mem = some (.ptr 1 0, i)) →
      (∀ o ∈ [56, 64, 72, 16, 128], ∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = none) →
      LoopRt rt S m0 F K Z B σ hv d.dmem ∧ TFrame Q F hv (Q.idx p 0) (start + Q.rowsBefore p 0) d ∧
        WordAt d.dmem (slot F 24) 8 (Q.ent p).toNat := by
    intro S' d hm' hwi hsp h32 hno
    refine ⟨LoopRt.after_frame hy hl hm' hwf hb0 hwi, ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 F),
      hm'.df.trans hfr.df, frame_keep hm' hb0 (by omega) (hno 56 (by simp)) hfr.cap,
      frame_keep hm' hb0 (by omega) (hno 64 (by simp)) hfr.ptr,
      frame_keep hm' hb0 (by omega) (hno 72 (by simp)) hfr.wn,
      frame_keep hm' hb0 (by omega) (hno 16 (by simp)) hfr.wend,
      frame_keep hm' hb0 (by omega) (hno 128 (by simp)) hfr.last, hfr.le⟩, ?_⟩
    have := frame_write hm' hb0 (o := 24) (by omega) h32
    rwa [show (Sym.ptr 1 0).eval env = Q.ent p from add_ofInt_zero _] at this
  refine walk_then hp wOut hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- An empty part, the last.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcl] at hc1
    rw [hcz] at hc2
    have hlst : p + 1 = Q.P := of_decide_eq_true hc1
    have h0 : Q.nc p = 0 := of_decide_eq_true hc2
    obtain ⟨hl', hfr', -⟩ := hfr0 hm' (by decide) rfl (by decide) (by decide)
    refine .done _ (.inl ?_)
    simp only [hlst, ↓reduceIte]
    refine ⟨rfl, σ, hv, hl', ?_, ?_⟩
    · rw [← hlst, ← Q.idx_last, ← Q.rowsBefore_last, h0]
      exact hfr'
    · rw [← hlst]
      refine DoneAt.next_part ?_
      rw [h0]
      exact DoneAt.after_frame hy hdone hl hfr.le hm' hwf hb0 (by decide)
  · -- An empty part, not the last.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcl] at hc1
    rw [hcz] at hc2
    have hlst : ¬ p + 1 = Q.P := of_decide_eq_false hc1
    have h0 : Q.nc p = 0 := of_decide_eq_true hc2
    obtain ⟨hl', hfr', -⟩ := hfr0 hm' (by decide) rfl (by decide) (by decide)
    refine .done _ (.inl ?_)
    simp only [hlst, ↓reduceIte]
    refine ⟨rfl, by omega, σ, hv, hl', ?_, (hm'.regs .rax _ rfl).trans hrax, ?_, ?_, ?_⟩
    · rw [← Q.idx_last, ← Q.rowsBefore_last, h0]
      exact hfr'
    · rw [← Q.idx_last, h0]
      exact (hm'.regs .rbp _ rfl).trans hrbp
    · exact (hm'.regs .r14 (.ptr 1 24) rfl).trans (Q.ent_succ p)
    · refine DoneAt.next_part ?_
      rw [h0]
      exact DoneAt.after_frame hy hdone hl hfr.le hm' hwf hb0 (by decide)
  · -- A part with chunks.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcz] at hc2
    have h0 : Q.nc p ≠ 0 := of_decide_eq_false hc2
    obtain ⟨hl', hfr', hpart⟩ := hfr0 hm' (by decide) rfl (by decide) (by decide)
    have hidx : 32 * Q.idx p 0 + 24 < 2 ^ 64 := by
      have := Q.idx_lt hpP (Nat.pos_of_ne_zero h0)
      have := hf.tasks
      omega
    refine .done _ (.inr ⟨rfl, hpP, Nat.pos_of_ne_zero h0, σ, hv, hl', hfr', ⟨
      (hm'.regs .rax _ rfl).trans hrax, (hm'.regs .rbp _ rfl).trans hrbp, ?_,
      (hm'.regs .rbx _ rfl).trans hop, (hm'.regs .r14 _ rfl).trans hol, ?_, ?_, hpart⟩, ?_⟩)
    · refine (hm'.regs .r15 _ rfl).trans ?_
      simp only [Sym.eval]
      rw [show env.regs .rbp = _ from hrbp]
      exact r15_eq hidx
    · refine (hm'.regs .r12 _ rfl).trans ?_
      show env.load 2 0 8 = _
      rw [hcp]
      simp [Parts.vec]
    · refine (hm'.regs .r13 _ rfl).trans ?_
      simp only [Sym.eval]
      rw [hcp, hnc, show (2 : Nat) = 2 from rfl, mul_apply, add_ofNat_apply, mul_apply, add_apply]
      unfold Parts.vec
      congr 2
      omega
    · exact DoneAt.after_frame hy hdone hl hfr.le hm' hwf hb0 (by decide)

end

/-! ## The chunks' body -/

theorem Parts.vec_toNat {Q : Parts} {fo start : Nat} (hf : PartsFit fo Q start) {p : Nat} (hp : p < Q.P)
    {c : Nat} (hc : c ≤ Q.nc p) : (Q.vec p c).toNat = (Q.cp p).toNat + 24 * c := by
  have := hf.vec p hp
  unfold NoWrap at this
  unfold Parts.vec
  rw [toNat_add_ofNat _ _ (by omega)]

theorem Parts.vec_succ (Q : Parts) (p c : Nat) :
    Q.vec p c + 16#64 + BitVec.ofInt 64 8 = Q.vec p (c + 1) := by
  unfold Parts.vec
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    add_ofNat_add_ofNat, add_ofNat_add_ofNat]
  congr 2

/-- The block's region for the task at `t`, below the capacity. -/
theorem block_slot {σ : RtState} {d : DataMem} {h : VecHdr} (hb : BlocksLive σ d (h.block 32)) {t : Nat}
    (ht : t < h.cap.toNat) :
    Mapped d (h.ptr + BitVec.ofNat 64 (32 * t)) 32 ∧ NoWrap (h.ptr + BitVec.ofNat 64 (32 * t)) 32 ∧
      (h.ptr + BitVec.ofNat 64 (32 * t)).toNat = h.ptr.toNat + 32 * t ∧
      NoWrap h.ptr (32 * h.cap.toNat) := by
  have h0 : h.cap ≠ 0 := fun e ↦ by rw [e] at ht; simp at ht
  obtain ⟨-, hm, hnw⟩ := hb (h.ptr, 32 * h.cap.toNat)
    (by simp only [VecHdr.block, h0, ↓reduceIte, List.mem_singleton])
  dsimp only at hm hnw
  unfold NoWrap at hnw
  have e : (h.ptr + BitVec.ofNat 64 (32 * t)).toNat = h.ptr.toNat + 32 * t :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨mapped_sub' hm (by omega), ?_, e, hnw⟩
  unfold NoWrap
  omega

section
variable [Host]

theorem body_spec {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    {p c : Nat} {st : MachineState} (h : TBody k rt S m0 F K Z B Q start p c st) :
    Eventually (step1 Host.exe) (fun st' ↦ if c + 1 = Q.nc p then
      (if p + 1 = Q.P then TEnd k rt S m0 F K Z B Q start st' else TOut k rt S m0 F K Z B Q start (p + 1) st')
      else THead k rt S m0 F K Z B Q start p (c + 1) st') st := by
  obtain ⟨hpc, hpP, hcn, σ, hv, hl, hfr, hrg, hdone, hncap⟩ := h
  have hF := hy.frame
  have hf := hy.fit
  have hQ := hy.partsAt hl
  set n := Q.idx p c with hn
  obtain ⟨hsm, hsnw, hsT, hbnw⟩ := block_slot hl.live hncap
  have hcap := hl.cap
  -- The slot's bytes are in the block.
  have hsb : ∀ i < 32, InRegions (hv.block 32) (hv.ptr + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact entry_inBlock hncap hi hcap
  have hsl : ∀ i < 32, ¬ low F S (hv.ptr + BitVec.ofNat 64 (32 * n) + BitVec.ofNat 64 i) :=
    fun i hi hlw ↦ (hl.lowOk _ hlw).2.2 (hsb i hi)
  have hvk : ∀ i < 8, K (Q.vec p c + 16#64 + BitVec.ofNat 64 i) := fun i hi ↦
    hy.keepParts _ (.inr (.inr ⟨p, hpP, c, hcn, inRange_off0 hi (by decide)⟩))
  let env : Env := { Env.ofMachine st.data [(F - 8#64, 176), (hv.ptr + BitVec.ofNat 64 (32 * n), 32),
    (Q.vec p c + 16#64, 8)] with roRegions := [2] }
  have hvnw : NoWrap (Q.vec p c + 16#64) 8 := by
    have := hf.vec p hpP
    have e := Q.vec_toNat hf hpP (Nat.le_of_lt hcn)
    unfold NoWrap at this ⊢
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_ofNat _ _ (by omega)]
    omega
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hl.frameMapped hF, hF.noWrap⟩, ⟨hsm, hsnw⟩,
      ⟨(hQ.cl p hpP c hcn).1, hvnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) hsl
      · exact hF.apart (by decide) fun i hi ↦ hy.keepLow _ (hvk i hi)
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) hsl)
      · refine apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_
        refine (hl.keep _ (hvk i hi)).2.2 ?_
        rw [addr_of_sub (hv.ptr + BitVec.ofNat 64 (32 * n)) (Q.vec p c + 16#64 + BitVec.ofNat 64 i)]
        exact hsb _ hin
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hb1r : env.regions[1]? = some (hv.ptr + BitVec.ofNat 64 (32 * n), 32) := rfl
  have hb2 : env.base 2 = Q.vec p c + 16#64 := rfl
  have hnlt := Q.idx_lt hpP hcn
  have hn32 : 32 * n + 32 ≤ 32 * hv.cap.toNat := by omega
  have hrows : start + Q.rowsBefore p (c + 1) < 2 ^ 64 := by
    have := Q.rowsBefore_succ_le hpP hcn
    have := hf.rows
    omega
  have hrs : Q.rowsBefore p (c + 1) = Q.rowsBefore p c + Q.cl p c := Q.rowsBefore_succ p c
  have hcl : env.load 2 0 8 = BitVec.ofNat 64 (Q.cl p c) :=
    eval_load (by rw [hb2, add_ofNat_zero]; exact hQ.cl p hpP c hcn)
  have hend : env.load 0 24 8 = BitVec.ofNat 64 (start + Q.rowsBefore p c) := frame_load rfl rfl hfr.wend
  have hpart : env.load 0 32 8 = Q.ent p := by rw [frame_load rfl rfl hrg.part, ofNat_toNat']
  have hlast : env.load 0 136 8 = Q.ent Q.P := by rw [frame_load rfl rfl hfr.last, ofNat_toNat']
  have hol64 : Q.ol p < 2 ^ 64 := lt_of_wordAt (hQ.ol p hpP)
  have hvec : (Sym.ptr 2 (-16)).eval env = Q.vec p c := by
    show Q.vec p c + 16#64 + BitVec.ofInt 64 (-16) = _
    rw [BitVec.add_assoc, show 16#64 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
  have hm0 : Match env bodyS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hfr.rsp, fb_add8]
    · show reg st.data .r12 = Q.vec p c + 16#64 + BitVec.ofInt 64 (-16)
      rw [hrg.r12]
      exact hvec.symm
    · show BinOp.apply .add .W64 (env.regs .rax) (env.regs .r15) =
        hv.ptr + BitVec.ofNat 64 (32 * n) + BitVec.ofInt 64 24
      rw [show env.regs .rax = _ from hrg.rax, show env.regs .r15 = _ from hrg.r15, add_apply,
        show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 by decide, add_ofNat_add_ofNat]
  have hcA : (SBool.cmp .eq .W64 (.ptr 2 8) (.reg .r13)).eval env = decide (c + 1 = Q.nc p) := by
    simp only [SBool.eval, Sym.eval]
    rw [hb2, Q.vec_succ, show env.regs .r13 = _ from hrg.r13]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [Q.vec_toNat hf hpP (by omega), Q.vec_toNat hf hpP (Nat.le_refl _)] at this
      omega
    · intro e
      rw [e]
  have hcB : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.load 0 32 8)) (.load 0 136 8)).eval env =
      decide (p + 1 = Q.P) := by
    simp only [SBool.eval, Sym.eval]
    rw [hpart, hlast, add_apply, BitVec.add_comm, show BitVec.ofNat 64 24 = BitVec.ofInt 64 24 by decide,
      Q.ent_succ]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact Q.ent_eq_last hf hpP
  -- After the body: the task written, `end` and the count advanced.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0, 1] S' = true →
      S'.reg .rsp = some (.ptr 0 8) →
      (∀ i < 8, findWrite 0 (24 + i) S'.mem = some (.bin .add .W64 (.load 2 0 8) (.load 0 24 8), i)) →
      (∀ i < 8, findWrite 0 (80 + i) S'.mem = some (.bin .add .W64 (.reg .rbp) (.lit 1), i)) →
      (∀ o ∈ [56, 64, 128, 24], ∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = none) →
      (∀ i < 8, findWrite 1 (0 + i) S'.mem = some (.ptr 2 (-16), i)) →
      (∀ i < 8, findWrite 1 (8 + i) S'.mem = some (.reg .rbx, i)) →
      (∀ i < 8, findWrite 1 (16 + i) S'.mem = some (.reg .r14, i)) →
      (∀ i < 8, findWrite 1 (24 + i) S'.mem = some (.load 0 24 8, i)) →
      LoopRt rt S m0 F K Z B σ hv d.dmem ∧
        TFrame Q F hv (Q.idx p (c + 1)) (start + Q.rowsBefore p (c + 1)) d ∧
        DoneAt d.dmem hv.ptr Q start p (c + 1) ∧ WordAt d.dmem (slot F 24) 8 (Q.ent p).toNat := by
    intro S' d hm' hwi hsp h24 h80 hno h0 h8 h16 h24'
    have hag : ∀ q, ¬ low F S q → ¬ InRegions (hv.block 32) q → d.dmem.get? q = st.data.dmem.get? q :=
      fun q hq hqb ↦ get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb'
          cases hb'
          exact hq (hF.low_of_frame hin)
        · rw [hb1r] at hb'
          cases hb'
          refine hqb ?_
          rw [addr_of_sub (hv.ptr + BitVec.ofNat 64 (32 * n)) q]
          exact hsb _ hin
    have hw1 : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 32 → (∀ i < 8, findWrite 1 (o + i) S'.mem = some (v, i)) →
        WordAt d.dmem (hv.ptr + BitVec.ofNat 64 (32 * n + o)) 8 (v.eval env).toNat := fun ho hw ↦ by
      have := hm'.bytesAt_write hb1r ho hw
      rw [add_ofNat_add_ofNat] at this
      exact wordAt_of_bytesAt this
    have hentry : EntryAt d.dmem hv.ptr Q start p c := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := hw1 (o := 0) (by omega) h0
        rwa [Nat.add_zero, hvec] at this
      · have := hw1 (o := 8) (by omega) h8
        rwa [show (Sym.reg .rbx).eval env = Q.op p from hrg.rbx] at this
      · have := hw1 (o := 16) (by omega) h16
        rwa [show (Sym.reg .r14).eval env = BitVec.ofNat 64 (Q.ol p) from hrg.r14, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hol64] at this
      · have := hw1 (o := 24) (by omega) h24'
        rwa [show (Sym.load 0 24 8).eval env = _ from hend, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)] at this
    have hdone' : DoneAt d.dmem hv.ptr Q start p c :=
      hdone.of_agree fun p' c' hc hbf j hj ↦ by
        have hlt := Q.idx_lt_of_before hc hbf
        have hin := entry_inBlock (h := hv) (show Q.idx p' c' < hv.cap.toNat by omega) hj hcap
        refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb' hin' ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb'
          cases hb'
          exact (hl.lowOk _ (hF.low_of_frame hin')).2.2 hin
        · rw [hb1r] at hb'
          cases hb'
          rw [inRange_iff hsnw, hsT, toNat_add_ofNat _ _ (by unfold NoWrap at hbnw; omega)] at hin'
          omega
    refine ⟨hl.of_agree (hm'.kept_ro hwf) hy.got hy.keepLow hag, ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 F),
      hm'.df.trans hfr.df, frame_keep hm' hb0 (by omega) (hno 56 (by simp)) hfr.cap,
      frame_keep hm' hb0 (by omega) (hno 64 (by simp)) hfr.ptr, ?_, ?_,
      frame_keep hm' hb0 (by omega) (hno 128 (by simp)) hfr.last, by rw [Q.idx_succ]; omega⟩,
      hdone'.next_chunk hentry, frame_keep hm' hb0 (by omega) (hno 24 (by simp)) hrg.part⟩
    · have := frame_write hm' hb0 (o := 72) (by omega) h80
      rwa [show (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval env = BitVec.ofNat 64 (n + 1) by
        simp only [Sym.eval]; rw [show env.regs .rbp = _ from hrg.rbp, add_ofNat_apply],
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← Q.idx_succ] at this
    · have := frame_write hm' hb0 (o := 16) (by omega) h24
      rwa [show (Sym.bin .add .W64 (.load 2 0 8) (.load 0 24 8)).eval env =
          BitVec.ofNat 64 (start + Q.rowsBefore p (c + 1)) by
        simp only [Sym.eval]; rw [hcl, hend, add_ofNat_apply, hrs]; congr 1; omega,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrows] at this
  have hrbp' : (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval env = BitVec.ofNat 64 (Q.idx p (c + 1)) := by
    simp only [Sym.eval]
    rw [show env.regs .rbp = _ from hrg.rbp, add_ofNat_apply, Q.idx_succ]
  have hr14' : (Sym.bin .add .W64 (.lit 24) (.load 0 32 8)).eval env = Q.ent (p + 1) := by
    simp only [Sym.eval]
    rw [hpart, add_apply, BitVec.add_comm, show BitVec.ofNat 64 24 = BitVec.ofInt 64 24 by decide, Q.ent_succ]
  refine walk_then hp wBody hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- The part's last chunk, the last part.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have hlst : p + 1 = Q.P := of_decide_eq_true hc1
    have hcl' : c + 1 = Q.nc p := of_decide_eq_true hc2
    obtain ⟨hl', hfr', hd', -⟩ := post hm' (by decide) rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hlst, hcl', ↓reduceIte]
    refine ⟨rfl, σ, hv, hl', ?_, ?_⟩
    · rw [← hlst, ← Q.idx_last, ← Q.rowsBefore_last, ← hcl']
      exact hfr'
    · rw [← hlst]
      refine DoneAt.next_part ?_
      rw [← hcl']
      exact hd'
  · -- The part's last chunk, another part.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcB] at hc1
    rw [hcA] at hc2
    have hlst : ¬ p + 1 = Q.P := of_decide_eq_false hc1
    have hcl' : c + 1 = Q.nc p := of_decide_eq_true hc2
    obtain ⟨hl', hfr', hd', -⟩ := post hm' (by decide) rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hlst, hcl', ↓reduceIte]
    refine ⟨rfl, by omega, σ, hv, hl', ?_, (hm'.regs .rax _ rfl).trans hrg.rax, ?_,
      (hm'.regs .r14 _ rfl).trans hr14', ?_⟩
    · rw [← Q.idx_last, ← Q.rowsBefore_last, ← hcl']
      exact hfr'
    · rw [← Q.idx_last, ← hcl']
      exact (hm'.regs .rbp _ rfl).trans hrbp'
    · refine DoneAt.next_part ?_
      rw [← hcl']
      exact hd'
  · -- Another chunk.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc2, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hcA] at hc2
    have hcl' : ¬ c + 1 = Q.nc p := of_decide_eq_false hc2
    obtain ⟨hl', hfr', hd', hpart'⟩ := post hm' (by decide) rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    refine .done _ ?_
    simp only [hcl', ↓reduceIte]
    refine ⟨rfl, hpP, by omega, σ, hv, hl', hfr', ⟨(hm'.regs .rax _ rfl).trans hrg.rax,
      (hm'.regs .rbp _ rfl).trans hrbp', ?_, (hm'.regs .rbx _ rfl).trans hrg.rbx,
      (hm'.regs .r14 _ rfl).trans hrg.r14, ?_, (hm'.regs .r13 _ rfl).trans hrg.r13, hpart'⟩, hd'⟩
    · refine (hm'.regs .r15 _ rfl).trans ?_
      simp only [Sym.eval]
      rw [show env.regs .r15 = _ from hrg.r15, add_ofNat_apply, Q.idx_succ]
      congr 1
      omega
    · refine (hm'.regs .r12 _ rfl).trans ?_
      show env.base 2 + BitVec.ofInt 64 8 = _
      rw [hb2, Q.vec_succ]

end

/-! ## `grow_one` -/

theorem mem_block {h : VecHdr} {b : BitVec 64 × Nat} (hb : b ∈ h.block 32) :
    b = (h.ptr, 32 * h.cap.toNat) ∧ h.cap ≠ 0 := by
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · exact ⟨List.mem_singleton.mp hb, ‹_›⟩

theorem cap_pos {h : VecHdr} (h0 : h.cap ≠ 0) : 0 < h.cap.toNat := by
  rcases Nat.eq_zero_or_pos h.cap.toNat with e | e
  · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) h0
  · exact e

theorem FrameFit.slot_toNat {S : Nat} {F : BitVec 64} (h : FrameFit S F) {o : Nat} (ho : o < 176) :
    (slot F o).toNat = F.toNat + o := by
  have := h.hi
  unfold slot
  rw [toNat_add_ofNat _ _ (by omega)]

theorem FrameFit.stack_toNat {S : Nat} {F : BitVec 64} (h : FrameFit S F) :
    (F - 8#64 - BitVec.ofNat 64 S).toNat = F.toNat - 8 - S := by
  have h1 := h.fb
  have h2 := h.lo
  have h3 : S % 2 ^ 64 = S := Nat.mod_eq_of_lt (by have := F.isLt; omega)
  rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, h3]
  omega

/-- `grow_one`'s stack and return slot are `low`. -/
theorem FrameFit.stack_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {q : BitVec 64}
    (hq : InRange (F - 8#64 - BitVec.ofNat 64 S) (S + 8) q) : low F S q := by
  have h1 := h.stack_toNat
  have h2 := h.lowBase
  have hh := h.hi
  have hl := h.lo
  rw [inRange_iff (by omega)] at hq
  unfold low
  rw [inRange_iff (by omega)]
  omega

/-- The tasks' `Vec` in the frame is `low`. -/
theorem FrameFit.vec_low {S : Nat} {F : BitVec 64} (h : FrameFit S F) {q : BitVec 64}
    (hq : InRange (slot F 56) 16 q) : low F S q := by
  have h1 := h.slot_toNat (o := 56) (by omega)
  have h2 := h.lowBase
  have hh := h.hi
  have hl := h.lo
  rw [inRange_iff (by omega)] at hq
  unfold low
  rw [inRange_iff (by omega)]
  omega

/-- The frame's words are neither in `grow_one`'s scratch stack nor, but the tasks' `Vec`, in what it
may change in the frame. -/
theorem FrameFit.slot_off {S : Nat} {F : BitVec 64} (h : FrameFit S F) {o i : Nat} (hoi : o + i < 168)
    (hv : o + i < 56 ∨ 72 ≤ o + i) :
    ¬ InRange (F - 8#64 - BitVec.ofNat 64 S) S (slot F o + BitVec.ofNat 64 i) ∧
      ¬ InRange (slot F 56) 16 (slot F o + BitVec.ofNat 64 i) := by
  have h1 := h.stack_toNat
  have h2 := h.slot_toNat (o := 56) (by omega)
  have hh := h.hi
  have hl := h.lo
  have e : (slot F o + BitVec.ofNat 64 i).toNat = F.toNat + (o + i) := by
    unfold slot
    rw [add_ofNat_add_ofNat, toNat_add_ofNat _ _ (by omega)]
  constructor
  · rw [inRange_iff (by omega), e]
    omega
  · rw [inRange_iff (by omega), e]
    omega

variable [Kraken.Labels] in
/-- **`grow_one`'s precondition** at the call, RSP at the return slot `F - 8`, RDI the tasks' `Vec`. -/
theorem grow_pre {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
    {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start) {σ : RtState} {h : VecHdr}
    {d : MachineData} (hl : LoopRt rt S m0 F K Z B σ h d.dmem) (hrsp : rspOf d = F - 8#64)
    (hrdi : reg d .rdi = slot F 56) (hdf : d.df = false) (hcap : WordAt d.dmem (slot F 56) 8 h.cap.toNat)
    (hptr : WordAt d.dmem (slot F 64) 8 h.ptr.toNat) : GrowOnePreFor 32 rt S σ h d := by
  have hF := hy.frame
  have hs := hF.stack_toNat
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  have h56 := hF.slot_toNat (o := 56) (by omega)
  have hsr : stackRegion d S = (F - 8#64 - BitVec.ofNat 64 S, S + 8) := by
    unfold stackRegion
    rw [hrsp]
  have hsl : ∀ q, scratchRet d S q → low F S q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [hrsp] at hq
    exact hF.stack_low hq
  have hblk : ∀ b ∈ h.block 32, ∀ i < b.2, ¬ low F S (b.1 + BitVec.ofNat 64 i) := fun b hb i hi hlw ↦ by
    obtain ⟨rfl, -⟩ := mem_block hb
    exact (hl.lowOk _ hlw).2.2 ⟨_, hb, inRange_off0 hi (by have := hl.cap; omega)⟩
  have hbpos : ∀ b ∈ h.block 32, 0 < b.2 := fun b hb ↦ by
    obtain ⟨rfl, h0⟩ := mem_block hb
    have := cap_pos h0
    show 0 < 32 * h.cap.toNat
    omega
  refine ⟨hdf, ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩, hl.rt.1, hl.rt.2.1,
    fun q hq ↦ (hl.lowOk q (hsl q hq)).2.1, hl.rt.2.2, fun l hl' i hi hin ↦ hy.got l hl' i hi ?_⟩,
    ⟨by rw [hrdi]; exact hcap, by rw [hrdi, show slot F 56 + 8#64 = slot F 64 by
      unfold slot; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]]; exact hptr⟩,
    hl.cap, hl.live, ?_, fun q hq ↦ ?_, ?_⟩
  · rw [hrsp]
    exact (hl.lowOk _ (hF.stack_low (inRange_off0 hi (by have := F.isLt; omega)))).1
  · exact hsl _ hin
  · -- The tasks' `Vec`, the stack and the block are apart.
    rw [hsr, hrdi]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr
      · unfold NoWrap; rw [h56]; omega
      · unfold NoWrap; rw [hs]; omega
      · exact (hl.live r hr).2.2
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ?_)
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · unfold Apart; rw [h56, hs]; omega
        · exact apart_of_not_inRange (Nat.zero_lt_succ _) (hbpos b hb) fun i hi hin ↦
            hblk b hb i hi (hF.vec_low hin)
      · intro b hb
        exact apart_of_not_inRange (show 0 < S + 8 by omega) (hbpos b hb) fun i hi hin ↦
          hblk b hb i hi (hF.stack_low hin)
      · unfold VecHdr.block
        split
        · exact List.Pairwise.nil
        · exact List.pairwise_singleton _ _
  · obtain ⟨r, hr, hin⟩ := hq
    rw [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hin
    exact (hl.lowOk q (hF.vec_low hin)).2.1
  · intro l hl' i hi hin
    rw [hrdi] at hin
    exact hy.got l hl' i hi (hF.vec_low hin)

/-- A word read at another address that holds the same bytes. -/
theorem WordAt.moved {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hag i (List.mem_range.mp hi)]

theorem isSome_not_isNone {o : Option UInt8} (h : o.isSome) : ¬ o.isNone := by
  cases o <;> simp_all

/-- A block a growth handed out holds no byte that was the runtime's, unmapped or in the old block. -/
theorem not_moved {S : Nat} {σ σ' : RtState} {m m' : MachineData} {h h' : VecHdr}
    (hmv : Moved S σ σ' m m' (h.block 32) (h'.block 32)) {q : BitVec 64} (hq : ¬ σ.own q)
    (hmq : (m.dmem.get? q).isSome) (hqb : ¬ InRegions (h.block 32) q) : ¬ InRegions (h'.block 32) q := by
  rcases hmv with e | hh
  · rw [e]
    exact hqb
  · rintro ⟨b, hb, hin⟩
    obtain ⟨-, -, hby⟩ := hh b hb
    have hi := hin
    unfold InRange at hi
    rw [addr_of_sub b.1 q] at hq hmq hqb
    rcases (hby _ hi).1 with h1 | h1 | h1
    · exact hq h1
    · exact isSome_not_isNone hmq h1
    · exact hqb h1

variable [Kraken.Labels] in
/-- **After `grow_one`**: the runtime at some `σ'`, the tasks' `Vec` `h'` of capacity
`max (2 cap) 4` holding the old block's bytes, the rest of the frame as it was, what the loop keeps. -/
theorem grow_post {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}
    {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start) {σ : RtState} {h : VecHdr}
    {d m2 : MachineData} (hl : LoopRt rt S m0 F K Z B σ h d.dmem) (hrsp : rspOf d = F - 8#64)
    (hrdi : reg d .rdi = slot F 56) (hpost : GrowOnePostFor 32 8 rt S σ h d m2) :
    ∃ σ' h', LoopRt rt S m0 F K Z B σ' h' m2.dmem ∧ RawVecAt m2.dmem (slot F 56) h' ∧
      h'.cap.toNat = max (2 * h.cap.toNat) 4 ∧
      (∀ o v, o + 8 ≤ 168 → (o + 8 ≤ 56 ∨ 72 ≤ o) → WordAt d.dmem (slot F o) 8 v →
        WordAt m2.dmem (slot F o) 8 v) ∧
      (∀ j v, j + 8 ≤ 32 * h.cap.toNat → WordAt d.dmem (h.ptr + BitVec.ofNat 64 j) 8 v →
        WordAt m2.dmem (h'.ptr + BitVec.ofNat 64 j) 8 v) ∧
      Saved d m2 ∧ m2.df = false := by
  obtain ⟨σ', h', ⟨⟨hsr, hkept⟩, hinv, hla, hso, hown, hgs⟩, hraw, hP, hc63, -, hbl, hbytes, hlv, hmv,
    hno, -, -, hdf⟩ := hpost
  have hF := hy.frame
  rw [hrdi] at hraw hno hso hown
  -- What the growth may change, apart from the tasks' `Vec`, is no `low` and no kept byte.
  have hnotown : ∀ q, ¬ σ.own q → (d.dmem.get? q).isSome → ¬ InRegions (h.block 32) q →
      ¬ InRange (slot F 56) 16 q → ¬ σ'.own q := fun q hq hmq hqb hqv ho ↦ by
    rcases hown q ho with h1 | h1 | h1 | h1
    · exact hq h1
    · exact isSome_not_isNone hmq h1
    · exact hqv h1
    · exact hqb h1
  have hscr : ∀ q, scratch d S q → low F S q := fun q hq ↦
    hF.stack_low (by unfold scratch at hq; rw [hrsp] at hq; unfold InRange at hq ⊢; omega)
  -- A byte of data memory that is neither the runtime's nor the old block's is in no new live block
  -- but the old live blocks.
  have hlive' : ∀ q, ¬ σ.own q → (d.dmem.get? q).isSome → ¬ InRegions (h.block 32) q →
      ¬ InLive σ q → ¬ InLive σ' q := fun q ho hm hqb hq ⟨b, hb, hin⟩ ↦ by
    rw [hlv, List.mem_append] at hb
    rcases hb with hb | hb
    · exact not_moved hmv ho hm hqb ⟨b, hb, hin⟩
    · exact hq ⟨b, mem_of_foldl_erase hb, hin⟩
  have hkeepq : ∀ q, K q → ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ InRegions (h.block 32) q := fun q hq ↦
    have h1 := hl.keep q hq
    ⟨h1.2.1, by rw [h1.1]; exact hy.keepMapped q hq, h1.2.2⟩
  refine ⟨σ', h', ⟨⟨hinv, hla, hgs⟩, hbl, hc63, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ hkept q (hl.kept q hq), fun q hq ↦ ?_, fun q hq ↦ ?_, fun b hb ↦ ?_⟩, hraw, hP, ?_, ?_,
    ⟨hsr, hkept⟩, hdf⟩
  · obtain ⟨h1, h2, h3⟩ := hl.lowOk q hq
    refine ⟨hkept q h1, fun ho ↦ ?_, not_moved hmv h2 h1 h3⟩
    by_cases hv : InRange (slot F 56) 16 q
    · exact hno q ⟨_, List.mem_singleton_self _, hv⟩ ho
    · exact hnotown q h2 h1 h3 hv ho
  · obtain ⟨h1, h2, h3⟩ := hl.keep q hq
    have hlq := hy.keepLow q hq
    have hmq : (d.dmem.get? q).isSome := by rw [h1]; exact hy.keepMapped q hq
    have hqv : ¬ InRange (slot F 56) 16 q := fun hv ↦ hlq (hF.vec_low hv)
    refine ⟨?_, hnotown q h2 hmq h3 hqv, not_moved hmv h2 hmq h3⟩
    rw [← h1]
    refine hso q ?_
    rintro (h4 | h4 | (h4 | h4) | h4)
    · exact h2 h4
    · exact hlq (hscr q h4)
    · exact hqv h4
    · exact h3 h4
    · exact isSome_not_isNone hmq h4
  · obtain ⟨h1, h2, h3⟩ := hl.lowOk q hq
    exact hlive' q h2 h1 h3 (hl.lowLive q hq)
  · obtain ⟨h1, h2, h3⟩ := hkeepq q (hy.zKeep q hq)
    exact hlive' q h1 h2 h3 (hl.zLive q hq)
  · rw [hlv]
    refine List.mem_append_right _ (mem_foldl_erase (hl.bLive b hb) fun hbo ↦ ?_)
    obtain ⟨hpos, hk⟩ := hy.bKeep b hb
    have hk0 := hk 0 hpos
    rw [BitVec.add_zero] at hk0
    exact (hkeepq _ hk0).2.2 ⟨b, hbo, by simp only [InRange, BitVec.sub_self, BitVec.toNat_ofNat]; omega⟩
  · intro o v ho hv hw
    refine hw.of_agree fun i hi ↦ hso _ ?_
    have hoff := hF.slot_off (o := o) (i := i) (by omega) (by omega)
    have hlq := hF.slot_low (o := o) (i := i) (by omega)
    obtain ⟨-, h2, h3⟩ := hl.lowOk _ hlq
    rintro (h4 | h4 | (h4 | h4) | h4)
    · exact h2 h4
    · unfold scratch at h4
      rw [hrsp] at h4
      exact hoff.1 h4
    · exact hoff.2 h4
    · exact h3 h4
    · exact isSome_not_isNone (hw.1 i hi) h4
  · intro j v hj hw
    refine WordAt.moved hw fun i hi ↦ ?_
    have := hbytes (j + i) (by simp [NativeRustcX64.bytesOf]; omega)
    rw [← add_ofNat_add_ofNat] at this
    rw [this, add_ofNat_add_ofNat]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hm := hw.1 i hi
    rw [add_ofNat_add_ofNat] at hm
    cases e : d.dmem.get? (h.ptr + BitVec.ofNat 64 (j + i)) with
    | none => rw [e] at hm; cases hm
    | some x => rfl

/-! ## The chunks' head -/

theorem TFrame.of_same {Q : Parts} {F : BitVec 64} {h : VecHdr} {n e : Nat} {m m' : MachineData}
    (hf : TFrame Q F h n e m) (hd : m'.dmem = m.dmem) (hrsp : reg m' .rsp = F) (hdf : m'.df = m.df) :
    TFrame Q F h n e m' :=
  ⟨hrsp, hdf.trans hf.df, hd ▸ hf.cap, hd ▸ hf.ptr, hd ▸ hf.wn, hd ▸ hf.wend, hd ▸ hf.last, hf.le⟩

theorem TRegs.of_same {Q : Parts} {F : BitVec 64} {h : VecHdr} {p c : Nat} {m m' : MachineData}
    (hr : TRegs Q F h p c m) (hd : m'.dmem = m.dmem)
    (hk : ∀ r ∈ [Reg64.rax, .rbp, .r15, .rbx, .r14, .r12, .r13], reg m' r = reg m r) :
    TRegs Q F h p c m' :=
  ⟨(hk _ (by simp)).trans hr.rax, (hk _ (by simp)).trans hr.rbp, (hk _ (by simp)).trans hr.r15,
    (hk _ (by simp)).trans hr.rbx, (hk _ (by simp)).trans hr.r14, (hk _ (by simp)).trans hr.r12,
    (hk _ (by simp)).trans hr.r13, hd ▸ hr.part⟩

theorem fb_add64 (F : BitVec 64) : F - 8#64 + BitVec.ofInt 64 64 = slot F 56 := by
  rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 (56 + 8) by decide, slot_eq]

section
variable [Host]

/-- **The chunks' head**: with room in the tasks' `Vec`, to the body; full, through `grow_one` (or to
one of its stops) to the body with the `Vec` grown. -/
theorem head_spec {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) {p c : Nat} {st : MachineState}
    (h : THead k rt S m0 F K Z B Q start p c st) :
    Eventually (step1 Host.exe) (fun st' ↦ TBody k rt S m0 F K Z B Q start p c st' ∨ AtStop st') st := by
  obtain ⟨hpc, hpP, hcn, σ, hv, hl, hfr, hrg, hdone⟩ := h
  have hF := hy.frame
  set n := Q.idx p c with hn
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + 53)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hl.frameMapped hF, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  have hm0 : Match env headS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hfr.rsp, fb_add8]
  have hcap64 := lt_of_wordAt hfr.cap
  have hn64 : n < 2 ^ 64 := by have := hfr.le; omega
  have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.load 0 64 8))).eval env =
      !decide (n = hv.cap.toNat) := by
    simp only [SBool.eval, Sym.eval]
    rw [show env.regs .rbp = _ from hrg.rbp, frame_load rfl rfl hfr.cap, eq_apply hn64 hcap64]
  refine walk_then hp wHead hwf.toWFRo ⟨trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- Room for the task.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    simp only [Stop.Ok] at hpc'
    subst hpc'
    rw [hc] at hc1
    have hne : n ≠ hv.cap.toNat := by simpa using hc1
    have hdm : d.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
    refine .done _ (.inl ⟨rfl, hpP, hcn, σ, hv, hdm ▸ hl,
      hfr.of_same hdm ((hm'.regs .rsp _ rfl).trans (fb_add8 F)) hm'.df,
      hrg.of_same hdm fun r hr ↦ hm'.regs r (.reg r) ?_, hdm ▸ hdone, by have := hfr.le; omega⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · -- Full: `grow_one`.
    rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc', hret⟩
    rw [hc] at hc1
    have he : n = hv.cap.toNat := by simpa using hc1
    have hl1 : LoopRt rt S m0 F K Z B σ hv d.dmem := LoopRt.after_frame hy hl hm' hwf.toWFRo hb0 (by decide)
    have hrsp1 : rspOf d = F - 8#64 := (hm'.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
    have hrdi1 : reg d .rdi = slot F 56 := (hm'.regs .rdi (.ptr 0 64) rfl).trans (fb_add64 F)
    have hdf1 : d.df = false := hm'.df.trans hfr.df
    have hcap1 := frame_keep hm' hb0 (o := 56) (by omega) (by decide) hfr.cap
    have hptr1 := frame_keep hm' hb0 (o := 64) (by omega) (by decide) hfr.ptr
    have hwn1 := frame_keep hm' hb0 (o := 72) (by omega) (by decide) hfr.wn
    have hwend1 := frame_keep hm' hb0 (o := 16) (by omega) (by decide) hfr.wend
    have hlast1 := frame_keep hm' hb0 (o := 128) (by omega) (by decide) hfr.last
    have hpart1 := frame_keep hm' hb0 (o := 24) (by omega) (by decide) hrg.part
    have hdone1 : DoneAt d.dmem hv.ptr Q start p c :=
      DoneAt.after_frame hy hdone hl hfr.le hm' hwf.toWFRo hb0 (by decide)
    have hk1 : ∀ r ∈ [Reg64.rbp, .r15, .rbx, .r14, .r12, .r13], reg d r = reg st.data r := fun r hr ↦
      hm'.regs r (.reg r) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hpre := grow_pre hy hl1 hrsp1 hrdi1 hdf1 hcap1 hptr1
    have hpc1 : pc = Kraken.label! eventGrowOneSym := hpc'
    subst hpc1
    refine Eventually.bind (hgrow σ hv d hpre) fun st2 h2 ↦ ?_
    rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hstop
    · obtain ⟨σ', h', hl2, hraw, hcap', hfw, hmw, ⟨hsv, -⟩, hdf2⟩ := grow_post hy hl1 hrsp1 hrdi1 hpost
      have hrsp2' : reg st2.data .rsp = F := by
        show rspOf st2.data = F
        rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
      have hcs : ∀ r ∈ [Reg64.rbp, .r15, .rbx, .r14, .r12, .r13], reg st2.data r = reg st.data r :=
        fun r hr ↦ (hsv r (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hk1 r hr)
      have hptr2 : WordAt st2.data.dmem (slot F 64) 8 h'.ptr.toNat := by
        have := hraw.2
        rwa [show slot F 56 + 8#64 = slot F 64 by
          unfold slot; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]] at this
      let env2 : Env := Env.ofMachine st2.data [(F - 8#64, 176)]
      have hwf2 : env2.WF := Env.wf_of ⟨⟨hl2.frameMapped hF, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
      have hm2 : Match env2 headS st2.data := by
        refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
        show reg st2.data .rsp = F - 8#64 + BitVec.ofInt 64 8
        rw [hrsp2', fb_add8]
      refine walk_then hp wPost hwf2.toWFRo ⟨trivial, trivial⟩ (hpc2.trans hret) hm2 ⟨?_, trivial⟩
      rintro ⟨d3, pc3⟩ ⟨hm3, -, hpc3⟩
      simp only [Stop.Ok] at hpc3
      subst hpc3
      have hdm : d3.dmem = st2.data.dmem := hm3.dmem_eq hwf2 rfl
      have hle' : n < h'.cap.toNat := by rw [hcap']; omega
      refine .done _ (.inl ⟨rfl, hpP, hcn, σ', h', hdm ▸ hl2, ⟨(hm3.regs .rsp _ rfl).trans (fb_add8 F),
        hm3.df.trans hdf2, hdm ▸ hraw.1, hdm ▸ hptr2, hdm ▸ hfw 72 _ (by omega) (by omega) hwn1,
        hdm ▸ hfw 16 _ (by omega) (by omega) hwend1, hdm ▸ hfw 128 _ (by omega) (by omega) hlast1,
        Nat.le_of_lt hle'⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdm ▸ hfw 24 _ (by omega) (by omega) hpart1⟩,
        ?_, hle'⟩)
      · refine (hm3.regs .rax (.load 0 72 8) rfl).trans ?_
        show env2.load 0 72 8 = _
        rw [frame_load (o := 64) rfl rfl hptr2, ofNat_toNat']
      · exact (hm3.regs .rbp (.reg .rbp) rfl).trans ((hcs .rbp (by simp)).trans hrg.rbp)
      · exact (hm3.regs .r15 (.reg .r15) rfl).trans ((hcs .r15 (by simp)).trans hrg.r15)
      · exact (hm3.regs .rbx (.reg .rbx) rfl).trans ((hcs .rbx (by simp)).trans hrg.rbx)
      · exact (hm3.regs .r14 (.reg .r14) rfl).trans ((hcs .r14 (by simp)).trans hrg.r14)
      · exact (hm3.regs .r12 (.reg .r12) rfl).trans ((hcs .r12 (by simp)).trans hrg.r12)
      · exact (hm3.regs .r13 (.reg .r13) rfl).trans ((hcs .r13 (by simp)).trans hrg.r13)
      · rw [hdm]
        intro p' c' hc hb
        have hlt := Q.idx_lt_of_before hc hb
        obtain ⟨w0, w8, w16, w24⟩ := hdone1 p' c' hc hb
        exact ⟨hmw _ _ (by omega) w0, hmw _ _ (by omega) w8, hmw _ _ (by omega) w16,
          hmw _ _ (by omega) w24⟩
    · exact .done _ (.inr hstop)

end

/-! ## The loops -/

section
variable [Host]

/-- **The chunks' loop** of part `p`, from chunk `c`: to the next part, or the end, or a stop. -/
theorem chunk_loop {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) {p : Nat} :
    ∀ j c, Q.nc p - c = j → ∀ st, THead k rt S m0 F K Z B Q start p c st →
      Eventually (step1 Host.exe) (fun st' ↦ (if p + 1 = Q.P then TEnd k rt S m0 F K Z B Q start st'
        else TOut k rt S m0 F K Z B Q start (p + 1) st') ∨ AtStop st') st := by
  intro j
  induction j with
  | zero => intro c hj st h; exact absurd h.2.2.1 (by omega)
  | succ j ih =>
    intro c hj st h
    refine Eventually.bind (head_spec hp hy hgrow h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · refine Eventually.bind (body_spec hp hy h1) fun st2 h2 ↦ ?_
      by_cases hc : c + 1 = Q.nc p
      · simp only [hc, ↓reduceIte] at h2
        exact .done _ (.inl h2)
      · simp only [hc, ↓reduceIte] at h2
        exact ih (c + 1) (by omega) st2 h2
    · exact .done _ (.inr h1)

/-- **The parts' loop**, from part `p`: to the end, or a stop. -/
theorem part_loop {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) :
    ∀ j p, Q.P - p = j → ∀ st, TOut k rt S m0 F K Z B Q start p st →
      Eventually (step1 Host.exe) (fun st' ↦ TEnd k rt S m0 F K Z B Q start st' ∨ AtStop st') st := by
  intro j
  induction j with
  | zero => intro p hj st h; exact absurd h.2.1 (by omega)
  | succ j ih =>
    intro p hj st h
    have next : ∀ st', (if p + 1 = Q.P then TEnd k rt S m0 F K Z B Q start st'
        else TOut k rt S m0 F K Z B Q start (p + 1) st') →
        Eventually (step1 Host.exe) (fun st' ↦ TEnd k rt S m0 F K Z B Q start st' ∨ AtStop st') st' :=
      fun st' h' ↦ by
        by_cases hl : p + 1 = Q.P
        · simp only [hl, ↓reduceIte] at h'
          exact .done _ (.inl h')
        · simp only [hl, ↓reduceIte] at h'
          exact ih (p + 1) (by omega) st' h'
    refine Eventually.bind (out_spec hp hy h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1
    · exact next st1 h1
    · refine Eventually.bind (chunk_loop hp hy hgrow _ 0 rfl st1 h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact next st2 h2
      · exact .done _ (.inr h2)

/-- **A table's tasks** (the `SET` dispatch's): from the dispatch's entry, `RowSet::append` builds the
tasks of the parts' chunks in the tasks' `Vec`, `end` past their rows (`TEnd`), or reaches a stop
(`grow_one`'s, its allocation failing). -/
theorem tasks_spec {k : Nat} (hp : Placed setSeg k) {rt : Runtime} {S : Nat} {m0 : MachineData}
    {F : BitVec 64} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) {sf : BitVec 64} {st : MachineState}
    (h : TEntry k rt S m0 F K Z B Q start sf st) :
    Eventually (step1 Host.exe) (fun st' ↦ TEnd k rt S m0 F K Z B Q start st' ∨ AtStop st') st := by
  refine Eventually.bind (entry_spec hp hy h) fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · exact part_loop hp hy hgrow _ 0 rfl st1 h1
  · exact .done _ (.inl h1)

end

end

end ProverX64V3Clmul.Trace.Append
