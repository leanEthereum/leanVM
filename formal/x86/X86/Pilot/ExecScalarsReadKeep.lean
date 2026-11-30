module

public import X86.Pilot.ExecScalarsReadBytes

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect, the bytes kept

`Cx m m' d d0`: what `post_of` works from (`ReadPre`, `PostX` for `at`'s memory `d`, `Post`'s frame with its memory
`d0`). Through `PostX`'s frame from `d` (`extK`): the header's first 24 bytes and `used` (`hdr_d`), the array
(`arr_d`) and the pages but the cell's state byte (`page_d`). Through `Post`'s frame from the entry (`postK`): the
header's other fields (`hdr_m`) and the links' table, `chains` and `edges` (`blk_m`).
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [AllocModel] {m m' : MachineData} {d d0 : DataMem}

/-- What `post_of` works from. -/
structure Cx (m m' : MachineData) (d d0 : DataMem) : Prop where
  pre : ReadPre m
  x : ReadOwn.PostX m m' d
  g0 : Grown m.dmem d0 (reg m .rdi)
  lt0 : ReadOwn.cOf m / 65536 < lenAt d0 (reg m .rdi)
  fr0 : SameOutside m.dmem m'.dmem (ReadOwn.Fr m d0)

theorem cx_of (h : ReadPre m) (hq : ReadOwn.PostD m m') : ∃ d d0, Cx m m' d d0 := by
  obtain ⟨⟨d0, hg, -, -, hlt, -, -, -, -, hfr, -⟩, d, hx⟩ := hq
  exact ⟨d, d0, h, hx, hg, hlt, hfr⟩

namespace Cx

variable (hc : Cx m m' d d0)
include hc

theorem c_eq : ReadOwn.cOf m = (reg m .rsi).toNat := Nat.mod_eq_of_lt hc.pre.2.1
theorem inv : MemInv m.dmem (reg m .rdi) := hc.pre.1.inv
theorem gr : Grown m.dmem d (reg m .rdi) := hc.x.af.gr
theorem lt : (reg m .rsi).toNat / 65536 < lenAt d (reg m .rdi) := by rw [← hc.c_eq]; exact hc.x.af.lt

theorem stkM : Mapped m.dmem (W 376 m) (stack + 384) := by
  have h := (pre_of hc.pre).stk.wMap
  rwa [show stack + 376 + 8 = stack + 384 by omega] at h

theorem stkN : NoWrap (W 376 m) (stack + 384) := by
  have h := (pre_of hc.pre).stk.wNw
  rwa [show stack + 376 + 8 = stack + 384 by omega] at h

theorem bW : ∀ b ∈ memBlocks m.dmem (reg m .rdi), b.2 ≠ 0 → Apart b.1 b.2 (W 376 m) (stack + 384) :=
  fun b hb h0 => apart_w hc.pre.1.stk (hc.pre.1.win b hb h0)

theorem hW : Apart (reg m .rdi) 144 (W 376 m) (stack + 384) := apart_w hc.pre.1.stk hc.pre.1.hW

/-- The reads' block after: the entry's, or bytes not data memory in `d`. -/
theorem rd' {q : BitVec 64} (h : ReadOwn.InRd m'.dmem (ReadOwn.RV m) q) :
    ReadOwn.InRd m.dmem (ReadOwn.RV m) q ∨ d.get? q = none := by
  rcases hc.x.ext.blk with ⟨hp, hcap⟩ | ⟨-, -, hb⟩
  · left
    unfold ReadOwn.InRd blkAt at h ⊢
    rw [hp, hcap] at h
    exact h
  · obtain ⟨hk, he⟩ := inRange_eq h
    have hle : blkAt m'.dmem (ReadOwn.RV m) 4 ≤ capAt m'.dmem (ReadOwn.RV m) * 4 := by
      unfold blkAt
      split <;> omega
    rw [← he]
    exact hb _ (by omega)

/-- **Through `PostX`'s frame**: a byte of `d` outside the cell's state byte, the reads' header and old block, the
registry and the stack. -/
theorem extK {q : BitVec 64} (hs : (d.get? q).isSome)
    (h1 : ¬InRange (ReadOwn.cellOf m d + BitVec.ofNat 64 20) 1 q) (h2 : ¬InRange (ReadOwn.RV m) 24 q)
    (h3 : ¬ReadOwn.InRd m.dmem (ReadOwn.RV m) q) (h4 : ¬InRange base size q)
    (h5 : ¬InRange (W 376 m) (stack + 384) q) : m'.dmem.get? q = d.get? q := by
  refine hc.x.ext.fr q ?_
  rintro (h | h | h | h | h | h)
  · exact h1 h
  · exact h2 h
  · rcases hc.rd' h with h | h
    · exact h3 h
    · rw [h] at hs
      exact absurd hs (by decide)
  · exact h3 h
  · exact h4 h
  · exact h5 h

/-- **Through `Post`'s frame**: a byte of the entry outside `self`'s first 24 bytes, the reads' header, `used` and
`counts`, the old pages, array and reads, the registry and the stack. -/
theorem postK {q : BitVec 64} (hs : (m.dmem.get? q).isSome) (h1 : ¬InRange (reg m .rdi) 24 q)
    (h2 : ¬InRange (ReadOwn.RV m) 32 q) (h3 : ¬InPg m.dmem (reg m .rdi) q) (h4 : ¬InArr m.dmem (reg m .rdi) q)
    (h5 : ¬ReadOwn.InRd m.dmem (ReadOwn.RV m) q) (h6 : ¬InRange base size q)
    (h7 : ¬InRange (W 376 m) (stack + 376) q) : m'.dmem.get? q = m.dmem.get? q := by
  refine hc.fr0 q ?_
  rintro (h | h | h | h | h | h | h)
  · exact h1 h
  · exact h2 h
  · have h' : InRange (cellAddr d0 (reg m .rdi) (ReadOwn.cOf m) + BitVec.ofNat 64 0) 21 q := by
      rw [BitVec.add_zero]
      exact h
    rcases pa_of_pg hc.g0 (cell_pg hc.g0.pages hc.lt0 (by decide) h') with h | h | h
    · exact h3 h
    · exact h4 h
    · rw [h] at hs
      exact absurd hs (by decide)
  · rcases h with h | h
    · exact h4 h
    · exact h5 h
  · rw [h] at hs
    exact absurd hs (by decide)
  · exact h6 h
  · exact h7 h

/-- A byte of `self`. -/
theorem hdr_in {i : Nat} (hi : i < 144) : InRange (reg m .rdi) 144 (reg m .rdi + BitVec.ofNat 64 i) :=
  inRange_add hc.pre.1.hNw hi

theorem hdr_nat {i : Nat} (hi : i < 144) : (reg m .rdi + BitVec.ofNat 64 i).toNat = (reg m .rdi).toNat + i := by
  have h := hc.pre.1.hNw
  unfold NoWrap at h
  exact toNat_add_ofNat _ _ (by omega)

/-- `self`'s bytes outside the reads' header in `d`. -/
theorem hdr_d {i : Nat} (hi : i < 144) (hr : ¬(104 ≤ i ∧ i < 128)) :
    m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = d.get? (reg m .rdi + BitVec.ofNat 64 i) := by
  have hI := hc.inv
  have hN := hc.pre.1.hNw
  have hin := hc.hdr_in hi
  have e := hc.hdr_nat hi
  have hNat := hN
  unfold NoWrap at hNat
  have hA : ¬InArr m.dmem (reg m .rdi) (reg m .rdi + BitVec.ofNat 64 i) := fun h =>
    blk_out hI hc.pre.1.hdr hN (List.mem_of_getElem? (mb_arr _ _)) h hin
  refine hc.extK (hc.gr.kept _ hA (hc.pre.1.hMap i hi)) (fun h => ?_) (fun h => ?_) (fun h => ?_)
    (nin hc.pre.1.hG hN base_nw hin) (nin hc.hW hN hc.stkN hin)
  · exact pa_out hI hc.pre.1.hdr hc.pre.1.hMap hN
      (pa_of_pg hc.gr (cell_pg hc.gr.pages hc.x.af.lt (by decide) h)) hin
  · unfold ReadOwn.RV ReadOwn.MOf at h
    rw [inRange_add_iff (by omega), e] at h
    omega
  · exact blk_out hI hc.pre.1.hdr hN (List.mem_of_getElem? (mb_rd _ _)) h hin

/-- `self`'s bytes outside its first 24, the reads' header, `used` and `counts`, as at the entry. -/
theorem hdr_m {i : Nat} (hi : i < 144) (h24 : 24 ≤ i) (hr : ¬(104 ≤ i ∧ i < 136)) :
    m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) := by
  have hI := hc.inv
  have hN := hc.pre.1.hNw
  have hin := hc.hdr_in hi
  have e := hc.hdr_nat hi
  have hNat := hN
  unfold NoWrap at hNat
  have hS := hc.stkN
  refine hc.postK (hc.pre.1.hMap i hi) (fun h => ?_) (fun h => ?_) (fun ⟨j, hj, h⟩ => ?_) (fun h => ?_)
    (fun h => ?_) (nin hc.pre.1.hG hN base_nw hin)
    (nin (hc.hW.mono (Nat.le_refl _) (by omega)) hN (hS.mono (by omega)) hin)
  · rw [X86.Sym.inRange_iff (by omega), e] at h
    omega
  · unfold ReadOwn.RV ReadOwn.MOf at h
    rw [inRange_add_iff (by omega), e] at h
    omega
  · exact blk_out hI hc.pre.1.hdr hN (List.mem_of_getElem? (mb_pg hj)) h hin
  · exact blk_out hI hc.pre.1.hdr hN (List.mem_of_getElem? (mb_arr _ _)) h hin
  · exact blk_out hI hc.pre.1.hdr hN (List.mem_of_getElem? (mb_rd _ _)) h hin

/-- **The links' table, `chains` and `edges`** as at the entry. -/
theorem blk_m {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {b : BitVec 64 × Nat}
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some b) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : m'.dmem.get? q = m.dmem.get? q := by
  have hI := hc.inv
  have hN := hc.pre.1.hNw
  have hbm := List.mem_of_getElem? hb
  have hS := hc.stkN
  have hout := blk_out hI hc.pre.1.hdr hN hbm hq
  refine hc.postK (blk_some hI hbm hq) (fun h => hout (h.mono (by decide)))
    (fun h => hout (h.widen (by decide) hN (by decide))) (fun ⟨j, hj, h⟩ => mb_disj hI (by omega) (mb_pg hj) hb h hq)
    (fun h => mb_disj hI (i := lenAt _ _) (by omega) (mb_arr _ _) hb h hq)
    (fun h => mb_disj hI (i := lenAt _ _ + 4) (by omega) (mb_rd _ _) hb h hq) (blk_out hI hI.gh base_nw hbm hq)
    fun h => blk_out hI (fun b hb h0 => (hc.bW b hb h0).mono (Nat.le_refl _) (by omega)) (hS.mono (by omega)) hbm hq h

/-- The links' table, `chains` and `edges` are data memory in `d`. -/
theorem blk_d {k : Nat} (hk1 : 1 ≤ k) {b : BitVec 64 × Nat}
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some b) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : (d.get? q).isSome :=
  hc.gr.kept _ (fun h => mb_disj hc.inv (i := lenAt _ _) (by omega) (mb_arr _ _) hb h hq)
    (blk_some hc.inv (List.mem_of_getElem? hb) hq)

end Cx

end

end X86.Pilot.ExecScalarsRead
