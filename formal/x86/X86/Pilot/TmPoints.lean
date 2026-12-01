module

public import X86.Pilot.TmDefs
public import X86.Spec.CallStep

/-!
# `Try_map`: the points between calls

`H` a turn's head, `AL` back from `__rust_alloc`, `CL` the copy loop's head, `MS` back from `stack_offsets`, `ST` the
stores. A temporary (`Tmp`) is live, new since the entry, apart from the earlier layouts' blocks.
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.Mso
open X86.Pilot.TmWalks (K)

@[expose] public section

variable [AllocModel]

/-- Layout `t`'s slot in the frame, and its block's pointer at `d`. -/
def slot (m : MachineData) (t : Nat) : BitVec 64 := B m + BitVec.ofNat 64 (64 + 32 * t)
def blkW (m : MachineData) (d : DataMem) (t : Nat) : BitVec 64 := word d (slot m t + BitVec.ofNat 64 8)

/-- A temporary of `n` words at `p`: live, new since the entry, apart from the first `i` layouts' blocks. -/
structure Tmp (m : MachineData) (i : Nat) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  nw : NoWrap p (8 * n)
  map : Mapped d p (8 * n)
  g : Apart p (8 * n) base size
  lv : live d p = some (8 * n)
  fresh : ∀ q < 8 * n, m.dmem.get? (p + BitVec.ofNat 64 q) = none
  ap : ∀ t < i, nT m t ≠ 0 → Apart p (8 * n) (blkW m d t) (8 * nT m t)

/-! ## Layouts through a change -/

theorem LayAt.blk_notW {m : MachineData} (hpre : Pre m) {d : DataMem} {a : BitVec 64} {t : Nat}
    (h : LayAt m d a t) (hn : nT m t ≠ 0) {i n : Nat} (hi : i < 8 * nT m t) (hle : n ≤ stack + 384) :
    ¬InRange (W m) n (word d (a + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) :=
  fresh_notW hpre ((h.2.2.2.2.1 hn).2.2.2.2.2 i hi) hle

theorem LayAt.blk_notG {m : MachineData} {d : DataMem} {a : BitVec 64} {t : Nat} (h : LayAt m d a t)
    (hn : nT m t ≠ 0) {i : Nat} (hi : i < 8 * nT m t) :
    ¬InRange base size (word d (a + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, pN, -, pG, -⟩ := h.2.2.2.2.1 hn
  exact (show Apart base size _ (8 * nT m t) from pG.elim Or.inr Or.inl).notIn0 base_nw pN (Nat.le_refl _) hi

theorem LayAt.blk_map {m : MachineData} {d : DataMem} {a : BitVec 64} {t : Nat} (h : LayAt m d a t)
    (hn : nT m t ≠ 0) {i : Nat} (hi : i < 8 * nT m t) :
    (d.get? (word d (a + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)).isSome :=
  (h.2.2.2.2.1 hn).2.2.2.1 i hi

/-- **A layout kept** through a change outside its words and its block. -/
theorem LayAt.keepB {m : MachineData} {d d' : DataMem} {a : BitVec 64} {t : Nat}
    (h : LayAt m d a t) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hA : ∀ j < 32, ¬X (a + BitVec.ofNat 64 j))
    (hB : nT m t ≠ 0 → ∀ i < 8 * nT m t, ¬X (word d (a + BitVec.ofNat 64 8) + BitVec.ofNat 64 i))
    (hk : Kept d d') : LayAt m d' a t := by
  obtain ⟨h0, h16, h24, hz, hnz, hw⟩ := h
  have wd : ∀ o, o + 8 ≤ 32 → word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by rw [← add_ofNat_add]; exact hA _ (by omega)
  have hp : word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8) := wd 8 (by decide)
  have h0' : word d' a = word d a := by
    have := wd 0 (by decide)
    rwa [BitVec.add_zero] at this
  refine ⟨h0'.trans h0, (wd 16 (by decide)).trans h16, (wd 24 (by decide)).trans h24, ?_⟩
  rw [hp]
  generalize word d (a + BitVec.ofNat 64 8) = p at hz hnz hw hB ⊢
  by_cases hn : nT m t = 0
  · exact ⟨hz, fun h => absurd hn h, fun j hj => absurd hj (by omega)⟩
  · obtain ⟨p0, p8, pN, pM, pG, pF⟩ := hnz hn
    refine ⟨hz, fun _ => ⟨p0, p8, pN, pM.of_kept hk, pG, pF⟩, fun j hj => ?_⟩
    rw [hf.word fun i hi => by rw [← add_ofNat_add]; exact hB hn _ (by omega)]
    exact hw j hj

/-- **`Inv` through a change**: the new frame's words given, every change in `Xf`, off the earlier layouts' slots
and blocks. -/
theorem Inv.keep {m d d' : MachineData} {i : Nat} (hI : Inv m i d) (hcf : CallFrame m (B m) (ws m) d')
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hXf : ∀ q, X q → Xf m q)
    (hS : ∀ t < i, ∀ j < 32, ¬X (slot m t + BitVec.ofNat 64 j))
    (hBk : ∀ t < i, nT m t ≠ 0 → ∀ j < 8 * nT m t, ¬X (blkW m d.dmem t + BitVec.ofNat 64 j))
    (hk : Kept d.dmem d'.dmem) : Inv m i d' :=
  ⟨hcf, (hI.fr.trans hf).mono fun q h => h.elim id (hXf q), fun t ht =>
    (hI.lay t ht).keepB hf (hS t ht) (hBk t ht) hk⟩

/-- **A temporary kept** through a change off it and off the earlier layouts' slots, keeping the registry entry. -/
theorem Tmp.keep {m : MachineData} {i : Nat} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Tmp m i d p n)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hS : ∀ t < i, ∀ j < 32, ¬X (slot m t + BitVec.ofNat 64 j))
    (hk : Kept d d') (hl : live d' p = live d p) : Tmp m i d' p n :=
  ⟨h.nw, h.map.of_kept hk, h.g, hl.trans h.lv, h.fresh, fun t ht hn => by
    have e : blkW m d' t = blkW m d t := hf.word fun j hj => by
      rw [slot, ← add_ofNat_add, ← add_ofNat_add]
      have := hS t ht (8 + j) (by omega)
      rwa [slot, ← add_ofNat_add] at this
    rw [e]
    exact h.ap t ht hn⟩

variable [XHostV]

/-- Turn `i`'s head. -/
structure H (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  lt : i < 3
  inv : Inv m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i)
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 32
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 K

/-- Back from `__rust_alloc`: the temporary at RAX. -/
structure AL (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  lt : i < 3
  inv : Inv m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i)
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 32
  r12 : st.data.regs.get64 .r12 = nW m i
  r15 : st.data.regs.get64 .r15 = bpT m i
  n0 : nT m i ≠ 0
  ax : st.data.regs.get64 .rax ≠ 0
  tmp : Tmp m i st.data.dmem (st.data.regs.get64 .rax) (nT m i)

/-- The copy loop's head after `j` words. -/
structure CL (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  lt : i < 3
  jl : j < nT m i
  inv : Inv m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i)
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 32
  r12 : st.data.regs.get64 .r12 = nW m i
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 j
  r15 : st.data.regs.get64 .r15 = bpT m i + BitVec.ofNat 64 (80 * j + 64)
  cap : word st.data.dmem (B m + BitVec.ofNat 64 24) = nW m i
  tmp : Tmp m i st.data.dmem (st.data.regs.get64 .r13) (nT m i)
  cp : ∀ t < j, word st.data.dmem (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * t)) = kap m i t

/-- The temporary's capacity word, and the temporary when it is one. -/
def TmpCap (m : MachineData) (i : Nat) (d : DataMem) (p : BitVec 64) : Prop :=
  (nT m i = 0 ∧ word d (B m + BitVec.ofNat 64 24) = 0) ∨
    (nT m i ≠ 0 ∧ word d (B m + BitVec.ofNat 64 24) = nW m i ∧ Tmp m i d p (nT m i))

/-- At the call to `stack_offsets`: `sizes` in R13, its count in R12. -/
structure MP (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  lt : i < 3
  inv : Inv m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i)
  rbx : st.data.regs.get64 .rbx = B m + BitVec.ofNat 64 32
  r12 : st.data.regs.get64 .r12 = nW m i
  cap : TmpCap m i st.data.dmem (st.data.regs.get64 .r13)
  cp : nT m i ≠ 0 → ∀ t < nT m i, word st.data.dmem (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * t)) = kap m i t

/-- Back from `stack_offsets`: its output at `B + 32`. -/
structure MS (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 57)
  lt : i < 3
  inv : Inv m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i)
  out : LayAt m st.data.dmem (B m + BitVec.ofNat 64 32) i
  cap : TmpCap m i st.data.dmem (st.data.regs.get64 .r13)
  oap : nT m i ≠ 0 → Apart (st.data.regs.get64 .r13) (8 * nT m i)
    (word st.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8)) (8 * nT m i)

/-- Before the stores: the output in R15, R12, RBX, RCX. -/
structure ST (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 67)
  lt : i < 3
  inv : Inv m i st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i
  r14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i)
  out : LayAt m st.data.dmem (B m + BitVec.ofNat 64 32) i
  r15 : st.data.regs.get64 .r15 = word st.data.dmem (B m + BitVec.ofNat 64 32)
  r12 : st.data.regs.get64 .r12 = word st.data.dmem (B m + BitVec.ofNat 64 40)
  rbx : st.data.regs.get64 .rbx = word st.data.dmem (B m + BitVec.ofNat 64 48)
  rcx : st.data.regs.get64 .rcx = word st.data.dmem (B m + BitVec.ofNat 64 56)

end

end X86.Pilot.TryMap
