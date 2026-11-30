module

public import X86.Pilot.EqSumsCuts
public import X86.Pilot.EqTabExitKit
public import X86.Cfg.Tac2

/-!
# `multilinear::eq_sums`: the stack's numbers, what calls keep

`geo`: the window and the frame as numbers; `win_part`, `win_apart`: parts of the window. `Lw`: the stack below
`B + 16`, which every callee may write. `fx_keep`: a range the entry maps apart from the stack and the registry is
outside `Fx` and any callee's change. `Bk.keep`, `Bk.apartFx`: a block through a change.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

section
variable [AllocModel]

/-- The numbers of the stack. -/
theorem geo {D : Nat} {m : MachineData} (hs : Stk (fr D) m) :
    stack + fr D ≤ (rspOf m).toNat ∧ (W (fr D) m).toNat = (rspOf m).toNat - (stack + fr D) ∧
      (B m).toNat = (rspOf m).toNat - 328 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h1 := hs.sp
  have h2 := hs.wNw
  obtain ⟨hW, -⟩ := hs.nat
  have e := fr_eq D
  have hB : (B m).toNat = (rspOf m).toNat - 328 := toNat_below (by omega)
  unfold NoWrap at h2
  exact ⟨h1, hW, hB, by omega_only [h1, h2, hW]⟩

/-- A part of the window: mapped in any memory keeping the entry's, not wrapping. -/
theorem win_part {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64}
    {n : Nat} (h1 : (W (fr D) m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨h0, hW, -, -⟩ := geo hs
  exact part_ok hs.wMap hs.wNw hk h1 (by omega_only [h0, hW, h2])

/-- A range apart from the window is apart from a part of it. -/
theorem win_apart {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {a b : BitVec 64} {n k : Nat}
    (ha : Apart a n (W (fr D) m) (stack + fr D + 8)) (h1 : (W (fr D) m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) : Apart a n b k := by
  obtain ⟨h0, hW, -, -⟩ := geo hs
  unfold Apart at ha ⊢
  omega_only [h0, hW, ha, h1, h2]

/-- The frame, return address included. -/
theorem frameM {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 336 ∧ NoWrap (B m) 336 := by
  obtain ⟨h0, hW, hB, h8⟩ := geo hs
  exact win_part hs hk (by omega_only [h0, hW, hB, fr_eq D]) (by omega_only [h0, hB, fr_eq D])

/-- The stack below `B + 16`: every callee's window. -/
def Lw (D : Nat) (m : MachineData) (q : BitVec 64) : Prop := InRange (W (fr D) m) (stack + fr D - 312) q

/-- A byte of `Lw` is a byte of the stack below the return address. -/
theorem lw_fx {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {q : BitVec 64} (h : Lw D m q) :
    InRange (W (fr D) m) (stack + fr D) q := by
  have w0 := hs.wNw
  unfold NoWrap at w0
  unfold Lw at h
  rw [inRange_iff (by omega_only [w0])] at h
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h]

/-- A walk's writes in the frame below the return address lie in the stack below the return address. -/
theorem fr0 {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (fun q => ∃ p ∈ lim, (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2))
    (hl : lim.all (fun q => decide (0 ≤ q.2.1) && decide (q.2.2 ≤ 328)) = true) :
    SameOutside d d' (InRange (W (fr D) m) (stack + fr D)) := by
  obtain ⟨hsp, hW, hB, hr8⟩ := geo hs
  refine hf.mono fun q hq => ?_
  have := inLim hl hq
  rw [inRange_iff (by omega_only [hW, hsp, hr8])]
  omega_only [this, hW, hB, hsp, fr_eq D]

omit [AllocModel] in
/-- A byte not data memory after a `Kept` was not before. -/
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} (h : d'.get? a = none) : d.get? a = none :=
  EqTab.none_of_kept hk h

/-- **A range the entry maps apart from the stack and the registry**: its bytes outside `Fx`, outside `Lw`, the
registry and the bytes not data memory in any memory keeping the entry's. -/
theorem fx_keep {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n)
    (hn : NoWrap a n) (hw : Apart a n (W (fr D) m) (stack + fr D + 8)) (hg : Apart a n base size) {i : Nat}
    (hi : i < n) :
    ¬Fx D m (a + BitVec.ofNat 64 i) ∧ ∀ d : DataMem, Kept m.dmem d →
      ¬(Lw D m (a + BitVec.ofNat 64 i) ∨ InRange base size (a + BitVec.ofNat 64 i) ∨
        d.get? (a + BitVec.ofNat 64 i) = none) := by
  have w0 := hs.wNw
  have nW : ¬InRange (W (fr D) m) (stack + fr D) (a + BitVec.ofNat 64 i) :=
    not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (w0.mono (by omega)) hi
  have nG : ¬InRange base size (a + BitVec.ofNat 64 i) := not_inRange_of_apart hg hn base_nw hi
  have hM := hm i hi
  refine ⟨fun h => ?_, fun d hk h => ?_⟩
  · rcases h with h | h | h
    · exact nW h
    · exact nG h
    · rw [h] at hM; exact absurd hM (by decide)
  · rcases h with h | h | h
    · exact nW (lw_fx hs h)
    · exact nG h
    · have := hk _ hM
      rw [h] at this
      exact absurd this (by decide)

/-- **A block allocated since the entry**: its bytes outside `Lw`, the registry and the bytes not data memory where
it is data memory. -/
theorem Bk.notCh {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hb : Bk m d p n) {i : Nat} (hi : i < n) :
    ¬(Lw D m (p + BitVec.ofNat 64 i) ∨ InRange base size (p + BitVec.ofNat 64 i) ∨
      d.get? (p + BitVec.ofNat 64 i) = none) := by
  have w0 := hs.wNw
  have aW : Apart p n (W (fr D) m) (stack + fr D + 8) :=
    AllocZeroed.fresh_apart hb.fresh (by omega) hs.wMap (by omega) hs.wNw
  rintro (h | h | h)
  · exact not_inRange_of_apart (aW.mono (Nat.le_refl _) (by omega)) hb.fresh.1 (w0.mono (by omega)) hi (lw_fx hs h)
  · exact not_inRange_of_apart hb.fresh.2.2.2 hb.fresh.1 base_nw hi h
  · have := hb.fresh.2.2.1 i hi
    rw [h] at this
    exact absurd this (by decide)

/-- A block's bytes were not data memory at the entry. -/
theorem Bk.none {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Bk m d p n) {i : Nat} (hi : i < n) :
    m.dmem.get? (p + BitVec.ofNat 64 i) = none := hb.fresh.2.1 i hi

/-- **A block through a change** that misses it, keeps data memory and its registry entry. -/
theorem Bk.keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (hb : Bk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Bk m d' p n :=
  ⟨hb.ne, hb.al, ⟨hb.fresh.1, hb.fresh.2.1, hb.fresh.2.2.1.of_kept hk, hb.fresh.2.2.2⟩, hl.trans hb.lv⟩

/-- Two blocks, one allocated when the other was data memory: apart. -/
theorem Bk.apart {m : MachineData} {d d' : DataMem} {p q : BitVec 64} {n k : Nat} (hp : Fresh d d' p n)
    (hn : 0 < n) (hq : Bk m d q k) (hk : 0 < k) : Apart p n q k :=
  AllocZeroed.fresh_apart hp hn hq.fresh.2.2.1 hk hq.fresh.1

omit [AllocModel] in
/-- A word of a range outside a change. -/
theorem word_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {n o : Nat}
    (hx : ∀ i < n, ¬X (a + BitVec.ofNat 64 i)) (ho : o + 8 ≤ n) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hx _ (by omega)

omit [AllocModel] in
/-- A table of a range outside a change. -/
theorem tbl_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {f : Nat → El}
    {N : Nat} (hx : ∀ i < 16 * N, ¬X (a + BitVec.ofNat 64 i)) (ht : TblAt d a f N) : TblAt d' a f N := fun j hj => by
  obtain ⟨e0, e8⟩ := ht j hj
  refine ⟨(word_keep hf hx (o := 16 * j) (by omega)).trans e0, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e8 ⊢
  exact (word_keep hf hx (o := 16 * j + 8) (by omega)).trans e8

omit [AllocModel] in
/-- A 128-bit word of a range outside a change. -/
theorem w128_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {n o : Nat}
    (hx : ∀ i < n, ¬X (a + BitVec.ofNat 64 i)) (ho : o + 16 ≤ n) :
    word128 d' (a + BitVec.ofNat 64 o) = word128 d (a + BitVec.ofNat 64 o) := by
  unfold word128
  rw [word_keep hf hx (o := o) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    word_keep hf hx (o := o + 8) (by omega)]

omit [AllocModel] in
/-- Bytes of a range apart from another, as offsets. -/
theorem apart_off {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k) {i : Nat}
    (hi : i < n) : ¬InRange b k (a + BitVec.ofNat 64 i) := not_inRange_of_apart h ha hb hi

end

end

end X86.Pilot.EqSums
