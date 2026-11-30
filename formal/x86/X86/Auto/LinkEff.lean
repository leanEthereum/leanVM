module

public import X86.Auto.LinkDefs
public import X86.Pilot.PBitsMem
public import X86.Pilot.ExecScalarsLinkWr
public import X86.Pilot.ExecScalarsLinkCells
public import X86.Pilot.ExecScalarsLinkModel
public import X86.Pilot.ExecScalarsLinkSpec
public import X86.Pilot.ExecScalarsReadBytes
public import X86.Pilot.PutGrow
public import X86.Cfg.Sim3Own

/-!
# `Mem::link`: the `Mem` from the entry, step by step

`Ef m M d mw`: the `Mem` at `d` an effect from `link`'s entry `m` with its window (`MemEff`), the model's `mw`. It goes
through writes in the window (`Ef.walk`), a callee's effect (`Ef.call`, at the callee's entry `Ef.callAt`), and writes
in place: the chains' and edges' lengths, a page, the chains' and edges' blocks (`Ef.wr`, the decoded `Mem` then
`memOf`).
-/

namespace X86.Auto.Link

open X86 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.Put X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr

@[expose] public section

variable [AllocModel]

theorem LinkAt.memAt {m : MachineData} {M : BitVec 64} (h : LinkAt m M) : MemAt lStk m M :=
  ⟨h.stk, h.inv, h.hMap, h.hNw, h.hW, h.hG, h.win, h.hdr, h.al⟩

/-- The `Mem` at `M` at `d`: an effect from the entry `m` with `link`'s window, the model's `mw`. -/
def Ef (m : MachineData) (M : BitVec 64) (d : MachineData) (mw : MemW) : Prop := MemEff m.dmem d.dmem M (Link.Win m) mw

section
variable {m : MachineData} {M : BitVec 64} (hM : MemAt lStk m M)
include hM

/-- **Writes in the window.** -/
theorem Ef.walk {d d' : MachineData} {mw : MemW} (he : Ef m M d mw) {Y : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem Y) (hY : ∀ q, Y q → Link.Win m q) (hk : Kept d.dmem d'.dmem) : Ef m M d' mw :=
  hM.walk he hf hY hk

/-- **A callee's entry facts**, its RSP the frame's (96 bytes below the entry's). -/
theorem Ef.memAt {d : MachineData} {mw : MemW} (he : Ef m M d mw) (hdf : d.df = m.df)
    (hr : rspOf d = rspOf m - BitVec.ofNat 64 96) : MemAt (cStk - 8) d M :=
  hM.sub he hdf hr (by unfold lStk fsz cStk; omega) (by decide)

theorem Ef.callAt {d : MachineData} {mw : MemW} (he : Ef m M d mw) (hdf : d.df = m.df)
    (hr : rspOf d = rspOf m - BitVec.ofNat 64 96) : MemCallAt d M :=
  (Ef.memAt hM he hdf hr).toCall

/-- **A callee's effect**, from its entry at the frame. -/
theorem Ef.call {d1 d2 : MachineData} {mw mw' : MemW} (he : Ef m M d1 mw)
    (hr : rspOf d1 = rspOf m - BitVec.ofNat 64 96)
    (h2 : MemEff d1.dmem d2.dmem M (X86.Pilot.ExecScalarsMemSpec.Win d1) mw') : Ef m M d2 mw' :=
  memEff_trans he h2 fun q hq => hM.winSub hr (n' := cStk - 8) (by unfold lStk fsz cStk; omega)
    (by rw [winN_call]; exact hq)

/-- A byte of the window is no byte of the `Mem`'s blocks at an effect from the entry. -/
theorem Ef.winOut {d : MachineData} {mw : MemW} (he : Ef m M d mw) {q : BitVec 64} (hq : Link.Win m q) :
    ¬InMem d.dmem M q := fun ⟨b, hb, hin⟩ => by
  obtain ⟨hk, e⟩ := inRange_eq hin
  rcases he.new b hb _ hk with h | h
  · rw [e] at h
    exact hM.notMemQ hq h
  · rw [e] at h
    have := hM.winSome hq
    rw [h] at this
    exact absurd this (by decide)

/-- The `Mem`'s blocks at an effect from the entry are apart from the header. -/
theorem Ef.hdr {d : MachineData} {mw : MemW} (he : Ef m M d mw) :
    ∀ b ∈ memBlocks d.dmem M, b.2 ≠ 0 → Apart b.1 b.2 M 144 := fun b hb h0 =>
  frold_apart (he.new b hb) (he.inv.own b hb h0).2 (Nat.pos_of_ne_zero h0) (by decide) hM.hMap hM.hNw
    fun q hq hin => by
      obtain ⟨hk', e⟩ := inRange_eq hin
      exact hM.hdrNotMem hk' (by rw [e]; exact hq)

/-- **Writes in place**: within the window, the chains' and edges' lengths (within their capacities), the pages, the
chains' and edges' blocks. -/
theorem Ef.wrIn {d d' : MachineData} {mw : MemW} (he : Ef m M d mw)
    (hf : SameOutside d.dmem d'.dmem fun q => Link.Win m q ∨ WrM d.dmem M q)
    (hk : Kept d.dmem d'.dmem)
    (lc : lenAt d'.dmem (at' M 56) ≤ capAt d.dmem (at' M 56))
    (le : lenAt d'.dmem (at' M 80) ≤ capAt d.dmem (at' M 80)) :
    WrIn d.dmem d'.dmem M (Link.Win m) := by
  have hI := he.inv
  have hreg : ∀ i < size, d'.dmem.get? (base + BitVec.ofNat 64 i) = d.dmem.get? (base + BitVec.ofNat 64 i) :=
    fun i hi => hf _ fun h => by
      have hq := inRange_add base_nw hi
      rcases h with h | h | h | h | h | h
      · exact not_inRange_of_apart (apart_symm hM.stk.wG) base_nw hM.stk.wNw hi h
      · exact not_inRange_of_apart (apart_symm hM.hG) base_nw hM.hNw hi (inRange_sub hM.hNw (by decide) h)
      · exact not_inRange_of_apart (apart_symm hM.hG) base_nw hM.hNw hi (inRange_sub hM.hNw (by decide) h)
      · obtain ⟨j, hj, h⟩ := h
        have hb := List.mem_of_getElem? (mb_pg (d := d.dmem) (M := M) hj)
        exact not_inRange_of_apart (apart_symm (hI.gh _ hb (by simp))) base_nw
          (hI.own _ hb (by simp)).2 hi h
      · have hb := List.mem_of_getElem? (mb_ch d.dmem M)
        exact not_inRange_of_apart (apart_symm (hI.gh _ hb (ne0 h))) base_nw (hI.own _ hb (ne0 h)).2 hi h
      · have hb := List.mem_of_getElem? (mb_ed d.dmem M)
        exact not_inRange_of_apart (apart_symm (hI.gh _ hb (ne0 h))) base_nw (hI.own _ hb (ne0 h)).2 hi h
  exact ⟨hI, hM.hNw, Ef.hdr hM he, hf.mono fun q h => h.elim .inr .inl,
    fun q hq => ⟨fun h => X86.Cfg.not_in_apart hM.hNw hM.stk.wNw hM.hW h hq, Ef.winOut hM he hq⟩, hk,
    fun q => congrFun (AllocModel.live_congr hreg) q, lc, le⟩

omit hM in
/-- `Ef` through writes in place, the decoded `Mem` `memOf`. -/
theorem Ef.wr {d d' : MachineData} {mw : MemW} (he : Ef m M d mw) (hW : WrIn d.dmem d'.dmem M (Link.Win m)) :
    Ef m M d' (memOf d'.dmem M) :=
  memEff_trans he (hW.eff rfl) fun _ h => h

/-- A byte of a block of the `Mem` at an effect from the entry is outside the window and the header. -/
theorem Ef.blkOut {d : MachineData} {mw : MemW} (he : Ef m M d mw) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks d.dmem M) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬Link.Win m q ∧ ¬InRange M 144 q :=
  ⟨fun h => Ef.winOut hM he h ⟨b, hb, hq⟩, fun h => nin (Ef.hdr hM he b hb (ne0 hq))
    (he.inv.own b hb (ne0 hq)).2 hM.hNw hq h⟩


/-- The `Mem` with its chains (`o = 56`) or edges (`o = 80`) set. -/
def setV (o : Nat) (mw : MemW) (f : Nat → Nat × Nat) (n : Nat) : MemW :=
  if o = 56 then { mw with chains := f, nch := n } else { mw with edges := f, ned := n }

/-- The chains (`o = 56`) or the edges. -/
def vecOf (o : Nat) (mw : MemW) : Nat → Nat × Nat := if o = 56 then mw.chains else mw.edges

/-- **Slot `i` of the chains or edges written**, within their capacity, and their length to `max len (i + 1)`, with
writes in the window: the decoded `Mem` the model's with the slot's pair. -/
theorem Ef.vec {d d' : MachineData} {mw : MemW} (he : Ef m M d mw) {o i : Nat} (ho : o = 56 ∨ o = 80)
    (hi : i ≤ lenAt d.dmem (at' M o)) (hic : i < capAt d.dmem (at' M o))
    (hf : SameOutside d.dmem d'.dmem fun q => Link.Win m q ∨
      InRange (ptrAt d.dmem (at' M o) + BitVec.ofNat 64 (8 * i)) 8 q ∨
      InRange (at' M (o + 16)) 8 q)
    (hk : Kept d.dmem d'.dmem)
    (hn : lenAt d'.dmem (at' M o) = max (lenAt d.dmem (at' M o)) (i + 1)) :
    Ef m M d' (setV o mw (upd (vecOf o mw) i
      (u32 d'.dmem (at' (ptrAt d.dmem (at' M o)) (8 * i)),
        u32 d'.dmem (at' (ptrAt d.dmem (at' M o)) (8 * i + 4))))
      (lenAt d'.dmem (at' M o))) := by
  have hI := he.inv
  have hdec := he.dec
  have hNw := hM.hNw
  have hvec : VecAt d.dmem (at' M o) 8 := by
    rcases ho with rfl | rfl
    · exact hI.chains
    · exact hI.edges
  have hle := hvec.le
  have hc0 : capAt d.dmem (at' M o) ≠ 0 := by omega
  obtain ⟨-, -, -, vN, -, -⟩ := hvec.own hc0
  generalize hP : ptrAt d.dmem (at' M o) = P at *
  generalize hC : capAt d.dmem (at' M o) = C at *
  have vN' := vN
  unfold NoWrap at vN'
  -- this vector's block and its index among the `Mem`'s blocks
  have hkb : ∃ kb, (memBlocks d.dmem M)[lenAt d.dmem M + kb]? = some (P, C * 8) ∧ (kb = 2 ∨ kb = 3) ∧
      (o = 56 → kb = 2) ∧ (o = 80 → kb = 3) := by
    have hv : vblk d.dmem (at' M o) 8 = (P, C * 8) := by
      unfold vblk blkAt
      rw [hP, hC]
      simp only [show C ≠ 0 by omega, ↓reduceIte]
    rcases ho with rfl | rfl
    · exact ⟨2, by rw [← hv]; exact mb_ch _ _, .inl rfl, fun _ => rfl, fun h => absurd h (by decide)⟩
    · exact ⟨3, by rw [← hv]; exact mb_ed _ _, .inr rfl, fun h => absurd h (by decide), fun _ => rfl⟩
  obtain ⟨kb, hkb, hk23, hk56, hk80⟩ := hkb
  have hbm := List.mem_of_getElem? hkb
  -- a byte of the slot is a byte of the block
  have hsN : (P + BitVec.ofNat 64 (8 * i)).toNat = P.toNat + 8 * i := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hsl : ∀ q, InRange (P + BitVec.ofNat 64 (8 * i)) 8 q → InRange P (C * 8) q := fun q hq => by
    rw [X86.Sym.inRange_iff (by rw [hsN]; omega), hsN] at hq
    rw [X86.Sym.inRange_iff vN']
    omega
  -- a byte of the header but the length word is no write
  have hlw : ∀ q, InRange (at' M (o + 16)) 8 q → InRange M 144 q := fun q hq =>
    inRange_sub hNw (by rcases ho with rfl | rfl <;> decide) hq
  have hYblk : ∀ {b : BitVec 64 × Nat} {j : Nat}, (memBlocks d.dmem M)[j]? = some b → j ≠ lenAt d.dmem M + kb →
      ∀ q, InRange b.1 b.2 q → d'.dmem.get? q = d.dmem.get? q := fun {b} {j} hb hj q hq => hf _ fun h => by
    have hout := Ef.blkOut hM he (List.mem_of_getElem? hb) hq
    rcases h with h | h | h
    · exact hout.1 h
    · exact mb_disj hI hj hb hkb hq (hsl q h)
    · exact hout.2 (hlw q h)
  have hhdr : ∀ q, InRange M 144 q → ¬InRange (at' M (o + 16)) 8 q → d'.dmem.get? q = d.dmem.get? q :=
    fun q hq hn' => hf _ fun h => by
      rcases h with h | h | h
      · exact X86.Cfg.not_in_apart hNw hM.stk.wNw hM.hW hq h
      · exact (Ef.blkOut hM he hbm (hsl q h)).2 hq
      · exact hn' h
  -- header words but the length word, the blocks but this one, this vector's other slots: kept
  have hM144 := hNw
  unfold NoWrap at hM144
  have hatN : ∀ w, w < 144 → (at' M w).toNat = M.toNat + w := fun w hw => by
    unfold at'
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
  have hdrN : ∀ {w j : Nat}, w + j < 144 → (at' M w + BitVec.ofNat 64 j).toNat = M.toNat + (w + j) := fun h => by
    rw [X86.Sym.toNat_add_ofNat _ _ (by rw [hatN _ (by omega)]; omega), hatN _ (by omega)]
    omega
  have hlwN : (at' M (o + 16)).toNat = M.toNat + (o + 16) := hatN _ (by rcases ho with rfl | rfl <;> omega)
  have hdrAg : ∀ w, w + 8 ≤ 144 → (w + 8 ≤ o + 16 ∨ o + 24 ≤ w) → Agree d.dmem d'.dmem (at' M w) 8 :=
    fun w hw hd j hj => hhdr _ (by rw [X86.Sym.inRange_iff hNw, hdrN (by omega)]; omega) (by
      rw [X86.Sym.inRange_iff (by rw [hlwN]; rcases ho with rfl | rfl <;> omega), hlwN, hdrN (by omega)]
      omega)
  have hblkAg : ∀ {b : BitVec 64 × Nat} {j : Nat}, (memBlocks d.dmem M)[j]? = some b →
      j ≠ lenAt d.dmem M + kb →
      ∀ n, n ≤ b.2 → Agree d.dmem d'.dmem b.1 n := fun {b} {j} hb hj n hn t ht =>
    hYblk hb hj _ (inRange_add (hI.own b (List.mem_of_getElem? hb) (by omega)).2 (by omega))
  have hslotK : ∀ j < C, j ≠ i → Agree d.dmem d'.dmem (at' P (8 * j)) 8 := fun j hj hji t ht => hf _ fun h => by
    have hq : InRange P (C * 8) (at' P (8 * j) + BitVec.ofNat 64 t) := by
      rw [X86.Sym.inRange_iff vN']
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have hout := Ef.blkOut hM he hbm hq
    rcases h with h | h | h
    · exact hout.1 h
    · rw [X86.Sym.inRange_iff (by rw [hsN]; omega), hsN] at h
      unfold at' at h
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
      omega
    · exact hout.2 (hlw _ h)
  have hlen' : lenAt d'.dmem (at' M o) ≤ C := by rw [hn]; omega
  have hW : WrIn d.dmem d'.dmem M (Link.Win m) := by
    refine Ef.wrIn hM he (hf.mono fun q h => ?_) hk ?_ ?_
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr ?_
        have hq := hsl q h
        have hv : vblk d.dmem (at' M o) 8 = (P, C * 8) := by
          unfold vblk blkAt
          rw [hP, hC]
          simp only [show C ≠ 0 by omega, ↓reduceIte]
        rcases ho with rfl | rfl
        · exact .inr (.inr (.inr (.inl (by rw [hv]; exact hq))))
        · exact .inr (.inr (.inr (.inr (by rw [hv]; exact hq))))
      · rcases ho with rfl | rfl
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
    · rcases ho with rfl | rfl
      · rw [← hC] at hlen'
        exact hlen'
      · have e := (hdrAg 72 (by decide) (.inl (by decide))).wd (Nat.le_refl 8)
        have : lenAt d'.dmem (at' M 56) = lenAt d.dmem (at' M 56) := by
          unfold lenAt
          rw [show at' M 56 + BitVec.ofNat 64 16 = at' M 72 from at_add M 56 16, e]
        rw [this]
        exact hI.chains.le
    · rcases ho with rfl | rfl
      · have e := (hdrAg 96 (by decide) (.inr (by decide))).wd (Nat.le_refl 8)
        have : lenAt d'.dmem (at' M 80) = lenAt d.dmem (at' M 80) := by
          unfold lenAt
          rw [show at' M 80 + BitVec.ofNat 64 16 = at' M 96 from at_add M 80 16, e]
        rw [this]
        exact hI.edges.le
      · rw [← hC] at hlen'
        exact hlen'
  have hpg : ∀ j < lenAt d.dmem M, Agree d.dmem d'.dmem (pptr d.dmem M j) 1572864 := fun j hj =>
    hblkAg (mb_pg hj) (by omega) _ (Nat.le_refl _)
  have hoth : ∀ {o' kb'}, (memBlocks d.dmem M)[lenAt d.dmem M + kb']? = some (vblk d.dmem (at' M o') 8) →
      kb' ≠ kb → VecAt d.dmem (at' M o') 8 →
      Agree d.dmem d'.dmem (ptrAt d.dmem (at' M o')) (8 * lenAt d.dmem (at' M o')) := fun hb hne hv =>
    hblkAg hb (by omega) _ (by
      have := hv.le
      show _ ≤ blkAt _ _ _
      unfold blkAt
      split <;> omega)
  have hsk : ∀ j < lenAt d.dmem (at' M o), j ≠ i → Agree d.dmem d'.dmem (at' P (8 * j)) 8 := fun j hj hji =>
    hslotK j (by omega) hji
  have hE := Ef.wr he hW
  suffices hd : memOf d'.dmem M = setV o mw (upd (vecOf o mw) i
      (u32 d'.dmem (at' P (8 * i)), u32 d'.dmem (at' P (8 * i + 4)))) (lenAt d'.dmem (at' M o)) by
    rw [← hd]
    exact hE
  rw [hW.dec, cellW_keep hpg, ← hdec]
  rcases ho with rfl | rfl
  · have hl80 : lenAt d'.dmem (at' M 80) = lenAt d.dmem (at' M 80) := by
      unfold lenAt
      rw [show at' M 80 + BitVec.ofNat 64 16 = at' M 96 from at_add M 80 16,
        (hdrAg 96 (by decide) (.inr (by decide))).wd (Nat.le_refl 8)]
    have hch := pairAt_upd (d := d.dmem) (d' := d'.dmem) (p := P) (v := (u32 d'.dmem (at' P (8 * i)),
      u32 d'.dmem (at' P (8 * i + 4)))) hn hi hsk rfl
    rw [hP, hch, hl80, funext (pairAt_congr (hoth (mb_ed _ _) (by omega) hI.edges))]
    subst hP
    rfl
  · have hl56 : lenAt d'.dmem (at' M 56) = lenAt d.dmem (at' M 56) := by
      unfold lenAt
      rw [show at' M 56 + BitVec.ofNat 64 16 = at' M 72 from at_add M 56 16,
        (hdrAg 72 (by decide) (.inl (by decide))).wd (Nat.le_refl 8)]
    have hch := pairAt_upd (d := d.dmem) (d' := d'.dmem) (p := P) (v := (u32 d'.dmem (at' P (8 * i)),
      u32 d'.dmem (at' P (8 * i + 4)))) hn hi hsk rfl
    rw [hP, hch, hl56, funext (pairAt_congr (hoth (mb_ch _ _) (by omega) hI.chains))]
    subst hP
    rfl


/-- **Cell `x`'s state byte written `1`**, with writes in the window. -/
theorem Ef.st {d d' : MachineData} {mw : MemW} (he : Ef m M d mw) {x : Nat}
    (hx : x / 65536 < lenAt d.dmem M)
    (hf : SameOutside d.dmem d'.dmem fun q => Link.Win m q ∨
      InRange (cellAddr d.dmem M x + BitVec.ofNat 64 20) 1 q)
    (hk : Kept d.dmem d'.dmem) (hv : wordN d'.dmem (at' (cellAddr d.dmem M x) 20) 1 = BitVec.ofNat 64 1) :
    Ef m M d' { mw with cell := upd mw.cell x { mw.cell x with st := 1 } } := by
  have hI := he.inv
  have hdec := he.dec
  have hNw := hM.hNw
  have hpgm := List.mem_of_getElem? (mb_pg hx)
  obtain ⟨-, -, -, pn, -, -, -⟩ := hI.pages.own _ hx
  have hcb : ∀ q, InRange (cellAddr d.dmem M x + BitVec.ofNat 64 20) 1 q →
      InRange (pptr d.dmem M (x / 65536)) 1572864 q := fun q hq => by
    rw [cell_add] at hq
    have := Nat.mod_lt x (show 65536 > 0 by decide)
    unfold NoWrap at pn
    rw [inRange_add_iff (by omega)] at hq
    rw [X86.Sym.inRange_iff pn]
    omega
  have hYblk : ∀ {b : BitVec 64 × Nat} {j : Nat}, (memBlocks d.dmem M)[j]? = some b → j ≠ x / 65536 →
      ∀ q, InRange b.1 b.2 q → d'.dmem.get? q = d.dmem.get? q := fun {b} {j} hb hj q hq => hf _ fun h => by
    rcases h with h | h
    · exact (Ef.blkOut hM he (List.mem_of_getElem? hb) hq).1 h
    · exact mb_disj hI hj hb (mb_pg hx) hq (hcb q h)
  have hhdr : Agree d.dmem d'.dmem M 144 := fun i hi => hf _ fun h => by
    rcases h with h | h
    · exact X86.Cfg.not_in_apart hNw hM.stk.wNw hM.hW (inRange_add hNw hi) h
    · exact (Ef.blkOut hM he hpgm (hcb _ h)).2 (inRange_add hNw hi)
  have hl : ∀ o, o + 24 ≤ 144 → lenAt d'.dmem (at' M o) = lenAt d.dmem (at' M o) := fun o ho => len_eq hhdr ho
  have hW : WrIn d.dmem d'.dmem M (Link.Win m) := by
    refine Ef.wrIn hM he (hf.mono fun q h => ?_) hk ?_ ?_
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr (.inl (cell_pg hI.pages hx (by decide) h))))
    · rw [hl 56 (by decide)]; exact hI.chains.le
    · rw [hl 80 (by decide)]; exact hI.edges.le
  have hE := Ef.wr he hW
  have hvec : ∀ {o kb}, (memBlocks d.dmem M)[lenAt d.dmem M + kb]? = some (vblk d.dmem (at' M o) 8) →
      VecAt d.dmem (at' M o) 8 →
      Agree d.dmem d'.dmem (ptrAt d.dmem (at' M o)) (8 * lenAt d.dmem (at' M o)) := fun hb hv t ht =>
    hYblk hb (by omega) _ (inRange_add (hI.own _ (List.mem_of_getElem? hb) (by
      have := hv.le
      show blkAt _ _ _ ≠ 0
      unfold blkAt
      split <;> omega)).2 (by
      have := hv.le
      show _ < blkAt _ _ _
      unfold blkAt
      split <;> omega))
  have hcw := cellW_st (v := 1) hx (fun j hj i hi hne => by
    by_cases hjx : j = x / 65536
    · subst hjx
      refine hf _ fun h => ?_
      rcases h with h | h
      · exact (Ef.blkOut hM he hpgm (inRange_add pn hi)).1 h
      · rw [cell_add] at h
        have := Nat.mod_lt x (show 65536 > 0 by decide)
        unfold NoWrap at pn
        rw [inRange_add_iff (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
        omega
    · exact hYblk (mb_pg hj) hjx _ (inRange_add (hI.pages.own j hj).2.2.2.1 hi)) hv (by decide)
  suffices hd : memOf d'.dmem M = { mw with cell := upd mw.cell x { mw.cell x with st := 1 } } by
    rw [← hd]
    exact hE
  rw [hW.dec, hcw, hl 56 (by decide), hl 80 (by decide), funext (pairAt_congr (hvec (mb_ch _ _) hI.chains)),
    funext (pairAt_congr (hvec (mb_ed _ _) hI.edges)), ← hdec]
  rfl

end

end

end X86.Auto.Link
