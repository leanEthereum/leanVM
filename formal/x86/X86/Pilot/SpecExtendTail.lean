module

public import X86.Pilot.SpecExtendDefs
public import X86.Pilot.SpecExtendWalks

/-!
# `Vec<u8>::spec_extend` from a slice: from `memcpy`'s call

`AtMc`: the machine at `memcpy(ptr + len, start, n)`, `n ≠ 0`, room made (`Room`), the frame's words in place.
`fromMc`: `memcpy`, then the walk to the return (`wC`), then the postcondition.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

theorem apart_left {a b : BitVec 64} {n k o w : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hw : o + w ≤ n)
    (hp : 0 < w) : Apart (a + BitVec.ofNat 64 o) w b k := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem apart_in {a W b : BitVec 64} {k N w : Nat} (h : Apart W N a k) (h1 : W.toNat ≤ b.toNat)
    (h2 : b.toNat + w ≤ W.toNat + N) : Apart b w a k := by
  unfold Apart at *
  omega

theorem nw_in {W b : BitVec 64} {N w : Nat} (h : NoWrap W N) (h2 : b.toNat + w ≤ W.toNat + N) : NoWrap b w := by
  unfold NoWrap at *
  omega

theorem ofNat_add_toNat (a b : BitVec 64) : BitVec.ofNat 64 (a.toNat + b.toNat) = b + a := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [AllocModel]

/-- A range apart from the old buffer misses it. -/
theorem not_old {m : MachineData} (h : Pre m) {a : BitVec 64} {k : Nat} (ha : NoWrap a k)
    (hA : capOf m ≠ 0 → Apart a k (ptrOf m) (capOf m * 1)) : ∀ i < k, ¬Old m (a + BitVec.ofNat 64 i) := by
  intro i hi hx
  unfold Old oszW at hx
  by_cases hc : capOf m = 0
  · rw [show capW m.dmem (selfOf m) = 0 from hc] at hx
    exact absurd hx (Nat.not_lt_zero _)
  · have hc' : capW m.dmem (selfOf m) ≠ 0 := hc
    simp only [hc', ↓reduceIte] at hx
    obtain ⟨-, -, -, hnw, -, -, -⟩ := h.hdr.own hc
    exact not_inRange_of_apart (hA hc) ha hnw hi hx

/-- A part of the window misses the old buffer. -/
theorem win_not_old {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (WS m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (WS m).toNat + (stack + 256)) : ∀ i < k, ¬Old m (b + BitVec.ofNat 64 i) := by
  refine not_old h (nw_in h.wNw h2) fun hc => ?_
  obtain ⟨-, -, -, -, -, hap, -⟩ := h.hdr.own hc
  exact apart_in hap.symm h1 h2

variable [XHostV]

/-- At `memcpy`'s call: `n ≠ 0`, room made. -/
structure AtMc (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 23)
  n0 : nOf m ≠ 0
  rsp : rspOf st.data = F m
  rdi : reg st.data .rdi = ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (lenOf m)
  rsi : reg st.data .rsi = srcOf m
  rdx : reg st.data .rdx = nB m
  rbx : reg st.data .rbx = selfOf m
  r12 : reg st.data .r12 = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  r14 : reg st.data .r14 = nB m
  rbp : reg st.data .rbp = reg m .rbp
  r13 : reg st.data .r13 = reg m .r13
  room : Room 1 (nOf m) m.dmem st.data.dmem (selfOf m)
  len : word st.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16)
  frame : SameOutside m.dmem st.data.dmem (Chg m st.data.dmem)
  words : WordsAt st.data.dmem (F m) (ws m)
  data : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome
  df : st.data.df = false

/-- The facts `fromMc` needs at the call, as numbers and apartness. -/
structure McGeo (m : MachineData) (d : DataMem) : Prop where
  c0 : capW d (selfOf m) * 1 ≠ 0
  le : lenOf m + nOf m ≤ capW d (selfOf m) * 1
  pNw : NoWrap (ptrW d (selfOf m)) (capW d (selfOf m) * 1)
  pMap : Mapped d (ptrW d (selfOf m)) (capW d (selfOf m) * 1)
  pG : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 1) base size
  pB : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 1) (srcOf m) (nOf m)
  pW : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 1) (WS m) (stack + 256)
  pS : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 1) (selfOf m) 24

theorem mcGeo {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtMc k m st) :
    McGeo m st.data.dmem := by
  have hr := hA.room.room
  have hn := hA.n0
  have hc : capW st.data.dmem (selfOf m) ≠ 0 := by intro h0; rw [h0] at hr; omega
  obtain ⟨-, hnw, hmp, hg, -⟩ := hA.room.buf hc
  have hpos : 0 < capW st.data.dmem (selfOf m) * 1 := by omega
  have hw := h.wNw
  have hs := h.hdr.sNw
  refine ⟨by omega, by unfold lenOf; omega, hnw, hmp, hg,
    hA.room.apart h.bMap h.bNw (by omega) hpos (not_old h h.bNw h.bO),
    hA.room.apart h.wMap h.wNw (by omega) hpos (win_not_old h (Nat.le_refl _) (Nat.le_refl _)),
    hA.room.apart h.hdr.sMap h.hdr.sNw (by omega) hpos (not_old h h.hdr.sNw fun hc => ?_)⟩
  obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
  exact hap.symm

omit [XHostV] in
/-- The window's numbers. -/
theorem fz {m : MachineData} (h : Pre m) :
    (F m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 88 ∧ (WS m).toNat = (rspOf m).toNat - (stack + 248) ∧
      (F m).toNat = (rspOf m).toNat - 48 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ stack + 248 ≤ (rspOf m).toNat := by
  obtain ⟨hW, hF, hE⟩ := geo h
  have := h.sp
  exact ⟨by rw [toNat_below (by omega)]; omega, hW, hF, hE, this⟩

theorem mcPre {k : Nat} {m : MachineData} (h : Pre m) {st : MachineState} (hA : AtMc k m st) :
    Memcpy.Pre st.data := by
  have g := mcGeo h hA
  obtain ⟨hZ, hW, hF, hE, hsp⟩ := fz h
  have hn : 0 < nOf m := Nat.pos_of_ne_zero hA.n0
  have hz : Memcpy.zone st.data = F m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hA.rsp]
  have hd : Memcpy.dst st.data = ptrW st.data.dmem (selfOf m) + BitVec.ofNat 64 (lenOf m) := hA.rdi
  have hs : Memcpy.src st.data = srcOf m := hA.rsi
  have hl : Memcpy.len st.data = nOf m := by unfold Memcpy.len; rw [hA.rdx]; rfl
  have hZW1 : (WS m).toNat ≤ (F m - BitVec.ofNat 64 40).toNat := by omega
  have hZW2 : (F m - BitVec.ofNat 64 40).toNat + 48 ≤ (WS m).toNat + (stack + 256) := by omega
  have hal := h.al
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA.df⟩
  · rw [hd, hl]; exact g.pMap.shift g.le
  · rw [hd, hl]; exact g.pNw.shift g.le hn
  · rw [hs, hl]
    exact fun i hi => hA.data _ (not_old h h.bNw h.bO i hi) (h.bMap i hi)
  · rw [hs, hl]; exact h.bNw
  · rw [hd, hs, hl]; exact apart_left g.pB g.pNw g.le hn
  · rw [hz]
    exact fun i hi => hA.data _ (win_not_old h hZW1 hZW2 i hi) (mapped_sub h.wMap h.wNw hZW1 hZW2 i hi)
  · rw [hz]; exact nw_in h.wNw hZW2
  · rw [hd, hl, hz]; exact apart_left (apart_in g.pW.symm hZW1 hZW2).symm g.pNw g.le hn
  · rw [hs, hl, hz]; exact (apart_in h.bW.symm hZW1 hZW2).symm
  · rw [hA.rsp, hF]; omega

end

end

end X86.Pilot.SpecExtend
