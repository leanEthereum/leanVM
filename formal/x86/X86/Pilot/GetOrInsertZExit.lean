module

public import X86.Pilot.GetOrInsertZTurn

/-!
# `cpu::hints::WordMap::get_or_insert`'s zeroing loop, the exit

`wZ`'s exit after the last slot: every tag zero, the header `cap = n` the new size and `ptr` the new block, the
rehash loop's state with no slot put back (`RC 0`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The exit's writes: four ranges of the frame, the header's first 24 bytes, slot `i`'s tag. -/
def XZ (m : MachineData) (Q : BitVec 64) (i : Nat) (q : BitVec 64) : Prop :=
  ((G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 32) ∨
    ((G m).toNat + 40 ≤ q.toNat ∧ q.toNat < (G m).toNat + 48) ∨
    ((G m).toNat + 56 ≤ q.toNat ∧ q.toNat < (G m).toNat + 72) ∨
    ((G m).toNat + 96 ≤ q.toNat ∧ q.toNat < (G m).toNat + 120) ∨
    ((selfOf m).toNat ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 24) ∨
    (Q.toNat + 24 * i ≤ q.toNat ∧ q.toNat < Q.toNat + 24 * i + 8)

omit [XHostV] in
theorem XZ_G {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {i : Nat} (hi : i < szOf m) {o w : Nat}
    (ho : o + w ≤ 176) (hw : o + w ≤ 24 ∨ 120 ≤ o ∨ (32 ≤ o ∧ o + w ≤ 40) ∨ (48 ≤ o ∧ o + w ≤ 56) ∨
      (72 ≤ o ∧ o + w ≤ 96)) {j : Nat} (hj : j < w) :
    ¬XZ m Q i (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have qW := N.qW
  have hW := N.hW
  have ha : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (G m).toNat + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  unfold XZ
  rw [ha]
  omega

omit [XHostV] in
theorem XZ_base {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {i : Nat} (hi : i < szOf m) {j : Nat}
    (hj : j < size) : ¬XZ m Q i (base + BitVec.ofNat 64 j) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have kG := N.kG
  have hG := N.hG
  have qG := N.qG
  have bnw := N.bnw
  unfold XZ
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem XZ_slot {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {i j b : Nat} (hj : j < szOf m) (hji : j ≠ i)
    (hb : b < 24) : ¬XZ m Q i (Q + BitVec.ofNat 64 (24 * j + b)) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have qW := N.qW
  have qh := N.qh
  have qnw := N.qnw
  unfold XZ
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

omit [XHostV] in
theorem XZ_H {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {i : Nat} (hi : i < szOf m) {j : Nat} (hj : j < 8) :
    ¬XZ m Q i (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have hW := N.hW
  have qh := N.qh
  have hnw := N.hnw
  have ha : (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j).toNat = (selfOf m).toNat + 24 + j := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  unfold XZ
  rw [ha]
  omega

/-- **The exit**: `RC 0` after the last slot. -/
theorem zExit {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {st : MachineState}
    (hZ : ZH k m Q i st) (hlast : i + 1 = szOf m) {st' : MachineState}
    (hm' : Match (EZ m Q i st.data) wZ.S1 st'.data) : RC m Q 0 st'.data := by
  have N := nq_of hpre hZ.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hi := hZ.lt
  have qnw := N.qnw
  have qW := N.qW
  have qG := N.qG
  have qh := N.qh
  have hW := N.hW
  have hG := N.hG
  have hnw := N.hnw
  have bnw := N.bnw
  have kG := N.kG
  have hqi : (Q + BitVec.ofNat 64 (24 * i)).toNat = Q.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hwf := EZ_wf hpre hZ
  ok_split wZ_ok with z1 z2 z3 z4 z5 z6 z7 z8 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16
  have hf : SameOutside st.data.dmem st'.data.dmem (XZ m Q i) :=
    (hm'.sameOutside_within hwf y15).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      unfold XZ
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb) <;>
        dsimp only at h1 h2
      · exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
      · exact .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))
      · rw [hqi] at h1 h2
        exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
  have hk' := hm'.kept hwf
  have hm0 := (stk hpre hZ.cf.kept (b := G m) (n := 176) (by omega) (by omega)).1
  have hWG : ∀ o, o + 8 ≤ 176 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym wZ.S1.mem 0 o 8).eval (EZ m Q i st.data) := fun o ho =>
    hm'.word hwf (r := 0) (sz := 176) (by rw [y16]; rfl) rfl ho
  have hWH : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      (loadSym wZ.S1.mem 1 o 8).eval (EZ m Q i st.data) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 32) (by rw [y16]; rfl) rfl ho
  have hLG : ∀ o, o + 8 ≤ 176 → (Sym.load 0 o 8).eval (EZ m Q i st.data) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hm0 ho
  have hLH : ∀ o, o + 8 ≤ 32 → (Sym.load 1 o 8).eval (EZ m Q i st.data) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.hMap.of_kept hZ.cf.kept) ho).trans (hdr_FZ hpre N hZ.frame ho)
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj => XZ_base N hi hj
  have hn := hpre.big
  have hnb : (nW m).toNat ≤ magic := hn
  unfold magic at hnb
  have htag : ∀ j < szOf m, tagAt st'.data.dmem Q j = 0 := fun j hj => by
    rcases Nat.lt_or_ge j i with hj' | hj'
    · rw [tag_congr hf fun b hb => XZ_slot N hj (by omega) hb]
      exact hZ.done j hj'
    · obtain rfl : j = i := by omega
      unfold tagAt
      rw [← add_ofNat_zero (Q + BitVec.ofNat 64 (24 * j)),
        hm'.word hwf (r := 2) (sz := 8) (by rw [y16]; rfl) rfl (by decide), y14]
      rfl
  have hcx : cx24.eval (EZ m Q i st.data) = BitVec.ofNat 64 (24 * nOf m) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (reg st.data .r13) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (reg st.data .r13) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
    rw [hZ.r13]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Width.bits, Nat.reducePow, Nat.reduceMod]
    unfold nOf
    omega
  have e0 := hWH 0 (by decide)
  rw [add_ofNat_zero] at e0
  refine ⟨hZ.gr, Nat.zero_le _, (reg_of hm' y6).trans rfl, (reg_of hm' y2).trans hcx,
    (reg_of hm' y4).trans (hLH 8 (by decide)), (reg_of hm' y3).trans ((hLG 80 (by decide)).trans hZ.w80),
    (reg_of hm' y1).trans hZ.r12, (reg_of hm' y5).trans (eval_ptr rfl 16), ?_,
    (hf.wordN fun j hj => XZ_G N hi (o := 20) (w := 4) (by decide) (by decide) hj).trans hZ.w20,
    by rw [hWG 24 (by decide), y8]; exact hZ.r12,
    (hf.word fun j hj => XZ_G N hi (o := 32) (w := 8) (by decide) (by decide) hj).trans hZ.w32,
    by rw [hWG 40 (by decide), y9]; exact ptr0 rfl,
    (hf.word fun j hj => XZ_G N hi (o := 48) (w := 8) (by decide) (by decide) hj).trans hZ.w48,
    by rw [hWG 56 (by decide), y13, hLH 0 (by decide), add_ofNat_zero]; rfl,
    by rw [hWG 64 (by decide), y7]; exact hcx,
    by rw [e0, y11, hLG 72 (by decide), hZ.w72],
    by rw [hWH 8 (by decide), y10, hLG 80 (by decide), hZ.w80],
    by rw [hWH 16 (by decide), y12]; exact hZ.r12,
    (hf.word fun j hj => XZ_H N hi hj).trans (hdr_FZ hpre N hZ.frame (by decide)), hZ.p0,
    ⟨hZ.fresh.1, hZ.fresh.2.1, hZ.fresh.2.2.1.of_kept hk', hZ.fresh.2.2.2⟩,
    ⟨by rw [hlv]; exact hZ.adds.1, fun q hq => (hlv q).trans (hZ.adds.2 q hq), hZ.adds.3⟩,
    fun j hj => .inl (htag j hj), fun j hj => ?_, (hZ.frame.trans hf).mono fun q hq => ?_⟩
  · refine hZ.cf.walk hm' hwf y15 (r := 0) (sz := 176) rfl rfl fun q hq hne b sz' hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold Apart
      dsimp only
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold Apart
      dsimp only
      rw [hqi]
      omega
  · rw [show rehashT (tOf m) (szOf m) 0 j = none from rfl]
    simp only [view, htag j hj, ↓reduceIte]
  · unfold XZ at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq
    · exact .inr hq
    · exact .inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)))
    · exact .inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)))
    · exact .inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)))
    · exact .inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩)))
    · exact .inl ((inRange_iff hpre.hNw).mpr ⟨by omega, by omega⟩)
    · exact .inr (.inl ((inRange_iff hZ.fresh.1).mpr ⟨by omega, by omega⟩))

end

end

end X86.Pilot.GetOrInsert
