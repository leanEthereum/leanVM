module

public import X86.Pilot.FvPHdPg2
public import X86.Pilot.FvPHdCnt

/-!
# `leanvm_fv_prove`'s guest: `Reader::fill` at the reader at 10608

The model's `wordsR n` on the bytes left (`words_run`, `words_none`, `words_get`); `fill_pre`: `ReaderFill.Pre` at a
call with the reader at 10608 and the output in the frame; `fill_out`: after it, the output's bytes the next bytes
left, the reader past them; `u32_load`: a frame `u32` of known bytes as the walk's environment loads it.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut

@[expose] public section

/-! ## The model -/

theorem chunks_getD : ∀ (n : Nat) (bs : List UInt8), 4 * n ≤ bs.length → ∀ j < n,
    (chunks 4 n bs).getD j [] = (List.range 4).map fun t => bs.getD (4 * j + t) 0
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, bs, h, j, hj => by
    cases j with
    | zero =>
      simp only [chunks, List.getD_cons_zero]
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      simp only [List.getElem_take, List.getElem_map, List.getElem_range, Nat.mul_zero, Nat.zero_add,
        List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp at h1; omega), Option.getD_some]
    | succ j =>
      simp only [chunks, List.getD_cons_succ]
      rw [chunks_getD n (bs.drop 4) (by simp; omega) j (by omega)]
      refine List.map_congr_left fun t _ => ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [show 4 + (4 * j + t) = 4 * (j + 1) + t by omega]

theorem words_run {n : Nat} {g : List UInt8} (h : 4 * n ≤ g.length) :
    (wordsR n).run g = some ((chunks 4 n (g.take (4 * n))).map Nat.ofBytes, g.drop (4 * n)) := by
  unfold wordsR
  refine FvPHd.run_bind.mpr ⟨g.take (4 * n), g.drop (4 * n), ?_, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩
  show takeR (4 * n) g = _
  simp [takeR, h]

theorem words_none {n : Nat} {g : List UInt8} (h : g.length < 4 * n) : (wordsR n).run g = none := by
  unfold wordsR
  rw [StateT.run_bind]
  show (takeR (4 * n) g).bind _ = none
  simp [takeR, show ¬4 * n ≤ g.length by omega]

/-- Word `j` of `wordsR n`: its four bytes. -/
theorem words_get {n : Nat} {g : List UInt8} (h : 4 * n ≤ g.length) {j : Nat} (hj : j < n) :
    ((chunks 4 n (g.take (4 * n))).map Nat.ofBytes).getD j 0 =
      Nat.ofBytes ((List.range 4).map fun t => g.getD (4 * j + t) 0) := by
  have e : ((chunks 4 n (g.take (4 * n))).map Nat.ofBytes).getD j 0 =
      Nat.ofBytes ((chunks 4 n (g.take (4 * n))).getD j []) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (chunks 4 n (g.take (4 * n)))[j]? <;> rfl
  rw [e, chunks_getD n _ (by simp; omega) j hj]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.mp ht
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-! ## The call -/

/-- A guest byte through a change keeping the guest. -/
theorem guest_byte (hpre : Pre K Kn M m) {d : DataMem}
    (hg : ∀ i < gN m, d.get? (gP m + BitVec.ofNat 64 i) = m.dmem.get? (gP m + BitVec.ofNat 64 i)) {i : Nat}
    (hi : i < gN m) : d.get? (gP m + BitVec.ofNat 64 i) = some ((guestOf m).getD i 0) := by
  rw [hg i hi]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hpre.gMap i hi)
  rw [hy]
  unfold guestOf bytesOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, hy]
  rfl

/-- **`ReaderFill.Pre`** at a call with the reader at 10608 (`L` bytes left), `n` words out at frame `o`. -/
theorem fill_pre (hpre : Pre K Kn M m) {mf : MachineData} (hk : Kept m.dmem mf.dmem)
    (hsp : rspOf mf = G m - 8#64) (hdi : reg mf .rdi = fa m 10608) {o n L : Nat} (hsi : reg mf .rsi = fa m o)
    (hdx : reg mf .rdx = BitVec.ofNat 64 n) (hn : 0 < n) (hn' : n ≤ 16) (ho : 40 ≤ o) (ho' : o + 4 * n ≤ 10608)
    (hw1 : word mf.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - L))
    (hw2 : word mf.dmem (fa m 10616) = BitVec.ofNat 64 L) (hL : L ≤ gN m) : ReaderFill.Pre mf := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have gw := hpre.gW
  have gnw := hpre.gNw
  have glt := hpre.gLt
  unfold Apart at gw
  unfold NoWrap at gnw
  have h8 := FvPNode.g8_nat hpre
  have fs := FvPNode.fa_nat hpre (o := 10608) (by omega)
  have fo := FvPNode.fa_nat hpre (o := o) (by omega)
  have hS : ReaderFill.selfOf mf = fa m 10608 := hdi
  have hO : ReaderFill.outOf mf = fa m o := hsi
  have hN : ReaderFill.nOf mf = n := by
    unfold ReaderFill.nOf
    rw [show mf.regs.get64 .rdx = BitVec.ofNat 64 n from hdx]
    exact Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)
  have hI : ReaderFill.inOf mf = gP m + BitVec.ofNat 64 (gN m - L) := by unfold ReaderFill.inOf; rw [hS, hw1]
  have hLn : ReaderFill.lenOf mf = L := by
    unfold ReaderFill.lenOf
    rw [hS, FvPNode.fa_add, hw2]
    exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  -- The bytes left start past the guest's start, or at 0 when none are left at the address space's end.
  have hIn : (gP m + BitVec.ofNat 64 (gN m - L)).toNat = (gP m).toNat + (gN m - L) ∨
      L = 0 ∧ (gP m + BitVec.ofNat 64 (gN m - L)).toNat = 0 := by
    by_cases hw : (gP m).toNat + (gN m - L) < 2 ^ 64
    · exact .inl (toNat_add_ofNat _ _ hw)
    · refine .inr ⟨by omega, ?_⟩
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show gN m - L < 2 ^ 64 by omega),
        show (gP m).toNat + (gN m - L) = 2 ^ 64 by omega]
  have hW : (W K m).toNat = (rspOf m).toNat - (stack + K) := n4
  have sm := FvPNode.frm hpre hk (o := 10608) (n := 16) (by omega) (by omega)
  have om := FvPNode.frm hpre hk (o := o) (n := 4 * n) (by omega) (by omega)
  have km := part_ok (b := G m - 8#64) (n := 8) hpre.stk.wMap hpre.stk.wNw hk (by rw [h8, n4]; omega)
    (by rw [h8, n4]; omega)
  have im : Mapped mf.dmem (gP m + BitVec.ofNat 64 (gN m - L)) L ∧ NoWrap (gP m + BitVec.ofNat 64 (gN m - L)) L := by
    rcases hIn with hIn | ⟨rfl, -⟩
    · exact part_ok hpre.gMap hpre.gNw hk (by rw [hIn]; omega) (by rw [hIn]; omega)
    · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by unfold NoWrap; omega⟩
  rw [hW] at gw
  refine ⟨by rw [hN]; exact hn, by rw [hS]; exact sm.1, by rw [hS]; exact sm.2, by rw [hI, hLn]; exact im.1,
    by rw [hI, hLn]; exact im.2, by rw [hO, hN]; exact om.1, by rw [hO, hN]; exact om.2, by rw [hsp]; exact km.1,
    by rw [hsp]; exact km.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Apart
  · rw [hS, hI, hLn, fs]; rcases hIn with hIn | ⟨rfl, hIn⟩ <;> rw [hIn] <;> omega
  · rw [hS, hO, hN, fs, fo]; omega
  · rw [hS, hsp, fs, h8]; omega
  · rw [hI, hLn, hO, hN, fo]; rcases hIn with hIn | ⟨rfl, hIn⟩ <;> rw [hIn] <;> omega
  · rw [hI, hLn, hsp, h8]; rcases hIn with hIn | ⟨rfl, hIn⟩ <;> rw [hIn] <;> omega
  · rw [hO, hN, hsp, fo, h8]; omega

/-- **After `Reader::fill`** of `n ≤ L / 4` words: the output's bytes the next bytes left. -/
theorem fill_out (hpre : Pre K Kn M m) {mf m' : MachineData} (hpost : ReaderFill.Post mf m')
    (hdi : reg mf .rdi = fa m 10608) {o n : Nat} (hsi : reg mf .rsi = fa m o) (hdx : reg mf .rdx = BitVec.ofNat 64 n)
    (hn' : n ≤ 16) {rest : List UInt8} (hw1 : word mf.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - rest.length))
    (hw2 : word mf.dmem (fa m 10616) = BitVec.ofNat 64 rest.length) (hL : rest.length ≤ gN m)
    (hsfx : rest = (guestOf m).drop (gN m - rest.length))
    (hg : ∀ i < gN m, mf.dmem.get? (gP m + BitVec.ofNat 64 i) = m.dmem.get? (gP m + BitVec.ofNat 64 i))
    (hfit : 4 * n ≤ rest.length) :
    (∀ j < n, ∀ t < 4, m'.dmem.get? (fa m o + BitVec.ofNat 64 (4 * j + t)) = some (rest.getD (4 * j + t) 0)) ∧
      word m'.dmem (fa m 10608) = gP m + BitVec.ofNat 64 (gN m - (rest.drop (4 * n)).length) ∧
      word m'.dmem (fa m 10616) = BitVec.ofNat 64 (rest.drop (4 * n)).length := by
  have glt := hpre.gLt
  have gnw := hpre.gNw
  unfold NoWrap at gnw
  have hS : ReaderFill.selfOf mf = fa m 10608 := hdi
  have hN : ReaderFill.nOf mf = n := by
    unfold ReaderFill.nOf
    rw [show mf.regs.get64 .rdx = BitVec.ofNat 64 n from hdx]
    exact Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)
  have hI : ReaderFill.inOf mf = gP m + BitVec.ofNat 64 (gN m - rest.length) := by
    unfold ReaderFill.inOf; rw [hS, hw1]
  have hLn : ReaderFill.lenOf mf = rest.length := by
    unfold ReaderFill.lenOf
    rw [hS, FvPNode.fa_add, hw2]
    exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  have hK : ReaderFill.kOf mf = n := by unfold ReaderFill.kOf; rw [hN, hLn]; omega
  obtain ⟨hb, h1, h2, -⟩ := hpost
  rw [hK, hI] at hb
  rw [hS, hI, hK] at h1
  rw [hS, hLn, hK] at h2
  refine ⟨fun j hj t ht => ?_, ?_, ?_⟩
  · rw [show ReaderFill.outOf mf = fa m o from hsi] at hb
    have hr : rest.getD (4 * j + t) 0 = (guestOf m).getD (gN m - rest.length + (4 * j + t)) 0 := by
      conv => lhs; rw [hsfx]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hb j hj t ht, ← add_ofNat_add, guest_byte hpre hg (by omega), Option.getD_some, hr]
  · rw [h1, ← add_ofNat_add, List.length_drop, show gN m - rest.length + 4 * n = gN m - (rest.length - 4 * n) by omega]
  · rw [show fa m 10616 = fa m 10608 + BitVec.ofNat 64 8 from (FvPNode.fa_add m 10608 8).symm, h2,
      List.length_drop]

omit [XHostV] [AllocModel] in
/-- A frame `u32` of known bytes, as the walk's environment loads it. -/
theorem u32_load {d : MachineData} {ret : BitVec 64} {o : Nat} {f : Nat → UInt8}
    (h : ∀ i < 4, d.dmem.get? (fa m (o + i)) = some (f i)) :
    (E m d ret).load 0 (o + 16) 4 = BitVec.ofNat 64 (Nat.ofBytes ((List.range 4).map f)) := by
  unfold Env.load
  rw [List.map_congr_left fun i hi => by
    show (d.dmem.get? (G m - 16#64 + BitVec.ofNat 64 (o + 16 + i))).getD 0 = f i
    rw [show o + 16 + i = o + i + 16 by omega, fa_ptr, h i (List.mem_range.mp hi)]; rfl,
    ofBytes_natCast, BitVec.ofInt_natCast]

end

end

end X86.Pilot.FvPG
