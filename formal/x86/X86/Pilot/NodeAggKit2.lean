module

public import X86.Pilot.NodeAggKit

/-!
# `Node::__aggregate_with`: the steps' kit, part 2

The children's words and tags (`byte1`, `eq8`, `tag_ro`), the multiples of the count the code computes (`shl48`,
`alias160`), the window at a cut (`win_kept`), a fresh block apart from the entry's data (`apart_fresh`), what every cut
keeps through a walk and an allocation (`body_call`), the frame's root kept (`daFr_keep`).
-/

namespace X86.Pilot.NodeAggKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts

@[expose] public section

/-- A byte's one-byte load is the byte. -/
theorem byte1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (wordN d a 1).toNat = ((d.get? a).getD 0).toNat := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold wordN
  rw [h, hb]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  omega

/-- A byte's test against zero. -/
theorem eq8 : ∀ t < 256, CmpOp.apply .eq .W8 (BitVec.ofNat 64 t) (BitVec.ofNat 64 0) = decide (t = 0) := by
  decide +kernel

/-- `48 n` and `160 i` as the code computes them. -/
theorem shl48 : ∀ n < 17, BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) =
    BitVec.ofNat 64 (48 * n) := by
  decide +kernel

theorem alias160 : ∀ i < 17, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (160 * i) := by
  decide +kernel

/-- Bytes not data memory in `d`, apart from bytes that are. -/
theorem apart_fresh {d : DataMem} {p a : BitVec 64} {n n' : Nat} (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hm : Mapped d a n') (hp : NoWrap p n) (h0 : 0 < n) (h0' : 0 < n') : Apart p n a n' := by
  unfold Apart
  unfold NoWrap at hp
  refine Classical.byContradiction fun hc => ?_
  have hlt : p.toNat < a.toNat + n' ∧ a.toNat < p.toNat + n := by omega
  by_cases hle : a.toNat ≤ p.toNat
  · have h1 := hm (p.toNat - a.toNat) (by omega)
    have h2 := hf 0 (by omega)
    rw [show a + BitVec.ofNat 64 (p.toNat - a.toNat) = p + BitVec.ofNat 64 0 by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega,
      h2] at h1
    exact absurd h1 (by decide)
  · have h1 := hm 0 (by omega)
    have h2 := hf (a.toNat - p.toNat) (by omega)
    rw [show p + BitVec.ofNat 64 (a.toNat - p.toNat) = a + BitVec.ofNat 64 0 by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega] at h2
    rw [h2] at h1
    exact absurd h1 (by decide)

section
variable [XHostV] [AllocModel] {K Kc : Nat} {F : Fns} {m : MachineData}

/-- Child `i`'s tag byte at a cut is the entry's, 0 or 1. -/
theorem tag_ro (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {i : Nat} (hi : i < nCh m) :
    st.data.dmem.get? (chA m i + 48#64) = m.dmem.get? (chA m i + 48#64) := by
  have h := ro_same hpre hB (r := (chP m, 160 * nCh m)) (by simp [roL]) (i := 160 * i + 48) (by dsimp only; omega)
  dsimp only at h
  rwa [chA, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A part of the window at a cut: mapped, not wrapping, apart from the registry. -/
theorem win_kept (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (W K m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n ∧ Apart b n base size := by
  obtain ⟨hs, -, h3, hw, -⟩ := geo hpre
  have wG := hpre.stk.wG
  have hn := hpre.stk.wNw
  obtain ⟨hM, hN⟩ := part_ok (n := n) hpre.stk.wMap hn hk h1 (by omega_only [h1, h2, hw, hs])
  refine ⟨hM, hN, ?_⟩
  unfold Apart at wG ⊢
  unfold NoWrap at hn
  omega_only [h1, h2, hw, hs, wG, hn]

omit [XHostV] [AllocModel] in
/-- The bytes `p + (q - p)` of a range are its bytes. -/
theorem in_blk {p q : BitVec 64} {n : Nat} {P : BitVec 64 → Prop} (h : ∀ i < n, P (p + BitVec.ofNat 64 i))
    (hq : InRange p n q) : P q := by
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [← e]; exact h _ hq

/-- A raw block's byte is data memory at a cut. -/
theorem raw_some (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {q : BitVec 64}
    (hq : InAny (rawBlks m) q) : (st.data.dmem.get? q).isSome := by
  rw [hB.raw q hq]
  obtain ⟨r, hr, hin⟩ := hq
  have hv : ∀ {v : BitVec 64} {e : Nat}, VecAt m.dmem v e → InRange (blkR m.dmem v e).1 (blkR m.dmem v e).2 q →
      (m.dmem.get? q).isSome := fun {v e} h hin => by
    show (m.dmem.get? q).isSome
    unfold blkR blkAt at hin
    by_cases h0 : capAt m.dmem v = 0
    · rw [ite_eq_left h0] at hin; unfold InRange at hin; omega
    · rw [ite_eq_right h0] at hin
      exact in_blk (P := fun q => (m.dmem.get? q).isSome) (h.own h0).2.2.1 hin
  simp only [rawBlks, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hv hpre.vecs.1 hin
  · exact hv hpre.vecs.2.1 hin

/-- **What every cut keeps, through writes below the saves, in the registry or not data memory before** (a walk's,
an allocation's), RSP back at `G`, the entry's blocks kept in the registry. -/
theorem body_frame (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → ((W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange base size q ∨
      st.data.dmem.get? q = none)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hlv : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live st.data.dmem q) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, -, hs, -, h8⟩ := geo hpre
  have wG := hpre.stk.wG
  have bnw := AllocModel.base_nw
  have hwn := hpre.stk.wNw
  have hz : ∀ q, InRange base size q → size ≠ 0 := fun q h e => by unfold InRange at h; rw [e] at h; omega
  have aG : ∀ q, InRange base size q → Apart (rspOf m + 8#64) 16 base size := fun q h =>
    sep_ap hpre.wSep (i := 2) (j := 5) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) (hz q h)
  unfold Apart at wG aG
  unfold NoWrap at bnw hwn
  -- A byte from the window's start to the stack argument's end that `Y` holds is below the saves.
  have hlo : ∀ q, Y q → (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 24 → q.toNat < (SA m).toNat :=
    fun q hy a b => by
      rcases hY q hy with h | h | h
      · exact h.2
      · have := aG q h
        rw [inRange_iff bnw] at h; omega
      · have := hB.ko q (by
          by_cases hq : q.toNat < (rspOf m).toNat + 8
          · have e : q = W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) := by
              apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
            rw [e]; exact hpre.stk.wMap _ (by omega)
          · have e : q = rspOf m + 8#64 + BitVec.ofNat 64 (q.toNat - (rspOf m).toNat - 8) := by
              apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega), h8]; omega
            rw [e]; exact hpre.aMap.1 _ (by omega))
        rw [h] at this; exact absurd this (by decide)
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ?_, hdf.trans hB.df, ?_, hB.ko.trans hk, fun q hq => ?_,
    fun q hq => (hlv q hq).trans (hB.lv q hq)⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 48 + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), hs]
    have := hlo _ hx (by rw [e]; omega) (by rw [e]; omega)
    rw [e, hs] at this
    omega
  · rw [hf.word fun i hi hx => by
      have e : (rspOf m + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
        rw [toNat_add_ofNat _ _ (by omega), h8]
      have := hlo _ hx (by rw [e]; omega) (by rw [e]; omega)
      rw [e, hs] at this
      omega]
    exact hB.arg
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => ?_
    rcases hY q hx with h | h | h
    · refine .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
      show InRange (W K m) (stack + K + 8) q
      rw [inRange_iff (by omega)]
      omega
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · rcases Classical.em ((m.dmem.get? q).isSome) with hs' | hs'
      · have := hB.ko q hs'; rw [h] at this; exact absurd this (by decide)
      · exact .inr (by simpa using hs')
  · refine (hf q fun hx => ?_).trans (hB.raw q hq)
    rcases hY q hx with h | h | h
    · exact stk_not_raw hpre h.1 (by omega) hq
    · obtain ⟨r, hr, hin⟩ := hq
      have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
      have hA : Apart r.1 r.2 base size := by
        simp only [rawBlks, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact sep_ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL, rawBlks]) h0 (hz q h)
        · exact sep_ap hpre.wSep (i := 4) (j := 5) (by decide) (by simp [wrL, rawBlks]) h0 (hz q h)
      have hn := raw_nw hpre r hr
      unfold Apart at hA
      unfold NoWrap at hn
      rw [inRange_iff hn] at hin
      rw [inRange_iff bnw] at h
      omega
    · have := raw_some hpre hB hq; rw [h] at this; exact absurd this (by decide)

end

end

end X86.Pilot.NodeAggKit
