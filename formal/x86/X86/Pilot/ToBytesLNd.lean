module

public import X86.Pilot.ToBytesLKit
public import X86.Pilot.ToBytesWalksL1
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the nodes' loop head

`nd`: from `A430 t`, `w430` reads node `t`'s key, copies its sibling into the frame, and enters the search for
`key ^^^ 1` over all the nodes (`A442 0 len`), or with one node its last probe (`A453`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

theorem lxor1 (x : Nat) :
    BinOp.apply .xor .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x ^^^ 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64 <;> simp [hi]

section
variable [AllocModel] [XHost]

/-- **The nodes' loop head.** -/
theorem nd {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat)
    (nb : BitVec 64) (t : Nat) (st : MachineState) (hA : A430 k m p c q l nb t st) : Eventually (stepX)
    (fun st' => (∃ b s, A442 k m p c q l nb t b s st') ∨ A453 k m p c q l nb t st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hnb := hA.nbuf
  have hb := hnb.buf
  have hle := hnb.le
  have hrn := hnb.rn
  have hnw := hb.nw
  unfold NoWrap at hnw
  have ht := hA.ht
  obtain ⟨jM, jN, -⟩ := hb.slot (o := 40 * t) (l := 40) (by omega) (by decide)
  have a1 := hb.apart (o := 40 * t) (l := 40) (by omega) (by decide) fM0 (by decide)
  unfold Apart at a1
  let E := Env.ofMachine st.data [(B G m, 288), (nb + BitVec.ofNat 64 (40 * t), 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨jM, jN⟩] [a1]
  have hm : Match E S430 st.data := by
    match_with using [S430] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    all_goals (show st.data.regs.get64 .rbp = _
               rw [hA.tr.rbp, Env.base_eq (b := nb + BitVec.ofNat 64 (40 * t)) (n := 40) rfl, BitVec.ofInt_ofNat,
                 BitVec.add_zero])
  have hn := hnb.el t ht
  have q0 : E.load 1 0 8 = BitVec.ofNat 64 (nAt m p l t) := by
    rw [load_eq (r := 1) rfl jM (by decide), BitVec.add_zero]
    exact hn.key
  have hlen : (nodesOf m p l).length < 2 ^ 64 := by omega
  have hrbx := hA.tr.rbx
  ok_split w430_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ww rg b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 ww' rg'
  walk_open hp w430 hwf hA.ip hm [hrbx] [hlen] as st1 hm1 hc1 hpc1
  · -- more than one node: the search
    have hne : (nodesOf m p l).length ≠ 1 := by leaf_only hc1 [hrbx] [hlen]
    have hc := lfr hwin hm1 hwf ww rfl rfl
    have hM1 := Mid.walk0 hwin hM hm1 hwf ww rfl rfl rfl
    have hs : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w430.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [rg]; rfl) rfl ho
    obtain ⟨mF, -, -⟩ := fpart hwin hM1.cf.kept (o := 32) (l := 32) (by decide) (by decide)
    have hsib : bytesOf st1.data.dmem (fa m 32) 32 = ((nodesOf m p l).getD t (0, [])).2 := by
      rw [← hn.sib, bytes32 mF, bytes32 (jM.shift (o := 8) (by decide))]
      have e0 : word st1.data.dmem (fa m 32) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8) := by
        rw [hs 32 (by decide), a11]; exact load_eq (r := 1) rfl jM (by decide)
      have e1 : word st1.data.dmem (fa m 32 + BitVec.ofNat 64 8) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8 + BitVec.ofNat 64 8) := by
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact (hs 40 (by decide)).trans (by rw [a10]; exact load_eq (r := 1) rfl jM (by decide))
      have e2 : word st1.data.dmem (fa m 32 + BitVec.ofNat 64 16) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8 + BitVec.ofNat 64 16) := by
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact (hs 48 (by decide)).trans (by rw [a9]; exact load_eq (r := 1) rfl jM (by decide))
      have e3 : word st1.data.dmem (fa m 32 + BitVec.ofNat 64 24) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8 + BitVec.ofNat 64 24) := by
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact (hs 56 (by decide)).trans (by rw [a8]; exact load_eq (r := 1) rfl jM (by decide))
      rw [e0, e1, e2, e3]
    refine .done _ (.inl ⟨0, (nodesOf m p l).length, hpc1, hA.lt, hA.hl, ht, by omega, by omega, rfl,
      (reg_of hm1 a5).trans (eval_ptr rfl 16), (reg_of hm1 a2).trans (by
        show BinOp.apply .xor .W64 (E.load 1 0 8) (BitVec.ofNat 64 1) = _
        rw [q0]; exact lxor1 _), (reg_of hm1 a4).trans rfl, (reg_of hm1 a3).trans hrbx, hsib,
      ⟨(keepR hm1 a1 (by simp)).trans hA.tr.rbp, (keepR hm1 a1 (by simp)).trans hA.tr.r15,
        (keepR hm1 a1 (by simp)).trans hrbx, (keepR hm1 a1 (by simp)).trans hA.tr.r12⟩,
      ⟨(reg_of hm1 a6).trans (eval_ptr rfl 64), (reg_of hm1 a7).trans (eval_ptr rfl 120)⟩,
      hM1, hA.dv.lkeep hwin hc, hnb.lkeep hwin hc, hA.apQ⟩)
  · -- one node: the last probe
    have he : (nodesOf m p l).length = 1 := by
      have h0 : (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1)) = false := hc1.1
      rw [Bool.not_eq_false', ceq, hrbx] at h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hlen] at this
      exact this
    have hc := lfr hwin hm1 hwf ww' rfl rfl
    have hM1 := Mid.walk0 hwin hM hm1 hwf ww' rfl rfl rfl
    have hs : ∀ o, o + 8 ≤ 288 → word st1.data.dmem (fa m o) = (loadSym w430.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [rg']; rfl) rfl ho
    obtain ⟨mF, -, -⟩ := fpart hwin hM1.cf.kept (o := 32) (l := 32) (by decide) (by decide)
    have hsib : bytesOf st1.data.dmem (fa m 32) 32 = ((nodesOf m p l).getD t (0, [])).2 := by
      rw [← hn.sib, bytes32 mF, bytes32 (jM.shift (o := 8) (by decide))]
      have e0 : word st1.data.dmem (fa m 32) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8) := by
        rw [hs 32 (by decide), b10]; exact load_eq (r := 1) rfl jM (by decide)
      have e1 : word st1.data.dmem (fa m 32 + BitVec.ofNat 64 8) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8 + BitVec.ofNat 64 8) := by
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact (hs 40 (by decide)).trans (by rw [b9]; exact load_eq (r := 1) rfl jM (by decide))
      have e2 : word st1.data.dmem (fa m 32 + BitVec.ofNat 64 16) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8 + BitVec.ofNat 64 16) := by
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact (hs 48 (by decide)).trans (by rw [b8]; exact load_eq (r := 1) rfl jM (by decide))
      have e3 : word st1.data.dmem (fa m 32 + BitVec.ofNat 64 24) = word st.data.dmem (nb + BitVec.ofNat 64 (40 * t) +
          BitVec.ofNat 64 8 + BitVec.ofNat 64 24) := by
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact (hs 56 (by decide)).trans (by rw [b7]; exact load_eq (r := 1) rfl jM (by decide))
      rw [e0, e1, e2, e3]
    refine .done _ (.inr ⟨hpc1, hA.lt, hA.hl, ht, (reg_of hm1 b4).trans (eval_ptr rfl 16),
      (reg_of hm1 b2).trans (by
        show BinOp.apply .xor .W64 (E.load 1 0 8) (BitVec.ofNat 64 1) = _
        rw [q0]; exact lxor1 _), ?_, hsib,
      ⟨(keepR hm1 b1 (by simp)).trans hA.tr.rbp, (keepR hm1 b1 (by simp)).trans hA.tr.r15,
        (keepR hm1 b1 (by simp)).trans hrbx, (keepR hm1 b1 (by simp)).trans hA.tr.r12⟩,
      ⟨(reg_of hm1 b5).trans (eval_ptr rfl 64), (reg_of hm1 b6).trans (eval_ptr rfl 120)⟩,
      hM1, hA.dv.lkeep hwin hc, hnb.lkeep hwin hc, hA.apQ⟩)
    rw [reg_of hm1 b3, he, bsLoop_one (by decide)]
    rfl

end

end

end X86.Pilot.ToBytes
