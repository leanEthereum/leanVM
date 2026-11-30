module

public import X86.Pilot.NC3Done

/-!
# `product::polynomial`'s pool task (`New_call_3`): the output

The fold's end (385): `out[i] = (bits, sums)` written, then the next item's head (36) or the exit (403) (`nstep`).
-/

namespace X86.Pilot.NC3Out

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Done

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem shiftCnt {k : Nat} (hk : k < 64) : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
  simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [AllocModel] [XHost] in
/-- `out[i]`'s address as the binary computes it. -/
theorem slot_val (b : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 b (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) =
      b + BitVec.ofNat 64 (48 * i) := by
  rw [mulN, addN]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCnt (show 4 < 64 by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_mul_mod, show (i + i * 2) * 2 ^ 4 = 48 * i by omega]

/-- **What every point keeps**, through frame writes missing its constants and writes outside the stack region. -/
theorem fx_keepO {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → (Lo m p ∧ Cs m p) ∨ ¬((T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864))
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hc : ∀ o, (o = 88 ∨ (112 ≤ o ∧ o + 8 ≤ 144) ∨ (448 ≤ o ∧ o + 8 ≤ 480)) →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho => by
    refine fw_keep hpre hf (by omega) fun p hp => ?_
    rcases hX p hp with ⟨-, h⟩ | h
    · unfold Cs at h; omega
    · omega
  refine ⟨hrbp.trans hF.rbp, hrbx.trans hF.rbx, hr13.trans hF.r13, hr14.trans hF.r14,
    hF.cf.keep hf (fun p hp i hi h => ?_) hdf hk, (hc 88 (by omega)).trans hF.c88,
    (hc 112 (by omega)).trans hF.c112, (hc 120 (by omega)).trans hF.c120, (hc 128 (by omega)).trans hF.c128,
    (hc 136 (by omega)).trans hF.c136, fun t ht => (hc (448 + 8 * t) (by omega)).trans (hF.c448 t ht)⟩
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hX _ h with ⟨⟨-, h'⟩, -⟩ | h'
  · omega
  · omega

/-- **The fold's end**: `out[i]` written, then the next item's head or the exit. -/
theorem nstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {sp bc bp : BitVec 64} (st : MachineState) (hA : A385 k c m i d0 sp bc bp st) :
    Eventually stepX (fun st' => H36 k c m (i + 1) st' ∨ X403 k c m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hge := hI.ge
  have hlt := hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF0⟩ := mapF hpre hk
  obtain ⟨hmS, hnS0⟩ := mapSA hpre hk
  have hmO := slot_map hpre hge hlt hk
  have hnO := slot_nw hpre hge hlt
  obtain ⟨si1, si2, si3⟩ := slot_nat hpre hge hlt
  have oK := hpre.oK
  unfold Apart KN at oK
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (slotA m i, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF0⟩, ⟨hmS, hnS0⟩, ⟨hmO, hnO⟩] [g1, g2, g3, g4, si1, si2, si3, oK]
  have hl : ∀ o, o + 8 ≤ 35584 → E.load 0 o 8 = fw m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmF ho
  have hl72 : E.load 0 72 8 = BitVec.ofNat 64 i := (hl 72 (by decide)).trans hI.w72
  have hl112 : E.load 0 112 8 = outB m := (hl 112 (by decide)).trans hI.fx.c112
  have hm0 : Match E (fr [48]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hm : Match E SN st.data := hm0.withAlias (by
    rw [Env.base_eq (b := slotA m i) (n := 48) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    show BinOp.apply .add .W64 (E.load 0 112 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 0 72 8)
      (BinOp.apply .mul .W64 (E.load 0 72 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [hl112, hl72, slot_val]
    rfl)
  ok_split wN_ok with f0 kp0 s72 s0 s8 s16 s24 s32 s40 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hi64 : i + 1 < 2 ^ 64 := by
    have he : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    unfold eOf at hlt; omega_only [he, hlt]
  have hl136 : E.load 0 136 8 = BitVec.ofNat 64 (eOf m) :=
    (hl 136 (by decide)).trans (hI.fx.c136.trans (toN _))
  have common : ∀ st' : MachineState, Match E wN.S0 st'.data →
      Fx m st' ∧ rspOf st'.data = F m + BitVec.ofNat 64 32 ∧ fw m st'.data.dmem 72 = BitVec.ofNat 64 (i + 1) ∧
        Dn c m (i + 1) st'.data.dmem ∧ Kept m.dmem st'.data.dmem := by
    intro st' hm'
    have hf := (hm'.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact (Or.inl ⟨h1, h2⟩ : ((F m).toNat + 72 ≤ q.toNat ∧ q.toNat < (F m).toNat + 80) ∨
          ((slotA m i).toNat ≤ q.toNat ∧ q.toNat < (slotA m i).toNat + 48))
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inr ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hW2 : ∀ o, o + 8 ≤ 48 → word st'.data.dmem (slotA m i + BitVec.ofNat 64 o) =
        (loadSym wN.S0.mem 2 o 8).eval E := fun o ho => hm'.word hwf (r := 2) (sz := 48) (by rw [rg0]; rfl) rfl ho
    have hW0 : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wN.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [rg0]; rfl) rfl ho
    have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' kp0 hq
    have hdn := dn_next hpre hA hf (fun q h => h) hk1
      (by rw [show slotA m i = slotA m i + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hW2 0 (by decide), s0]
          exact (hl 64 (by decide)).trans hA.w64)
      (by rw [hW2 8 (by decide), s8]; exact (hl 56 (by decide)).trans hA.w56)
      (by rw [hW2 16 (by decide), s16]; exact hA.r15)
      (by rw [hW2 24 (by decide), s24]; rfl)
      (by rw [hW2 32 (by decide), s32]; exact (hl 80 (by decide)).trans hA.w80)
      (by rw [hW2 40 (by decide), s40]; rfl)
    have hF := fx_keepO hpre hI.fx hf (fun q h => by
        rcases h with h | h
        · exact .inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩
        · exact .inr fun h' => by omega)
      ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp))
      (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
    refine ⟨hF, (reg_of hm' hsp).trans (eval_ptr rfl 32), ?_, hdn, hk.trans hk1⟩
    rw [hW0 72 (by decide), s72]
    show BinOp.apply .add .W64 (E.load 0 72 8) (BitVec.ofNat 64 1) = _
    rw [hl72, addN]
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  walk_leaves hp wN hwf hA.pc hm []
  · -- The next item.
    have hne : i + 1 ≠ eOf m := by leaf_nat hc [hl72, hl136, addN, eqN]
    obtain ⟨hF, hrsp, h72, hdn, hk0⟩ := common st' hm'
    exact .done _ (.inl ⟨hpc', Nat.le_trans hge (Nat.le_succ _), by omega, hrsp, hF, h72, hdn, hk0, Kept.refl _,
      SameOutside.refl _ _⟩)
  · -- The exit.
    have heq : i + 1 = eOf m := by leaf_nat hc [hl72, hl136, addN, eqN]
    obtain ⟨hF, hrsp, -, hdn, -⟩ := common st' hm'
    exact .done _ (.inr ⟨hpc', hrsp, hF.rbp, hF.cf, heq ▸ hdn⟩)

end

end X86.Pilot.NC3Out
