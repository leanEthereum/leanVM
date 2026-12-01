module

public import X86.Pilot.GetOrInsertRSt
public import X86.Pilot.GetOrInsertFin

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash loop, a full old slot

`wL`'s call leaf: `slot` on the new table for old slot `i`'s key (its precondition from the model's empty slot, its
probe the model's `jr`), then `wS` to `RC (i + 1)` (`rFull`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg
open X86.Pilot.WordMapSlot (stops probe hashOf)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A full old slot**: from `wL`'s call leaf, `slot` and `wS` to `RC (i + 1)` at the head. -/
theorem rFull {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post) {m : MachineData} (hpre : Pre m)
    {Q : BitVec 64} {i : Nat} {st : MachineState} (hR : RC m Q i st.data) (hi : i < nOf m)
    (ht : tagAt m.dmem (ptrW m) i = 1) {st2 : MachineState} (hm2 : Match (EL k m i st.data) wL.S2 st2.data)
    (hpc2 : st2.pc = Labels.label slotL ∧ retOf st2.data = Host.addrOf (k + 81)) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 65) ∧ RC m Q (i + 1) st'.data) st2 := by
  have N := nq_of hpre hR.fresh
  have O := no_of hpre hR.fresh (by omega)
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have qnw := N.qnw
  have qW := N.qW
  have h16 := N.sz16
  have h63 := N.sz63
  have hwf := EL_wf (k := k) hpre hR hi
  ok_split wL_ok with a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
  have hk0 := hR.cf.kept
  have hd2' := frR hm2 hwf b10 (r := 0) rfl rfl
  have hd2 : SameOutside st.data.dmem st2.data.dmem
      (fun q => (G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 16) := hd2'.mono fun q ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    exact ⟨h1, h2⟩
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have hS : ∀ j < szOf m, ∀ b < 24, ¬((G m).toNat + 8 ≤ (Q + BitVec.ofNat 64 (24 * j + b)).toNat ∧
      (Q + BitVec.ofNat 64 (24 * j + b)).toNat < (G m).toNat + 16) := fun j hj b hb hx => by
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hview : ∀ j < szOf m, view st2.data.dmem Q j = rehashT (tOf m) (szOf m) i j := fun j hj =>
    (view_congr hd2 (hS j hj)).trans (hR.tbl j hj)
  have htags : TagsOk st2.data.dmem Q (szOf m) := fun j hj => by
    rw [tag_congr hd2 (hS j hj)]
    exact hR.tags j hj
  have hmap : Mapped st2.data.dmem Q (24 * szOf m) := hR.fresh.2.2.1.of_kept hk2
  have hrbx : reg st2.data .rbx = BitVec.ofNat 64 (szOf m) := (reg_all hm2 b9 (by simp)).trans hR.rbx
  have hl : WordMapSlot.lenOf st2.data = szOf m := by
    show (reg st2.data .rsi).toNat = _
    rw [show reg st2.data .rsi = _ from reg_of hm2 b2]
    show (reg st.data .rbx).toNat = _
    rw [hR.rbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs : WordMapSlot.slotsOf st2.data = Q := (reg_of hm2 b3).trans hR.rsi
  have hkey : WordMapSlot.keyOf st2.data = keyI m i := (reg_of hm2 b1).trans (EL_load hpre hR hi (by decide))
  have hsp2 : rspOf st2.data = G m + BitVec.ofNat 64 8 := (reg_of hm2 b5).trans (eval_ptr rfl 8)
  have hpw := szOf_pow hpre
  have hh := WordMapSlot.hash_lt (key := keyI m i) hpw (by omega) (by omega)
  have hpre2 : WordMapSlot.Pre st2.data := by
    have hK : Mapped st2.data.dmem (rspOf st2.data) 8 := by
      rw [hsp2]
      exact ((stk hpre (hk0.trans hk2) (b := G m + BitVec.ofNat 64 8) (n := 8)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega))).1
    refine ⟨by rw [hl]; omega, by rw [hl]; exact hpw, by rw [hl, hs]; exact hmap, by rw [hl, hs]; exact hR.fresh.1,
      hK, by rw [hsp2]; unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by rw [hl, hs, hsp2]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega, ?_⟩
    rw [hl, hs, hkey]
    have hc := cntT_rehash (tOf m) (szOf m) i
    have hc2 := cntT_le (tOf m) i
    have hns := O.nsz
    obtain ⟨e, he, hz⟩ := exists_empty (t := rehashT (tOf m) (szOf m) i) (n := szOf m) (by omega)
    obtain ⟨j, hj, hsj⟩ := found_of_empty (t := view st2.data.dmem Q) (key := keyI m i) hh he
      (by rw [hview e he]; exact hz)
    refine ⟨j, hj, ?_⟩
    rw [stops_all hmap htags _ (Nat.mod_lt _ (by omega))]
    exact hsj
  refine call_leaf (env := EL k m i st.data) (k := k) (i := 81) hpc2 hsl hpre2 fun st3 hpc3 hsp3 hq => ?_
  obtain ⟨hax, hd3, hsv⟩ := hq
  have hax' : reg st3.data .rax = BitVec.ofNat 64 (jr m i) := by
    rw [show reg st3.data .rax = _ from hax, hl, hs, hkey,
      probe_view (by omega) (stops_all hmap htags) _ _ hh, probeT_congr (by omega) hview _ _ hh]
    rfl
  have hcs : ∀ q, calleeSaved q = true → reg st3.data q = reg st2.data q := hsv.1
  have hsp : rspOf st3.data = G m + BitVec.ofNat 64 16 := by
    rw [hsp3, hsp2, BitVec.add_assoc]
    rfl
  have h15 : reg st3.data .r15 = Q := (hcs .r15 rfl).trans ((reg_of hm2 b8).trans hR.rsi)
  have hk3 : Kept st.data.dmem st3.data.dmem := by rw [hd3]; exact hk2
  have hwfS := ES_wf hpre hR.fresh (hk0.trans hk3) hk3 (jr_lt hpre i)
  have hmS := ES_match hpre hsp h15 hax'
  have hbx3 : reg st3.data .rbx = BitVec.ofNat 64 (szOf m) := (hcs .rbx rfl).trans hrbx
  have hj := jr_lt hpre i
  walk_leaves hp wS hwfS hpc3 hmS []
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rbx))).eval (ES m Q (jr m i) st3.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rw [show (ES m Q (jr m i) st3.data).regs .rax = reg st3.data .rax from rfl, hax',
      show (ES m Q (jr m i) st3.data).regs .rbx = reg st3.data .rbx from rfl, hbx3, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show jr m i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show szOf m < 2 ^ 64 by omega)] at h
    exact h hj
  · refine .done _ ⟨hpc', rStore hpre hR hi ht (by rw [hd3]; exact hd2) hk3 (hsv.2.2.trans hm2.df) hbx3
      ((hcs .rbp rfl).trans ((reg_of hm2 b4).trans (EL_load hpre hR hi (by decide))))
      ((hcs .r12 rfl).trans ((reg_of hm2 b6).trans hR.rdi))
      ((hcs .r13 rfl).trans ((reg_of hm2 b7).trans (EL_load hpre hR hi (by decide))))
      ((hcs .r14 rfl).trans ((reg_all hm2 b9 (by simp)).trans hR.r14)) h15 hm'⟩

end

end

end X86.Pilot.GetOrInsert
