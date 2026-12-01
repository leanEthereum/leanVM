module

public import X86.Pilot.GetOrInsertIns

/-!
# `cpu::hints::WordMap::get_or_insert`'s last `slot` and return

`finFound`: `wE`'s return from a full key's slot, its value. `fin`: from `AtFin` through `slot`'s contract and `wE`.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg
open X86.Pilot.WordMapSlot (stops probe hashOf)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A full slot**: from `slot`'s return at a full `jj`, the return with its value. -/
theorem finFound {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hd : d.dmem = d0.dmem) (hdf : d.df = d0.df) (ht1 : tagAt d0.dmem Q (jj m) = 1) {st' : MachineState}
    (hm' : Match (EE m Q (jj m) d) wE.S2 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 168 8).eval (EE m Q (jj m) d))) : Ret m st' := by
  have N := hA.ne hpre
  have hj := N.j
  have qnw := N.qnw
  have hwf := EE_wf hpre hA hd hj
  ok_split wE_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5
  obtain ⟨hpc, hrsp, hsv⟩ := finExit hpre hA hd hm' b2 b3 hpc'
  have hd' : st'.data.dmem = d0.dmem := (Match.dmem_eq hm' hwf b4).trans hd
  have hs : tbl1 (tOf m) (nOf m) (lenOf m) (jj m) = some (word d0.dmem (Q + BitVec.ofNat 64 (24 * jj m + 8)),
      wordN d0.dmem (Q + BitVec.ofNat 64 (24 * jj m + 16)) 4) := by
    rw [← hA.tbl _ hj]
    have h1 : ((1 : BitVec 64) = 0) = False := by simp
    simp only [view, ht1, h1, ↓reduceIte]
  have hj1 : j1 (tOf m) (nOf m) (lenOf m) (keyOf m) = jj m := rfl
  have hlo : lenOut (tOf m) (nOf m) (lenOf m) (keyOf m) = lenOf m := by unfold lenOut; rw [hj1, hs]
  have hvo : valOut (tOf m) (nOf m) (lenOf m) (keyOf m) (valOf m) =
      wordN d0.dmem (Q + BitVec.ofNat 64 (24 * jj m + 16)) 4 := by unfold valOut; rw [hj1, hs]
  have hto : ∀ i, tblOut (tOf m) (nOf m) (lenOf m) (keyOf m) (valOf m) i = tbl1 (tOf m) (nOf m) (lenOf m) i :=
    fun i => by unfold tblOut; rw [hj1, hs]
  have m1 : Mapped d.dmem (Q + BitVec.ofNat 64 (24 * jj m)) 24 := hd ▸ hA.map.shift (by omega)
  have hq : qOut m st'.data = Q := by unfold qOut; rw [hd']; exact hA.h8
  refine ⟨hpc, hrsp, ?_⟩
  unfold Post
  rw [hq, hd', hlo]
  refine ⟨hA.h0, hA.h16, ?_, ?_, hA.tags, fun i hi => (hto i).symm ▸ hA.tbl i hi, hA.map, hA.nw, hA.blk,
    hA.frame, ⟨hsv, fun q hq hs => hd' ▸ hA.kept q hq hs, hm'.df.trans (hdf.trans hA.df)⟩⟩
  · rw [hA.h24]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lenW m).isLt).symm
  · rw [show reg st'.data .rax = _ from reg_of hm' b1, hvo]
    show (EE m Q (jj m) d).load 1 16 4 = _
    rw [load_eqN (r := 1) rfl m1 (by decide), hd, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The last `slot` and the return**, from `AtFin` at the call. -/
theorem fin {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post) {m : MachineData} (hpre : Pre m)
    {Q : BitVec 64} {st : MachineState} (hA : AtFin m Q st.data)
    (hpc : st.pc = Labels.label slotL ∧ retOf st.data = Host.addrOf (k + 111)) :
    Eventually (stepX) (Ret m) st := by
  have N := hA.ne hpre
  have hj := N.j
  have qnw := N.qnw
  have n63 := N.n63
  refine call_leaf (env := EE m Q 0 st.data) (k := k) (i := 111) hpc hsl (finPre hpre hA)
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hd, hsv⟩ := hq
  have hl : WordMapSlot.lenOf st.data = nnOf m := by
    show (reg st.data .rsi).toNat = _
    rw [hA.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hax' : reg st2.data .rax = BitVec.ofNat 64 (jj m) := by
    rw [show reg st2.data .rax = _ from hax, hl, show WordMapSlot.slotsOf st.data = Q from hA.rdi,
      show WordMapSlot.keyOf st.data = keyOf m from hA.rdx, finProbe hpre hA]
    rfl
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := hsv.1
  have hsp : rspOf st2.data = G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hA.rsp, BitVec.add_assoc]
    rfl
  have hwf := EE_wf hpre hA hd hj
  have hm := EE_match hpre hA hcs hax' hsp
  have h13 : reg st2.data .r13 = BitVec.ofNat 64 (nnOf m) := (hcs .r13 rfl).trans hA.r13
  have m1 : Mapped st2.data.dmem (Q + BitVec.ofNat 64 (24 * jj m)) 24 := hd ▸ hA.map.shift (by omega)
  have ht := hA.tags _ hj
  unfold tagAt at ht
  rw [← hd] at ht
  have hl1 : (EE m Q (jj m) st2.data).load 1 0 1 = wordN st2.data.dmem (Q + BitVec.ofNat 64 (24 * jj m)) 1 := by
    rw [load_eqN (r := 1) rfl m1 (by decide), add_ofNat_zero]
  walk_leaves hp wE hwf hpc2 hm []
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .r13))).eval (EE m Q (jj m) st2.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rw [show (EE m Q (jj m) st2.data).regs .rax = reg st2.data .rax from rfl, hax',
      show (EE m Q (jj m) st2.data).regs .r13 = reg st2.data .r13 from rfl, h13, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show jj m < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show nnOf m < 2 ^ 64 by omega)] at h
    exact h hj
  · have h0 := (tagByte (m1.mono (by decide)) ht hl1 hc.1).mp rfl
    refine .done _ (finIns hpre hA hd hcs hsv.2.2 ?_ hm' hpc')
    unfold tagAt
    rw [← hd]
    exact h0
  · have h0 := tagByte (m1.mono (by decide)) ht hl1 hc.1
    simp only [Bool.false_eq_true, false_iff] at h0
    refine .done _ (finFound hpre hA hd hsv.2.2 ?_ hm' hpc')
    unfold tagAt
    rw [← hd]
    exact ht.resolve_left h0

end

end

end X86.Pilot.GetOrInsert
