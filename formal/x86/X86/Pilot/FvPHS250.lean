module

public import X86.Pilot.FvPHS250d

/-!
# `leanvm_fv_prove`'s guest: the store into the last group (250 to 307)

`m250`: the store's match (R15 the element's end, RAX + 8 RCX the slot). `s250`: `w250`'s leaf, the hint pushed to
the last group (`hs_push` over the store's writes), the model one record further (`hintsPre_succ`), the frame kept.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

omit [AllocModel] in
theorem E250_base (m d : MachineData) (n' : Nat) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (E250 m d n' ret) = G m - 16#64 + BitVec.ofNat 64 o := eval_ptr rfl o

omit [AllocModel] in
/-- **The store's match** at 250. -/
theorem m250 {n' : Nat} {st : MachineState} (hsp : rspOf st.data = G m)
    (hrax : reg st.data .rax = ptrAt st.data.dmem (lastV m st.data.dmem n'))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (5 * lenAt st.data.dmem (lastV m st.data.dmem n')))
    (hr15 : reg st.data .r15 = eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofNat 64 32) :
    Match (E250 m st.data n' 0) S250 st.data := by
  have h0 : Match (E250 m st.data n' 0) (init [19680, 32, 40] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (E250_base m st.data n' 0 16).symm), trivial⟩ trivial trivial trivial
  refine (h0.withAlias ?_).withAlias ?_
  · show reg st.data .r15 = eAt (ptrAt st.data.dmem (fa m 6384)) n' + BitVec.ofInt 64 32
    rw [hr15]
    rfl
  · show BinOp.apply .add .W64 (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 8)) =
      slotH m st.data.dmem n' + BitVec.ofInt 64 0
    rw [hrax, hrcx]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold slotH
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← BitVec.ofNat_mul]
    have e : 5 * lenAt st.data.dmem (lastV m st.data.dmem n') * 8 = 40 * lenAt st.data.dmem (lastV m st.data.dmem n') :=
      by omega
    rw [e]

/-- **The store into the last group** (250 to 307). -/
theorem s250 (hp : Placed code k) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8} {n' : Nat}
    {st : MachineState} (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st) :
    Eventually stepX (A307 k K m j hd) st := by
  have hB := hA.bd
  have hk := hB.kept
  obtain ⟨cap, ptr, hvr, hS⟩ := hA.vec
  have hh := hA.hl.hints
  have hwf := E250_wf hpre hk hS hh hA.hn hA.room 0
  have hm := m250 hB.rsp hA.rax hA.rcx hA.r15
  ok_split f250 with sp rg kp ww l24 t0 t4 t8 t12 t16 t20 q24 t24 t28 t32 t36
  refine walk_then hp w250 hwf (by walk_ret) hA.pc' hm ⟨fun st1 hh1 => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  have hX := xs_of hpre hA hS hm1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ sp).trans ((E250_base _ _ _ _ 16).trans (by bv_omega))
  have hB1 := FvPG.bodyX hB st1.pc hsp1 hm1.df hX
    (fun q hq => FvPG.none_wr hpre (xs_fresh hS hh hA.hn hA.room hq)) hk1
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    congrFun (live_congr fun i hi => hX _ (xs_reg hS hh hA.hn hA.room i hi))
  have nX : ∀ o i, o + i < 19608 → ¬XS m st.data.dmem n' (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o i hoi => xs_fr hpre hS hh hA.hn hA.room hoi
  have fw : ∀ o, o + 8 ≤ 19608 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    hX.word fun i hi => nX o i (by omega)
  have fwN : ∀ o n, o + n ≤ 19608 → wordN st1.data.dmem (fa m o) n = wordN st.data.dmem (fa m o) n :=
    fun o n ho => wordN_congr fun i hi => hX _ (nX o i (by omega))
  obtain ⟨hHS, hHi⟩ := hs_push (m := m) (d := st.data.dmem) (d' := st1.data.dmem) hS hh hA.hn hA.room
    (fun q _ h1 h2 => hX q fun hq => hq.elim h2 h1) (len250 hpre hA hS hm1) (fw 6384 (by decide))
    (fw 6392 (by decide)) (fw 6400 (by decide)) (fw 480 (by decide)) (fw 488 (by decide)) hlv hk1
    (lt_of_eq_of_lt (tg250 hpre hA hS hm1) hA.t16) (rblk250 hpre hA hS hm1 hvr hlv) hA.hpc
    fun hF => rdec_of hA.rcd (rv_lt m _ _ (Nat.lt_trans hA.t16 (by decide))) (st250 hpre hA hS hm1)
      (hb_of_vb hvr fun b hb => ⟨hF b hb, hlv _⟩)
  have hops1 : OpsAt st1.data.dmem (fa m 480) ops :=
    FvPG.OpsAt.keep hA.hl.ops hX (fun i hi => nX 480 i (by omega))
      (fun hc0 i hi => xs_ops hS hh hA.hl.ops hA.hn hA.room hc0 i hi) hlv hk1
  have hrd1 : RdAt m st1.data.dmem rest2 := ⟨hA.rd.ws.keep hX fun p hp i hi => nX p.1 i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega), hA.rd.le, hA.rd.sfx⟩
  obtain ⟨hw, h112, h104⟩ := hA.hl.hd
  have hhd1 : HdAt m st1.data.dmem hd := ⟨hw.keep hX fun p hp i hi => nX p.1 i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega),
    by rw [fwN 112 4 (by decide)]; exact h112, by rw [fwN 104 4 (by decide)]; exact h104⟩
  refine .done _ ⟨hpc1, hB1, ⟨(hd, ops, pc, pushHint hs pc h), rest2, hintsPre_succ hA.hl.run hA.step, rfl, hrd1,
    hhd1, hops1, hHi, ?_⟩, hA.hl.lt, hHS, ?_, ?_⟩
  · show lo32 (reg st1.data .rdi) = pc
    exact (congrArg lo32 (FvPG.keepR_reg hm1 kp (.tail _ (.head _)))).trans hA.edi
  · rw [fw 24 (by decide), fw 6392 (by decide)]
    exact hA.p24
  · rw [fwN 56 4 (by decide)]
    exact hA.s56

end

end

end X86.Pilot.FvPH
