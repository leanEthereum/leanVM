module

public import X86.Pilot.FvPNodeCall

/-!
# `leanvm_fv_prove`: the node's step

`afterNode`: from the node's return, the cut at 1513 (`INRO`): `Body` (the walk's and the node's writes within the
stack below the return address, the raw blocks, the registry, bytes not data memory), the frame's words, RBX and RBP
kept, the pending drops (`ownE_walk`, `ownE_node`). **`nodeOk`**: `NodeOk` from 1480, the trailing check's error by
`errE`, the children's niche refuted, the node's precondition by `nodePre`.
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggKit X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPNodeWalks
open X86.Pilot.DropCoord (szOf)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- The node's raw blocks as 1480's. -/
theorem rawB_eq {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) :
    NodeAggDefs.rawBlks mn = [blkR d (fa m 144) 2468, blkR d (fa m 168) 7804] := by
  unfold NodeAggDefs.rawBlks NodeAggDefs.rxH NodeAggDefs.rsH
  rw [ha.r8, ha.r9, blkR_move ha.hx, blkR_move ha.hs]

/-- What the walk and the node change: within the stack below the return address, the raw blocks, the registry,
bytes not data memory at the node's entry. -/
def Y (Kn : Nat) (m mn : MachineData) (q : BitVec 64) : Prop :=
  Wr m q ∨ InAny (NodeAggDefs.wrL Kn mn) q ∨ mn.dmem.get? q = none

/-- **A frame word** off the walk's and the node's writes is not `Y`. -/
theorem y_frame (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) (hnf : NF m d)
    (hk : Kept m.dmem mn.dmem) {o : Nat} (h1 : 16 ≤ o) (h2 : o + 8 ≤ 19664)
    (h3 : o + 8 ≤ 272 ∨ 328 ≤ o ∧ o + 8 ≤ 400 ∨ 456 ≤ o ∧ o + 8 ≤ 11792 ∨ 12024 ≤ o) :
    ∀ i < 8, ¬Y Kn m mn (fa m o + BitVec.ofNat 64 i) := by
  intro i hi hy
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hq : (fa m o + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 19656 + o + i := by
    rw [fa_add, fa_nat hpre (by omega)]; omega
  have hd : (m.dmem.get? (fa m o + BitVec.ofNat 64 i)).isSome :=
    (frm hpre (Kept.refl _) (o := o) (n := 8) (by omega) (by omega)).1 i hi
  rcases hy with hy | hy | hy
  · have h8 := g8_nat hpre
    have f1 := fa_nat hpre (o := 272) (by omega)
    have f2 := fa_nat hpre (o := 400) (by omega)
    rcases hy with h | h | h
    · rw [inRange_iff (by rw [h8]; omega), h8, hq] at h; omega
    · rw [inRange_iff (by rw [f1]; omega), f1, hq] at h; omega
    · rw [inRange_iff (by rw [f2]; omega), f2, hq] at h; omega
  · rw [wrL_eq ha] at hy
    obtain ⟨w, hw, hin⟩ := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · have f := fa_nat hpre (o := 11792) (by omega)
      rw [inRange_iff (by rw [f]; omega), f, hq] at hin; omega
    · have hW : (MallocKit.W Kn mn).toNat = (rspOf m).toNat - 19664 - (stack + Kn) := by
        unfold MallocKit.W; rw [ha.rsp, toNat_below (by rw [g8_nat hpre]; omega), g8_nat hpre]
      rw [inRange_iff (by rw [hW]; omega), hW, hq] at hin; omega
    · have f := fa_nat hpre (o := 0) (by omega)
      rw [inRange_iff (by rw [f]; omega), f, hq] at hin; omega
    · exact notIn_new (hnf.fresh _ (by simp [hpL])) hd hin
    · exact notIn_new (hnf.fresh _ (by simp [hpL])) hd hin
    · have hg := frg hpre (o := o) (n := 8) (by omega) (by omega)
      rw [Apart, fa_nat hpre (by omega)] at hg
      rw [inRange_iff n8, hq] at hin; omega
  · have := hk _ hd; rw [hy] at this; cases this

/-- `Y` is within the writable ranges or bytes not data memory at the entry. -/
theorem y_wr (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) (hnf : NF m d)
    (hk : Kept m.dmem mn.dmem) {q : BitVec 64} (hy : Y Kn m mn q) : InAny (wrL K m) q ∨ m.dmem.get? q = none := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hwin : ((MallocKit.W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 12024) →
      InAny (wrL K m) q ∨ m.dmem.get? q = none := fun h =>
    .inl ⟨(MallocKit.W K m, stack + K), by simp [wrL], by dsimp only; rw [inRange_iff (by rw [n4]; omega), n4]; omega⟩
  rcases hy with hy | hy | hy
  · exact .inl (wr_in hpre hy)
  · rw [wrL_eq ha] at hy
    obtain ⟨w, hw, hin⟩ := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · have f := fa_nat hpre (o := 11792) (by omega)
      rw [inRange_iff (by rw [f]; omega), f] at hin; exact hwin ⟨by rw [n4]; omega, by omega⟩
    · have hW : (MallocKit.W Kn mn).toNat = (rspOf m).toNat - 19664 - (stack + Kn) := by
        unfold MallocKit.W; rw [ha.rsp, toNat_below (by rw [g8_nat hpre]; omega), g8_nat hpre]
      rw [inRange_iff (by rw [hW]; omega), hW] at hin; exact hwin ⟨by rw [n4]; omega, by omega⟩
    · have f := fa_nat hpre (o := 0) (by omega)
      rw [inRange_iff (by rw [f]; omega), f] at hin; exact hwin ⟨by rw [n4]; omega, by omega⟩
    · exact .inr (in_blk (P := fun q => m.dmem.get? q = none) (hnf.fresh _ (by simp [hpL])) hin)
    · exact .inr (in_blk (P := fun q => m.dmem.get? q = none) (hnf.fresh _ (by simp [hpL])) hin)
    · exact .inl ⟨(base, size), by simp [wrL], hin⟩
  · exact .inr (ByteVecKit.none_of_kept hk hy)

omit [AllocModel] in
/-- A word's test against all ones. -/
theorem loadM (env : Sym.Env) (o : Nat) :
    (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 18446744073709551615)).eval env =
      (env.load 0 o 8 == BitVec.ofNat 64 18446744073709551615) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval]

omit [AllocModel] in
theorem notZ (env : Sym.Env) (r : Reg64) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0))).eval env = !(env.regs r == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply]

omit [XHost] in
/-- A raw block's bytes are a pending `free`'s. -/
theorem raw_free {d d' : DataMem} (hl : ∀ q, live d' q = live d q) {v : BitVec 64} {e : Nat} (hv : VecAt d v e)
    {cap ptr : BitVec 64} (hc : word d v = cap) (hp : ptrAt d v = ptr) {q : BitVec 64}
    (hin : InRange (blkR d v e).1 (blkR d v e).2 q) : cap ≠ 0 ∧ InRange ptr (szOf d' ptr) q := by
  have h0 : capAt d v ≠ 0 := fun h0 => by simp [blkR, blkAt, h0, InRange] at hin
  refine ⟨fun h => h0 (by unfold capAt; rw [hc, h]; rfl), ?_⟩
  obtain ⟨-, hlv, -⟩ := hv.own h0
  simp only [blkR, blkAt, h0, ↓reduceIte] at hin
  rw [← hp]
  unfold szOf
  rw [hl, hlv]
  exact hin

/-- **From the node's return** to the cut at 1513. -/
theorem afterNode (hpre : Pre K Kn M m) {st st1 st' : MachineState} (hbd : Body K m st)
    {c : CompiledV} {r : InputW} (hc : compiledOf (guestOf m) = some c) (hi : decodeW (inputOf m) = some r)
    (hn : NIn m st.data.dmem c r) {rate cs ps cx px a n cc : BitVec 64}
    (hws : WordsAt st.data.dmem (G m) (wsE m rate cs ps cx px a n cc))
    (hown : FvPCuts.OwnX K m st.data (dropsE m cs ps cx px a n cc))
    (ha : AtCall m st.data.dmem st1.data) (hbx : reg st1.data .rbx = fa m 11792) (hbp : reg st1.data .rbp = cc)
    (hin : NodeAggDefs.inOf st1.data = nodeIn (progOf c) r)
    (hg : NodeAggCallees.progV M.F st1.data.dmem (NodeAggDefs.gP st1.data) = guestOfC c)
    (hpc' : st'.pc = Host.addrOf (k + 1513)) (hsp' : rspOf st'.data = rspOf st1.data + 8#64)
    (hpost : NodeAggDefs.Post Kn M.F st1.data st'.data) : At k K m 1513 (INRO M K Kn m) st' := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hpost' := hpost
  obtain ⟨-, hso, hsv, hlv, -, -⟩ := hpost
  have hf := frs hpre ha
  have hk1 : Kept m.dmem st1.data.dmem := hbd.kept.trans ha.kept
  have hrw := rawB_eq ha
  have hrf : ∀ b ∈ NodeAggDefs.rawBlks st1.data, ∀ t < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 t) = none := by
    rw [hrw]
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hn.nf.fresh _ (by simp [hpL])
    · exact hn.nf.fresh _ (by simp [hpL])
  have hnr : ∀ q, (m.dmem.get? q).isSome → ¬InAny (NodeAggDefs.rawBlks st1.data) q := fun q hq ⟨b, hb, hin'⟩ =>
    notIn_new (hrf b hb) hq hin'
  have hk' : Kept m.dmem st'.data.dmem := fun q hq => hsv.2.1 q (hnr q hq) (hk1 q hq)
  have hY : SameOutside st.data.dmem st'.data.dmem (Y Kn m st1.data) := ha.wr.trans hso
  have hdf' : st'.data.df = m.df := hsv.2.2.trans (ha.df.trans hpre.stk.df.symm)
  have hw : ∀ o v, (o, v) ∈ wsE m rate cs ps cx px a n cc → word st.data.dmem (fa m o) = v := fun o v h => hws _ h
  refine ⟨hpc', ⟨by rw [hsp', ha.rsp]; exact BitVec.sub_add_cancel _ _, hbd.saves.keep hY fun w hw' j hj => ?_, hdf',
    (hbd.fr.trans hY).mono fun q h => h.elim id (y_wr hpre ha hn.nf hk1), hk'⟩,
    c, r, st1.data, hc, hi, hin, hg, ha.rdi, ha.rsp, hk1, hpost', hrf, a, n, cc, ?_, (hsv.1 .rbx rfl).trans hbx,
    (hsv.1 .rbp rfl).trans hbp, ?_⟩
  · have hw1 : w.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    rw [← sa_add]
    exact y_frame hpre ha hn.nf hk1 (o := 19608 + w.1) (by omega) (by omega) (by omega) j hj
  · have hw0 : WordsAt st.data.dmem (G m) [(24, a), (40, n), (256, oP m), (264, reg m .r9)] := fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact hws _ (by simp [wsE])
    refine hw0.keep hY fun p hp j hj => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact y_frame hpre ha hn.nf hk1 (o := 24) (by omega) (by omega) (by omega) j hj
    · exact y_frame hpre ha hn.nf hk1 (o := 40) (by omega) (by omega) (by omega) j hj
    · exact y_frame hpre ha hn.nf hk1 (o := 256) (by omega) (by omega) (by omega) j hj
    · exact y_frame hpre ha hn.nf hk1 (o := 264) (by omega) (by omega) (by omega) j hj
  · have hdf1 : st1.data.df = st.data.df := ha.df.trans (hbd.df.trans hpre.stk.df).symm
    refine ownE_node hpre (ownE_walk hpre hown ha.wr hk1 hdf1) (rb := NodeAggDefs.rawBlks st1.data)
      (fun q ⟨b, hb, hq⟩ => ?_) hso (fun q hq => ?_) (fun q hq hr' => hlv q hq hr') hk' hsv.2.2
    · rw [hrw] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact .inr (raw_free hf.live hn.x.1 (hw 144 cx (by simp [wsE]))
          (by unfold ptrAt; rw [fa_add]; exact hw 152 px (by simp [wsE])) hq)
      · exact .inl (raw_free hf.live hn.s.1 (hw 168 cs (by simp [wsE]))
          (by unfold ptrAt; rw [fa_add]; exact hw 176 ps (by simp [wsE])) hq)
    · rcases hq with hq | hq
      · have hq' := hq
        rw [wrL_eq ha] at hq
        obtain ⟨w, hw', hin'⟩ := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inr (.inl hin')
        · have hW : (MallocKit.W Kn st1.data).toNat = (rspOf m).toNat - 19664 - (stack + Kn) := by
            unfold MallocKit.W; rw [ha.rsp, toNat_below (by rw [g8_nat hpre]; omega), g8_nat hpre]
          rw [inRange_iff (by rw [hW]; omega), hW] at hin'
          exact .inl ⟨by rw [n4]; omega, by omega⟩
        · have f := fa_nat hpre (o := 0) (by omega)
          rw [inRange_iff (by rw [f]; omega), f] at hin'
          exact .inl ⟨by rw [n4]; omega, by omega⟩
        · exact .inr (.inr (.inl ⟨_, by rw [hrw]; simp, hin'⟩))
        · exact .inr (.inr (.inl ⟨_, by rw [hrw]; simp, hin'⟩))
        · exact .inr (.inr (.inr (.inl hin')))
      · exact .inr (.inr (.inr (.inr hq)))

omit [XHost] [AllocModel] in
/-- The frame words at 1480 are off the word at 32. -/
theorem wsE_ok (rate cs ps cx px a n c : BitVec 64) : WsOk (wsE m rate cs ps cx px a n c) := by
  intro w hw
  simp only [wsE, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold frame
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **The node's step**, given the node's stack covering its callees' and the decoded data at its call (`NodeX`). -/
theorem nodeOk (hKc : 1424 + Kc ≤ Kn) (hnx : NodeX M K Kn) : NodeOk M k K Kn Kc := by
  intro hp hc m hpre st hA
  obtain ⟨r, rest, hrun, hlr, ⟨c, hc', hpg⟩, hch, hx, hs, hnf, hnd, h13, cs, ps, cx, px, a, n, cc, hws, hown⟩ :=
    hA.inv
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hal := hpre.al
  have hk := hA.bd.kept
  have hn : NIn m st.data.dmem c r := ⟨hpg, hch, hx, hs, hnf⟩
  have hws' : WordsAt st.data.dmem (G m) (wsE m (BitVec.ofNat 64 r.logInvRate) cs ps cx px a n cc) := hws
  have hwf := E_wf hpre hk (Host.addrOf (k + 1513)).toBitVec
  have h16 : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by rw [toNat_below (by rw [n5]; omega), n5]; omega
  have hm := (E_match hA.bd.rsp (Host.addrOf (k + 1513)).toBitVec).withAlign (r := 0) (k := 4) (by
    show (G m - 16#64).toNat % 2 ^ 4 = 0
    rw [h16]; omega)
  ok_split f1480 with a0 m0 k0 rg sp ww di si dx cx' r8 r9 bx bp kp l16 l416 l424 l432 l448 l456 l464
  refine walk_then hp w1480 hwf (by walk_ret) hA.pc hm ⟨fun st1 hh => ?_, fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · have h0 := hh.2.1.1
    dsimp only at h0
    rw [notZ, Bool.not_eq_true', beq_eq_false_iff_ne] at h0
    have hne : rest ≠ [] := fun he => h0 (by
      apply BitVec.eq_of_toNat_eq
      show (reg st.data .r13).toNat = _
      rw [h13, he]; rfl)
    have hans : ans M m = .error .decode := by
      unfold ans fvModel; rw [hc', decode_none hrun hne]
    have hT : TP k K m 1480 (dropsE m cs ps cx px a n cc) (wsE m (BitVec.ofNat 64 r.logInvRate) cs ps cx px a n cc)
        st := ⟨hA.pc, hA.bd, hown.own, hws'⟩
    refine Eventually.mono (errE hp hpre (specs hc) (leafAt hpre hT hh rfl a0 m0).1 (by simp [wsE])
      (by simp [wsE]) (by simp [wsE]) (by simp [wsE]) (by simp [wsE]) (by simp [wsE]) (by simp [wsE])
      (wsE_ok _ _ _ _ _ _ _ _)
      hans) fun _ h => .inr h
  · exfalso
    have h0 := hh.2.1.1
    dsimp only at h0
    have hw120 : word st.data.dmem (fa m 120) = cc := hws (120, cc) (by simp)
    rw [loadM, beq_iff_eq, show (E m st.data (Host.addrOf (k + 1513)).toBitVec).load 0 136 8 =
      word st.data.dmem (fa m 120) from E_load hpre hk _ (o := 120) (by decide), hw120] at h0
    have hcap := hch.1.capOk
    unfold capAt at hcap
    rw [hw120, h0] at hcap
    exact absurd hcap (by decide)
  · obtain ⟨hm1, hc1, hpc1⟩ := hh
    have h1 := hc1.2.1
    dsimp only at h1
    rw [notZ, Bool.not_eq_false', beq_iff_eq] at h1
    have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by
      rw [← h13]; show (reg st.data .r13).toNat = 0; rw [show reg st.data .r13 = 0 from h1]; rfl)
    obtain ⟨ha, hbx, hbp, -⟩ := atCall_of hpre hA.bd hm1 hws'
    have hi := decode_some hrun hr0
    obtain ⟨hpreN, hin, hg⟩ :=
      nodePre hpre hKc ha hk hA.bd.fr hc' hi hn (hws (80, BitVec.ofNat 64 r.logInvRate) (by simp)) (by omega)
        (hnx m st.data st1.data c r hpre ha hk hA.bd.fr hc' hi hn (hnd c hc'))
    exact call_leaf hpc1 hc.node hpreN fun st' hpc' hsp' hpost =>
      .done _ (.inl (afterNode hpre hA.bd hc' hi hn hws' hown ha hbx hbp hin hg hpc' hsp' hpost))

end

end

end X86.Pilot.FvPNode
