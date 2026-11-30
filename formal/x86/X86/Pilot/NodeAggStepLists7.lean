module

public import X86.Pilot.NodeAggStepLists6
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: walk `w146`, the next child

Walk `w146`'s environment (`E146`: the frame, the lists' block at `48 i`), its copy (`cpy146`), its writes in the
lists' block (`r1_facts`: none at the entry, outside the registry, the window, the earlier lists and every list's
block); its first leaf, back to 141 with child `i + 1` next (`leaf0`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- `w146`'s environment. -/
abbrev E146 (k : Nat) (m : MachineData) (st : MachineState) (B : BitVec 64) (i : Nat) : Env :=
  Env.ofMachine st.data [(R0 m, 1424), (B + BitVec.ofNat 64 (48 * i), 48)] (fun _ => 0) (Host.addrOf (k + 146)).toBitVec

omit [XHost] [AllocModel] in
theorem ws141_le (m : MachineData) (B : BitVec 64) : ∀ p ∈ ws141 m B, p.1 + 8 ≤ 704 := by
  intro p hp
  simp only [ws141, ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [XHost] in
theorem base_in {j : Nat} (hj : j < size) : InRange base size (base + BitVec.ofNat 64 j) := by
  have bnw := AllocModel.base_nw
  unfold NoWrap at bnw
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- A byte of the window is data memory at the entry. -/
theorem win_some (hpre : Pre K Kc F m) {q : BitVec 64} (a : (W K m).toNat ≤ q.toNat)
    (b : q.toNat < (rspOf m).toNat + 8) : (m.dmem.get? q).isSome := by
  obtain ⟨h1, -, -, hw, -⟩ := geo hpre
  have hn := hpre.stk.wNw
  unfold NoWrap at hn
  have e : q = W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [e]
  exact hpre.stk.wMap _ (by omega)

/-- A word `w146` copies from the frame at 704. -/
theorem cpy146 (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} (hA : At146 k K m i B st)
    (hwf : (E146 k m st B i).WF) {S : SState} {d' : MachineData} (hm : Match (E146 k m st B i) S d')
    (hrg : S.regions = [1424, 48]) {o : Nat} (ho : o + 8 ≤ 48) (hl : loadSym S.mem 1 o 8 = .load 0 (736 + o) 8) :
    word d'.dmem (B + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) =
      word st.data.dmem (fa m 704 + BitVec.ofNat 64 o) := by
  rw [hm.word hwf (r := 1) (sz := 48) (by rw [hrg]; rfl) rfl ho, hl]
  show (E146 k m st B i).load 0 (736 + o) 8 = _
  rw [load_eq (r := 0) rfl (r0_map hpre hA.bd.ko).1 (by omega), add_ofNat_add (R0 m) 736 o,
    show R0 m + BitVec.ofNat 64 736 = fa m 704 from r0_fa m 704]

/-- **A byte `w146` writes in the lists' block**: none at the entry, outside the registry and the window, the
earlier lists' headers and every list's block. -/
theorem r1_facts (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} (hA : At146 k K m i B st)
    {q : BitVec 64} (a : (B + BitVec.ofNat 64 (48 * i)).toNat ≤ q.toNat)
    (b : q.toNat < (B + BitVec.ofNat 64 (48 * i)).toNat + 48) :
    m.dmem.get? q = none ∧ ¬InRange base size q ∧
      ((W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → False) ∧ ¬InRange B (48 * i) q ∧
      ¬InAny (lBlks st.data.dmem B i ++ [blkR st.data.dmem (fa m 704) 64, blkR st.data.dmem (fa m 728) 64]) q := by
  have hi := hA.lt
  have hb := hA.blk
  have hbn := hb.nw
  unfold NoWrap at hbn
  have hBi : (B + BitVec.ofNat 64 (48 * i)).toNat = B.toNat + 48 * i :=
    toNat_add_ofNat _ _ (by omega_only [hbn, hi])
  rw [hBi] at a b
  have hm : m.dmem.get? q = none := by
    have := hb.fr (q.toNat - B.toNat) (by omega_only [a, b, hi])
    rwa [show B + BitVec.ofNat 64 (q.toNat - B.toNat) = q by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega_only [a, b, hbn, hi])]; omega_only [a]] at this
  refine ⟨hm, fun hq => ?_, fun c d => ?_, fun hq => ?_, inB_notIn hA.ls hA.nw (by omega_only [hi])
    (by omega_only [a]) (by omega_only [a, b, hi])⟩
  · have ag := hb.ag
    have bnw := AllocModel.base_nw
    unfold Apart at ag
    unfold NoWrap at bnw
    rw [inRange_iff bnw] at hq
    omega_only [ag, hq, a, b, hi]
  · have := win_some hpre c d
    rw [hm] at this
    exact absurd this (by decide)
  · rw [inRange_iff (by omega_only [hbn, hi])] at hq
    omega_only [hq, a]

/-- **The next child** (`w146`'s first leaf, back at 141). -/
theorem leaf0 (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} (hA : At146 k K m i B st)
    (hwf : (E146 k m st B i).WF) {st1 : MachineState} (hm1 : Match (E146 k m st B i) w146.S0 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 141)) (hnx : i + 1 < nCh m) : At k K m 141 (ILists m (i + 1)) st1 := by
  have hB := hA.bd
  have hi := hA.lt
  have hb := hA.blk
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  ok_split w146_ok with k0 bx0 bp0 sp0 r150 a24 a16 a8 a0 a40 a32 ww0 rg0 k1 ax1 bx1 cx1 dx1 bp1 sp1 r131 r141 r151
    m40 m48 m352 m344 m336 b24 b16 b8 b0 b40 b32 ww1 rg1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => (B + BitVec.ofNat 64 (48 * i)).toNat ≤ q.toNat ∧
      q.toNat < (B + BitVec.ofNat 64 (48 * i)).toNat + 48) :=
    (frR hm1 hwf ww0 (r := 1) rfl (by decide)).mono fun q ⟨p, hp, a, c⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by simpa using a, c⟩
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hliv : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun j hj hx => (r1_facts hpre hA hx.1 hx.2).2.1 (base_in hj)
  have hfr : ∀ q, (G m).toNat ≤ q.toNat → q.toNat < (G m).toNat + 704 →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q a c =>
    hf1 q fun hx => (r1_facts hpre hA hx.1 hx.2).2.2.1 (by omega_only [a, hg, hw, h1, h2])
      (by omega_only [c, hg, h1, h2])
  have hws1 : WordsAt st1.data.dmem (G m) (ws141 m B) := hA.ws.keep hf1 fun p hp j hj hx => by
    have hp1 := ws141_le m B p hp
    have e1 : (G m + BitVec.ofNat 64 p.1).toNat = (G m).toNat + p.1 :=
      toNat_add_ofNat _ _ (by omega_only [hp1, hg, h1, h2, h3])
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (G m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [hp1, hj, hg, h1, h2, h3]), e1]
    exact (r1_facts hpre hA hx.1 hx.2).2.2.1 (by omega_only [e, hg, hw, h1, h2])
      (by omega_only [e, hp1, hj, hg, h1, h2])
  have hb392 : word st1.data.dmem (fa m 392) = B := hws1 (392, B) (by simp [ws141])
  have hw0 : ∀ o ∈ [0, 8, 16, 24, 32, 40], word st1.data.dmem (B + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) =
      word st.data.dmem (fa m 704 + BitVec.ofNat 64 o) := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cpy146 hpre hA hwf hm1 rg0 (by decide) a0
    · exact cpy146 hpre hA hwf hm1 rg0 (by decide) a8
    · exact cpy146 hpre hA hwf hm1 rg0 (by decide) a16
    · exact cpy146 hpre hA hwf hm1 rg0 (by decide) a24
    · exact cpy146 hpre hA hwf hm1 rg0 (by decide) a32
    · exact cpy146 hpre hA hwf hm1 rg0 (by decide) a40
  have hls := lists_add hi hb.nw hA.ls hA.nw hf1 hk1
    (fun q hq => ⟨(r1_facts hpre hA hq.1 hq.2).2.2.2.1, (r1_facts hpre hA hq.1 hq.2).2.2.2.2⟩) hliv hw0
  refine ⟨hpc1, body_new hpre hB hf1 (fun q hq => .inr (.inr (r1_facts hpre hA hq.1 hq.2).1)) hk1 hm1.df hsp1
    (fun q _ => hliv q), pts_all hpre, by rw [nC_eq]; exact hnx, by rw [hb392]; exact hls, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · rw [reg_all hm1 k0 (q := .r13) (by simp), hb392]; exact hA.r13
  · rw [reg_of hm1 bx0]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .rbx) = _
    rw [hA.rbx, addN, show 48 + 48 * i = 48 * (i + 1) by omega]
  · rw [reg_all hm1 k0 (q := .r14) (by simp)]; exact hA.r14
  · rw [reg_of hm1 r150]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (st.data.regs.get64 .r15) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hA.r15, chA, chA, BitVec.add_comm (BitVec.ofNat 64 160), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · rw [reg_of hm1 bp0]; exact (eval_ptr rfl 736).trans (r0_fa m 704)
  · rw [reg_all hm1 k0 (q := .r12) (by simp)]; exact hA.r12
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | hp
    · exact hws1 _ (by simp [ws141])
    · exact hws1 _ (by simp [ws141])
    · exact hws1 _ (by simp [ws141])
    · exact hws1 _ (by simp [ws141])
    · exact hws1 _ (by simp [ws141])
    · exact hws1 p (by simp only [ws141, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr (.inr hp))))))
  · rw [hfr _ (by rw [fa_nat hpre (o := 6) (by decide)]; omega_only [])
      (by rw [fa_nat hpre (o := 6) (by decide)]; omega_only [])]
    exact hA.ne
  · rw [daFr_keep hf1 fun o ho hx => (r1_facts hpre hA hx.1 hx.2).2.2.1
      (by rw [fa_nat hpre (by omega_only [ho])]; omega_only [hg, hw, h1, h2])
      (by rw [fa_nat hpre (by omega_only [ho])]; omega_only [ho, hg, h1, h2])]
    exact hA.da
  · rw [hb392]
    exact ⟨hb.nz, (hliv B).trans hb.live, hb.map.of_kept hk1, hb.nw, hb.ag, hb.fr⟩

end

end X86.Pilot.NodeAggStepLists
