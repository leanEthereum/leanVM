module

public import X86.Pilot.NodeAggStepLists7
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: walk `w146`, past the last child

`w146`'s second leaf (`leaf1`): the last child's vectors copied, the lists' vector set up for the sort (capacity 304,
pointer 312, length 320; pointer and length at 8 and 16), to 174 with every child's lists.
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- `48 n` as the code computes it. -/
theorem mul48 : ∀ n < 17, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
    (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (48 * n) := by
  decide +kernel

/-- Frame words through writes in region 0 and to bytes outside the window. -/
theorem ws_lim2 (hpre : Pre K Kc F m) {d d' : DataMem} {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws)
    {lim : List (Nat × Nat × Nat)} {R : BitVec 64 → Prop} (hf : SameOutside d d' (fun q => InLim m lim q ∨ R q))
    (hR : ∀ q, R q → (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → False)
    (hok : ws.all (fun p => decide (p.1 + 8 ≤ 1376) && lim.all fun q => decide (q.2.2 ≤ p.1 + 32) ||
      decide (p.1 + 40 ≤ q.2.1)) = true) : WordsAt d' (G m) ws := by
  obtain ⟨h1, h2, h3, hw, hg, -, hr, -⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  have hp' := List.all_eq_true.mp hok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp'
  have e1 : (G m + BitVec.ofNat 64 p.1).toNat = (G m).toNat + p.1 :=
    toNat_add_ofNat _ _ (by omega_only [hp', hg, h1, h2, h3])
  have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (G m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [hp', hi, hg, h1, h2, h3]), e1]
  rcases hx with ⟨q, hq, a, b⟩ | hx
  · have hq' := hp'.2 q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
    rw [e] at a b
    omega_only [hq', a, b, hi, hg, hr, h1, h2]
  · exact hR _ hx (by omega_only [e, hg, hw, h1, h2]) (by omega_only [e, hp', hi, hg, h1, h2])

/-- **Past the last child** (`w146`'s second leaf, to 174). -/
theorem leaf1 (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState} (hA : At146 k K m i B st)
    (hwf : (E146 k m st B i).WF) {st1 : MachineState} (hm1 : Match (E146 k m st B i) w146.S1 st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 174)) (hnl : i + 1 = nCh m) : At k K m 174 (ISort m 0) st1 := by
  have hB := hA.bd
  have hi := hA.lt
  have hb := hA.blk
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hn16 := nch_le hpre
  have hR := r0_map hpre hB.ko
  ok_split w146_ok with k0 bx0 bp0 sp0 r150 a24 a16 a8 a0 a40 a32 ww0 rg0 k1 ax1 bx1 cx1 dx1 bp1 sp1 r131 r141 r151
    m40 m48 m352 m344 m336 b24 b16 b8 b0 b40 b32 ww1 rg1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => InLim m [(0, 40, 56), (0, 336, 360)] q ∨
      ((B + BitVec.ofNat 64 (48 * i)).toNat ≤ q.toNat ∧ q.toNat < (B + BitVec.ofNat 64 (48 * i)).toNat + 48)) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', a, c⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ : R0 m = b ∧ 1424 = sz := by simpa [Env.ofMachine_regions] using hb'
        exact .inl ⟨(0, 40, 56), by simp, a, c⟩
      · obtain ⟨rfl, rfl⟩ : R0 m = b ∧ 1424 = sz := by simpa [Env.ofMachine_regions] using hb'
        exact .inl ⟨(0, 336, 360), by simp, a, c⟩
      · obtain ⟨rfl, rfl⟩ : B + BitVec.ofNat 64 (48 * i) = b ∧ 48 = sz := by
          simpa [Env.ofMachine_regions] using hb'
        exact .inr ⟨by simpa using a, c⟩
  have win : ∀ q : BitVec 64, InLim m [(0, 40, 56), (0, 336, 360)] q →
      (W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat :=
    fun q hx => by
      have := inLim_le (lo := 40) (hi := 360) (by decide) hx
      exact ⟨by omega_only [this, hr, hw, h1, h2], by omega_only [this, hr, hs, h1, h2]⟩
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 32).trans (r0_g m))
  have hliv : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun j hj hx => hx.elim
    (fun hx => win_reg hpre (win _ hx).1 (by have := (win _ hx).2; omega_only [this, hs]) j hj rfl)
    fun hx => (r1_facts hpre hA hx.1 hx.2).2.1 (base_in hj)
  have hR1 : ∀ q : BitVec 64, ((B + BitVec.ofNat 64 (48 * i)).toNat ≤ q.toNat ∧
      q.toNat < (B + BitVec.ofNat 64 (48 * i)).toNat + 48) → (W K m).toNat ≤ q.toNat →
      q.toNat < (rspOf m).toNat + 8 → False := fun q hx => (r1_facts hpre hA hx.1 hx.2).2.2.1
  -- The frame's words.
  have hwG : ∀ o, o + 40 ≤ 1424 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym w146.S1.mem 0 (o + 32) 8).eval (E146 k m st B i) := fun o ho => by
    rw [show G m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 (o + 32) from (r0_fa m o).symm]
    exact hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg1]; rfl) rfl (by omega)
  have hLd : ∀ o, o + 8 ≤ 1424 → (E146 k m st B i).load 0 o 8 = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hR.1 ho
  have hW : ∀ p ∈ ws141 m B, word st.data.dmem (G m + BitVec.ofNat 64 p.1) = p.2 := hA.ws
  have l424 : (E146 k m st B i).load 0 424 8 = B := by
    rw [hLd 424 (by decide), show R0 m + BitVec.ofNat 64 424 = fa m 392 from r0_fa m 392]
    exact hW (392, B) (by simp [ws141])
  have l120 : (E146 k m st B i).load 0 120 8 = reg m .rcx := by
    rw [hLd 120 (by decide), show R0 m + BitVec.ofNat 64 120 = fa m 88 from r0_fa m 88]
    exact hW (88, reg m .rcx) (by simp [ws141, ws66])
  have l416 : (E146 k m st B i).load 0 416 8 = reg m .rcx := by
    rw [hLd 416 (by decide), show R0 m + BitVec.ofNat 64 416 = fa m 384 from r0_fa m 384]
    exact hW (384, reg m .rcx) (by simp [ws141])
  have l112 : (E146 k m st B i).load 0 112 8 = outOf m := by
    rw [hLd 112 (by decide), show R0 m + BitVec.ofNat 64 112 = fa m 80 from r0_fa m 80]
    exact hW (80, outOf m) (by simp [ws141])
  have l80 : (E146 k m st B i).load 0 80 8 = rsH m := by
    rw [hLd 80 (by decide), show R0 m + BitVec.ofNat 64 80 = fa m 48 from r0_fa m 48]
    exact hW (48, rsH m) (by simp [ws141])
  have l64 : (E146 k m st B i).load 0 64 8 = rxH m := by
    rw [hLd 64 (by decide), show R0 m + BitVec.ofNat 64 64 = fa m 32 from r0_fa m 32]
    exact hW (32, rxH m) (by simp [ws141])
  have h312 : word st1.data.dmem (fa m 312) = B := by
    show word st1.data.dmem (G m + BitVec.ofNat 64 312) = B
    rw [hwG 312 (by decide), m344]
    exact l424
  have hk66 : WordsAt st1.data.dmem (G m) (ws66 m) :=
    ws_lim2 hpre (fun p hp => hA.ws p (by simp only [ws141, List.mem_cons]; exact .inr (.inr (.inr (.inr (.inr
      (.inr hp))))))) hf1 hR1 (by simp [ws66])
  -- The lists.
  have hw0 : ∀ o ∈ [0, 8, 16, 24, 32, 40], word st1.data.dmem (B + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) =
      word st.data.dmem (fa m 704 + BitVec.ofNat 64 o) := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cpy146 hpre hA hwf hm1 rg1 (by decide) b0
    · exact cpy146 hpre hA hwf hm1 rg1 (by decide) b8
    · exact cpy146 hpre hA hwf hm1 rg1 (by decide) b16
    · exact cpy146 hpre hA hwf hm1 rg1 (by decide) b24
    · exact cpy146 hpre hA hwf hm1 rg1 (by decide) b32
    · exact cpy146 hpre hA hwf hm1 rg1 (by decide) b40
  have hls := lists_add hi hb.nw hA.ls hA.nw hf1 hk1 (fun q hq => hq.elim (fun hx => by
      have hs' := win_some hpre (win q hx).1 (by have := (win q hx).2; omega_only [this, hs])
      exact ⟨notIn_new (fun t ht => hb.fr t (by omega_only [ht, hi])) hs', old_notIn hA.ls hA.nw hs'⟩)
      fun hx => ⟨(r1_facts hpre hA hx.1 hx.2).2.2.2.1, (r1_facts hpre hA hx.1 hx.2).2.2.2.2⟩) hliv hw0
  rw [hnl] at hls
  have hn0 : nCh m ≠ 0 := by omega
  -- Bytes of the frame below 704 the walk does not write.
  have hnot : ∀ o, o < 704 → ¬(8 ≤ o ∧ o < 24) → ¬(304 ≤ o ∧ o < 328) →
      ¬(InLim m [(0, 40, 56), (0, 336, 360)] (fa m o) ∨ ((B + BitVec.ofNat 64 (48 * i)).toNat ≤ (fa m o).toNat ∧
        (fa m o).toNat < (B + BitVec.ofNat 64 (48 * i)).toNat + 48)) := fun o ho h0 h1' hx => by
    have hf := fa_nat hpre (o := o) (by omega)
    refine hx.elim (fun ⟨p, hp, a, c⟩ => ?_) fun hx => hR1 _ hx (by rw [hf]; omega_only [hg, hw, h1, h2])
      (by rw [hf]; omega_only [ho, hg, h1, h2])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hf] at a c
    rcases hp with rfl | rfl
    · dsimp only at a c; omega_only [a, c, h0, hg, hr, h1, h2]
    · dsimp only at a c; omega_only [a, c, h1', hg, hr, h1, h2]
  have hfr : ∀ o, o < 704 → ¬(8 ≤ o ∧ o < 24) → ¬(304 ≤ o ∧ o < 328) →
      st1.data.dmem.get? (fa m o) = st.data.dmem.get? (fa m o) := fun o ho h0 h1' => hf1 _ (hnot o ho h0 h1')
  refine ⟨hpc1, body_new hpre hB hf1 (fun q hq => hq.elim (fun hx => .inl (win q hx))
    (fun hx => .inr (.inr (r1_facts hpre hA hx.1 hx.2).1))) hk1 hm1.df hsp1 (fun q _ => hliv q), Nat.zero_le _,
    fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, ?_, by rw [h312]; exact hls, fun _ => ?_⟩
  · rw [reg_of hm1 dx1, h312, Nat.mul_zero, BitVec.add_zero]; exact l424
  · rw [reg_of hm1 ax1, h312]
    show BinOp.apply .add .W64 ((E146 k m st B i).load 0 424 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
      ((E146 k m st B i).load 0 120 8) (BinOp.apply .mul .W64 ((E146 k m st B i).load 0 120 8)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [l424, l120, rcx_eq, mul48 _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_all hm1 k1 (q := .r12) (by simp)]; exact hA.r12
  · rw [reg_of hm1 r131]; exact l112
  · rw [reg_of hm1 r141]; exact l80
  · rw [reg_of hm1 r151]; exact l64
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | hp
    · show word st1.data.dmem (G m + BitVec.ofNat 64 8) = word st1.data.dmem (fa m 312)
      rw [hwG 8 (by decide), m40, h312]; exact l424
    · show word st1.data.dmem (G m + BitVec.ofNat 64 16) = reg m .rcx
      rw [hwG 16 (by decide), m48]; exact l120
    · show word st1.data.dmem (G m + BitVec.ofNat 64 304) = reg m .rcx
      rw [hwG 304 (by decide), m336]; exact l416
    · show word st1.data.dmem (G m + BitVec.ofNat 64 320) = reg m .rcx
      rw [hwG 320 (by decide), m352]; exact l120
    · exact hk66 p hp
  · rw [ite_eq_right hn0, hfr 6 (by decide) (by decide) (by decide)]; exact hA.ne
  · rw [daFr_keep hf1 fun o ho => hnot o (by omega_only [ho]) (by omega_only [ho]) (by omega_only [ho])]
    exact hA.da
  · rw [h312]
    exact ⟨hb.nz, (hliv B).trans hb.live, hb.map.of_kept hk1, hb.nw, hb.ag, hb.fr⟩

end

end X86.Pilot.NodeAggStepLists
