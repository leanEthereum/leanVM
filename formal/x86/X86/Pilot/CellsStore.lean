module

public import X86.Pilot.CellsGrow
public meta import X86.Code.F.Cells_19d5c705
public meta import X86.Sym

/-!
# `cells`: the store, the move to `out`, and the contract

The `F128` at the slot after the elements, the local length, the header copied to `out`, the pops, the return
(`store`, its leaf's facts by `stFrame`, `stHdr`, `stElems`, `stPost`), and the contract (`spec`).
-/

namespace X86.Pilot.Cells

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushSiteKit
  X86.Pilot.CellsWalks X86.Code.F.Cells_19d5c705

@[expose] public section

variable [AllocModel] [XHostV]

/-- The slot after the elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (L m) + BitVec.ofNat 64 (16 * nC m)

/-- The store's environment: the frame, `out`, the slot. -/
abbrev Es (st : MachineState) (m : MachineData) : Env :=
  Env.ofMachine st.data [(B m, 88), (outOf m, 24), (sl st.data.dmem m, 16)] (fun _ => 0) 0

omit [XHostV] in
/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} {st : MachineState} (hS : St m st) :
    capAt st.data.dmem (L m) ≠ 0 ∧ (ptrAt st.data.dmem (L m)).toNat + capAt st.data.dmem (L m) * 16 ≤ 2 ^ 64 ∧
      16 * nC m + 16 ≤ capAt st.data.dmem (L m) * 16 ∧
      (sl st.data.dmem m).toNat = (ptrAt st.data.dmem (L m)).toNat + 16 * nC m ∧
      ((ptrAt st.data.dmem (L m)).toNat + capAt st.data.dmem (L m) * 16 ≤ (W 296 m).toNat ∨
        (W 296 m).toNat + (stack + 304) ≤ (ptrAt st.data.dmem (L m)).toNat) ∧
      ((ptrAt st.data.dmem (L m)).toNat + capAt st.data.dmem (L m) * 16 ≤ (outOf m).toNat ∨
        (outOf m).toNat + 24 ≤ (ptrAt st.data.dmem (L m)).toNat) ∧
      ((ptrAt st.data.dmem (L m)).toNat + capAt st.data.dmem (L m) * 16 ≤ base.toNat ∨
        base.toNat + size ≤ (ptrAt st.data.dmem (L m)).toNat) := by
  have hlt := hS.lt
  have hc : capAt st.data.dmem (L m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, -⟩ := hS.vec.own hc
  have bW := hS.bW
  have bO := hS.bO
  unfold NoWrap at o4
  unfold Apart at bW bO o5
  refine ⟨hc, o4, by omega, ?_, bW, bO, o5⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
theorem stBm {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : Mapped st.data.dmem (B m) 88 :=
  (frame_ok hpre).1.of_kept hS.ko

omit [XHostV] in
/-- The store's environment is well formed. -/
theorem stWf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : (Es st m).WF := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, o3, o4, -, -⟩ := hS.vec.own hc
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 16 := mapped_sub o3 o4 (by omega) (by omega)
  have hsN : NoWrap (sl st.data.dmem m) 16 := by unfold NoWrap; omega_only [n1, n2, n3]
  have oB : (B m).toNat + 88 ≤ (outOf m).toNat ∨ (outOf m).toNat + 24 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, o0, oW]
  have sB : (B m).toNat + 88 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 16 ≤ (B m).toNat := by
    omega_only [hB, hW, h0, w0, n1, n2, n3, n4]
  have so : (outOf m).toNat + 24 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 16 ≤ (outOf m).toNat := by
    omega_only [n1, n2, n3, n5]
  have hBn' := hBn
  have hoN' := hpre.oN
  have hsN' := hsN
  unfold NoWrap at hBn' hoN' hsN'
  unfold Es
  env_with [⟨stBm hpre hS, hBn⟩, ⟨hpre.oM.of_kept hS.ko, hpre.oN⟩, ⟨hsM, hsN⟩] [oB, sB, so, hBn', hoN', hsN']

/-- The walk's writes: the local length, `out`, the slot. -/
theorem stFrame {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    SameOutside st.data.dmem st'.data.dmem (fun q => InRange (B m + BitVec.ofNat 64 32) 8 q ∨
      InRange (outOf m) 24 q ∨ InRange (sl st.data.dmem m) 16 q) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  ok_split wS_ok with hk hsp hpop hw0 hw8 hw16 hw32 hs0 hs8 hww hr
  refine ((hm'.sameOutside_within (stWf hpre hS) hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    left
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0])]; omega_only [hB, hW, h0, w0]),
      toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0])]
    omega_only [h1, h2]
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right; left
    rw [inRange_iff (by omega_only [o0])]
    omega_only [h1, h2]
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right; right
    rw [inRange_iff (by omega_only [n1, n2, n3])]
    omega_only [h1, h2]

/-- `out`'s header after the store: the local vector's block, the length one more; the registry kept. -/
theorem stHdr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    ptrAt st'.data.dmem (outOf m) = ptrAt st.data.dmem (L m) ∧
      capAt st'.data.dmem (outOf m) = capAt st.data.dmem (L m) ∧ lenAt st'.data.dmem (outOf m) = nC m + 1 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  have hBm := stBm hpre hS
  ok_split wS_ok with hk hsp hpop hw0 hw8 hw16 hw32 hs0 hs8 hww hr
  have hO : ∀ o, o + 8 ≤ 24 →
      word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym wS.S0.mem 1 o 8).eval (Es st m) :=
    fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl ho
  have hLw : ∀ o, o + 8 ≤ 24 → (Es st m).load 0 (16 + o) 8 = word st.data.dmem (L m + BitVec.ofNat 64 o) :=
    fun o ho => by
      rw [load_eq (r := 0) rfl hBm (by omega)]
      unfold L
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlen := hS.lt
  have hcO := hS.vec.capOk
  refine ⟨?_, ?_, ?_, GrowKit.live_of_same hfw fun i hi => ?_⟩
  · unfold ptrAt
    rw [hO 8 (by decide), hw8]
    exact hLw 8 (by decide)
  · unfold capAt
    have := hO 0 (by decide)
    rw [BitVec.add_zero, hw0] at this
    rw [this]
    show ((Es st m).load 0 16 8).toNat = _
    rw [(hLw 0 (by decide) : (Es st m).load 0 16 8 = _), BitVec.add_zero]
  · unfold lenAt
    rw [hO 16 (by decide), hw16]
    show (BinOp.apply .add .W64 (reg st.data .r14) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.r14]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  · have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
    rintro (h | h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0])]; omega_only [hB, hW, h0, w0]),
        e, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0])] at h
      omega_only [h, hB, hW, h0, w0, wG, hi]
    · rw [inRange_iff (by omega_only [o0]), e] at h
      omega_only [h, oG, hi]
    · rw [inRange_iff (by omega_only [n1, n2, n3]), e, n3] at h
      omega_only [h, n1, n2, n6, hi]

/-- The elements after the store: the `F128` pushed. -/
theorem stElems {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    elems st'.data.dmem (ptrAt st.data.dmem (L m)) 2 (nC m + 1) = xsOf m ++ [[x0 m, x1 m]] := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  ok_split wS_ok with hk hsp hpop hw0 hw8 hw16 hw32 hs0 hs8 hww hr
  have hW2 : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 2 o 8).eval (Es st m) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 16) (by rw [hr]; rfl) rfl ho
  have hel : elem st'.data.dmem (ptrAt st.data.dmem (L m)) 2 (nC m) = [x0 m, x1 m] := by
    rw [elem2]
    have e0 := hW2 0 (by decide)
    rw [BitVec.add_zero, hs0] at e0
    have e8 := hW2 8 (by decide)
    rw [hs8] at e8
    show [word st'.data.dmem (sl st.data.dmem m), word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 8)] = _
    rw [e0, e8]
    show [reg st.data .r12, reg st.data .r13] = _
    rw [hS.r12, hS.r13]
  have hX : ∀ i < 8 * (2 * nC m), ¬(InRange (B m + BitVec.ofNat 64 32) 8 (ptrAt st.data.dmem (L m) +
      BitVec.ofNat 64 i) ∨ InRange (outOf m) 24 (ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i) ∨
      InRange (sl st.data.dmem m) 16 (ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i)) := by
    intro i hi
    have e : (ptrAt st.data.dmem (L m) + BitVec.ofNat 64 i).toNat = (ptrAt st.data.dmem (L m)).toNat + i :=
      toNat_add_ofNat _ _ (by omega_only [n1, n2, hi])
    rintro (h | h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0])]; omega_only [hB, hW, h0, w0]),
        e, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0])] at h
      omega_only [h, hB, hW, h0, w0, n1, n2, n4, hi]
    · rw [inRange_iff (by omega_only [o0]), e] at h
      omega_only [h, n1, n2, n5, hi]
    · rw [inRange_iff (by omega_only [n1, n2, n3]), e, n3] at h
      omega_only [h, hi]
  rw [elems_push' hfw hX, hS.xs, hel]

omit [XHostV] in
theorem St.word_at {m : MachineData} {st : MachineState} (hS : St m st) {o : Nat} {v : BitVec 64}
    (hp : (o, v) ∈ ws m) : word st.data.dmem (B m + BitVec.ofNat 64 o) = v := hS.words _ hp

/-- The contract's postcondition after the store. -/
theorem stPost {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : Post m st'.data := by
  obtain ⟨hB, hW, h0, w0, wG, b0, s0, sW, sG, o0, oW, oG, hL⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hwf := stWf hpre hS
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  obtain ⟨hp', hc', hl', hlive⟩ := stHdr hpre hS hm'
  ok_split wS_ok with hk hsp hpop hw0 hw8 hw16 hw32 hs0 hs8 hww hr
  refine ⟨⟨by rw [hl', hc']; exact hS.lt, by rw [hc']; exact hS.vec.capOk, fun h => ?_⟩, by
    rw [hp', hl']; exact stElems hpre hS hm', by rw [hp', hc']; exact hS.fresh,
    fun q hq => by rw [hlive]; exact hS.reg q (by rw [← hp']; exact hq), ?_,
    ⟨fun q hq => ?_, hS.ko.trans hk', hm'.df.trans hS.df⟩⟩
  · rw [hc'] at h ⊢
    rw [hp']
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := hS.vec.own h
    exact ⟨p1, by rw [hlive]; exact p2, p3.of_kept hk', p4, p5, hS.bO⟩
  · have hB32 : (B m + BitVec.ofNat 64 32).toNat = (rspOf m).toNat - 48 := by
      rw [toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0]), hB]
      omega_only [h0]
    rw [hp', hc']
    refine (hS.fr.trans (stFrame hpre hS hm')).mono fun q h => ?_
    rcases h with (h | h | h) | h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inr (inW hpre (o := 48) hB32 (by omega_only []) (by omega_only []) h)))
    · exact .inl h
    · exact .inr (.inl (in_below (o := 16 * nC m) (by rw [n3]) (by omega_only [n2]) h))
  · refine exit_saved (d := st.data) (R := [(B m, 88), (outOf m, 24), (sl st.data.dmem m, 16)]) (b := B m)
      (sz := 88) hm' (r := 0) rfl (stBm hpre hS) hpop (fun p hp => ?_) (fun q hq hn => ?_) q hq
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact hS.rbp | exact absurd (by simp [pops]) hn

omit [AllocModel] [XHostV] in
theorem b88 (m : MachineData) : B m + BitVec.ofNat 64 88 = rspOf m + 8#64 := by
  unfold B; rw [← r_add 80 m, BitVec.add_assoc]; rfl

/-- **The store**: the `F128` at the slot, the header moved to `out`, the return. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 21)) (hS : St m st) : Eventually (stepX) (Ret m) st := by
  have hrsp := hS.rsp
  have hr14 := hS.r14
  have hBm := stBm hpre hS
  have hn16 := hpre.n16
  have hm : Match (Es st m) SS st.data := by
    match_with using [SS, slotS, Es] [hrsp, hr14, sl] []
    · exact hS.rbx.trans (ptr0 rfl).symm
    · show BinOp.apply .add .W64 ((Es st m).load 0 24 8)
        (BinOp.apply .shl .W64 (reg st.data .r14) (BitVec.ofNat 64 4)) = (Es st m).base 2 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hBm (by decide), hr14, shl4 (by omega), Env.base_eq (r := 2) rfl,
        show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold sl ptrAt L
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  ok_split wS_ok with hk hsp hpop hw0 hw8 hw16 hw32 hs0 hs8 hww hr
  exact walk_then hp wS (stWf hpre hS) (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨exit_ret (d := st.data)
      (R := [(B m, 88), (outOf m, 24), (sl st.data.dmem m, 16)]) (b := B m) (sz := 88) (r := 0) rfl hBm (o := 80)
      (by decide) (hS.word_at (by simp [ws])) hpc', exit_rsp (d := st.data)
      (R := [(B m, 88), (outOf m, 24), (sl st.data.dmem m, 16)]) (b := B m) (sz := 88) hm' (r := 0) rfl hsp
      (k := 88) (b88 m), stPost hpre hS hm'⟩, trivial⟩

/-- **The contract**: placed anywhere, with `clone`'s and `grow_one`'s contracts at their labels, `cells` returns the
source's elements with the `F128` pushed. -/
theorem spec {k : Nat} (hp : Placed code k) (hcl : Spec (Labels.label cloneL) VecClone.Pre VecClone.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hcl hpre) fun st0 ⟨hpc0, hH0⟩ => ?_
  exact Eventually.bind (grow hp hg hpre hpc0 hH0) fun st1 ⟨hpc1, hS⟩ => store hp hpre hpc1 hS

end

end X86.Pilot.Cells
