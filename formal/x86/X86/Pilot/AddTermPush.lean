module

public import X86.Pilot.AddTermStore
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-!
# `constraints::add_term`: the store and the contract

The store of `[c, lo, hi]` at the slot after the elements and of the length, the pops, the return (`store`, its
leaf's facts by `stFrame`, `stHdr`, `stElems`, `stFr`, `storeLeaf`), and the contract (`spec`): the scan a loop over
the elements passed.
-/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

variable [AllocModel] [XHostV]

/-- The slot after the elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (vOf m) + BitVec.ofNat 64 (24 * lenM m)

/-- The store's environment: the frame, the header, the slot. -/
abbrev Es (st : MachineState) (m : MachineData) : Env :=
  Env.ofMachine st.data [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 24)] (fun _ => 0) 0

omit [XHostV] in
/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} {st : MachineState} (hS : St m st) :
    capAt st.data.dmem (vOf m) ≠ 0 ∧
      (ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 24 ≤ 2 ^ 64 ∧
      24 * lenM m + 24 ≤ capAt st.data.dmem (vOf m) * 24 ∧
      (sl st.data.dmem m).toNat = (ptrAt st.data.dmem (vOf m)).toNat + 24 * lenM m ∧
      ((ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 24 ≤ (W 264 m).toNat ∨
        (W 264 m).toNat + (stack + 272) ≤ (ptrAt st.data.dmem (vOf m)).toNat) ∧
      ((ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 24 ≤ (vOf m).toNat ∨
        (vOf m).toNat + 24 ≤ (ptrAt st.data.dmem (vOf m)).toNat) ∧
      ((ptrAt st.data.dmem (vOf m)).toNat + capAt st.data.dmem (vOf m) * 24 ≤ base.toNat ∨
        base.toNat + size ≤ (ptrAt st.data.dmem (vOf m)).toNat) := by
  have hlt := hS.lt
  have hc : capAt st.data.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, o6⟩ := hS.vec.own hc
  have bW := hS.bW
  unfold NoWrap at o4
  unfold Apart at bW o5 o6
  have hc24 : 24 * lenM m + 24 ≤ capAt st.data.dmem (vOf m) * 24 := by omega
  refine ⟨hc, o4, hc24, ?_, bW, o6, o5⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
/-- The store's environment is well formed. -/
theorem stWf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : (Es st m).WF := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, o3, o4, -, -⟩ := hS.vec.own hc
  have hBm : Mapped st.data.dmem (B m) 56 := keepM hS.ko hBm0 (oldB hpre)
  have hvM : Mapped st.data.dmem (vOf m) 24 := keepM hS.ko hpre.vM (oldV hpre)
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 24 := mapped_sub o3 o4 (by omega) (by omega)
  have vB' := vB hpre
  unfold Apart at vB'
  unfold Es
  env_auto

/-- The walk's writes: the length and the slot. -/
theorem stFrame {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    SameOutside st.data.dmem st'.data.dmem
      (fun q => InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl st.data.dmem m) 24 q) := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hw16' hww hr
  refine ((hm'.sameOutside_within (stWf hpre hS) hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    left
    range_omega
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right
    range_omega

/-- The header after the store: the block kept, the length incremented, still a vector. -/
theorem stHdr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    ptrAt st'.data.dmem (vOf m) = ptrAt st.data.dmem (vOf m) ∧
      capAt st'.data.dmem (vOf m) = capAt st.data.dmem (vOf m) ∧ lenAt st'.data.dmem (vOf m) = lenM m + 1 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧ VecAt st'.data.dmem (vOf m) 24 := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hlen := len24 hpre
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hw16' hww hr
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hv0 : word st'.data.dmem (vOf m) = word st.data.dmem (vOf m) := hfw.word fun i hi => by range_omega
  have hv8 : ptrAt st'.data.dmem (vOf m) = ptrAt st.data.dmem (vOf m) := hfw.word fun i hi => by range_omega
  have hcap : capAt st'.data.dmem (vOf m) = capAt st.data.dmem (vOf m) := by unfold capAt; rw [hv0]
  have hl : lenAt st'.data.dmem (vOf m) = lenM m + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 1) (sz := 24) (by rw [hr]; rfl) rfl (by decide), hw16]
    show (BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.r13]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have hlive : ∀ q, live st'.data.dmem q = live st.data.dmem q := GrowKit.live_of_same hfw fun i hi => by range_omega
  refine ⟨hv8, hcap, hl, hlive, by rw [hl, hcap]; have := hS.lt; omega, by rw [hcap]; exact hS.vec.capOk,
    fun h0' => ?_⟩
  rw [hcap] at h0' ⊢
  rw [hv8]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hS.vec.own h0'
  exact ⟨p1, by rw [hlive]; exact p2, p3.of_kept hk', p4, p5, p6⟩

/-- The elements after the store: `[c, lo, hi]` pushed. -/
theorem stElems {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    elems st'.data.dmem (ptrAt st'.data.dmem (vOf m)) 3 (lenAt st'.data.dmem (vOf m)) =
      addTerm (cOf m) (loOf m) (hiOf m) (xsOf m) := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  obtain ⟨hv8, -, hl, -, -⟩ := stHdr hpre hS hm'
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hw16' hww hr
  have hW2 : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 2 o 8).eval (Es st m) :=
    fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [hr]; rfl) rfl ho
  have hel : elem st'.data.dmem (ptrAt st.data.dmem (vOf m)) 3 (lenM m) = [cOf m, loOf m, hiOf m] := by
    rw [elem3]
    have e0 := hW2 0 (by decide)
    rw [BitVec.add_zero, hw0] at e0
    have e8 := hW2 8 (by decide)
    rw [hw8] at e8
    have e16 := hW2 16 (by decide)
    rw [hw16'] at e16
    show [word st'.data.dmem (sl st.data.dmem m), word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 8),
      word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 16)] = _
    rw [e0, e8, e16]
    show [reg st.data .r12, reg st.data .r15, reg st.data .rbx] = _
    rw [hS.r12, hS.r15, hS.rbx]
  rw [hv8, hl, elems_push' hfw (fun i hi => by range_omega), hS.xs, hel, addTerm_none (none_c hS.miss)]

/-- The contract's frame after the store. -/
theorem stFr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : SameOutside m.dmem st'.data.dmem (Fr m st'.data.dmem) := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨hv8, hcap, -, -, -⟩ := stHdr hpre hS hm'
  refine (hS.fr.trans (stFrame hpre hS hm')).mono fun q h => ?_
  unfold Fr
  rw [hv8, hcap]
  rcases h with (h | h | h | h | h) | h | h
  · exact .inl (inRange_le h (by decide))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · left; revert h; range_omega
  · right; right; left; revert h; range_omega

omit [XHostV] in
theorem St.word_at {m : MachineData} {st : MachineState} (hS : St m st) {o : Nat} {v : BitVec 64}
    (hp : (o, v) ∈ ws m) : word st.data.dmem (B m + BitVec.ofNat 64 o) = v := hS.words _ hp

/-- The callee-saved registers after the store's pops. -/
theorem stSaved {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : ∀ q, calleeSaved q = true → reg st'.data q = reg m q := by
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hBm : Mapped st.data.dmem (B m) 56 := keepM hS.ko hBm0 (oldB hpre)
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hw16' hww hr
  refine exit_saved (d := st.data) (R := [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 24)]) (b := B m) (sz := 56)
    hm' (r := 0) rfl hBm hpop (fun p hp => ?_) (fun q hq hn => ?_)
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
    · exact ⟨by decide, (hS.word_at (by simp [ws]))⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hS.rbp | exact absurd (by simp [pops]) hn

/-- The contract's postcondition after the store. -/
theorem stPost {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : Post m st'.data := by
  have hwf := stWf hpre hS
  obtain ⟨hv8, hcap, -, hlive, hV⟩ := stHdr hpre hS hm'
  have hrel : Realloc m.dmem st'.data.dmem (ptrM m) (blkM m) (ptrAt st'.data.dmem (vOf m))
      (capAt st'.data.dmem (vOf m) * 24) := by
    rw [hv8, hcap]
    exact hS.rel.keep hlive
  exact ⟨hV, stElems hpre hS hm', hrel, stFr hpre hS hm',
    ⟨stSaved hpre hS hm', hS.ko.trans (hm'.kept hwf), hm'.df.trans hS.df⟩⟩

/-- **The store's return**: the leaf's facts give the contract. -/
theorem storeLeaf {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (Es st m))) : Ret m st' := by
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hBm : Mapped st.data.dmem (B m) 56 := keepM hS.ko hBm0 (oldB hpre)
  ok_split wS_ok with hk hsp hpop hw16 hw0 hw8 hw16' hww hr
  exact ⟨exit_ret (d := st.data) (R := [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 24)]) (b := B m) (sz := 56)
      (r := 0) rfl hBm (o := 48) (by decide) (hS.word_at (by simp [ws])) hpc',
    exit_rsp (d := st.data) (R := [(B m, 56), (vOf m, 24), (sl st.data.dmem m, 24)]) (b := B m) (sz := 56) hm'
      (r := 0) rfl hsp (k := 56) (b56 m), stPost hpre hS hm'⟩

/-- **The store**: `[c, lo, hi]` at the slot after the elements, the length incremented, the return. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 32)) (hS : St m st) : Eventually (stepX) (Ret m) st := by
  have hrsp := hS.rsp
  have hr14 := hS.r14
  have hrax := hS.rax
  have hr13 := hS.r13
  have hm : Match (Es st m) SS st.data := by match_auto using [SS, slotS, Es] [hrsp, hr14, hrax, hr13, sl]
  exact walk_then hp wS (stWf hpre hS) (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (storeLeaf hpre hS hm' hpc'), trivial⟩

/-- **The contract**: placed anywhere, with `grow_one`'s contract at its label, `add_term` adds the term. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st0 ⟨hpc0, hH0⟩ => ?_
  refine Sym.loop (Q := Ret m) (fun n st => ∃ j, n = lenM m - j ∧ st.pc = Host.addrOf (k + 15) ∧ Hd m j st)
    (fun _ st ⟨j, hn, hpc, hH⟩ => ?_) ⟨0, rfl, hpc0, hH0⟩
  refine Eventually.bind (head hp hpre hpc hH) fun st1 h1 => ?_
  rcases h1 with ⟨hpc1, hj, hH1⟩ | ⟨hpc1, hj, hH1⟩
  · refine Eventually.mono (turn hp hpre hpc1 hj hH1) fun st2 h2 => ?_
    rcases h2 with h2 | ⟨hpc2, hH2⟩
    · exact .inl h2
    · exact .inr ⟨lenM m - (j + 1), by omega, j + 1, rfl, hpc2, hH2⟩
  · subst hj
    exact Eventually.mono (Eventually.bind (full hp hg hpre hpc1 hH1) fun st2 ⟨hpc2, hS⟩ => store hp hpre hpc2 hS)
      fun _ h => .inl h

end

end X86.Pilot.AddTerm
