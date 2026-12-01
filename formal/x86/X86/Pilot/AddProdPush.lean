module

public import X86.Pilot.AddProdStore
public import X86.Pilot.AddProdTurn
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: the store

The store of `[a, 0, 8, 0]` at the slot after the groups and of the length (`store`): the tail's point with a group
pushed (`MP`). The header after it (`stHdr`), the groups (`stElems`, `stNew`), the frame (`stFr`).
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddProdWalks
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

variable [AllocModel] [XHostV]

/-- The header after the store: the block kept, the length incremented, still a vector. -/
theorem stHdr {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    ptrAt st'.data.dmem (gv m) = ptrAt st.data.dmem (gv m) ∧
      capAt st'.data.dmem (gv m) = capAt st.data.dmem (gv m) ∧ lenAt st'.data.dmem (gv m) = lenM m + 1 ∧
      (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧ VecAt st'.data.dmem (gv m) 32 := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hlen := len32 hpre
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  ok_split wS_ok with hk hsp hw16 hw24 hw16' hw8 hw0 hww hr
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hv0 : word st'.data.dmem (gv m) = word st.data.dmem (gv m) := hfw.word fun i hi => by range_omega
  have hv8 : ptrAt st'.data.dmem (gv m) = ptrAt st.data.dmem (gv m) := hfw.word fun i hi => by range_omega
  have hcap : capAt st'.data.dmem (gv m) = capAt st.data.dmem (gv m) := by unfold capAt; rw [hv0]
  have hl : lenAt st'.data.dmem (gv m) = lenM m + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 2) (sz := 24) (by rw [hr]; rfl) rfl (by decide), hw16]
    show (BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.rbx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
    omega
  have hlive : ∀ q, live st'.data.dmem q = live st.data.dmem q := GrowKit.live_of_same hfw fun i hi => by range_omega
  refine ⟨hv8, hcap, hl, hlive, by rw [hl, hcap]; have := hS.lt; omega, by rw [hcap]; exact hS.vec.capOk,
    fun h0' => ?_⟩
  rw [hcap] at h0' ⊢
  rw [hv8]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hS.vec.own h0'
  exact ⟨p1, by rw [hlive]; exact p2, p3.of_kept hk', p4, p5, p6⟩

/-- The groups after the store: the entry's, then `[a, 0, 8, 0]`. -/
theorem stElems {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    elems st'.data.dmem (ptrAt st'.data.dmem (gv m)) 4 (lenM m) = xsOf m ∧
      elem st'.data.dmem (ptrAt st'.data.dmem (gv m)) 4 (lenM m) = [mnOf m, 0, 8, 0] := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hwf := stWf hpre hS
  have hfw := stFrame hpre hS hm'
  obtain ⟨hv8, -, -, -, -⟩ := stHdr hpre hS hm'
  ok_split wS_ok with hk hsp hw16 hw24 hw16' hw8 hw0 hww hr
  have hW1 : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (sl st.data.dmem m + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 1 o 8).eval (Es st m) :=
    fun o ho => hm'.word hwf (r := 1) (sz := 32) (by rw [hr]; rfl) rfl ho
  rw [hv8]
  refine ⟨by rw [elems_keep hfw fun i hi => by range_omega]; exact hS.xs, ?_⟩
  rw [elem_eq, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil]
  have e0 := hW1 0 (by decide)
  have e8 := hW1 8 (by decide)
  have e16 := hW1 16 (by decide)
  have e24 := hW1 24 (by decide)
  rw [hw0] at e0
  rw [hw8] at e8
  rw [hw16'] at e16
  rw [hw24] at e24
  have hs : ptrAt st.data.dmem (gv m) + BitVec.ofNat 64 (8 * (4 * lenM m)) = sl st.data.dmem m := by
    unfold sl; rw [show 8 * (4 * lenM m) = 32 * lenM m by omega]
  rw [hs, e0, e8, e16, e24]
  show [reg st.data .r15, BitVec.ofNat 64 0, BitVec.ofNat 64 8, BitVec.ofNat 64 0] = _
  rw [hS.r15]
  rfl

/-- The tail's memory after the store. -/
theorem stMP {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) : MP m st'.data.dmem := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  have hwf := stWf hpre hS
  obtain ⟨hv8, hcap, hl, hlive, hV⟩ := stHdr hpre hS hm'
  obtain ⟨hxs, hnew⟩ := stElems hpre hS hm'
  refine ⟨g_none hS.miss, hV, hl, hxs, hnew, by rw [hv8, hcap]; exact hS.rel.keep hlive,
    by rw [hv8, hcap]; exact hS.bW, hS.ko.trans (hm'.kept hwf), ?_⟩
  refine (hS.fr.trans (stFrame hpre hS hm')).mono fun q h => ?_
  rw [hv8, hcap]
  rcases h with (h | h | h | h | h) | h | h
  · exact .inl (AddTerm.inRange_le h (by decide))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))
  · left; revert h; range_omega
  · right; right; left; revert h; range_omega

omit [AllocModel] [XHostV] in
theorem ovf_cond [Labels] {E : Env} {n : Nat} (hn : n + 1 < 2 ^ 64) (h : E.regs .rbx = BitVec.ofNat 64 n)
    (hc : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.lit 0))).eval E = false) : False := by
  have h' : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0)) = false := hc
  rw [h, eqN] at h'
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow,
    Bool.not_eq_false', decide_eq_true_eq] at h'
  omega

/-- **The store**: `[a, 0, 8, 0]` at the slot after the groups, the length incremented: the tail's point. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 39)) (hS : St m st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 52) ∧ Tj m st') st := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hlen := len32 hpre
  have hrsp := hS.rsp
  have hr13 : reg st.data .r13 = gv m + BitVec.ofInt 64 (-24) := hS.r13.trans (gv_back _)
  have hsl : reg st.data .rax + reg st.data .rbp = sl st.data.dmem m + BitVec.ofInt 64 0 := by
    rw [hS.rax, hS.rbp, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl
  have hwf := stWf hpre hS
  have hm : Match (Es st m) SS st.data := by match_auto using [SS, Es] [hrsp, hsl, hr13]
  refine walk_then hp wS hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨hpc', ?_⟩,
    fun st' ⟨_, hc, _⟩ => (ovf_cond (n := lenM m) (by omega) hS.rbx hc.1).elim, trivial⟩
  obtain ⟨hv8, -, -, -, -⟩ := stHdr hpre hS hm'
  have hfw := stFrame hpre hS hm'
  ok_split wS_ok with hk hsp hw16 hw24 hw16' hw8 hw0 hww hr
  have hws : WordsAt st'.data.dmem (B m) (ws m) := hS.words.keep hfw fun p hp i hi => by
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have vB' := vB hpre
    unfold Apart at vB'
    unfold NoWrap at hBn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rintro (h | h)
    · revert h; range_omega
    · revert h; range_omega
  exact ⟨by rw [hv8]; exact (keepR hm' hk (by simp)).trans hS.rax,
    (keepR hm' hk (by simp)).trans (by rw [g_none hS.miss]; exact hS.rbx), (keepR hm' hk (by simp)).trans hS.rcx,
    (keepR hm' hk (by simp)).trans hS.r8, (keepR hm' hk (by simp)).trans hS.r12,
    (keepR hm' hk (by simp)).trans hS.r14, (reg_of hm' hsp).trans (eval_ptr rfl 8), hws, hm'.df.trans hS.df,
    .inr (stMP hpre hS hm')⟩

end

end X86.Pilot.AddProd
