module

public import X86.Pilot.AddProdGrow
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: the push

The capacity test (`full`: room, or `grow_one`), and the store of `[a, 0, 8, 0]` after the groups and of the length
(`store`, its leaf's facts by `stFrame`, `stHdr`, `stMP`): the tail's point with a group pushed.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddProdWalks
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

theorem cap_test [Labels] {E : Env} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h1 : E.regs .rbx = BitVec.ofNat 64 a) (h2 : E.load 1 0 8 = BitVec.ofNat 64 b) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.load 1 0 8))).eval E = !decide (a = b) := by
  show (!(CmpOp.apply .eq .W64 (E.regs .rbx) (E.load 1 0 8))) = _
  rw [h1, h2, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [AllocModel] [XHostV]

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem full {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 32) (GrowOne.Post 8 32))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 29))
    (hH : Pt m (lenM m) st) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 39) ∧ St m st') st := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hfr0 : SameOutside m.dmem st.data.dmem (InRange (B m) 80) := hH.fr.mono fun q h => B32_in hpre h
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hfr0 hH.cf.kept
  have hBm : Mapped st.data.dmem (B m) 88 := hBm0.of_kept hH.cf.kept
  have hvM : Mapped st.data.dmem (gv m) 24 := hpre.vM.of_kept hH.cf.kept
  have vB' := vB hpre
  unfold Apart at vB'
  have hrsp := hH.rsp
  have hr13 : reg st.data .r13 = gv m + BitVec.ofInt 64 (-24) := hH.r13.trans (gv_back _)
  have hlen := len32 hpre
  have hcapOk : capM m * 32 < 2 ^ 63 := hpre.vec.capOk
  let E := Env.ofMachine st.data [(B m, 88), (gv m, 24)] (fun _ => 0) (Host.addrOf (k + 36)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E AddProdWalks.SP st.data := by match_auto using [AddProdWalks.SP] [hrsp, hr13]
  ok_split wP_ok with hk0 hsp0 hmem0 hr0 hcs1 hk1 hdi1 hsp1 hw1 hw16 hw24 hww1 hr1
  have hcap : E.load 1 0 8 = BitVec.ofNat 64 (capM m) := by
    rw [load_eq (r := 1) rfl hvM (by decide), BitVec.add_zero, hv0]
    unfold capM capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ht := cap_test (E := E) (a := lenM m) (b := capM m) (by omega) (by omega) hH.rbx hcap
  refine walk_then hp wP hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    trivial⟩
  · have hne : lenM m ≠ capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem0
    have hk : ∀ q ∈ all13, reg st'.data q = reg st.data q := fun q hq => keepR hm' hk0 hq
    have hH' : Pt m (lenM m) st' :=
      ⟨(hk _ (by simp [all13])).trans hH.rax, (hk _ (by simp [all13])).trans hH.rbx,
        (hk _ (by simp [all13])).trans hH.rbp, (hk _ (by simp [all13])).trans hH.rcx,
        (hk _ (by simp [all13])).trans hH.r8, (hk _ (by simp [all13])).trans hH.r12,
        (hk _ (by simp [all13])).trans hH.r13, (hk _ (by simp [all13])).trans hH.r14,
        (hk _ (by simp [all13])).trans hH.r15, (reg_of hm' hsp0).trans (eval_ptr rfl 8),
        ⟨by rw [hd]; exact hH.cf.words, hm'.df.trans hH.cf.df, by rw [hd]; exact hH.cf.kept⟩,
        by rw [hd]; exact hH.fr, hH.miss⟩
    exact .done _ ⟨hpc', noGrow hpre hH' hne⟩
  · have hfull : lenM m = capM m := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 32) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 88) (lo := 0) (hi := 32) rfl (hBn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hfr1 : SameOutside m.dmem st'.data.dmem (InRange (B m) 80) :=
      (hfr0.trans hf).mono fun q h => h.elim id fun h => AddTerm.inRange_le h (by decide)
    have hk1' : Kept m.dmem st'.data.dmem := hH.cf.kept.trans (hm'.kept hwf)
    have hsp1' : rspOf st'.data = B m := (reg_of hm' hsp1).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = gv m := by
      refine (reg_of hm' hdi1).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 24) = _
      rw [hH.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hcs : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q := fun q hq => reg_cs hm' hcs1 hq
    have hW8 : ∀ o, o + 8 ≤ 88 →
        word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 88) (by rw [hr1]; rfl) rfl ho
    have hws : WordsAt st'.data.dmem (B m) ((16, loOf m) :: (24, hiOf m) :: ws m) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hW8 16 (by decide)).trans (by rw [hw16]; exact hH.rcx)
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (hW8 24 (by decide)).trans (by rw [hw24]; exact hH.r8)
      refine (hH.cf.words.keep hf fun p hp i hi => ?_) p hp
      have ho : 32 ≤ p.1 ∧ p.1 ≤ 80 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      unfold NoWrap at hBn
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
    exact call_leaf hpc' hg (callPre hpre hdi hsp1' hfr1 hk1' (hm'.df.trans hH.cf.df) hfull)
      fun st2 hpc2 hsp2 hq => afterCall hp hpre hfull hH.miss hdi hsp1' hfr1 hk1' (hm'.df.trans hH.cf.df) hws
        ((hcs _ rfl).trans hH.rbx) ((hcs _ rfl).trans hH.rbp) ((hcs _ rfl).trans hH.r12) ((hcs _ rfl).trans hH.r13)
        ((hcs _ rfl).trans hH.r14) ((hcs _ rfl).trans hH.r15) hpc2 hsp2 hq

/-- The slot after the groups. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (gv m) + BitVec.ofNat 64 (32 * lenM m)

/-- The store's environment: the frame, the slot, the header. -/
abbrev Es (st : MachineState) (m : MachineData) : Env :=
  Env.ofMachine st.data [(B m, 88), (sl st.data.dmem m, 32), (gv m, 24)] (fun _ => 0) 0

omit [XHostV] in
/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} {st : MachineState} (hS : St m st) :
    capAt st.data.dmem (gv m) ≠ 0 ∧
      (ptrAt st.data.dmem (gv m)).toNat + capAt st.data.dmem (gv m) * 32 ≤ 2 ^ 64 ∧
      32 * lenM m + 32 ≤ capAt st.data.dmem (gv m) * 32 ∧
      (sl st.data.dmem m).toNat = (ptrAt st.data.dmem (gv m)).toNat + 32 * lenM m ∧
      ((ptrAt st.data.dmem (gv m)).toNat + capAt st.data.dmem (gv m) * 32 ≤ (W 296 m).toNat ∨
        (W 296 m).toNat + (stack + 304) ≤ (ptrAt st.data.dmem (gv m)).toNat) ∧
      ((ptrAt st.data.dmem (gv m)).toNat + capAt st.data.dmem (gv m) * 32 ≤ (gv m).toNat ∨
        (gv m).toNat + 24 ≤ (ptrAt st.data.dmem (gv m)).toNat) ∧
      ((ptrAt st.data.dmem (gv m)).toNat + capAt st.data.dmem (gv m) * 32 ≤ base.toNat ∨
        base.toNat + size ≤ (ptrAt st.data.dmem (gv m)).toNat) := by
  have hlt := hS.lt
  have hc : capAt st.data.dmem (gv m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, o5, o6⟩ := hS.vec.own hc
  have bW := hS.bW
  unfold NoWrap at o4
  unfold Apart at bW o5 o6
  have hc32 : 32 * lenM m + 32 ≤ capAt st.data.dmem (gv m) * 32 := by omega
  refine ⟨hc, o4, hc32, ?_, bW, o6, o5⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

omit [XHostV] in
/-- The store's environment is well formed. -/
theorem stWf {m : MachineData} (hpre : Pre m) {st : MachineState} (hS : St m st) : (Es st m).WF := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  obtain ⟨-, -, o3, o4, -, -⟩ := hS.vec.own hc
  have hBm : Mapped st.data.dmem (B m) 88 := AddTerm.keepM hS.ko hBm0 (oldB hpre)
  have hvM : Mapped st.data.dmem (gv m) 24 := AddTerm.keepM hS.ko hpre.vM (oldV hpre)
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 32 := mapped_sub o3 o4 (by omega) (by omega)
  have vB' := vB hpre
  unfold Apart at vB'
  unfold Es
  env_auto

/-- The walk's writes: the length and the slot. -/
theorem stFrame {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hS : St m st)
    (hm' : Match (Es st m) wS.S0 st'.data) :
    SameOutside st.data.dmem st'.data.dmem
      (fun q => InRange (gv m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl st.data.dmem m) 32 q) := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5, n6⟩ := stNums hS
  ok_split wS_ok with hk hsp hw16 hw24 hw16' hw8 hw0 hww hr
  refine ((hm'.sameOutside_within (stWf hpre hS) hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    right
    range_omega
  · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    left
    range_omega

end

end X86.Pilot.AddProd
