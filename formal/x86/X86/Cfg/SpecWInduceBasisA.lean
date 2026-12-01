module

public import X86.Cfg.SpecWInduceBasisKit
public import X86.Cfg.SpecWFieldMul

/-!
# `induce_basis`' pool task, every step's writes confined: the prologue, the exit, a task's head

The pilot's `exit`, `entry`, `thead` (`field::axpy` into task `i`'s chunk and its frame), `a58` over `wstep (Wt m)`.
-/

namespace X86.Pilot.InduceBasisTask

open X86.Sym X86.Model X86.Code.F.New_call_def13893
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.FieldMul (tableAddr)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **The exit**: the saves popped, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hsv hmem
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_thenW hp wX hwf (by walk_ret)
    (allWithin_cov wX wX_w (fun _ h => by simp at h)) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨hd ▸ hX.done, hd ▸ hX.frame, fun q hq => ?_, hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), hX.fix.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 0 (by decide)
    · exact hreg 1 (by decide)
    · exact hreg 2 (by decide)
    · exact hreg 3 (by decide)
    · exact hreg 4 (by decide)
    · exact hreg 5 (by decide)

/-- **The prologue**: the pushes, the aligned frame, the closure's words; the first task's head, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => H30 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hdi1 hsi1 hdx1 hsv1 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 96 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 800) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold G
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
    omega
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have kC := hpre.kC
  have c0 := hpre.cNw
  unfold Apart at kC
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 64 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = cw m o :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 896), (clOf m, 64)] (fun _ => 0) 0
  have a1 : Apart (G m) 896 (clOf m) 64 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 64 → (Sym.load 1 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [896, 64] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 96).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)
  have hrg : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      InRange (T m) 976 p := fun p hp => by
    have := hX1 p hp
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have hgT : ∀ p : BitVec 64, (G m).toNat ≤ p.toNat → p.toNat < (G m).toNat + 896 → InRange (T m) 976 p := by
    intro p h1 h2
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  -- The saves and the return address, past the frame's writes.
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896) →
      st'.data.regs.get64 .rbp = st1.data.regs.get64 .rbp → st'.data.df = st1.data.df →
      Kept st1.data.dmem st'.data.dmem → Fix m st' := by
    intro st' X hf hX hb hdf hk
    have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st1.data.dmem
      (SA m + BitVec.ofNat 64 o) :=
      fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
    refine ⟨hb.trans hrbp1, fun i hi => ?_, ?_, hdf.trans hm1.df, hk1.trans hk⟩
    · rw [hw _ (by omega), hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hw 48 (by decide), keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega, sa48]
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 896) rfl (by decide) (covG hpre)) hpc1 hmP
      ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_),
    fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty range.
    ok_split wP_0 with hbp0 hsp0 h184 hww0 hrg0
    have hes := (hcond _ hc2.1).mp rfl
    have hf2 := frR hm2 hwfP hww0 (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 184, 192)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    exact ⟨hpc2, hsave st2 _ hf2 hX (hm2.regs .rbp _ hbp0) hm2.df (hm2.kept hwfP), done_zero hes,
      (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)⟩
  · -- The first task's head.
    ok_split wP_1 with hbp1' hsp1' h14 hbx h184 hcs hww1' hrg1'
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf2 := frR hm2 hwfP hww1' (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 128, 200)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 896 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    have hw : ∀ o, o + 8 ≤ 896 → word st2.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 896) (by rw [hrg1']; rfl) rfl ho
    refine ⟨hpc2, (hm2.regs .r14 _ h14).trans (hrsi1.trans (toN _)), (hm2.regs .rbx _ hbx).trans (hl1 32 (by decide)),
      (hm2.regs .rsp _ hsp1').trans (eval_ptr rfl 96),
      hsave st2 _ hf2 hX (hm2.regs .rbp _ hbp1') hm2.df (hm2.kept hwfP), ⟨fun q hq => ?_, ?_⟩,
      ⟨Nat.le_refl _, hlt, done_zero (Nat.le_refl _), fun h => absurd h (by decide), ?_⟩⟩
    · rw [hw q.1 (cst_le q hq).1, beq_iff_eq.mp (List.all_eq_true.mp hcs q hq)]
      exact hl1 q.2 (cst_le q hq).2
    · rw [hw 184 (by decide), h184]
      exact hrdx1
    · exact (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)

/-- **A task's head**: `axpy` over the chunk; back from it with the chunk `axpy`'s values. -/
theorem theadW {k : Nat} (hp : Placed code k)
  (hax : SpecW (Labels.label axpyL) FieldAxpy.Pre FieldAxpy.Wt FieldAxpy.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H30 k m i st) :
    Eventually (wstep (Wt m)) (A58 k m i) st := by
  have hge := hH.tk.ge
  have hlt := hH.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m i) := by simpa using hH.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hk : Kept m.dmem st.data.dmem := hH.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have kO := hpre.kO
  have kA := hpre.kA
  unfold Apart at kO kA
  have a1 : Apart (G m) 896 (loQ m) 8 := by unfold Apart; omega
  have a2 : Apart (G m) 896 (lamP m) 16 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 896), (loQ m, 8), (lamP m, 16)] (fun _ => 0) (Host.addrOf (k + 58)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.oMap.of_kept hk, hpre.oNw⟩, ⟨hpre.aMap.of_kept hk, hpre.aNw⟩, trivial⟩
    (by simp [E, a1, a2, hpre.oA])
  have hld : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hc : ∀ q ∈ cstSlots, (Sym.load 0 q.1 8).eval E = cw m q.2 :=
    fun q hq => (hld q.1 (cst_le q hq).1).trans (hH.cst.cs q hq)
  have hm : Match E SH st.data := by
    have h0 : Match E (init [896, 8, 16] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show E.load 0 152 8 = E.base 1 + BitVec.ofInt 64 0
      rw [show E.load 0 152 8 = _ from hc (152, 24) (by decide), Env.base_eq (b := loQ m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 136 8 = E.base 2 + BitVec.ofInt 64 0
      rw [show E.load 0 136 8 = _ from hc (136, 0) (by decide), Env.base_eq (b := lamP m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := G m) (n := 896) rfl]; omega
  -- `lo`'s byte, and `i << lo`.
  have bO := hpre.bO
  have o0 := hpre.oNw
  unfold Apart at bO
  unfold NoWrap at o0
  have hlo : st.data.dmem.get? (loQ m) = m.dmem.get? (loQ m) := hf0 _ fun h => by
    rcases wr_iv hpre (by omega) h with h | h <;> omega
  have hbyte : (Sym.load 1 0 1).eval E = BitVec.ofNat 64 ((word m.dmem (loQ m)).toNat % 256) := by
    show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun j =>
      (st.data.dmem.get? (E.base 1 + BitVec.ofNat 64 (0 + j))).getD 0)) = _
    rw [Env.base_eq (b := loQ m) (n := 8) rfl]
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Nat.add_zero, BitVec.ofInt_natCast, BitVec.add_zero]
    have hb := X86.Pilot.DaDigestModel.byte_of_word (d := m.dmem) (a := loQ m) hpre.oMap rfl (i := 0) (by decide)
    rw [BitVec.add_zero] at hb
    rw [hlo, hb]
    simp
  have hr14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 i := hH.r14
  have hix : ixS.eval E = BitVec.ofNat 64 i <<< sh m := by
    show BinOp.apply .shl .W64 ((Sym.reg .r14).eval E) (BinOp.apply .merge .W8 ((Sym.load 0 152 8).eval E)
      (UnOp.apply .trunc .W8 ((Sym.load 1 0 1).eval E))) = _
    have hsc := sc_merge ((Sym.load 0 152 8).eval E) ((Sym.load 1 0 1).eval E)
    rw [hr14]
    simp only [BinOp.apply, low_W64, ext_W64] at hsc ⊢
    rw [hsc, hbyte, BitVec.toNat_ofNat]
    unfold sh
    congr 1
    omega
  have hixN : (ixS.eval E).toNat = ix m i := by rw [hix]; rfl
  have hiN : i < 2 ^ 64 := by
    have := (m.regs.get64 .rdx).isLt; simp only [Width.bits] at this; unfold eOf at hlt; omega
  have hch := ch_le hpre hge hlt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hqB := hpre.eqB i hge hlt
  have e160 : E.load 0 160 8 = cw m 16 := hc (160, 16) (by decide)
  have e176 : E.load 0 176 8 = cw m 48 := hc (176, 48) (by decide)
  have e168 : E.load 0 168 8 = cw m 56 := hc (168, 56) (by decide)
  have e144 : E.load 0 144 8 = cw m 40 := hc (144, 40) (by decide)
  have e128 : E.load 0 128 8 = cw m 8 := hc (128, 8) (by decide)
  have hWi : Wn m * i < 2 ^ 64 := by omega
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (cw m 48) = BitVec.ofNat 64 (Wn m * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiN, Nat.mul_comm]
    rfl
  have hsub : BinOp.apply .sub .W64 (cw m 56) (BitVec.ofNat 64 (Wn m * i)) = BitVec.ofNat 64 (bN m - Wn m * i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show cw m 56 = BitVec.ofNat 64 (bN m) from toN _, subN (by omega) hbN]
  have hol : olS.eval E = BitVec.ofNat 64 (oL m i) := by
    simp only [olS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    rw [show E.regs .r14 = BitVec.ofNat 64 i from hH.r14, e176, e168, hmul, hsub, minA]
    unfold oL Wn
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrem : BinOp.apply .sub .W64 (cw m 16) (ixS.eval E) = BitVec.ofNat 64 (eqN m - ix m i) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show cw m 16 = BitVec.ofNat 64 (eqN m) from toN _, show ixS.eval E = BitVec.ofNat 64 (ix m i) from
      hix.trans (toN _), subN (a := eqN m) (b := ix m i) (by omega) (cw m 16).isLt]
  refine walk_thenW hp wH hwf (by walk_ret)
    (allWithin_box wH wH_w (r := 0) (lo := 0) (hi := 896) rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .ult .W64 (E.load 0 160 8) (ixS.eval E) = true := hc0.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
    rw [e160, hixN] at h
    unfold eqN at hqB
    omega
  · exfalso
    have h : ((SBool.cmp .ult .W64 olS (.bin .sub .W64 (.load 0 160 8) ixS)).not.and
      (SBool.cmp .eq .W64 olS (.bin .sub .W64 (.load 0 160 8) ixS)).not).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
    rw [show E.load 0 160 8 = cw m 16 from e160, hol, hrem] at h
    obtain ⟨h1, h2⟩ := h
    have hq16 := (cw m 16).isLt
    unfold eqN at hqB
    simp only [BitVec.toNat_ofNat, Width.bits] at h1
    rcases Nat.lt_or_eq_of_le (show oL m i ≤ eqN m - ix m i by unfold eqN; omega) with h | h
    · exact h1 (by unfold eqN at h ⊢; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h)
    · exact h2 (by rw [h])
  · -- The call to `axpy`.
    ok_split wH_2 with hdi h12 hsi h9 h15 h8 hcx hdx hsp hbx h14 hbp hww hrg
    have hob : obS.eval E = oB m i := by
      simp only [obS, Sym.eval]
      rw [e144, e176, show E.regs .r14 = BitVec.ofNat 64 i from hH.r14, hmul, shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have heb : ebS.eval E = eB m i := by
      simp only [ebS, Sym.eval]
      rw [e128, show ixS.eval E = BitVec.ofNat 64 (ix m i) from hix.trans (toN _), shl4]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have hkA := hpre.bA.symm
    have hkA' := hpre.kA.symm
    have hlam : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (lamP m + BitVec.ofNat 64 o) := fun o ho =>
      (load_eq (r := 2) rfl (hpre.aMap.of_kept hk) ho).trans (keepRd hpre (by omega) hf0 hkA hkA' hpre.aNw ho)
    have rdi1 : reg d1 .rdi = oB m i := (hm1.regs .rdi _ hdi).trans hob
    have r121 : reg d1 .r12 = oB m i := (hm1.regs .r12 _ h12).trans hob
    have rsi1 : reg d1 .rsi = BitVec.ofNat 64 (oL m i) := (hm1.regs .rsi _ hsi).trans hol
    have r91 : reg d1 .r9 = BitVec.ofNat 64 (oL m i) := (hm1.regs .r9 _ h9).trans hol
    have r151 : reg d1 .r15 = BitVec.ofNat 64 (oL m i) := (hm1.regs .r15 _ h15).trans hol
    have r81 : reg d1 .r8 = eB m i := (hm1.regs .r8 _ h8).trans heb
    have rcx1 : reg d1 .rcx = word m.dmem (lamP m + BitVec.ofNat 64 8) := (hm1.regs .rcx _ hcx).trans
      (hlam 8 (by decide))
    have rdx1 : reg d1 .rdx = word m.dmem (lamP m) :=
      (hm1.regs .rdx _ hdx).trans ((hlam 0 (by decide)).trans (by rw [BitVec.add_zero]))
    have rsp1 : rspOf d1 = G m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 88)
    have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hkd : Kept m.dmem d1.dmem := hk.trans hk1
    have hn : FieldAxpy.n d1 = oL m i := by
      unfold FieldAxpy.n; rw [rsi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hF : FieldAxpy.F d1 = G m + BitVec.ofNat 64 24 := by
      unfold FieldAxpy.F
      rw [rsp1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, g_add hpre.kLo (o := 88) (by decide), g_add hpre.kLo (o := 24) (by decide),
        BitVec.toNat_ofNat]
      omega
    have b0 := hpre.bNw
    have q0 := hpre.qNw
    have x0 := hpre.xNw
    have kB := hpre.kB
    have kQ := hpre.kQ
    have kX := hpre.kX
    unfold NoWrap at b0 q0 x0
    unfold Apart at kB kQ kX
    have hob' := oB_nat hpre hge hlt
    have heb' := eB_nat hpre hge hlt
    have hg24 := g_add hpre.kLo (o := 24) (by decide)
    have hpreA : FieldAxpy.Pre d1 := by
      refine ⟨by rw [r91, rsi1], ?_, ?_, ?_, ?_, ?_, ?_, hpre.xMap.of_kept hkd, hpre.xNw, hpre.xAl, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · rw [hn]; omega
      · show Mapped d1.dmem (reg d1 .rdi) (16 * FieldAxpy.n d1)
        rw [rdi1, hn]; exact (hpre.bMap.shift (o := 16 * (Wn m * i)) (n' := 16 * oL m i) (by omega)).of_kept hkd
      · show NoWrap (reg d1 .rdi) (16 * FieldAxpy.n d1)
        rw [rdi1, hn]; unfold NoWrap; rw [hob']; omega
      · show Mapped d1.dmem (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [r81, hn]; exact (hpre.qMap.shift (o := 16 * ix m i) (n' := 16 * oL m i) (by omega)).of_kept hkd
      · show NoWrap (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [r81, hn]; unfold NoWrap; rw [heb']; omega
      · show Apart (reg d1 .rdi) (16 * FieldAxpy.n d1) (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [rdi1, r81, hn]; have bQ := hpre.bQ; unfold Apart at bQ ⊢; rw [hob', heb']; omega
      · rw [rsp1, g_add hpre.kLo (by decide)]; omega
      · rw [hF]; exact (hmG.shift (o := 24) (n' := 72) (by decide)).of_kept hk1
      · rw [hF]; unfold NoWrap; rw [hg24]; omega
      · show Apart (reg d1 .rdi) (16 * FieldAxpy.n d1) (FieldAxpy.F d1) 72
        rw [rdi1, hn, hF]; unfold Apart; rw [hob', hg24]; omega
      · show Apart (reg d1 .r8) (16 * FieldAxpy.n d1) (FieldAxpy.F d1) 72
        rw [r81, hn, hF]; unfold Apart; rw [heb', hg24]; omega
      · rw [hF]; unfold Apart; rw [hg24]; omega
      · show Apart tableAddr 16 (reg d1 .rdi) (16 * FieldAxpy.n d1)
        rw [rdi1, hn]; have bX := hpre.bX; unfold Apart at bX ⊢; rw [hob']; omega
      · show Apart tableAddr 16 (reg d1 .r8) (16 * FieldAxpy.n d1)
        rw [r81, hn]; have xQ := hpre.xQ; unfold Apart at xQ ⊢; rw [heb']; omega
    exact call_leafW hpc1 hax hpreA (fun p h => h.elim
        (fun h => oWin hge hlt p (by rw [show FieldAxpy.y d1 = oB m i from rdi1, hn] at h; exact h))
        (fun h => gWin hpre (o := 24) (n := 64) (by decide) p (by rw [hF] at h; exact h))) fun st2 hpc2 hsp2 hQ => .done
          _ (tback hpre hH rdi1 r121 r151
      ((hm1.regs .r14 _ h14).trans hH.r14) ((hm1.regs .rbx _ hbx).trans hH.rbx) (hm1.regs .rbp _ hbp) rcx1 rdx1 r81
      rsp1 hm1.df hn hF hf1 hk1 st2 hpc2 hsp2 hQ)

/-- **Back from `axpy`**: the first chunk's head (a task's chunk is never empty). -/
theorem a58W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hA : A58 k m i st) : Eventually (wstep (Wt m)) (C61 k m i 0) st := by
  have hch := ch_le hpre hA.tk.ge hA.tk.lt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  obtain ⟨hwf, hm, hld⟩ := envF hpre hA.fix.kept hA.rsp 0
  ok_split wA_0 with h14 hsp0 hbx0 hbp0 hm0
  ok_split wA_1 with hcx1 hsp1 hk1 hm1
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval
      (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0) = b → b = false := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [← hb, show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).regs .r15 = _ from hA.r15]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (by show ¬(oL m i = 0); omega)
  refine walk_thenW hp wA hwf (by walk_ret)
    (allWithin_cov wA wA_w (fun _ h => by simp at h)) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exact absurd (hz _ hc.2.1) (by decide)
  · exact absurd (hz _ hc.2.1) (by decide)
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    have hreg : ∀ q, wA.S1.reg q = some (.reg q) → st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q h => hm'.regs q _ h
    have hk := List.all_eq_true.mp hk1
    have kq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hreg q (beq_iff_eq.mp (hk q hq))
    refine ⟨hpc', by omega, (hm'.regs .rcx _ hcx1).trans rfl, ?_, ?_, (kq .r14 (by simp)).trans hA.r14,
      (kq .rbx (by simp)).trans hA.rbx, (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 96),
      fix_of_eq hd (kq .rbp (by simp)) hm'.df hA.fix, cst_of_eq hd hA.cst, ?_⟩
    · rw [kq .r12 (by simp), hA.r12, Nat.mul_zero, BitVec.add_zero]
    · rw [kq .r15 (by simp), hA.r15, Nat.mul_zero, Nat.sub_zero]
    · rw [Nat.mul_zero]; exact tk_of_eq hd hA.tk

end

end

end X86.Pilot.InduceBasisTask
