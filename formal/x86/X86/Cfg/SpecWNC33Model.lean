module

public import X86.Pilot.NC33Model
public import X86.Cfg.SpecWNC33Walks

/-!
# `Lanes::fold`'s pool task, every step's writes confined: the window, the entry and the exit

`Wt m`, what `Post` frames: the task's chunks and the stack below the return address. A walk writes the frame
(`covF`), the saves' area (`covSA`) or chunk `i` (`covO`); a callee's window is a part of the frame (`inF`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the task's chunks, the stack below the return address (`Wr m (eOf m)`). -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (oA m) (128 * (eOf m - sOf m)) p ∨ InRange (T m) 1368 p

theorem covF {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (Fb m).toNat + 0 ≤ q.toNat → q.toNat < (Fb m).toNat + 1280 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5, -⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5, -⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- Frame bytes `[o, o + n)` are in the window. -/
theorem inF {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 1280) :
    ∀ p, InRange (Fb m + BitVec.ofNat 64 o) n p → Wt m p := by
  obtain ⟨-, g1, g2, g3, g4, g5, -⟩ := gp hpre
  intro p hp
  have e := fb_add hpre (o := o) (by omega)
  rw [inRange_iff (by omega), e] at hp
  exact covF hpre p (by omega) (by omega)

theorem inF0 {m : MachineData} (hpre : Pre m) {n : Nat} (h : n ≤ 1280) : ∀ p, InRange (Fb m) n p → Wt m p := by
  obtain ⟨-, g1, g2, g3, g4, g5, -⟩ := gp hpre
  intro p hp
  rw [inRange_iff (by omega)] at hp
  exact covF hpre p (by omega) (by omega)

/-- Chunk `i`'s bytes are in the window. -/
theorem covO {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) :
    ∀ q : BitVec 64, (outE m i).toNat + 0 ≤ q.toNat → q.toNat < (outE m i).toNat + 128 → Wt m q := by
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have e : outE m i = oA m + BitVec.ofNat 64 (128 * (i - sOf m)) := by
    unfold oA outE
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hn : (outE m i).toNat = (oA m).toNat + 128 * (i - sOf m) := by rw [e, toNat_add_ofNat _ _ (by omega)]
  have hl : 128 * (i - sOf m) + 128 ≤ 128 * (eOf m - sOf m) := by omega
  exact fun q hq1 hq2 => .inl (inRange_of_nat o0 (by omega) (by omega))

/-- A walk's writes in the frame (region 0) and chunk `i` (region `r`). -/
theorem covFO {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {env : Env}
    (h0 : env.regions[0]? = some (Fb m, 1280)) {r : Nat} (hr : env.regions[r]? = some (outE m i, 128))
    {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => (p.1 == 0 && decide (p.2.2 ≤ 1280)) || (p.1 == r && decide (p.2.2 ≤ 128))) = true) :
    ∀ p ∈ lim, ∀ b sz, env.regions[p.1]? = some (b, sz) → ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat →
      a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a ha1 ha2
  have h := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨he, hle⟩ | ⟨he, hle⟩
  · rw [he, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact covF hpre a (by omega) (by omega)
  · rw [he, hr, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact covO hpre h1 h2 a (by omega) (by omega)

/-- **The exit**: the saves popped, the return. -/
theorem exitW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX k m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX0 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wXt_ok with hsp hsv hmem
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_thenW hp wXt hwf (by walk_ret) (allWithin_cov wXt wXt_nil nofun) hX.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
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

/-- **The prologue**: the pushes, the aligned frame, the closure's words; the first chunk's head, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => H23 k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5, _⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hk1' hsv1 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 48) wE wE_w rfl (by decide) (covSA hpre)) rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = Fb m + BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 1152) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold Fb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    have := and_m32 (SA m)
    generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a at this ⊢
    omega
  have hkr : ∀ q ∈ [Reg64.rdi, .rsi, .rdx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk1' q hq))
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hkr .rdi (by simp)
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hkr .rsi (by simp)
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hkr .rdx (by simp)
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have kC := hpre.cK
  have c0 := hpre.cNw
  unfold Apart at kC
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = cw m o :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapF hpre hk1
  let EP := Env.ofMachine st1.data [(Fb m, 1280), (clOf m, 40)] (fun _ => 0) 0
  have a1 : Apart (Fb m) 1280 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [1280, 40] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 128).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; omega)
  have hrg : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧
      p.toNat < (SA m).toNat + q.2.2) →
      InRange (T m) 1368 p := fun p hp => by
    have := hX1 p hp
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have hgT : ∀ p : BitVec 64, (Fb m).toNat ≤ p.toNat → p.toNat < (Fb m).toNat + 1280 →
      InRange (T m) 1368 p := by
    intro p h1 h2
    unfold InRange
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  -- The saves and the return address, past the frame's writes.
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (Fb m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1280) →
      st'.data.regs.get64 .rbp = st1.data.regs.get64 .rbp → st'.data.df = st1.data.df →
      Kept st1.data.dmem st'.data.dmem → Fix m st' := by
    intro st' X hf hX hb hdf hk
    have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
        word st1.data.dmem (SA m + BitVec.ofNat 64 o) :=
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
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wP wP_w rfl (by decide) (covF hpre)) hpc1 hmP
    ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_), fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty range.
    ok_split wP_0 with hsp0 hbp0 hww0 hrg0
    have hes := (hcond _ hc2.1).mp rfl
    have hf2 := frR hm2 hwfP hww0 (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 208, 216)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → (Fb m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1280 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    exact ⟨hpc2, hsave st2 _ hf2 hX (hm2.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp hbp0 .rbp (by simp))))
      hm2.df (hm2.kept hwfP), done_zero hes,
      (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)⟩
  · -- The first chunk's head.
    ok_split wP_1 with hsp1' hkp h8 h160 h168 h176 h192 h200 h208 hww1' hrg1'
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf2 := frR hm2 hwfP hww1' (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 160, 216)], (Fb m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (Fb m).toNat + q.2.2) → (Fb m).toNat ≤ p.toNat ∧ p.toNat < (Fb m).toNat + 1280 := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      simp only at h1 h2
      omega
    have hw : ∀ o, o + 8 ≤ 1280 → word st2.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 1280) (by rw [hrg1']; rfl) rfl ho
    have hk2 : ∀ q ∈ [Reg64.rbp, .rsi], st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq =>
      hm2.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc2, Nat.le_refl _, hlt, (hk2 .rsi (by simp)).trans (hrsi1.trans (toN _)),
      (hm2.regs .r8 _ h8).trans (hl1 8 (by decide)), (hm2.regs .rsp _ hsp1').trans (eval_ptr rfl 128),
      hsave st2 _ hf2 hX (hk2 .rbp (by simp)) hm2.df (hm2.kept hwfP), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      done_zero (Nat.le_refl _), ?_⟩
    · rw [hw 160 (by decide), h160]; exact hl1 24 (by decide)
    · rw [hw 168 (by decide), h168]; exact hl1 16 (by decide)
    · rw [hw 176 (by decide), h176]; exact hl1 8 (by decide)
    · rw [hw 192 (by decide), h192]; exact hl1 32 (by decide)
    · rw [hw 200 (by decide), h200]; exact hl1 0 (by decide)
    · rw [hw 208 (by decide), h208]; exact hrdx1
    · exact (hf1.trans hf2).mono fun p h => .inr (h.elim (hrg p) fun h' => hgT p (hX p h').1 (hX p h').2)

end

end

end X86.Pilot.NC33Model
