module

public import X86.Pilot.ExpandCalls2
public import X86.Pilot.ExpandTask
public import X86.Sym.Div
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): the entry, the item head, the column's case

The prologue to the first item's head or the exit (`entry`), the head through the division to the block and column
(`headStep`, a zero width refuted by `Pre.wNZ`), the column's parity and `Lin` (`dStep`). Also the step lemmas the
later modules share: a walk's kept registers (`keeps_reg`), `Fix` and `Base` through writes below the saves.
-/

namespace X86.Pilot.ExpandHead

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo

@[expose] public section

theorem wE_rsp : (wE.S0.reg .rsp == some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584))
    (.lit 800))) = true := by decide +kernel

theorem wP_rbp : (wP.S0.reg .rbp == some (.reg .rbp) && wP.S1.reg .rbp == some (.reg .rbp)) = true := by
  decide +kernel

theorem wH_d : ((divState .W64 .rcx wH.S1).map fun S =>
    S.reg .rax == some (.bin .udiv .W64 (.reg .rsi) (.load 1 0 8)) &&
    S.reg .rdx == some (.bin .umod .W64 (.reg .rsi) (.load 1 0 8)) && keeps S [.rbx, .r12, .r15, .rbp, .rsi] &&
    S.reg .rsp == some (.ptr 0 96) && loadSym S.mem 0 96 8 == .reg .rsi && writesWithin S [(0, 96, 104)] &&
    S.regions == [896, 8]) = some true := by decide +kernel

theorem wH_ds : (divState .W64 .rcx wH.S1).isSome = true := by decide +kernel

/-! ## Shared step lemmas -/

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by simp_all
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by simp_all

theorem keeps_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem inLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun q => decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : g + lo ≤ x ∧ x < g + hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

theorem udivN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .udiv .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a / x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem umodN {a : Nat} (ha : a < 2 ^ 64) (x : BitVec 64) :
    BinOp.apply .umod .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (a % x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)]

theorem par8 (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod,
    Nat.and_one_is_mod]
  omega

theorem shr1 {c : Nat} (hc : c < 2 ^ 64) : BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) =
    BitVec.ofNat 64 (c / 2) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 c).ushiftRight 1 = BitVec.ofNat 64 c >>> 1 from rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show c / 2 ^ 1 < 2 ^ Width.W64.bits by simp only [Width.bits]; omega)]

theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-- An equality test of a number below `2 ^ 64` with zero. -/
theorem eqz {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 c)) (BitVec.ofNat 64 0) =
      decide (c = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc]

/-- An unsigned comparison of two numbers below `2 ^ 64`. -/
theorem ultN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

section
variable [Host]

omit [Host] in
theorem fix_of_dmem {m : MachineData} {st st' : MachineState} (h : Fix m st) (hd : st'.data.dmem = st.data.dmem)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df) : Fix m st' :=
  ⟨hrbp.trans h.rbp, by rw [hd]; exact h.sv, by rw [hd]; exact h.ret, hdf.trans h.df, by rw [hd]; exact h.kept⟩

/-- `Fix` through writes below the saves. -/
theorem fix_keepS {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → p.toNat < (SA m).toNat)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hw : ∀ o, o + 8 ≤ 56 →
      word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; have := hX p hp; omega
  exact ⟨hrbp.trans hF.rbp, fun i hi => (hw _ (by omega)).trans (hF.sv i hi), (hw 48 (by decide)).trans hF.ret,
    hdf.trans hF.df, hF.kept.trans hk⟩

omit [Host] in
theorem base_of_dmem {m : MachineData} {v : Nat} {st st' : MachineState} (h : Base m v st)
    (hd : st'.data.dmem = st.data.dmem) (hrsp : rspOf st'.data = rspOf st.data)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df) : Base m v st' := by
  have hC := h.cst
  have hc : ∀ o, fwd m st'.data.dmem o = fwd m st.data.dmem o := fun o => by unfold fwd; rw [hd]
  exact ⟨hrsp.trans h.rsp, hrbx.trans h.rbx, fix_of_dmem h.fix hd hrbp hdf, ⟨(hc 104).trans hC.c104,
    (hc 112).trans hC.c112, (hc 120).trans hC.c120, (hc 128).trans hC.c128, (hc 136).trans hC.c136,
    (hc 144).trans hC.c144⟩, by rw [hd]; exact h.frame, by rw [hd]; exact h.done⟩

/-! ## The entry -/

theorem fix1 {m : MachineData} (hpre : Pre m) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0) wE.S0 st1.data) :
    Fix m st1 ∧ SameOutside m.dmem st1.data.dmem (fun p => (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48) := by
  obtain ⟨hmS, hnS⟩ := ExpandTask.sa_part hpre
  have hwf0 : (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  ok_split wE_ok with hbp1 hdi1 hsi1 hdx1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  have hf1 : SameOutside m.dmem st1.data.dmem (fun p => (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48) :=
    (frW hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)).mono fun p hp => by
      have := inLim (lo := 0) (hi := 48) (by decide) hp; omega
  have hw : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval
      (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho
  refine ⟨⟨(hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40), fun i hi => ?_, ?_, hm1.df, hm1.kept hwf0⟩, hf1⟩
  · rw [hw _ (by omega)]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hs0]; rfl
    · rw [hs1]; rfl
    · rw [hs2]; rfl
    · rw [hs3]; rfl
    · rw [hs4]; rfl
    · rw [hs5]; rfl
  · rw [keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega, ExpandTask.sa_add]

theorem rsp1 {m : MachineData} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0) wE.S0 st1.data) :
    rspOf st1.data = FB m + BitVec.ofNat 64 96 := by
  rw [show rspOf st1.data = _ from hm1.regs .rsp _ (beq_iff_eq.mp wE_rsp)]
  show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval (Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0))
    (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 800) = _
  rw [ptr0 rfl]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold FB
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-- **The entry**: the pushes, the frame, the closure's copies; the first item's head, or no items. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => OH k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hsa, ht, hfb, g3, g4, g5⟩ := geo hpre
  obtain ⟨hmS, hnS⟩ := ExpandTask.sa_part hpre
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (ExpandTask.sa_add m)).symm, trivial⟩ trivial trivial
      trivial
  ok_split wE_ok with hbp1 hdi1 hsi1 hdx1 hs0 hs1 hs2 hs3 hs4 hs5 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨hF1, hf1⟩ := fix1 hpre hm1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 := rsp1 hm1
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk1
  have tC := (sep hpre).tC
  unfold Apart at tC
  have c0 := hpre.cNw
  unfold NoWrap at c0
  let EP := Env.ofMachine st1.data [(FB m, 896), (clOf m, 48)] (fun _ => 0) 0
  have a1 : Apart (FB m) 896 (clOf m) 48 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hcl1 : ∀ o, o + 8 ≤ 48 →
      word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hl1 : ∀ o, o + 8 ≤ 48 → (Sym.load 1 o 8).eval EP = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [896, 48] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 96).symm, hrdi1.trans (ptr0 rfl).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega)
  ok_split wP_ok with r_bx r_12 r_15 r_si r_sp m144 m120 m112 m104 m128 m136 wwm rgm s0sp s0mem s0rg
  ok_split wP_rbp with s0bp s1bp
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hTn : NoWrap (T m) 976 := by unfold NoWrap; omega
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No items.
    have hes := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st1.data.dmem := Match.dmem_eq hm' hwfP s0mem
    refine ⟨hpc', (hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 96), fix_of_dmem hF1 hd (hm'.regs .rbp _ s0bp) hm'.df,
      ?_, fun v' h1 h2 => absurd h2 (by omega)⟩
    rw [hd]
    exact hf1.mono fun p hp => .inr ((inRange_iff hTn).mpr (by omega))
  · -- The first item's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frW hm' hwfP wwm (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (104 : Nat), (152 : Nat))], (FB m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (FB m).toNat + q.2.2) → (FB m).toNat + 104 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 152 :=
      fun p hp => inLim (by decide) hp
    have hw : ∀ o, o + 8 ≤ 896 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 896) (by rw [rgm]; rfl) rfl ho
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsi _ r_si).trans (hrsi1.trans (toN _)),
      (hm'.regs .r12 _ r_12).trans hrdx1, (hm'.regs .r15 _ r_15).trans (hl1 40 (by decide)),
      ⟨(hm'.regs .rsp _ r_sp).trans (eval_ptr rfl 96), (hm'.regs .rbx _ r_bx).trans (hl1 8 (by decide)),
        fix_keepS hpre hF1 hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ s1bp) hm'.df (hm'.kept hwfP),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, (hf1.trans hf).mono fun p hp => .inr ?_, fun v' h1 h2 => absurd h2 (by omega)⟩⟩
    · exact (hw 104 (by decide)).trans (by rw [m104]; exact hl1 32 (by decide))
    · exact (hw 112 (by decide)).trans (by rw [m112]; exact hl1 24 (by decide))
    · exact (hw 120 (by decide)).trans (by rw [m120]; exact hl1 16 (by decide))
    · exact (hw 128 (by decide)).trans (by rw [m128]; exact hrdx1)
    · exact (hw 136 (by decide)).trans (by rw [m136]; exact hl1 40 (by decide))
    · exact (hw 144 (by decide)).trans (by rw [m144]; exact hl1 0 (by decide))
    · rw [inRange_iff hTn]
      rcases hp with hp | hp
      · omega
      · have := hX p hp; omega

/-! ## The item head -/

/-- **The item head**: `v` saved, `v / width` and `v % width` by `DIV` (the width nonzero by `Pre.wNZ`). -/
theorem headStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState)
    (hH : OH k m v st) : Eventually (step1 Host.exe) (AtD k m v) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hH.base
  have hk := hB.fix.kept
  have hge := hH.ge
  have hlt := hH.lt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hS := sep hpre
  have tW := hS.tW
  unfold Apart at tW
  have w0 := hpre.wNw
  unfold NoWrap at w0
  let E := Env.ofMachine st.data [(FB m, 896), (widthP m, 8)] (fun _ => 0) 0
  have a1 : Apart (FB m) 896 (widthP m) 8 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.wMap.of_kept hk, hpre.wNw⟩, trivial⟩ (by simp [E, a1])
  have hld : ∀ o, o + 8 ≤ 896 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmF ho
  have hm : Match E SH st.data := by
    have h0 : Match E (init [896, 8] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · rw [hld 144 (by decide), hB.cst.c144, Env.base_eq (b := widthP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hwd : (Sym.load 1 0 8).eval E = word m.dmem (widthP m) := by
    have := loadIn hpre (Nat.le_of_lt hlt) hB.frame hk (R := [(FB m, 896), (widthP m, 8)]) (vars := fun _ => 0)
      (ret := 0) (r := 1) (o := 0) rfl hpre.wMap hpre.wNw (Apart.symm hS.tW) (Apart.symm hS.oW) (by decide)
    rwa [BitVec.add_zero] at this
  have hwn : (word m.dmem (widthP m)).toNat = widthOf m := rfl
  ok_split wH_ok with h_ax h_cx h_dx h_sp h_96 h_ww h_rg
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨_, hc, _⟩ => absurd hc.1 ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · intro h
    have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 1 0 8).eval E) ((Sym.load 1 0 8).eval E))
        (BitVec.ofNat 64 0) = true := h
    rw [hwd, toN (word m.dmem (widthP m)), hwn, eqz (by have := (word m.dmem (widthP m)).isLt; omega)] at h'
    exact hpre.wNZ (of_decide_eq_true h')
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hcx1 : d1.regs.get64 .rcx = word m.dmem (widthP m) := (hm1.regs .rcx _ h_cx).trans hwd
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wH_ds
  have hdp : (divD .W64 .rcx :: b3.drop 4).IsInfixAt Host.prog (k + 33) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b3.drop 4).IsInfixAt b3 3 from ⟨[], rfl⟩)
      b3_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => .done _ ?_
  · rw [hm1.getR h_dx]; rfl
  · rw [get_low, hcx1, low_W64, hwn]; exact hpre.wNZ
  have hd := wH_d
  rw [hS'] at hd
  simp only [Option.map_some, Option.some.injEq] at hd
  ok_split hd with d_ax d_dx d_kp d_sp d_96 d_ww d_rg
  have hsi : (Sym.reg .rsi).eval E = BitVec.ofNat 64 v := hH.rsi
  have hvl : v < 2 ^ 64 := by omega
  have hf := frW (st' := ⟨d2, pc2⟩) hm2 hwf d_ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
  refine ⟨hpc2, hge, hlt, ?_, ?_, ?_, ?_, ?_, base_keep hpre (Nat.le_of_lt hlt) hB hf (fun p hp => lwLim (by decide) hp)
    ((hm2.regs .rsp _ d_sp).trans (eval_ptr rfl 96)) (keeps_reg hm2 d_kp (by simp))
    (keeps_reg hm2 d_kp (by simp)) hm2.df (hm2.kept hwf)⟩
  · rw [hm2.regs .rax _ d_ax]
    show BinOp.apply .udiv .W64 ((Sym.reg .rsi).eval E) ((Sym.load 1 0 8).eval E) = _
    rw [hsi, hwd, udivN hvl, hwn]
    rfl
  · rw [hm2.regs .rdx _ d_dx]
    show BinOp.apply .umod .W64 ((Sym.reg .rsi).eval E) ((Sym.load 1 0 8).eval E) = _
    rw [hsi, hwd, umodN hvl, hwn]
    rfl
  · exact (keeps_reg hm2 d_kp (by simp)).trans hH.r12
  · exact (keeps_reg hm2 d_kp (by simp)).trans hH.r15
  · exact (hm2.word hwf (r := 0) (sz := 896) (by rw [d_rg]; rfl) rfl (o := 96) (by decide)).trans
      (by rw [d_96]; exact hsi)

end

end

end X86.Pilot.ExpandHead
