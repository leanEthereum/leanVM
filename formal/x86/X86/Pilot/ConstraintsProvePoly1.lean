module

public import X86.Pilot.ConstraintsProvePolyDefs
public import X86.Pilot.ConstraintsProveAccum3
public import X86.Pilot.ConstraintsProveShrinkKit
import all X86.Pilot.ConstraintsProveWalksP
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial, 520 to the branch on `zeta_m`

Walk `w520p`: the `eq` table's length halved (when nonzero), the bounds check on `n - 1` (refuted by `n ≤ zeta.len()`),
`zeta_m` loaded, its high limb stored at 24, `1 + zeta_m`'s low limb; to 537 (`zeta_m ≠ 0`) or 570 (`zeta_m = 0`).
-/

namespace X86.Pilot.ConstraintsProvePoly1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveLen X86.Pilot.ConstraintsProvePolyDefs
open X86.Pilot.ConstraintsProveWalksP
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.ConstraintsProveAccum2 (xorB eqB)
open X86.Pilot.ConstraintsProveAccum3 (xof_sub)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

def limQ : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 520, 528)]

omit [XHost] [AllocModel] in
theorem len_of' {d : DataMem} {v : BitVec 64} {xs : List V} (h : vecV d v = xs) : lenAt d v = xs.length := by
  rw [← h]; unfold vecV elV; simp

omit [XHost] [AllocModel] in
/-- `test` then `je`. -/
theorem test_eq' {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) =
      decide (n = 0) := by
  rw [show BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = BitVec.ofNat 64 n by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self], ConstraintsProveMax.eqN hn (by decide)]

/-- `zeta_m` read at a cut. -/
theorem zm_word (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {j : Nat} (hj : mOf m j < zN m) :
    zmOf m j = word128 st.data.dmem (zP m + BitVec.ofNat 64 (16 * mOf m j)) := by
  have hZ : (zP m, 16 * zN m) ∈ roL m := by simp [roL]
  have k0 := ro_word hpre hB.fr hZ (o := 16 * mOf m j) (by simp only; omega)
  have k8 := ro_word hpre hB.fr hZ (o := 16 * mOf m j + 8) (by simp only; omega)
  simp only at k0 k8
  unfold zmOf zetaOf elV
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  unfold word128
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, k0, k8]

/-- **The branch cut from 520's state**, the walk's writes at 24 and 488 given. -/
theorem qOf {k : Nat} (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {st : MachineState}
    (h : C520 k K m tp j s st) {d1 : MachineData} {pc1 : Int64} {i : Nat} (hpc : pc1 = Host.addrOf (k + i))
    (hf : SameOutside st.data.dmem d1.dmem (Xof m limQ)) (hk : Kept st.data.dmem d1.dmem)
    (hdf : d1.df = st.data.df) (hsp : rspOf d1 = G m) (hbp : reg d1 .rbp = reg st.data .rbp)
    (h24 : word d1.dmem (fa m 24) = FieldPowers.hi (zmOf m j))
    (h488 : word d1.dmem (fa m 488) = BitVec.ofNat 64 (s.eqr.length / 2))
    (hregs : [reg d1 .rbx, reg d1 .r12, reg d1 .r14, reg d1 .r11, reg d1 .r15] =
      [FieldPowers.lo (zmOf m j), FieldPowers.hi (zmOf m j), FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1,
        FieldPowers.hi s.claim, BitVec.ofNat 64 (mOf m j)]) :
    Q53 k K m tp j s i ⟨d1, pc1⟩ := by
  have hB := h.bd
  have hL : ∀ q, Xof m limQ q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  have ws0 := h.em.1
  have rd0 := h.em.2
  have hacc := acc_msgs m j s (tabs_len rd0)
  rw [hacc] at ws0
  have w0 : ∀ o v, (o, v) ∈ wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (pO m j s).1.1 ++ eW 296 304 (pO m j s).1.2 ++
      eW 40 32 (pO m j s).2.2 ++ eW 96 128 s.claim → word st.data.dmem (fa m o) = v := fun o v hv => ws0 _ hv
  have kk : ∀ o, o + 8 ≤ 800 → missW limQ o = true → word d1.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho hm => kw hpre hf ho hm
  have hlv : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => lo_reg hpre (hL _ hx) i hi rfl
  have hlen : lenAt st.data.dmem (fa m 472) = s.eqr.length := by
    rw [len_of' rd0.eqV.2, List.length_append, shrink_len, List.length_drop]
    omega
  have hfw : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616, 472, 480, 584, 592, 600],
      word d1.dmem (fa m o) = word st.data.dmem (fa m o) := by
    have hx : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616, 472, 480, 584, 592, 600],
        o + 8 ≤ 800 ∧ missW limQ o = true := by decide
    exact fun o ho => kk o (hx o ho).1 (hx o ho).2
  have hE : blkR st.data.dmem (fa m 472) 16 ∈ blks m st.data.dmem tp := by simp [blks]
  have heq : VecAt d1.dmem (fa m 472) 16 ∧ vecV d1.dmem (fa m 472) = shrink s.eqr := by
    have := vec_trunc rd0.eqV hk hlv (hfw 472 (by simp)) (by rw [fa_add]; exact hfw 480 (by simp))
      (L := s.eqr.length / 2) (by rw [hlen]; omega) (by rw [fa_add]; exact h488)
      (blk_keep hpre rd0.hp hf hL hE) (rd0.hp.map _ hE).2
    rwa [List.take_left' (shrink_len _)] at this
  refine ⟨hpc, body_lo hpre hB hf hL hk hdf hsp (hbp.trans hB.rbp), h.lt, hregs, ?_,
    inRounds_hdr rd0 (fun _ hr => pow_dvd8 hr) hk hfw (blk_keep hpre rd0.hp hf hL (by simp [blks]))
      (fun r hr => blk_keep hpre rd0.hp hf hL (List.mem_append_right _ hr))
      (blk_keep hpre rd0.hp hf hL (by simp [blks])) hlv (heap_lo hpre rd0.hp hf hL hk hB.psSt) heq, ?_⟩
  · intro p hp
    simp only [wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((((((rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl | rfl) | rfl
    · exact (kk 160 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (kk 624 (by decide) (by decide)).trans (w0 _ _ (by simp [wsN]))
    · exact (kk 192 (by decide) (by decide)).trans (w0 _ _ (by simp [wsR]))
    · exact (kk 680 (by decide) (by decide)).trans (w0 _ _ (by simp [wsR]))
    · exact (kk 16 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 736 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 296 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 304 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 40 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 32 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 96 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact (kk 128 (by decide) (by decide)).trans (w0 _ _ (by simp [eW]))
    · exact h24
  · show Cont _ _ _ (psAt m d1.dmem)
    rw [ps_lo hB hf hL]
    exact h.cont

/-- **520 to the branch on `zeta_m`.** -/
theorem toQ {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS}
    {st : MachineState} (h : C520 k K m tp j s st) :
    Eventually stepX (fun st' => (zmOf m j ≠ 0 ∧ Q53 k K m tp j s 537 st') ∨
      (zmOf m j = 0 ∧ Q53 k K m tp j s 570 st')) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hn40 : nOf m ≤ 40 := ConstraintsProveMax.maxTau_le fun a ha => (hpre.airs a ha).tau
  have hlt := h.lt
  have hzl := hpre.zl
  have hzN : zN m < 2 ^ 64 := (reg m .r8).isLt
  have hmm : mOf m j < zN m := by unfold mOf; omega
  have ws0 := h.em.1
  have rd0 := h.em.2
  have w0 : ∀ o v, (o, v) ∈ wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s (nA m)).1.1 ++
      eW 296 304 (accOf m j s (nA m)).1.2 ++ eW 40 32 (accOf m j s (nA m)).2.2 ++ eW 96 128 s.claim →
      word st.data.dmem (fa m o) = v := fun o v hv => ws0 _ hv
  have hlen : lenAt st.data.dmem (fa m 472) = s.eqr.length := by
    rw [len_of' rd0.eqV.2, List.length_append, shrink_len, List.length_drop]
    omega
  have hl64 : s.eqr.length < 2 ^ 64 := by rw [← hlen]; exact (word _ _).isLt
  -- `zeta_m`'s region.
  have hZ : (zP m, 16 * zN m) ∈ roL m := by simp [roL]
  obtain ⟨zM, zN'⟩ := ro_map hpre hB.ko hZ (o := 16 * mOf m j) (n := 16) (by decide) (by simp only; omega)
  simp only at zM zN'
  have zS := hpre.zS.1
  have zNw := (hpre.roMap _ hZ).2
  unfold NoWrap at zNw
  simp only at zNw
  have hzA : (zP m + BitVec.ofNat 64 (16 * mOf m j)).toNat = (zP m).toNat + 16 * mOf m j :=
    toNat_add_ofNat _ _ (by omega)
  have a01 : Apart (R0 m) 832 (zP m + BitVec.ofNat 64 (16 * mOf m j)) 16 := by
    unfold Apart at zS ⊢; rw [hzA]; omega
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  let E := Env.ofMachine st.data [(R0 m, 832), (zP m + BitVec.ofNat 64 (16 * mOf m j), 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨zM, zN'⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have ld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 (o + 32) 8).eval E = word st.data.dmem (fa m o) := fun o ho => by
    rw [show (Sym.load 0 (o + 32) 8).eval E = E.load 0 (o + 32) 8 from rfl, load_eq (r := 0) rfl m0 (by omega),
      r0_add]
  have h24 : word st.data.dmem (fa m 24) = zP m + BitVec.ofNat 64 (16 * mOf m j) := w0 _ _ (by simp [wsR])
  have hm : Match E S520p st.data := by
    have h0 : Match E (init [832, 16] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := zP m + BitVec.ofNat 64 (16 * mOf m j)) (n := 16) rfl]
      exact ((ld 24 (by decide)).trans h24).trans (BitVec.add_zero _).symm
  have hzm := zm_word hpre hB hmm
  have lz0 : (Sym.load 1 0 8).eval E = FieldPowers.lo (zmOf m j) := by
    rw [show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq (r := 1) rfl zM (by decide), hzm,
      add_ofNat_zero]
    exact (BitVec.extractLsb'_append64_lo _ _).symm
  have lz8 : (Sym.load 1 8 8).eval E = FieldPowers.hi (zmOf m j) := by
    rw [show (Sym.load 1 8 8).eval E = E.load 1 8 8 from rfl, load_eq (r := 1) rfl zM (by decide), hzm]
    exact (BitVec.extractLsb'_append64_hi _ _).symm
  have hn1 : (Sym.load 0 656 8).eval E = BitVec.ofNat 64 (nOf m - 1) :=
    (ld 624 (by decide)).trans (w0 _ _ (by simp [wsN]))
  have hzn : (Sym.load 0 200 8).eval E = BitVec.ofNat 64 (zN m) :=
    (ld 168 (by decide)).trans (rd0.ws (168, BitVec.ofNat 64 (zN m)) (by simp [wsS]))
  have hrcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 s.eqr.length := h.rcx
  have hbnd : (!CmpOp.apply .ult .W64 ((Sym.load 0 656 8).eval E) ((Sym.load 0 200 8).eval E)) = false := by
    rw [hn1, hzn, ultNN (by omega) hzN]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  have hor : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((Sym.load 1 8 8).eval E) ((Sym.load 1 0 8).eval E))
      (BitVec.ofNat 64 0) = decide (zmOf m j = 0) := by
    rw [lz8, lz0, eqB, show BinOp.apply .or .W64 (FieldPowers.hi (zmOf m j)) (FieldPowers.lo (zmOf m j)) =
      FieldPowers.lo (zmOf m j) ||| FieldPowers.hi (zmOf m j) by
        simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.or_comm _ _]
    exact decide_eq_decide.mpr (ConstraintsProveKit.orz _)
  have htst : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .rcx).eval E) ((Sym.reg .rcx).eval E))
      (BitVec.ofNat 64 0) = decide (s.eqr.length = 0) := by
    rw [hrcx]; exact test_eq' hl64
  ok_split w520p_ok with kp1 sp1 bx1 r121 r141 m561 ww1 rg1 kp3 sp3 bx3 r123 r143 m563 m5203 ww3 rg3
  -- What the four live leaves share.
  have regsOf : ∀ (d1 : MachineData) (S : SState), Match E S d1 → keeps S [.rbp, .r11, .r15] = true →
      S.reg .rbx = some (.load 1 0 8) → S.reg .r12 = some (.load 1 8 8) →
      S.reg .r14 = some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) →
      [reg d1 .rbx, reg d1 .r12, reg d1 .r14, reg d1 .r11, reg d1 .r15] =
        [FieldPowers.lo (zmOf m j), FieldPowers.hi (zmOf m j), FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1,
          FieldPowers.hi s.claim, BitVec.ofNat 64 (mOf m j)] := by
    intro d1 S hm1 kp bx r12 r14
    have kp' : ∀ q ∈ [Reg64.rbp, .r11, .r15], d1.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
    simp only [List.cons.injEq, and_true]
    refine ⟨(hm1.regs .rbx _ bx).trans lz0, (hm1.regs .r12 _ r12).trans lz8, ?_,
      (kp' .r11 (by simp)).trans h.r11, (kp' .r15 (by simp)).trans h.r15⟩
    refine (hm1.regs .r14 _ r14).trans ?_
    show BinOp.apply .xor .W64 ((Sym.load 1 0 8).eval E) (BitVec.ofNat 64 1) = _
    rw [xorB, lz0]
  have w24 : ∀ (d1 : MachineData) (S : SState), Match E S d1 → S.regions = [832, 16] →
      loadSym S.mem 0 56 8 = .load 1 8 8 → word d1.dmem (fa m 24) = FieldPowers.hi (zmOf m j) := by
    intro d1 S hm1 rg m56
    rw [← r0_add, hm1.word hwf (r := 0) (sz := 832) (o := 24 + 32) (by rw [rg]; rfl) rfl (by decide), m56]
    exact lz8
  have common : ∀ (d1 : MachineData) (S : SState) (i : Nat) (pc1 : Int64), pc1 = Host.addrOf (k + i) →
      Match E S d1 → SameOutside st.data.dmem d1.dmem (Xof m limQ) → S.reg .rsp = some (.ptr 0 32) →
      keeps S [.rbp, .r11, .r15] = true → S.reg .rbx = some (.load 1 0 8) → S.reg .r12 = some (.load 1 8 8) →
      S.reg .r14 = some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) → S.regions = [832, 16] →
      loadSym S.mem 0 56 8 = .load 1 8 8 →
      word d1.dmem (fa m 488) = BitVec.ofNat 64 (s.eqr.length / 2) → Q53 k K m tp j s i ⟨d1, pc1⟩ := by
    intro d1 S i pc1 hpc hm1 hf sp kp bx r12 r14 rg m56 h488
    have kp' : d1.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      hm1.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp kp .rbp (by simp)))
    exact qOf hpre h hpc hf (hm1.kept hwf) hm1.df ((hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m)))
      kp' (w24 d1 S hm1 rg m56) h488 (regsOf d1 S hm1 kp bx r12 r14)
  have hf1 : ∀ d1 : MachineData, Match E w520p.S1 d1 → SameOutside st.data.dmem d1.dmem (Xof m limQ) :=
    fun d1 hm1 => (frR hm1 hwf ww1 (r := 0) rfl (by decide)).mono fun q hq =>
      xof_sub (l := [(0, 56, 64)]) (l' := limQ) (by decide) hq
  have hf3 : ∀ d1 : MachineData, Match E w520p.S3 d1 → SameOutside st.data.dmem d1.dmem (Xof m limQ) :=
    fun d1 hm1 => frR hm1 hwf ww3 (r := 0) rfl (by decide)
  -- `rcx = 0`: the length word kept, zero.
  have h488z : ∀ d1 : MachineData, SameOutside st.data.dmem d1.dmem (Xof m [(0, 56, 64)]) → s.eqr.length = 0 →
      word d1.dmem (fa m 488) = BitVec.ofNat 64 (s.eqr.length / 2) := by
    intro d1 hf hl0
    rw [kw hpre hf (o := 488) (by decide) (by decide)]
    apply BitVec.eq_of_toNat_eq
    have e : (word st.data.dmem (fa m 488)).toNat = s.eqr.length := by
      rw [← hlen]; unfold lenAt; rw [fa_add]
    rw [e, hl0]
    rfl
  have h488n : ∀ (d1 : MachineData), Match E w520p.S3 d1 →
      word d1.dmem (fa m 488) = BitVec.ofNat 64 (s.eqr.length / 2) := by
    intro d1 hm1
    rw [← r0_add, hm1.word hwf (r := 0) (sz := 832) (o := 488 + 32) (by rw [rg3]; rfl) rfl (by decide), m5203]
    exact h.rax
  refine walk_then hp w520p hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc : (!CmpOp.apply .ult .W64 ((Sym.load 0 656 8).eval E) ((Sym.load 0 200 8).eval E)) = true := hc1.1
    rw [hbnd] at hc; exact absurd hc (by decide)
  · simp only [Stop.Ok] at hpc1
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((Sym.load 1 8 8).eval E) ((Sym.load 1 0 8).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    have c3 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .rcx).eval E) ((Sym.reg .rcx).eval E))
        (BitVec.ofNat 64 0) = true := hc1.2.2.1
    rw [hor] at c1; rw [htst] at c3
    exact .done _ (.inr ⟨of_decide_eq_true c1, common d1 _ 570 pc1 hpc1 hm1 (hf1 d1 hm1) sp1 kp1 bx1 r121 r141 rg1
      m561 (h488z d1 (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (of_decide_eq_true c3))⟩)
  · simp only [Stop.Ok] at hpc1
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((Sym.load 1 8 8).eval E) ((Sym.load 1 0 8).eval E))
        (BitVec.ofNat 64 0) = false := hc1.1
    have c3 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.reg .rcx).eval E) ((Sym.reg .rcx).eval E))
        (BitVec.ofNat 64 0) = true := hc1.2.2.1
    rw [hor] at c1; rw [htst] at c3
    exact .done _ (.inl ⟨of_decide_eq_false c1, common d1 _ 537 pc1 hpc1 hm1 (hf1 d1 hm1) sp1 kp1 bx1 r121 r141
      rg1 m561 (h488z d1 (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (of_decide_eq_true c3))⟩)
  · have hc : (!CmpOp.apply .ult .W64 ((Sym.load 0 656 8).eval E) ((Sym.load 0 200 8).eval E)) = true := hc1.1
    rw [hbnd] at hc; exact absurd hc (by decide)
  · simp only [Stop.Ok] at hpc1
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((Sym.load 1 8 8).eval E) ((Sym.load 1 0 8).eval E))
        (BitVec.ofNat 64 0) = true := hc1.1
    rw [hor] at c1
    exact .done _ (.inr ⟨of_decide_eq_true c1, common d1 _ 570 pc1 hpc1 hm1 (hf3 d1 hm1) sp3 kp3 bx3 r123 r143 rg3
      m563 (h488n d1 hm1)⟩)
  · simp only [Stop.Ok] at hpc1
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 ((Sym.load 1 8 8).eval E) ((Sym.load 1 0 8).eval E))
        (BitVec.ofNat 64 0) = false := hc1.1
    rw [hor] at c1
    exact .done _ (.inl ⟨of_decide_eq_false c1, common d1 _ 537 pc1 hpc1 hm1 (hf3 d1 hm1) sp3 kp3 bx3 r123 r143
      rg3 m563 (h488n d1 hm1)⟩)

end

end

end X86.Pilot.ConstraintsProvePoly1
