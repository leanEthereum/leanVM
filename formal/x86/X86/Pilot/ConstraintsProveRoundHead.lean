module

public import X86.Pilot.ConstraintsProveKit3
public import X86.Pilot.ConstraintsProveWalksR
public import X86.Pilot.ConstraintsProveInit
public import X86.Pilot.ConstraintsProveMax
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a round's head (`RoundHeadOk`)

From 102 to 159 by `wR (mOf m j)` (R15 the literal `n - j`, every shape folded): the round's shapes and the sums'
zeros written below the saves, missing the frame bytes the rounds read (`inRounds_walk`), the claim moved to 96 and
128; the leaf's facts are `rLeaf`'s.
-/

namespace X86.Pilot.ConstraintsProveRoundHead

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveWalksR X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

/-- The walk's writes in region 0. -/
def limR : List (Nat × Nat × Nat) := [(0, 48, 64), (0, 96, 104), (0, 120, 136), (0, 152, 168), (0, 224, 232),
  (0, 304, 312), (0, 328, 344), (0, 664, 672), (0, 696, 720), (0, 768, 776)]

theorem limR_avoid : avoidP limR = true := by decide

/-- `2^k` above eight is a multiple of eight. -/
theorem pow_dvd8 {k : Nat} (h : 8 < 2 ^ k) : 8 ∣ 2 ^ k := by
  have hk : 3 ≤ k := by
    refine Classical.byContradiction fun hc => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show k ≤ 2 by omega)
    omega
  exact ⟨2 ^ (k - 3), by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' hk]⟩

theorem accOf_zero (m : MachineData) (j : Nat) (s : RS) : accOf m j s 0 = ((0, 0), [], s.u) := by
  simp only [accOf, List.take_zero, List.foldl_nil]

theorem tabsAt_zero (m : MachineData) (j : Nat) (s : RS) : tabsAt m j s 0 = s.tabs := by
  simp only [tabsAt, accOf_zero, List.drop_zero, List.nil_append]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The leaf of `wR`**: the cut at 159, table 0. -/
theorem leaf {k : Nat} (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {st : MachineState}
    (h : C102 k K m tp j s st) {lf : Leaf} (hrl : rLeaf (mOf m j) lf = true) {st1 : MachineState}
    (hwf : (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0).WF)
    (hm1 : Match (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) lf.S st1.data)
    (hpc1 : lf.stop.Ok (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) k st1) : C159 k K m tp j s 0 st1 := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hr := hrl
  simp only [rLeaf] at hr
  ok_split hr with hstop _hc hkp hsp h15 h8 l128 l160 l48 l768 l328 l336 l56 l96 l120 l152 l224 l304 l664 l696 l704
    l712 hww hrg
  rw [hstop] at hpc1
  simp only [Stop.Ok] at hpc1
  have hr0 : [(R0 m, 832)][0]? = some (R0 m, 832) := rfl
  have hrg0 : lf.S.regions[0]? = some 832 := by rw [hrg]; rfl
  have hf1 : SameOutside st.data.dmem st1.data.dmem (Xof m limR) := frR hm1 hwf hww hr0 (by decide)
  have hX : ∀ q, Xof m limR q → Lo K m q ∧ ¬InP m q := fun q hq => lo_avoid hpre limR_avoid hq
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := (hm1.regs .rsp _ hsp).trans ((eval_ptr hr0 32).trans (r0_32 m))
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r9, .r10, .r11, .r12, .r13], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have fw : ∀ o r, r = o + 32 → o + 8 ≤ 800 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym lf.S.mem 0 r 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) := fun o r hr ho => by
    subst hr
    show word _ (fa m o) = _
    rw [← r0_add m o]
    exact hm1.word hwf hrg0 hr0 (by omega)
  have hkeep : WordsAt st1.data.dmem (G m) (wsN m tp ++ eW 40 32 s.u) :=
    wordsAt_miss hpre (h.ws) hf1 (os := [160, 624, 40, 32]) rfl (by decide)
  -- `zeta`'s pointer, as the walk read it.
  have hz : (Sym.load 0 312 8).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) = zP m := by
    refine (load_eq (m := st.data) (r := 0) (off := 312) (vars := fun _ => 0) (ret := 0) hr0 m0
      (by decide)).trans ?_
    rw [show R0 m + BitVec.ofNat 64 312 = G m + BitVec.ofNat 64 280 from r0_add m 280]
    exact h.rd.ws (280, zP m) (by simp [wsS])
  have hzS : (zS (mOf m j)).eval (Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0) =
      zP m + BitVec.ofNat 64 (16 * mOf m j) := by
    by_cases h0 : mOf m j = 0
    · simp only [zS, h0, ↓reduceIte, Nat.mul_zero, add_ofNat_zero]
      exact hz
    · simp only [zS, h0, ↓reduceIte]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (16 * mOf m j)) _ = _
      rw [addB, hz, BitVec.add_comm]
  have hws : WordsAt st1.data.dmem (G m) (wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s 0).1.1 ++
      eW 296 304 (accOf m j s 0).1.2 ++ eW 40 32 (accOf m j s 0).2.2 ++ eW 96 128 s.claim) := by
    rw [accOf_zero]
    intro p hp
    simp only [wsN, wsR, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact hkeep _ (by simp [wsN])
    · exact hkeep _ (by simp [wsN])
    · exact (fw 24 56 rfl (by decide)).trans (by rw [l56]; exact hzS)
    · exact (fw 64 96 rfl (by decide)).trans (by rw [l96]; rfl)
    · exact (fw 88 120 rfl (by decide)).trans (by rw [l120]; rfl)
    · exact (fw 120 152 rfl (by decide)).trans (by rw [l152]; rfl)
    · exact (fw 192 224 rfl (by decide)).trans (by rw [l224]; rfl)
    · exact (fw 272 304 rfl (by decide)).trans (by rw [l304]; rfl)
    · exact (fw 632 664 rfl (by decide)).trans (by rw [l664]; rfl)
    · exact (fw 664 696 rfl (by decide)).trans (by rw [l696]; rfl)
    · exact (fw 672 704 rfl (by decide)).trans (by rw [l704]; rfl)
    · exact (fw 680 712 rfl (by decide)).trans (by rw [l712]; rfl)
    · exact (fw 16 48 rfl (by decide)).trans (by rw [l48]; rfl)
    · exact (fw 736 768 rfl (by decide)).trans (by rw [l768]; rfl)
    · exact (fw 296 328 rfl (by decide)).trans (by rw [l328]; rfl)
    · exact (fw 304 336 rfl (by decide)).trans (by rw [l336]; rfl)
    · exact hkeep _ (by simp [eW])
    · exact hkeep _ (by simp [eW])
    · exact (fw 96 128 rfl (by decide)).trans (by rw [l128]; exact h.rax)
    · exact (fw 128 160 rfl (by decide)).trans (by rw [l160]; exact h.r11)
  have hrd := inRounds_walk hpre h.rd (fun _ hr => pow_dvd8 hr) limR_avoid hf1 hk1 hB.psSt
  have e : (fun i : Nat => if i < 0 then mOf m j else nOf m - j) = fun _ => nOf m - j :=
    funext fun i => by simp
  have hps : psAt m st1.data.dmem = psAt m st.data.dmem :=
    StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => hB.psSt q hq (hX q hx).1
  refine ⟨hpc1, body_lo hpre hB hf1 (fun q hq => (hX q hq).1) hk1 hm1.df hsp1 ((kp .rbp (by simp)).trans hB.rbp),
    h.lt, Nat.zero_le _, ?_, (kp .rbx (by simp)).trans h.rbx, hm1.regs .r15 _ h15, hm1.regs .r8 _ h8,
    (kp .r11 (by simp)).trans h.r11, hws, ?_, ?_⟩
  · exact (kp .r13 (by simp)).trans (h.r13.trans (by simp only [tabA, at', Nat.mul_zero, add_ofNat_zero]))
  · rw [tabsAt_zero, e]
    exact hrd
  · rw [hps]
    exact h.cont

/-- **A round's head** (102 to 159). -/
theorem roundHeadOk {k : Nat} : RoundHeadOk k K Kc D := by
  intro hp _ m hpre tp j s st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hn40 : nOf m ≤ 40 := ConstraintsProveMax.maxTau_le fun a ha => (hpre.airs a ha).tau
  have hlt := h.lt
  have hmm : mOf m j < 40 := by unfold mOf; omega
  have hkk : nOf m - j = mOf m j + 1 := by unfold mOf; omega
  obtain ⟨lf, hw, hrl⟩ := wR_some hmm
  have hstop : lf.stop = .at 159 := by
    have hr := hrl
    simp only [rLeaf] at hr
    ok_split hr with hs _a2 _a3 _a4 _a5 _a6 _a7 _a8 _a9 _a10 _a11 _a12 _a13 _a14 _a15 _a16 _a17 _a18 _a19 _a20 _a21
      _a22 _a23 _a24
    exact hs
  let E := Env.ofMachine st.data [(R0 m, 832)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (mOf m j + 1) := h.r15.trans (by rw [hkk])
  have hm : Match E (SR (mOf m j)) st.data := by
    have h0 : Match E (init [832] [(.rsp, .ptr 0 32), (.r15, .lit (mOf m j + 1))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 32).symm, h15, trivial⟩ trivial trivial trivial
    refine h0.withAlign (r := 0) (k := 5) ?_
    rw [Env.base_eq (b := R0 m) (n := 832) rfl]
    omega
  refine walk_cases hp hw hwf (fun l hl => by rw [List.mem_singleton.mp hl, hstop]; trivial) h.pc hm
    fun l hl st1 ⟨hm1, _, hpc1⟩ => ?_
  rw [List.mem_singleton.mp hl] at hm1 hpc1
  exact .done _ (leaf hpre h hrl hwf hm1 hpc1)

end

end

end X86.Pilot.ConstraintsProveRoundHead
