module

public import X86.Pilot.FromIter2Turn
public meta import X86.Sym

/-!
# Pilot: `Vec<(LeanXmssPublicKey, [u8; 32])>::from_iter` over 64-byte pairs

`from_iter` (`aggregation::node::aggregate_with`'s closure 15, an identity copy of each pair): `__rust_alloc(len, 1)`
(the contract with a nonnull result, `MallocKit.NonNull`; `rCall`), then the copy loop (`Head`, one turn `turn`: the
source and destination elements regions of their own, the element moved through the frame's scratch), or the empty
vector's return.
-/

namespace X86.Pilot.FromIter2

open X86.Sym X86.Code.F.From_iter_c8371441 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The words the entry walk leaves in the frame. -/
theorem wordsA {r : BitVec 64} {m : MachineData} (h : Pre m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m [(R 136 m, 144), (outOf m, 24)] (fun _ => 0) r) S st.data)
    (hwf : (Env.ofMachine m [(R 136 m, 144), (outOf m, 24)] (fun _ => 0) r).WF) (hf : pushOk S = true)
    (hr : S.regions = [144, 24]) : WordsAt st.data.dmem (R 136 m) (ws m) := by
  have fM := h.frame.1
  unfold pushOk at hf
  ok_split hf with h1 h2 h3 h4
  have hw : ∀ o, o + 8 ≤ 144 → word st.data.dmem (R 136 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(R 136 m, 144), (outOf m, 24)] (fun _ => 0) r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 144) (by rw [hr]; rfl) rfl ho
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [hw 112 (by decide), h1]; rfl
  · rw [hw 120 (by decide), h2]; rfl
  · rw [hw 128 (by decide), h3]; rfl
  · rw [hw 136 (by decide), h4]
    show (Env.ofMachine m _ _ _).load 0 136 8 = _
    rw [load_eq (r := 0) rfl fM (by decide), r_add]

/-- **The block**: `__rust_alloc(len, 1)`, then the loop's head. -/
theorem rCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre m)
    {st1 : MachineState} (hm1 : Match (Env.ofMachine m [(R 136 m, 144), (outOf m, 24)] (fun _ => 0)
      (Host.addrOf (k + 17)).toBitVec) wA.S1 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 17)) (hn : lenOf m ≠ 0) :
    Eventually (stepX) (fun st => ∃ p, Head k m p 0 st) st1 := by
  obtain ⟨hW, hR, hR8, hE, h0, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hst := h.stk
  have hl64 := h.l64
  have hal := h.al
  let EA := Env.ofMachine m [(R 136 m, 144), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨h.oMap, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr fO)
  ok_split wA1_ok with hbx1 hsi1 hdi1 hsp1 h141 h151 hkk1 hpo1 hww1 hr1
  have hreg1 : ∀ q s, wA.S1.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  have e8 := r8 m (by omega)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 128 m) 128) := by
    have h' : SameOutside m.dmem st1.data.dmem (InRange (R 136 m + BitVec.ofNat 64 8) 128) :=
      hm1.sameOutside_range hwf hww1 (r := 0) (sz := 144) (lo := 8) (hi := 136) rfl (fN.mono (by omega))
        (by decide)
    rw [e8] at h'
    exact h'
  have hk1 := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 128 m := (hreg1 _ _ hsp1).trans ((eval_ptr rfl 8).trans e8)
  have hcf1 : CallFrame m (R 136 m) (ws m) st1.data := ⟨wordsA h hm1 hwf hpo1 hr1, hm1.df, hk1⟩
  have hdi : (reg st1.data .rdi).toNat = lenOf m := by rw [hreg1 _ _ hdi1, lenS_eval]; rfl
  have hsi : (reg st1.data .rsi).toNat = 1 := by rw [hreg1 _ _ hsi1]; rfl
  have hpre1 := rustAllocPre hst hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 17) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal2, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hst hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 136 m) (ws m) st2.data := hcf1.call hsv hfr1 fun pr hpr j hj hx => by
    have ho : 112 ≤ pr.1 ∧ pr.1 ≤ 136 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (fM _ (by omega)) hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (hst.wNw.mono (by omega)), toNat_add_ofNat _ _ (by omega), hR, hW] at hx
      omega
  have hsp2' : rspOf st2.data = R 136 m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1', ← e8, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have fM2 := fM.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 136 m, 144)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data := by
    have h0 : Match EB (init [144] [(.rsp, .ptr 0 16)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (by align_omega)
  ok_split wB1_ok with haxB hbxB hcxB hdxB hsiB hspB h14B h15B hkkB hl40 hl32 hl24 hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  have hreg3 : ∀ q s, wB.S1.reg q = some s → reg st3.data q = s.eval EB := fun q s hq => hm3.regs q s hq
  have hfB : SameOutside st2.data.dmem st3.data.dmem (InRange (R 136 m + BitVec.ofNat 64 24) 24) :=
    hm3.sameOutside_range hwfB hwwB (r := 0) (sz := 144) (lo := 24) (hi := 48) rfl (fN.mono (by omega)) (by decide)
  have hW3 : ∀ o, o + 8 ≤ 144 → word st3.data.dmem (R 136 m + BitVec.ofNat 64 o) =
      (loadSym wB.S1.mem 0 o 8).eval EB := fun o ho => hm3.word hwfB (r := 0) (sz := 144) (by rw [hrB]; rfl) rfl ho
  have hk3 := hm3.kept hwfB
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi hx => by
    have g := fG
    have b0 := base_nw (self := ‹AllocModel›)
    have r0 := fN
    unfold NoWrap at b0 r0
    unfold Apart at g
    revert hx
    range_omega
  have h14 : reg st2.data .r14 = reg m .rdx - reg m .rsi :=
    (hreg2 .r14 rfl).trans ((hreg1 _ _ h141).trans lenS_eval)
  have h15 : reg st2.data .r15 = srcOf m := (hreg2 .r15 rfl).trans (hreg1 _ _ h151)
  have hcnt : BinOp.apply .shr .W64 (reg st2.data .r14) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (cntOf m) := by
    rw [shr6, h14]; rfl
  have hcs : ∀ q ∈ kept3, calleeSaved q = true := fun q hq => by
    simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  have r0 := fN
  unfold NoWrap at r0
  refine ⟨hpc3, by unfold cntOf; omega, hreg3 _ _ haxB, hreg3 _ _ hcxB, hreg3 _ _ hsiB, (hreg3 _ _ h15B).trans ?_,
    (hreg3 _ _ h14B).trans hcnt, (hreg3 _ _ hdxB).trans (eval_ptr rfl 80),
    (hreg3 _ _ hbxB).trans ((hreg2 .rbx rfl).trans (hreg1 _ _ hbx1)),
    fun q hq => (hreg3 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkkB q hq))).trans ((hreg2 q (hcs q hq)).trans
      (hreg1 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk1 q hq)))), (hreg3 _ _ hspB).trans (eval_ptr rfl 16),
    hcf2.walk hm3 hwfB hwwB (r := 0) (sz := 144) rfl rfl fun q hq hne => ?_,
    by rw [hW3 24 (by decide), hl24]; exact hcnt, by rw [hW3 32 (by decide), hl32]; rfl, hp0,
    ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq),
        hadd.3⟩, fun t ht => absurd ht (Nat.not_lt_zero _),
    (hfr.trans hfB).mono fun q hq => ?_⟩
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (reg st2.data .r15) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h15]
  · simp only [List.mem_singleton] at hq
    subst hq
    exact absurd rfl hne
  · rcases hq with (hq | hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (hq.mono (by omega)))
    · rw [inRange_iff (fN.shift (by omega) (by decide)), toNat_add_ofNat _ _ (by omega)] at hq
      exact .inr (.inr ((inRange_iff (hst.wNw.mono (by omega))).mpr (by rw [hW]; omega)))

/-- **The contract**: placed anywhere, `from_iter` returns a vector of the slice's 64-byte elements. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨hW, hR, hR8, hE, h0, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hst := h.stk
  have hal := h.al
  have hl63 := h.l63
  have hle := h.le
  have r0 := fN
  unfold NoWrap at r0
  let EA := Env.ofMachine m [(R 136 m, 144), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 17)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨h.oMap, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr fO)
  have hm : Match EA SA m := by
    have h0 : Match EA (init [144, 24] [(.rsp, .ptr 0 136)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((eval_ptr rfl 136).trans (r_add 136 m)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (by align_omega)).withAlias ?_
    show reg m .rdi = EA.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  have hz : ∀ b, (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rsi)).eval EA = b → (b = true ↔ lenOf m = 0) :=
    fun b hb => by
      rw [← hb, lenOf_eq h]
      show (CmpOp.apply .eq .W64 (reg m .rdx) (reg m .rsi)) = true ↔ _
      simp only [CmpOp.apply, low_W64, beq_iff_eq]
      unfold srcOf at hle ⊢
      constructor
      · intro e
        rw [e]
        omega
      · intro e
        exact BitVec.eq_of_toNat_eq (by omega)
  ok_split wA0_ok with hcs0 hsp0 hl0 hl8 hl16 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- The empty slice: the dangling vector.
    have hn : lenOf m = 0 := (hz _ hc.1).mp rfl
    have hc0 : cntOf m = 0 := by unfold cntOf; rw [hn]
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (R 136 m) 136 q ∨ InRange (outOf m) 24 q) :=
      (hm'.sameOutside_within hwf hww0).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff (fN.mono (by omega))).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff h.oNw).mpr ⟨by omega, by omega⟩)
    have hWo : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wA.S0.mem 1 o 8).eval EA := fun o ho => hm'.word hwf (r := 1) (sz := 24) (by rw [hr0]; rfl) rfl ho
    refine ⟨exit_ret (r := 0) rfl fM (o := 136) (by decide) (by rw [r_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 144) (r144 m), ?_, by rw [hWo 16 (by decide), hl16, hc0]; rfl,
      fun _ => ⟨by unfold blk; rw [hWo 8 (by decide), hl8]; rfl, live_eq hf fun i hi hx => ?_⟩,
      fun h' => absurd hn h', hf.mono fun q hq => ?_, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
    · have e := hWo 0 (by decide)
      rw [BitVec.add_zero] at e
      rw [e, hl0, hc0]
      rfl
    · rcases hx with hx | hx
      · exact not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi hx
      · exact not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
    · rcases hq with hq | hq
      · rw [inRange_iff (fN.mono (by omega))] at hq
        exact .inr (.inr (.inr ((inRange_iff (hst.wNw.mono (by omega))).mpr (by rw [hW]; omega))))
      · exact .inl hq
  · -- A nonempty slice: the block and the copy loop.
    have hn : lenOf m ≠ 0 := fun h0 => absurd ((hz _ hc.1).mpr h0) (by decide)
    exact Eventually.bind (rCall hp hra h hm1 hpc1 hn) fun st2 ⟨p, hH⟩ =>
      Sym.loop (Q := Ret m) (fun n st => ∃ i, n = cntOf m - i ∧ Head k m p i st)
        (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp h st hH) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨cntOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
        ⟨0, rfl, hH⟩
  · -- More than `isize::MAX` bytes: excluded.
    exfalso
    have h' : (SBool.not (SBool.msb .W64 lenS)).eval EA = false := hc.1
    have e : (reg m .rdx - reg m .rsi).toNat < 2 ^ 63 := hl63
    have ht : (SBool.not (SBool.msb .W64 lenS)).eval EA = true := by
      show (!(low .W64 (lenS.eval EA)).msb) = true
      rw [lenS_eval, show EA.regs .rdx = reg m .rdx from rfl, show EA.regs .rsi = reg m .rsi from rfl, low_W64,
        BitVec.msb_eq_decide]
      simpa using e
    rw [ht] at h'
    exact absurd h' (by decide)

end

end

end X86.Pilot.FromIter2
