module

public import X86.Pilot.FromIter4Turn
public meta import X86.Sym

/-!
# Pilot: `Vec<E>::from_iter` over a slice of `F128` (`to_scalar`)

`from_iter` (`stable_lean_vm_core::cpu`): for an empty slice the dangling vector, else `__rust_alloc(16 n, 8)` (the
contract with a nonnull result, `MallocKit.NonNull`; `aCall`); the walks join at 31 (`AtJ`); `reserve(&v, n)` (`toR`,
`afterR`: no growth); the empty slice's return or the copy loop (`Head`, `turn`).
-/

namespace X86.Pilot.FromIter4

open X86.Sym X86.Code.F.From_iter_4 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel] [Host]

/-- The words the entry walk leaves in the frame. -/
theorem wordsA {r : BitVec 64} {m : MachineData} (h : Pre m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) r) S st.data)
    (hwf : (Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) r).WF) (hf : pushOk S = true) (hr : S.regions = [88]) :
    WordsAt st.data.dmem (R 80 m) (ws m) := by
  have fM := h.frame.1
  unfold pushOk at hf
  ok_split hf with h40 h48 h56 h64 h72 h80
  have hw : ∀ o, o + 8 ≤ 88 → word st.data.dmem (R 80 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 88) (by rw [hr]; rfl) rfl ho
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hw 40 (by decide), h40]; rfl
  · rw [hw 48 (by decide), h48]; rfl
  · rw [hw 56 (by decide), h56]; rfl
  · rw [hw 64 (by decide), h64]; rfl
  · rw [hw 72 (by decide), h72]; rfl
  · rw [hw 80 (by decide), h80]
    show (Env.ofMachine m _ _ _).load 0 80 8 = _
    rw [load_eq (r := 0) rfl fM (by decide), r_add]

/-- **From the join**: `reserve`, then the empty slice's return or the copy loop. -/
theorem fromJ {k : Nat} (hp : Placed code k)
    (hres : Spec (Labels.label resL) (Reserve.PreNN 8 16) (Reserve.Post 8 16)) {m : MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hJ : AtJ k m p st) : Eventually (step1 Host.exe) (Ret m) st :=
  Eventually.bind (toR hp h hJ) fun st1 hA =>
    call_leaf (env := Env.ofMachine st1.data [] (fun _ => 0) 0) (k := k) (i := 39) ⟨hA.pc, hA.ret⟩ hres
      (resPre h hA) fun st2 hpc2 hsp2 hq =>
    Eventually.bind (fromD hp h (afterR h hA hpc2 hsp2 hq)) fun st3 h3 => h3.elim (.done _) fun hH =>
      Sym.loop (Q := Ret m) (fun n st => ∃ i, n = cntOf m - i ∧ Head k m p i st)
        (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn hp h st hH) fun st' h =>
          h.elim .inl fun hH' => .inr ⟨cntOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩)
        ⟨0, rfl, hH⟩

/-- **`__rust_alloc(16 n, 8)`**, then the null test and the join. -/
theorem aCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre m)
    {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec) wA.S1 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 24)) (hn : lenOf m ≠ 0) :
    Eventually (step1 Host.exe) (fun st => ∃ p, AtJ k m p st) st1 := by
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hst := h.stk
  have hsp0 := h.sp
  have hWR := hst.nat.1
  let EA := Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wA1_ok with hdi1 hsi1 hbx1 h121 h141 h151 hsp1 hbp1 hpo1 hww1 hr1
  have hreg1 : ∀ q s, wA.S1.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) := by
    have h' := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk1 := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 80 m := (hreg1 _ _ hsp1).trans (ptr0 rfl)
  have hcf1 : CallFrame m (R 80 m) (ws m) st1.data := ⟨wordsA h hm1 hwf hpo1 hr1, hm1.df, hk1⟩
  have hdi : (reg st1.data .rdi).toNat = lenOf m := by rw [hreg1 _ _ hdi1, lenS_eval]; rfl
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [hreg1 _ _ hsi1]; rfl
  have hpre1 := rustAllocPre hst hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 24) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hst hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 80 m) (ws m) st2.data := hcf1.call hsv hfr1 fun pr hpr j hj hx => by
    have ho : 40 ≤ pr.1 ∧ pr.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (fM _ (by omega)) hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (hst.wNw.mono (by omega)), toNat_add_ofNat _ _ (by omega), hR, hWR] at hx
      omega
  have hsp2' : rspOf st2.data = R 80 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have fM2 := fM.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 80 m, 88)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hcsB haxB hcxB hspB hmemB hrB
  have hwwB : writesWithin wB.S0 [] = true := by unfold writesWithin; rw [hmemB]; rfl
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => .done _ ⟨reg st2.data .rax, ?_⟩, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  have hreg3 : ∀ q s, wB.S0.reg q = some s → reg st3.data q = s.eval EB := fun q s hq => hm3.regs q s hq
  have hcs3 : ∀ q, calleeSaved q = true → reg st3.data q = reg st2.data q := hm3.calleeSaved hcsB
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwfB hwwB).mono fun q ⟨pr, hpr, _⟩ => absurd hpr List.not_mem_nil
  have hk3 := hm3.kept hwfB
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ hx => hx
  have h15 : reg st2.data .r15 = BitVec.ofNat 64 (cntOf m) := (hreg2 .r15 rfl).trans ((hreg1 _ _ h151).trans cntS_eval)
  refine ⟨hpc3, (hreg3 _ _ hspB).trans ((eval_ptr rfl 8).trans hsp2'.symm |>.trans hsp2'), hreg3 _ _ haxB,
    (hreg3 _ _ hcxB).trans h15, (hcs3 .r15 rfl).trans h15,
    (hcs3 .rbx rfl).trans ((hreg2 .rbx rfl).trans (hreg1 _ _ hbx1)),
    (hcs3 .r14 rfl).trans ((hreg2 .r14 rfl).trans (hreg1 _ _ h141)),
    (hcs3 .r12 rfl).trans ((hreg2 .r12 rfl).trans (hreg1 _ _ h121)),
    (hcs3 .rbp rfl).trans ((hreg2 .rbp rfl).trans (hreg1 _ _ hbp1)),
    ⟨fun _ => ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
      ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq)⟩⟩, fun h' => absurd h' hn,
      (hfr.trans hf3).mono fun q hq => ?_, hcf2.keep hf3 (fun _ _ _ _ hx => hx) hm3.df hk3⟩⟩
  rcases hq with (hq | hq | hq) | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · have wN := hst.wNw
    rw [inRange_iff (wN.mono (by omega)), hWR] at hq
    exact .inr (.inr ((inRange_iff (h.wNw.mono (by omega))).mpr (by rw [hW]; omega)))
  · exact hq.elim

/-- **The contract**: placed anywhere, `from_iter` returns a vector of the slice's elements. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hres : Spec (Labels.label resL) (Reserve.PreNN 8 16) (Reserve.Post 8 16)) :
    Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨hW, hR, hs, hE, hS⟩ := fz h
  obtain ⟨fM, fN, fG, fO, fS⟩ := h.frame
  have hl63 := h.l63
  have hl16 := h.l16
  have hle := h.le
  let EA := Env.ofMachine m [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial
      trivial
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
  ok_split wA0_ok with hax0 hcx0 hbx0 h120 h140 h150 hsp0 hbp0 hpo0 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => fromJ hp hres h (p := 8#64) ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.bind (aCall hp hra h hm1 hpc1 fun h0 =>
      absurd ((hz _ hc.1).mpr h0) (by decide)) fun st2 ⟨p, hJ⟩ => fromJ hp hres h hJ,
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn : lenOf m = 0 := (hz _ hc.1).mp rfl
    have hc0 : cntOf m = 0 := by unfold cntOf; rw [hn]
    have hreg : ∀ q s, wA.S0.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m) 80) := by
      have h' := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 88) (lo := 0) (hi := 80) rfl (fN.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hk1 := hm1.kept hwf
    have hlv : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi hx =>
      not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi hx
    refine ⟨hpc1, (hreg _ _ hsp0).trans (eval_ptr rfl 8), hreg _ _ hax0, (hreg _ _ hcx0).trans (by rw [hc0]; rfl),
      (hreg _ _ h150).trans cntS_eval, hreg _ _ hbx0, hreg _ _ h140, hreg _ _ h120, hreg _ _ hbp0,
      ⟨fun h' => absurd hn h', fun _ => ⟨rfl, hlv⟩, hf1.mono fun q hq => ?_, ⟨wordsA h hm1 hwf hpo0 hr0, hm1.df, hk1⟩⟩⟩
    rw [inRange_iff (fN.mono (by omega)), hR] at hq
    exact .inr (.inr ((inRange_iff (h.wNw.mono (by omega))).mpr (by rw [hW]; omega)))
  · -- More than `isize::MAX - 7` bytes: excluded.
    exfalso
    have hl : (lenS.eval EA).toNat = lenOf m := by rw [lenS_eval]; rfl
    have h' := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h'
    rw [show BinOp.apply .sub .W64 (EA.regs .rdx) (EA.regs .rsi) = lenS.eval EA from rfl] at h'
    have hC : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
    simp only [BitVec.ult, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      ← BitVec.toNat_inj, hl, hC] at h'
    omega

end

end

end X86.Pilot.FromIter4
