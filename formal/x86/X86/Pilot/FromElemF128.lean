module

public import X86.Pilot.FromElemF128Sew
public meta import X86.Sym

/-!
# Pilot: `<F128 as SpecFromElem>::from_elem`, `vec![F128::ZERO; n]`

`from_elem(n)` (`stable_pcs`; LTO folded the zero element): a trap when `16 n` exceeds `isize::MAX - 7`; for `n = 0`
the dangling `Vec { cap: 0, ptr: 8, len: 0 }` on the stack, else `__rust_alloc(16 n, 8)` (the contract with a nonnull
result, `MallocKit.NonNull`) and `Vec { cap: n, ptr, len: 0 }`; then `spec_extend_with(&v, n, 0)` and `v` moved to
`out`. The walks join at 31 (`AtJ`), then `spec_extend_with`'s call (`AtS`, `fromS`).
-/

namespace X86.Pilot.FromElemF128

open X86.Sym X86.Code.F.From_elem_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel] [Host]

/-- The words the entry walk leaves in the frame. -/
theorem wordsA {r : BitVec 64} {m : MachineData} (h : Pre m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) r) S st.data)
    (hwf : (Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) r).WF) (hf : pushOk S = true) (hr : S.regions = [72]) :
    WordsAt st.data.dmem (R 64 m) (ws m) := by
  have fM := h.frame.1
  unfold pushOk at hf
  ok_split hf with h40 h48 h56 h64
  have hw : ∀ o, o + 8 ≤ 72 → word st.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 72) (by rw [hr]; rfl) rfl ho
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [hw 40 (by decide), h40]; rfl
  · rw [hw 48 (by decide), h48]; rfl
  · rw [hw 56 (by decide), h56]; rfl
  · rw [hw 64 (by decide), h64]
    show (Env.ofMachine m _ _ _).load 0 64 8 = _
    rw [load_eq (r := 0) rfl fM (by decide), r_add]

/-- At the join (31): RAX the buffer `p`, RCX and R14 `n`. -/
structure AtJ (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  rsp : rspOf st.data = R 64 m + BitVec.ofNat 64 8
  rax : reg st.data .rax = p
  rcx : reg st.data .rcx = reg m .rsi
  r14 : reg st.data .r14 = reg m .rsi
  rbx : reg st.data .rbx = outOf m
  ks : ∀ q ∈ kept3, reg st.data q = reg m q
  own : nOf m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem st.data.dmem p (16 * nOf m) ∧ live st.data.dmem p = some (16 * nOf m)
  p8 : nOf m = 0 → p = 8#64
  lv : ∀ q, q ≠ p → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (fun q => InRange (R 64 m) 64 q ∨ InRange base size q ∨
    InRange (W m) (stack + 232) q ∨ m.dmem.get? q = none)
  cf : CallFrame m (R 64 m) (ws m) st.data

omit [AllocModel] [Host] in
theorem hsl (m : MachineData) (o : Nat) : R 64 m + BitVec.ofNat 64 (16 + o) = slot m + BitVec.ofNat 64 o := by
  unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **From the join**: the vector built, `spec_extend_with`'s call, the return. -/
theorem fromJ {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.Post) {m : MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hJ : AtJ k m p st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hk := hJ.cf.kept
  have fM1 := fM.of_kept hk
  let ED := Env.ofMachine st.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : ED.WF := Env.wf_of ⟨⟨fM1, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match ED SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hJ.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wD_ok with hdi hsi hdx h15 hsp hbx hkk hc16 hc24 hc32 hww hr
  refine walk_then hp wD hwf (by walk_ret) hJ.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => fromS hp hse h (p := p) ?_, trivial⟩
  have hreg : ∀ q s, wD.S0.reg q = some s → reg st'.data q = s.eval ED := fun q s hq => hm'.regs q s hq
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (R 64 m) 40) := by
    have h' := hm'.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 0) (hi := 40) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk' := hm'.kept hwf
  have hWd : ∀ o, o + 8 ≤ 72 → word st'.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wD.S0.mem 0 o 8).eval ED := fun o ho => hm'.word hwf (r := 0) (sz := 72) (by rw [hr]; rfl) rfl ho
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx =>
    not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi hx
  refine ⟨hpc'.1, hpc'.2, (hreg _ _ hsp).trans (ptr0 rfl), (hreg _ _ hdi).trans (eval_ptr rfl 16),
    (hreg _ _ hsi).trans hJ.r14, hreg _ _ hdx, (hreg _ _ hbx).trans hJ.rbx, (hreg _ _ h15).trans (eval_ptr rfl 16),
    fun q hq => (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk q hq))).trans (hJ.ks q hq), ?_, ?_, ?_,
    fun hn => ?_, hJ.p8, fun q hq => (hlv q).trans (hJ.lv q hq), (hJ.f.trans hf).mono fun q hq => ?_,
    hJ.cf.walk hm' hwf hww (r := 0) (sz := 72) rfl rfl fun q hq hne => ?_⟩
  · rw [show slot m = R 64 m + BitVec.ofNat 64 16 from rfl, hWd 16 (by decide), hc16]
    exact hJ.rcx
  · rw [← hsl m 8, hWd 24 (by decide), hc24]
    exact hJ.rax
  · rw [← hsl m 16, hWd 32 (by decide), hc32]
    rfl
  · obtain ⟨a, hF, hl⟩ := hJ.own hn
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, (hlv _).trans hl⟩
  · rcases hq with hq | hq
    · exact hq
    · exact .inl (hq.mono (by omega))
  · simp only [List.mem_singleton] at hq
    subst hq
    exact absurd rfl hne

/-- **`__rust_alloc(16 n, 8)`**, then the null test and the join. -/
theorem aCall {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.Post) {m : MachineData} (h : Pre m)
    {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec) wA.S1 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 24)) (hn : nOf m ≠ 0) :
    Eventually (step1 Host.exe) (Ret m) st1 := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hst := h.stk
  have hn16 := h.n16
  have hsp0 := h.sp
  have hWR := hst.nat.1
  let EA := Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wA1_ok with hdi1 hsi1 hsp1 hbx1 h141 hkk1 hpo1 hww1 hr1
  have hreg1 : ∀ q s, wA.S1.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
    have h' := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk1 := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 64 m := (hreg1 _ _ hsp1).trans (ptr0 rfl)
  have hcf1 : CallFrame m (R 64 m) (ws m) st1.data := ⟨wordsA h hm1 hwf hpo1 hr1, hm1.df, hk1⟩
  have hdi : (reg st1.data .rdi).toNat = 16 * nOf m := by rw [hreg1 _ _ hdi1]; exact s16_eval (E := EA) hn16
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [hreg1 _ _ hsi1]; rfl
  have hpre1 := rustAllocPre hst hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EA) (k := k) (i := 24) hpc1 hra hpre1 fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hst hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 64 m) (ws m) st2.data := hcf1.call hsv hfr1 fun pr hpr j hj hx => by
    have ho : 40 ≤ pr.1 ∧ pr.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (fM _ (by omega)) hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (hst.wNw.mono (by omega)), toNat_add_ofNat _ _ (by omega), hR, hWR] at hx
      omega
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have fM2 := fM.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 64 m, 72)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB1_ok with haxB hcxB h14B hbxB hspB hkkB hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => fromJ hp hse h (p := reg st2.data .rax) ?_, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  have hreg3 : ∀ q s, wB.S0.reg q = some s → reg st3.data q = s.eval EB := fun q s hq => hm3.regs q s hq
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) := by
    have h' := hm3.sameOutside_within hwfB hwwB
    exact h'.mono fun q ⟨pr, hpr, _⟩ => absurd hpr (List.not_mem_nil)
  have hk3 := hm3.kept hwfB
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ hx => hx
  have h14 : reg st2.data .r14 = reg m .rsi := (hreg2 .r14 rfl).trans (hreg1 _ _ h141)
  have hcs : ∀ q ∈ kept3, calleeSaved q = true := fun q hq => by
    simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  refine ⟨hpc3, (hreg3 _ _ hspB).trans ((eval_ptr rfl 8).trans hsp2'.symm |>.trans hsp2'), hreg3 _ _ haxB,
    (hreg3 _ _ hcxB).trans h14, (hreg3 _ _ h14B).trans h14,
    (hreg3 _ _ hbxB).trans ((hreg2 .rbx rfl).trans ((hreg1 _ _ hbx1).trans rfl)),
    fun q hq => (hreg3 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkkB q hq))).trans ((hreg2 q (hcs q hq)).trans
      (hreg1 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk1 q hq)))),
    fun _ => ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, (hlv _).trans hadd.1⟩,
    fun h' => absurd h' hn,
    fun q hq => (hlv q).trans (hadd.2 q hq), (hfr.trans hf3).mono fun q hq => ?_,
    hcf2.keep hf3 (fun _ _ _ _ hx => hx) hm3.df hk3⟩
  have none_of : ¬(m.dmem.get? q).isSome → m.dmem.get? q = none := fun hn' => by
    cases hm : m.dmem.get? q
    · rfl
    · rw [hm] at hn'; exact absurd rfl hn'
  rcases hq with (hq | hq | hq) | hq
  · exact .inr (.inr (.inr (none_of fun hq' => RustAlloc.not_fresh hF hq' hq)))
  · exact .inr (.inl hq)
  · have wN := hst.wNw
    have wN' := wN
    unfold NoWrap at wN'
    rw [inRange_iff (wN.mono (by omega)), hWR] at hq
    by_cases hlo : q.toNat < (R 64 m).toNat
    · refine .inr (.inr (.inl ((inRange_iff (h.wNw.mono (by omega))).mpr ?_)))
      rw [hW]
      omega
    · exact .inl ((inRange_iff (fN.mono (by omega))).mpr (by rw [hR] at hlo ⊢; omega))
  · exact hq.elim

/-- **The contract**: placed anywhere, `from_elem` returns a vector of `n` zero `F128`s. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m h
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hn16 := h.n16
  let EA := Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (r_add 64 m)).symm, trivial⟩ trivial trivial
      trivial
  have hz : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 s16 s16) (.lit 0)).eval EA = b → (b = true ↔ nOf m = 0) :=
    fun b hb => by
      rw [s16_zero hb, show (EA.regs .rsi) = reg m .rsi from rfl]
      unfold nOf at hn16 ⊢
      omega
  ok_split wA0_ok with hax0 hcx0 h140 hbx0 hsp0 hkk0 hpo0 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => fromJ hp hse h (p := 8#64) ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => aCall hp hra hse h hm1 hpc1 fun h0 => absurd ((hz _ hc.1).mpr h0) (by decide),
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn : nOf m = 0 := (hz _ hc.1).mp rfl
    have hsi : reg m .rsi = 0 := BitVec.eq_of_toNat_eq hn
    have hreg : ∀ q s, wA.S0.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
      have h' := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (fN.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hk1 := hm1.kept hwf
    have hlv : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi hx =>
      not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi hx
    refine ⟨hpc1, (hreg _ _ hsp0).trans (eval_ptr rfl 8), hreg _ _ hax0, (hreg _ _ hcx0).trans hsi.symm,
      hreg _ _ h140, hreg _ _ hbx0, fun q hq => hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk0 q hq)),
      fun h' => absurd hn h', fun _ => rfl, fun q _ => hlv q, hf1.mono fun q hq => .inl hq,
      ⟨wordsA h hm1 hwf hpo0 hr0, hm1.df, hk1⟩⟩
  · exfalso
    have h' : ovf.eval EA = false := hc.1
    rw [ovf_true (env := EA) hn16] at h'
    exact absurd h' (by decide)

end

end

end X86.Pilot.FromElemF128
