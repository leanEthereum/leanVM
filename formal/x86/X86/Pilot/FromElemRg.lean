module

public import X86.Pilot.FromElemLv
public import X86.Pilot.Reg0Inv
public meta import X86.Sym

/-!
# `<F128 as SpecFromElem>::from_elem` keeping the registry's invariant

`regInv_one`: a call after which every entry of the registry is gone, kept, or one fresh block's keeps
`Alloc.RegInv`. `PostRg` is `PostLv` with it: `spec_extend_with`'s `Room` keeps every entry but the old and new
buffers' and frees the old one when it moves (`lvSRg`). The steps are `FromElemLv`'s, `fromSRg` adding the invariant.
-/

namespace X86.Pilot.Reg0Alloc

open X86 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- **`RegInv` through a change** where every entry is gone, kept, or the one fresh block `P`. -/
theorem regInv_one {d d' : DataMem} (h : RegInv d) (hk : Kept d d') {P : BitVec 64} {N : Nat}
    (hq : ∀ q, live d' q = none ∨ live d' q = live d q ∨
      (q = P ∧ N ≠ 0 ∧ Fresh d d' P N ∧ live d' P = some N)) : RegInv d' := by
  intro p n hp
  rcases hq p with h0 | h1 | ⟨rfl, hN, hF, hl⟩
  · rw [hp] at h0
    exact absurd h0 (Option.some_ne_none _)
  · rw [hp] at h1
    obtain ⟨a, b, c⟩ := h p n h1.symm
    refine ⟨hk p a, fun i hi => hk _ (b i hi), fun q hq' hr => ?_⟩
    rcases hq q with z | e | ⟨rfl, hN, hF, -⟩
    · exact z
    · exact e.trans (c q hq' hr)
    · have h2 := mapped_at b hr
      have h3 := hF.2.1 0 (Nat.pos_of_ne_zero hN)
      rw [BitVec.add_zero] at h3
      rw [h3] at h2
      exact absurd h2 (by decide)
  · rw [hl] at hp
    cases hp
    obtain ⟨-, hfr, hM, -⟩ := hF
    refine ⟨start_of_mapped hM hN, hM, fun q hq' hr => ?_⟩
    rcases hq q with z | e | ⟨e, -⟩
    · exact z
    · exact e.trans (h.r0 q (none_at (C := fun _ => True) (fun i hi _ => hfr i hi) hr trivial))
    · exact absurd e hq'

end

end X86.Pilot.Reg0Alloc

namespace X86.Pilot.FromElemF128

open X86.Sym X86.Code.F.From_elem_7ea7f35c X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel]

/-- `PostLv`, and `RegInv` kept. -/
def PostRg (m m' : MachineData) : Prop := PostLv m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

def RetRg (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostRg m st.data

variable [XHostV]

/-- The registry after `spec_extend_with`: every entry kept or gone, but the new buffer's when `n ≠ 0`. -/
theorem lvSRg {k : Nat} {m : MachineData} {p : BitVec 64} {st : MachineState} (hA : AtSLv k m p st)
    {d2 : MachineData} (hq : SpecExtendWith.PostLv st.data d2) :
    ∀ q, (nOf m ≠ 0 → q ≠ ptrW d2.dmem (slot m)) →
      live d2.dmem q = none ∨ live d2.dmem q = live m.dmem q := by
  intro q h1
  have hnn : SpecExtendWith.nOf st.data = nOf m := by
    unfold SpecExtendWith.nOf SpecExtendWith.nB; rw [hA.base.rsi]; rfl
  by_cases hn : nOf m = 0
  · exact .inr ((hq.2 (hnn.trans hn) q).trans (hA.lv0 hn q))
  · have hsl : SpecExtendWith.selfOf st.data = slot m := hA.base.rdi
    have hptr : ptrW st.data.dmem (slot m) = p := hA.base.ptr
    by_cases hqp : q = p
    · subst hqp
      have hg := hq.1.1.gone
      rw [hsl, hptr] at hg
      refine .inl (hg ?_ (h1 hn))
      have hc : (reg m .rsi).toNat ≠ 0 := hn
      unfold oszW capW
      rw [hA.base.cap]
      simp only [hc, ↓reduceIte]
      exact Nat.mul_ne_zero hc (by decide)
    · have hl := hq.1.1.liveK q
      rw [hsl, hptr] at hl
      exact .inr ((hl hqp (h1 hn)).trans (hA.base.lv q hqp))

/-- **From `spec_extend_with`'s call**, with `PostRg`. -/
theorem fromSRg {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.PostLv) {m : MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hA : AtSLv k m p st) : Eventually (stepX) (RetRg m) st := by
  have hA0 := hA.base
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 40) ⟨hA0.pc, hA0.ret⟩ hse
    (sewPre h hA0) fun st2 hpc2 hsp2 hq => ?_
  have hAf := afterS h hA0 hq.1
  have hsv := hq.1.2.2.2.2
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := hsv.1
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hk2 := hAf.k
  have fM2 : Mapped st2.data.dmem (R 64 m) 72 := fM.of_kept hk2
  have oM2 : Mapped st2.data.dmem (outOf m) 24 := h.oMap.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 64 m, 72), (outOf m, 24)] (fun _ => 0) 0
  have hwf : EC.WF := Env.wf_of ⟨⟨fM2, fN⟩, ⟨oM2, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr fO)
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hA0.rsp])
  have h15 : reg st2.data .r15 = slot m := (hreg .r15 rfl).trans hA0.r15
  have hbx : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans hA0.rbx
  have hm : Match EC SC st2.data := by
    have h0 : Match EC (init [72, 24] [(.r15, .ptr 0 16), (.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h15.trans (eval_ptr rfl 16).symm, hsp2'.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .rbx = EC.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wC_ok with hspC hpopC hc0 hc8 hc16 hwwC hrC
  refine walk_then hp wC hwf (by walk_ret) hpc2 hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
    have h' := hm3.sameOutside_range hwf hwwC (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hWo : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm3.word hwf (r := 1) (sz := 24) (by rw [hrC]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 72 → (Sym.load 0 o 8).eval EC = word st2.data.dmem (R 64 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM2 ho
  have hsl : ∀ o, R 64 m + BitVec.ofNat 64 (16 + o) = slot m + BitVec.ofNat 64 o := fun o => by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcapO : capO m st3.data = capW st2.data.dmem (slot m) := by
    unfold capO capW
    have e := hWo 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, hc0, hL 16 (by decide)]
    rfl
  have hptrO : ptrO m st3.data = ptrW st2.data.dmem (slot m) := by
    unfold ptrO ptrW
    rw [hWo 8 (by decide), hc8, hL 24 (by decide), ← hsl 8]
  have hlenO : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rsi := by
    rw [hWo 16 (by decide), hc16, hL 32 (by decide),
      show R 64 m + BitVec.ofNat 64 32 = slot m + BitVec.ofNat 64 16 from hsl 16]
    exact hAf.len
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi hx =>
    not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
  refine ⟨exit_ret (r := 0) rfl fM2 (o := 64) (by decide) (hAf.words (64, word m.dmem (rspOf m)) (by simp [ws]))
    hpc3, exit_rsp hm3 rfl hspC (k := 72) (r72 m), ⟨?_,
    fun q h1 hq' => (hlv3 q).trans (lvS hA hq q (fun hn => by rw [← hptrO]; exact h1 hn) hq')⟩, ?ri⟩
  case ri =>
    intro r
    refine Reg0Alloc.regInv_one r (hk2.trans hk3) (P := ptrW st2.data.dmem (slot m))
      (N := capW st2.data.dmem (slot m) * 16) fun q => ?_
    by_cases hn : nOf m ≠ 0 ∧ q = ptrW st2.data.dmem (slot m)
    · obtain ⟨hn, rfl⟩ := hn
      have hroom := hAf.room
      have hc : capW st2.data.dmem (slot m) ≠ 0 := by omega
      obtain ⟨-, hF, hl⟩ := hAf.fresh hc
      exact .inr (.inr ⟨rfl, Nat.mul_ne_zero hc (by decide), ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩,
        (hlv3 _).trans hl⟩)
    · rw [hlv3 q]
      rcases lvSRg hA hq q (fun h1 h2 => hn ⟨h1, h2⟩) with h | h
      · exact .inl h
      · exact .inr (.inl h)
  unfold Post
  rw [hcapO, hptrO]
  refine ⟨hlenO, hAf.room, hAf.capOk, fun hc => ?_, fun t ht => ?_,
    fun q h1 h2 hq => (hlv3 q).trans (hAf.lv q h1 h2 hq), (hAf.f.trans hf3).mono fun q hq => ?_,
    ⟨exit_saved hm3 rfl fM2 hpopC (fun pr hpr => ?_) (fun q hq hq' => ?_), hk2.trans hk3,
      hm3.df.trans (hsv.2.2.trans hA0.cf.df)⟩⟩
  · obtain ⟨a, hF, hl⟩ := hAf.fresh hc
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, (hlv3 _).trans hl⟩
  · have hroom := hAf.room
    have hc : capW st2.data.dmem (slot m) ≠ 0 := by omega
    obtain ⟨-, hF, -⟩ := hAf.fresh hc
    have hA' := AllocZeroed.fresh_apart hF (by omega) h.oMap (by decide) h.oNw
    have kw : ∀ o, o + 8 ≤ capW st2.data.dmem (slot m) * 16 →
        word st3.data.dmem (ptrW st2.data.dmem (slot m) + BitVec.ofNat 64 o) =
          word st2.data.dmem (ptrW st2.data.dmem (slot m) + BitVec.ofNat 64 o) := fun o ho =>
      hf3.word fun j hj hx => not_inRange_of_apart hA' hF.1 h.oNw (i := o + j) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)
    rw [kw _ (by omega), kw _ (by omega)]
    exact hAf.el t ht
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact ⟨by decide, hAf.words (40, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hAf.words (48, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hAf.words (56, reg m .r15) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hq'
    · exact (hreg _ rfl).trans (hA0.ks _ (by simp [kept3]))
    · exact (hreg _ rfl).trans (hA0.ks _ (by simp [kept3]))
    · exact (hreg _ rfl).trans (hA0.ks _ (by simp [kept3]))
    · exact absurd (by simp) hq'
    · exact absurd (by simp) hq'

/-- **From the join**, with `PostRg`. -/
theorem fromJRg {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.PostLv) {m : MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hJ : AtJLv k m p st) : Eventually (stepX) (RetRg m) st := by
  have hJ0 := hJ.base
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hk := hJ0.cf.kept
  have fM1 := fM.of_kept hk
  let ED := Env.ofMachine st.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : ED.WF := Env.wf_of ⟨⟨fM1, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match ED SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hJ0.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wD_ok with hdi hsi hdx h15 hsp hbx hkk hc16 hc24 hc32 hww hr
  refine walk_then hp wD hwf (by walk_ret) hJ0.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => fromSRg hp hse h (p := p) ?_, trivial⟩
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
  refine ⟨⟨hpc'.1, hpc'.2, (hreg _ _ hsp).trans (ptr0 rfl), (hreg _ _ hdi).trans (eval_ptr rfl 16),
    (hreg _ _ hsi).trans hJ0.r14, hreg _ _ hdx, (hreg _ _ hbx).trans hJ0.rbx, (hreg _ _ h15).trans (eval_ptr rfl 16),
    fun q hq => (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk q hq))).trans (hJ0.ks q hq), ?_, ?_, ?_,
    fun hn => ?_, hJ0.p8, fun q hq => (hlv q).trans (hJ0.lv q hq), (hJ0.f.trans hf).mono fun q hq => ?_,
    hJ0.cf.walk hm' hwf hww (r := 0) (sz := 72) rfl rfl fun q hq hne => ?_⟩,
    fun hn q => (hlv q).trans (hJ.lv0 hn q)⟩
  · rw [show slot m = R 64 m + BitVec.ofNat 64 16 from rfl, hWd 16 (by decide), hc16]
    exact hJ0.rcx
  · rw [← hsl m 8, hWd 24 (by decide), hc24]
    exact hJ0.rax
  · rw [← hsl m 16, hWd 32 (by decide), hc32]
    rfl
  · obtain ⟨a, hF, hl⟩ := hJ0.own hn
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, (hlv _).trans hl⟩
  · rcases hq with hq | hq
    · exact hq
    · exact .inl (hq.mono (by omega))
  · simp only [List.mem_singleton] at hq
    subst hq
    exact absurd rfl hne

/-- **`__rust_alloc(16 n, 8)`**, with `PostRg`. -/
theorem aCallRg {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.PostLv) {m : MachineData} (h : Pre m)
    {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 24)).toBitVec) wA.S1 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 24)) (hn : nOf m ≠ 0) :
    Eventually (stepX) (RetRg m) st1 := by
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
    fun st3 ⟨hm3, _, hpc3⟩ => fromJRg hp hse h (p := reg st2.data .rax) ?_, trivial⟩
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
  refine ⟨⟨hpc3, (hreg3 _ _ hspB).trans ((eval_ptr rfl 8).trans hsp2'.symm |>.trans hsp2'), hreg3 _ _ haxB,
    (hreg3 _ _ hcxB).trans h14, (hreg3 _ _ h14B).trans h14,
    (hreg3 _ _ hbxB).trans ((hreg2 .rbx rfl).trans ((hreg1 _ _ hbx1).trans rfl)),
    fun q hq => (hreg3 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkkB q hq))).trans ((hreg2 q (hcs q hq)).trans
      (hreg1 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk1 q hq)))),
    fun _ => ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, (hlv _).trans hadd.1⟩,
    fun h' => absurd h' hn,
    fun q hq => (hlv q).trans (hadd.2 q hq), (hfr.trans hf3).mono fun q hq => ?_,
    hcf2.keep hf3 (fun _ _ _ _ hx => hx) hm3.df hk3⟩,
    fun h' => absurd h' hn⟩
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

/-- **The contract with the registry kept**: placed anywhere, `spec` with `PostRg`. -/
theorem specRg {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.PostLv) : Spec (Host.addrOf k) Pre PostRg := by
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
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => fromJRg hp hse h (p := 8#64) ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => aCallRg hp hra hse h hm1 hpc1 fun h0 => absurd ((hz _ hc.1).mpr h0) (by decide),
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
    refine ⟨⟨hpc1, (hreg _ _ hsp0).trans (eval_ptr rfl 8), hreg _ _ hax0, (hreg _ _ hcx0).trans hsi.symm,
      hreg _ _ h140, hreg _ _ hbx0, fun q hq => hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk0 q hq)),
      fun h' => absurd hn h', fun _ => rfl, fun q _ => hlv q, hf1.mono fun q hq => .inl hq,
      ⟨wordsA h hm1 hwf hpo0 hr0, hm1.df, hk1⟩⟩, fun _ q => hlv q⟩
  · exfalso
    have h' : ovf.eval EA = false := hc.1
    rw [ovf_true (env := EA) hn16] at h'
    exact absurd h' (by decide)

end

end

end X86.Pilot.FromElemF128
