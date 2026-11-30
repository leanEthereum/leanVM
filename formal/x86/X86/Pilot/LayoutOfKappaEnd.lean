module

public import X86.Pilot.LayoutOfKappaLoop2
public import X86.Pilot.LayoutOfFinDefs
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: past the kappas' map, `KappaOk`

The map's columns (`kloop`), past the map the length stored at 64 and the sources freed (`stepK352`, to `At56`), and
the part `KappaOk` from block 42 (`kappaOk`), and with block 56's base (`kappaOk'`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- The headers of the three `Vec<Block>`s through a frame that misses the body. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d0 d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d0 d X)
    (hX : Miss m d0 X) : ∀ v ∈ vH m, capAt d v = capAt d0 v ∧ ptrAt d v = ptrAt d0 v := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hFn : (F m + 272#64).toNat = (F m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  have hw : ∀ v ∈ vH m, ∀ o, o + 8 ≤ 24 → word d (v + BitVec.ofNat 64 o) = word d0 (v + BitVec.ofNat 64 o) := by
    intro v hv o ho
    obtain ⟨j, hj, rfl⟩ := vH_cases hv
    refine hf.word fun i hi hx => (hX _ hx).2.1 ?_
    rw [off2, off2, inRange_iff (by rw [hFn]; omega)]
    have ht := toNat_add_ofNat (F m + 272#64) (24 * j + (o + i)) (by rw [hFn]; omega)
    omega
  intro v hv
  refine ⟨?_, hw v hv 8 (by omega)⟩
  have := hw v hv 0 (by omega)
  rw [BitVec.add_zero] at this
  unfold capAt; rw [this]

/-- **The map's columns.** -/
theorem kloop {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk q : BitVec 64} :
    ∀ n j st, j + n = nCols → KL k m d0 blk q j st → Eventually (stepX) (K352 k m d0 blk q) st
  | 0, j, _, hn, h => absurd h.2.jlt (by omega)
  | n + 1, j, st, hn, h => (stepK333 hp hpre st h).bind fun st' h' => by
    rcases h' with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact kloop hp hpre n (j + 1) st' (by omega) h'
    · exact .done _ h'

/-- **Past the map**: the length stored, the sources freed. -/
theorem stepK352 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {d0 : DataMem} {blk q : BitVec 64} (st : MachineState)
    (h : K352 k m d0 blk q st) : Eventually (stepX) (At56' k m) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.fx.cf.kept
  have hk0 := h.fx.k0
  have hnc : nCols = 158 := rfl
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 362)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have l160 : E.load 0 160 8 = BitVec.ofNat 64 158 := (ld0 hpre hk (o := 144) (by omega)).trans h.src.cap
  walk_open hp k352 hwf h.pc hm [l160] [] as st1 hm1 hc1 hpc1
  ok_split k352_ok with a1kp a1di a1sp a1ra a1w80 a1ww a1rg
  have hfx1 : KFix m d0 st1 := KFix.walk hpre h.fx hm1 hwf a1ww (by decide) (avoid_of (ws_off' m) (by omega) rfl)
    (avoid_of (fws_off' m) (by omega) rfl)
  have hk1 := hfx1.cf.kept
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hl1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hp' with rfl | rfl <;> dsimp only at a b <;> omega
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have eWin : (Alloc.win st1.data).toNat = (F m).toNat - 8 - stack := by
    unfold Alloc.win; rw [toNat_below (by omega), hs1]
  have hdi : reg st1.data .rdi = blk := (reg_of hm1 a1di).trans h.r15
  have hbn := h.src.nw
  unfold NoWrap at hbn
  -- The sources' block: fresh at the entry, apart from the frame and the window.
  have hbF : ∀ i < 3792, m.dmem.get? (blk + BitVec.ofNat 64 i) = none := fun i hi => by
    cases hx : m.dmem.get? (blk + BitVec.ofNat 64 i) with
    | none => rfl
    | some y => have := hk0 _ (by rw [hx]; rfl); rw [h.src.f0 i hi] at this; exact absurd this (by decide)
  have hbW : Apart blk 3792 (W m) (wN + 8) := fresh_ap hbF h.src.nw (by decide) hpre.wMap (by omega)
  unfold Apart at hbW
  have wM : Mapped st1.data.dmem (Alloc.win st1.data) (stack + 8) := by
    have he : Alloc.win st1.data = W m + BitVec.ofNat 64 (wN - 936 - 8 - stack) :=
      BitVec.eq_of_toNat_eq (by rw [eWin, toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he]; exact (hpre.wMap.shift (by omega)).of_kept hk1
  have hsrc1 : Src m d0 blk st1.data.dmem := h.src.keep f1
    (fun o h1 h2 j hj hx => by
      obtain ⟨p, hp', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      rcases hp' with rfl | rfl <;> dsimp only at a b <;> omega)
    (fun i hi hx => by
      obtain ⟨p, hp', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rw [toNat_add_ofNat _ _ (by omega)] at a b
      rcases hp' with rfl | rfl <;> dsimp only at a b <;> omega) (hl1 _)
  have hP : Alloc.FreePre st1.data := by
    refine ⟨⟨by omega, wM, by unfold NoWrap; omega, by unfold Apart; omega, hfx1.cf.df.trans hpre.df⟩,
      .inr ⟨3792, ?_⟩⟩
    rw [hdi]
    exact ⟨hsrc1.lv, hsrc1.map, h.src.nw, hsrc1.rg, by unfold Apart; omega⟩
  have hlvb : live st1.data.dmem (reg st1.data .rdi) = some 3792 := by rw [hdi]; exact hsrc1.lv
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact h.src.ne
  have hFw : ∀ o, o + 8 ≤ 944 → ∀ j < 8,
      ¬(InRange (reg st1.data .rdi) 3792 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (Alloc.win st1.data) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o ho j hj hx => by
    rcases hx with hx | hx | hx
    · rw [hdi, inRange_iff (by omega), off2, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · exact word_reg hpre ho j hj hx
    · exact word_low hpre ho (by omega) j hj hx
  refine CallFrame.free hfx1.cf hpc1 hfree hP (X := fun x => InRange (reg st1.data .rdi) 3792 x ∨
    InRange base size x ∨ InRange (Alloc.win st1.data) stack x) (Rf := InRange (reg st1.data .rdi) 3792)
    (fun d' hq => ?_) (fun p hp' j hj => hFw p.1 (ws_off m p hp').2 j hj) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have h' := hq.2 3792 hlvb hnz
    exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
  obtain ⟨-, hl2, hlq, hfr2, hso⟩ := hq.2 3792 hlvb hnz
  rw [hdi] at hl2 hlq hfr2 hso
  have hkm2 : Kept m.dmem st2.data.dmem := fun x hx0 => hcfo.kept x (fun hr => by
    rw [hdi] at hr
    obtain ⟨i, hi, rfl⟩ := in_off' hr
    rw [hbF i hi] at hx0; exact absurd hx0 (by decide)) hx0
  have hX2 : ∀ x, (InRange blk 3792 x ∨ InRange base size x ∨ InRange (Alloc.win st1.data) stack x) → Xk m d0 x :=
    fun x hx => by
      rcases hx with hx | hx | hx
      · obtain ⟨i, hi, rfl⟩ := in_off' hx
        exact .inr (.inr (.inr (h.src.f0 i hi)))
      · exact .inr (.inr (.inl hx))
      · exact xk_win hpre d0 (by omega) (by omega) hx
  have fr2 : SameOutside d0 st2.data.dmem (Xk m d0) :=
    (hfx1.fr.trans hfr2).mono fun x hx => hx.elim id (hX2 x)
  have hFw' : ∀ o, o + 8 ≤ 944 → ∀ j < 8, ¬(InRange blk 3792 (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (Alloc.win st1.data) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o ho j hj hx =>
    hFw o ho j hj (by rw [hdi]; exact hx)
  have hd0 : ∀ x, (m.dmem.get? x).isSome ∨ (∃ v ∈ vH m, capAt d0 v ≠ 0 ∧ x = ptrAt d0 v) → (d0.get? x).isSome :=
    fun x hx => by
      rcases hx with hx | ⟨v, hv, hc, rfl⟩
      · exact hk0 x hx
      · obtain ⟨-, -, -, hb4⟩ := h.fx.bd.buf v hv
        obtain ⟨-, -, hm, -, -, -⟩ := hb4 hc
        have := hm 0 (by omega); rwa [BitVec.add_zero] at this
  have hnb : ∀ x, (d0.get? x).isSome → x ≠ blk := fun x hx e => by
    have := h.src.f0 0 (by omega); rw [BitVec.add_zero, ← e] at this; rw [this] at hx; exact absurd hx (by decide)
  have hbd : Body m st2.data.dmem 6 := Body.keep hpre h.fx.bd fr2 (miss_Xk hpre h.fx.bd hk0) hkm2 fun x hx =>
    (hlq x (hnb x (hd0 x hx))).trans ((hl1 x).trans (h.fx.lv x (hd0 x hx)))
  have hkq : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg st.data r := fun r hr =>
    (hcs2 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (reg_all hm1 a1kp hr)
  have hrbp : reg st2.data .rbp = q := (hkq .rbp (by simp)).trans h.rbp
  have hqn := h.kb.nw
  unfold NoWrap at hqn
  have hap := h.ap
  unfold Apart at hap
  have hqF : ∀ i < 16 * nCols, m.dmem.get? (q + BitVec.ofNat 64 i) = none := fun i hi => by
    cases hx : m.dmem.get? (q + BitVec.ofNat 64 i) with
    | none => rfl
    | some y => have := hk0 _ (by rw [hx]; rfl); rw [h.kb.f0 i hi] at this; exact absurd this (by decide)
  have hqW : Apart q (16 * nCols) (W m) (wN + 8) := fresh_ap hqF h.kb.nw (by decide) hpre.wMap (by omega)
  unfold Apart at hqW
  have hqX : ∀ i < 16 * nCols, ¬(InRange blk 3792 (q + BitVec.ofNat 64 i) ∨ InRange base size (q + BitVec.ofNat 64 i) ∨
      InRange (Alloc.win st1.data) stack (q + BitVec.ofNat 64 i)) := fun i hi hx => by
    rcases hx with hx | hx | hx
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
    · exact not_inRange_of_apart h.kb.rg h.kb.nw hbw hi hx
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx; omega
  have hqf1 : ∀ i < 16 * nCols, ¬∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 80, 88)],
      (Fb m).toNat + p.2.1 ≤ (q + BitVec.ofNat 64 i).toNat ∧ (q + BitVec.ofNat 64 i).toNat < (Fb m).toNat + p.2.2 :=
    fun i hi ⟨p, hp', a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rw [toNat_add_ofNat _ _ (by omega)] at a b
      rcases hp' with rfl | rfl <;> dsimp only at a b <;> omega
  have hwq : ∀ o, o + 8 ≤ 16 * nCols → word st2.data.dmem (q + BitVec.ofNat 64 o) =
      word st.data.dmem (q + BitVec.ofNat 64 o) := fun o ho =>
    (hfr2.word fun i hi => by rw [off2]; exact hqX _ (by omega)).trans
      (f1.word fun i hi => by rw [off2]; exact hqf1 _ (by omega))
  have hfw2 : WordsAt st2.data.dmem (F m) (fws m) :=
    hfx1.fw.keep hfr2 fun p hp' j hj => hFw' p.1 (by have := fws_off m p hp'; omega) j hj
  refine ⟨⟨hpc2, by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _, CallFrame.rebase hcfo rfl hkm2, ?_,
    (hkq .r14 (by simp)).trans h.r14, ?_, ?_, hbd⟩, d0, ⟨CallFrame.rebase hcfo rfl hkm2, hfw2, fr2,
      fun x hx => (hlq x (hnb x hx)).trans ((hl1 x).trans (h.fx.lv x hx)), h.fx.bd, hk0, fun x hx =>
      hso.2.1 x (fun hr => by
        obtain ⟨i, hi, rfl⟩ := in_off' hr
        rw [h.src.f0 i hi] at hx; exact absurd hx (by decide)) (hfx1.kd x hx)⟩, by rw [hrbp]; exact h.kb.f0⟩
  · refine WordsAt.append hfw2 fun p hp' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    rw [hfr2.word (hFw' 64 (by omega)), ← Fb_add, hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl
      (by omega), a1w80]
    exact h.rbx
  · rw [hrbp]
    refine ⟨h.kb.ne, (hlq q fun e => by rw [e] at hap; omega).trans ((hl1 q).trans h.kb.lv), fun i hi => ?_,
      h.kb.nw, h.kb.rg, hqF, fun v hv hc => ?_⟩
    · rw [hfr2 _ (hqX i hi)]; exact h.kb.map.of_kept (hm1.kept hwf) i hi
    · obtain ⟨hc', hp'⟩ := hdr_keep hpre fr2 (miss_Xk hpre h.fx.bd hk0) v hv
      rw [hc'] at hc ⊢
      rw [hp']
      obtain ⟨-, -, -, hb4⟩ := h.fx.bd.buf v hv
      obtain ⟨-, -, hm0, -, -, -⟩ := hb4 hc
      exact fresh_ap h.kb.f0 h.kb.nw (by decide) hm0 (by omega)
  · rw [hrbp]
    intro j hj
    have hj' : j < nCols := by rw [ks_len] at hj; exact hj
    obtain ⟨e0, e8⟩ := h.done j hj hj'
    exact ⟨(hwq _ (by omega)).trans e0, fun v hv => (hwq _ (by omega)).trans (e8 v hv)⟩

/-- **`KappaOk'`**: block 42 to block 56 with its base, its callees' contracts given. -/
theorem kappaOk' {k : Nat} (hp : Placed code k) (hck : Spec (Labels.label ckL) ColKappa.Pre ColKappa.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hfree : Spec (Labels.label "free") FreePre FreePost) : KappaOk' k := fun m hpre st h =>
  (stepK306 hp hck hpre st h).bind fun _ ⟨_, h1⟩ =>
    (stepK318 hp hra hpre _ h1).bind fun st2 h2 =>
      (stepK327 hp hpre st2 h2).bind fun _ h3 =>
        (kloop hp hpre nCols 0 _ (by omega) h3).bind fun _ h4 => stepK352 hp hfree hpre _ h4

/-- **`KappaOk`**: block 42 to block 56, its callees' contracts given. -/
theorem kappaOk {k : Nat} (hp : Placed code k) (hck : Spec (Labels.label ckL) ColKappa.Pre ColKappa.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (hfree : Spec (Labels.label "free") FreePre FreePost) : KappaOk k := fun m hpre st h =>
  (kappaOk' hp hck hra hfree m hpre st h).mono fun _ h => h.at56

end

end X86.Pilot.LayoutOf
