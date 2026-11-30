module

public import X86.Pilot.NC7Steps6
public import X86.Pilot.NC7Steps2

/-!
# `New_call_7`'s steps around its `calloc`s, the entry and the exit, with the registry's effect

`NC7Steps2.entry`, `NC7Steps1.exit`, `NC7Steps5.t58`, `NC7Steps6.t74` again, each also stating the registry's
effect: the walks write only the frame, a `calloc` adds its block and keeps every other entry.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Steps6 X86.Pilot.NC7Facts1

@[expose] public section

variable [XHost] [AllocModel]

/-- `free_step`, the block's entry gone. -/
theorem free_stepR {k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {ws : List (Nat × BitVec 64)} (hpre : Pre m) (hcf : CallFrame m (G m) ws st.data) (hws : InFrame ws)
    (hpc : Stop.Ok env k st (.call "free" i)) (hspec : Spec (Labels.label "free") FreePre FreePost)
    (hsp : rspOf st.data = G m) {n : Nat} (hb : Blk m st.data.dmem (reg st.data .rdi) n) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m + 8#64 →
      CallFrame m (G m) ws st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) →
      live st'.data.dmem (reg st.data .rdi) = none →
      (∀ q, q ≠ reg st.data .rdi → live st'.data.dmem q = live st.data.dmem q) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (stepX) R st') : Eventually (stepX) R st :=
  call_leaf hpc hspec (freePre hpre hcf.kept hsp (hcf.df.trans hpre.df) hb hn) fun st' hpc' hsp' hq => by
    obtain ⟨-, hnone, hl, hfr, hso⟩ := hq.2 n hb.lv hb.ne
    have hf : SameOutside st.data.dmem st'.data.dmem (fun q => InRange (reg st.data .rdi) n q ∨ AX st.data q) :=
      hfr.mono fun q h => by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
    have hX : ∀ p ∈ ws, ∀ j < 8,
        ¬(InRange (reg st.data .rdi) n (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
          AX st.data (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)) := fun p hp j hj h => by
      rcases h with h | h
      · exact notIn_none hb.nw hb.fresh (ws_byte hpre (Kept.refl _) (hws p hp) hj).1 h
      · exact ws_ok hpre hcf.kept hsp hws p hp j hj h
    refine cont st' hpc' (by rw [hsp', hsp]) ⟨hcf.words.keep hf hX, hso.2.2.trans hcf.df, fun q hq0 => ?_⟩ hf hnone
      hl
      hso.1
    exact hso.2.1 q (notIn_none hb.nw hb.fresh hq0) (hcf.kept q hq0)

/-- `exit`, memory kept. -/
theorem exitRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hX : X593 k m st) :
    Eventually (stepX) (fun st' => Ret m st' ∧ st'.data.dmem = st.data.dmem) st := by
  have hcf := hX.cf
  obtain ⟨hmG, hnG⟩ := mapG hpre hcf.kept
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hX.rsp]
  ok_split zX_0 with hsp hpop hmem
  walk_leaves hp zX hwf hX.pc hm [] as st' hm' hc hpc'
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  refine .done _ ⟨?_, hd⟩
  refine ⟨exit_ret (r := 0) rfl hmG (o := 41712) (by decide) (hcf.word_at (by simp [wsX])) hpc',
    exit_rsp hm' rfl hsp (k := 41720) (g_ret m), fun g h1 h2 => hd ▸ hX.done g h1 h2, hd ▸ hX.frame,
    exit_saved hm' rfl hmG hpop (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hcf.word_at (by simp [wsX])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

/-- `entry`, the registry kept. -/
theorem entryRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (TH k m (sOf m) st ∨ X593 k m st) ∧ ∀ q, live st.data.dmem q = live m.dmem q)
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hmG, hnG⟩ := mapG hpre (Kept.refl _)
  have hmC := hpre.cMap
  have hnC := hpre.cNw
  have aGC := apartG hpre hpre.fC hnC (by decide)
  unfold Apart at aGC
  let E0 := Env.ofMachine m [(G m, 41720), (clo m, 32)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_auto
  have hm0 : Match E0 SE m := by match_auto using [SE] [g_rsp, clo]
  have hl : ∀ o, o + 8 ≤ 32 → (Sym.load 1 o 8).eval E0 = word m.dmem (clo m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmC ho
  have hret : ∀ d : DataMem, SameOutside m.dmem d (InRange (G m + BitVec.ofNat 64 8) (41712 - 8)) →
      word d (G m + BitVec.ofNat 64 41712) = word m.dmem (rspOf m) := fun d hf => by
    rw [← g_rsp m]
    have hn := hnG
    unfold NoWrap at hn
    keep_auto [hf]
  walk_leaves hp wE hwf0 rfl hm0 [] as st1 hm1 hc1 hpc1
  · ok_split wE_0 with sp0 sv0 ww0 rg0
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 8) (41712 - 8)) :=
      hm1.sameOutside_range hwf0 ww0 (r := 0) (sz := 41720) (lo := 8) (hi := 41712) rfl (hnG.mono (by omega))
        (by decide)
    have hsv : ∀ i < 6, word st1.data.dmem (G m + BitVec.ofNat 64 (41664 + 8 * i)) =
        reg m (saves.getD i .rax) := fun i hi => by
      rw [hm1.word hwf0 (r := 0) (o := 41664 + 8 * i) (sz := 41720) (by rw [rg0]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp sv0 i (List.mem_range.mpr hi))]
      rfl
    refine .done _ ⟨.inr ⟨hpc1, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, by reg_auto [], fun g h1 h2 => ?_,
      hf1.mono fun p hp => .inl (fr_in hpre hp)⟩, MallocKit.live_eq hf1 (reg_notG hpre (by decide))⟩
    · simp only [wsX, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsv 0 (by decide)
      · exact hsv 1 (by decide)
      · exact hsv 2 (by decide)
      · exact hsv 3 (by decide)
      · exact hsv 4 (by decide)
      · exact hsv 5 (by decide)
      · exact hret _ hf1
    · simp only [sOf, eOf, reg] at h1 h2
      have := NC7Conds.nult_t hc1.1
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (by simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at this; omega)
  · ok_split wE_1 with sp1 bx1 w48 w152 w120 w144 w136 w128 w56 w104 sv1 kr1 ww1 rg1
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 8) (41712 - 8)) :=
      hm1.sameOutside_range hwf0 ww1 (r := 0) (sz := 41720) (lo := 8) (hi := 41712) rfl (hnG.mono (by omega))
        (by decide)
    have hw : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E0 :=
      fun o ho => hm1.word hwf0 (r := 0) (sz := 41720) (by rw [rg1]; rfl) rfl ho
    have hsv : ∀ i < 6, word st1.data.dmem (G m + BitVec.ofNat 64 (41664 + 8 * i)) =
        reg m (saves.getD i .rax) := fun i hi => by
      rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp sv1 i (List.mem_range.mpr hi))]
      rfl
    have hlt : sOf m < eOf m := NC7Conds.nult_f hc1.1
    refine .done _ ⟨.inl ⟨hpc1, Nat.le_refl _, hlt, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, by reg_auto [], ?_,
      fun g h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
      hf1.mono fun p hp => .inl (fr_in hpre hp)⟩, MallocKit.live_eq hf1 (reg_notG hpre (by decide))⟩
    · simp only [wsG, wsE, wsX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
      · exact hsv 0 (by decide)
      · exact hsv 1 (by decide)
      · exact hsv 2 (by decide)
      · exact hsv 3 (by decide)
      · exact hsv 4 (by decide)
      · exact hsv 5 (by decide)
      · exact hret _ hf1
      · rw [hw 120 (by decide), w120]; exact hl 24 (by decide)
      · rw [hw 128 (by decide), w128]; exact hl 16 (by decide)
      · rw [hw 136 (by decide), w136]; exact hl 8 (by decide)
      · rw [hw 144 (by decide), w144, hl 0 (by decide), BitVec.add_zero]; rfl
      · rw [hw 152 (by decide), w152]; rfl
      · rw [hw 48 (by decide), w48]; exact toN _
      · rw [hw 56 (by decide), w56]; exact shl_eq _ rfl
      · rw [hw 104 (by decide), w104]; exact mul_eq _ (by decide)
    · rw [show reg st1.data .rbx = _ from reg_of hm1 bx1]
      exact shl_eq _ rfl

/-- `t58`, the registry's other entries kept. -/
theorem t58Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} (st : MachineState)
    (hT : TH k m g st) (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (stepX) (fun st' => ∃ sP, (∀ q, q ≠ sP → live st'.data.dmem q = live st.data.dmem q) ∧
      A74 k m g sP st')
      st := by
  have hP := hpre.toPre
  have hcf := hT.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  have hmD := hP.dMap.of_kept hcf.kept
  have hmI := hP.iMap.of_kept hcf.kept
  have hmK := hP.kMap.of_kept hcf.kept
  have hnD := hP.dNw
  have hnI := hP.iNw
  have hnK := hP.kNw
  have hge : g ≤ eOf m := Nat.le_of_lt hT.hi
  have xD := notXT hP hP.dMap hnD hP.fD hP.oD hP.rD hge
  have xI := notXT hP hP.iMap hnI hP.fI hP.oI hP.rI hge
  have xK := notXT hP hP.kMap hnK hP.fK hP.oK hP.rK hge
  have w144 : word st.data.dmem (G m + BitVec.ofNat 64 144) = depthP m := hcf.word_at (by simp [wsG, wsE])
  have w136 : word st.data.dmem (G m + BitVec.ofNat 64 136) = inpP m := hcf.word_at (by simp [wsG, wsE])
  have w128 : word st.data.dmem (G m + BitVec.ofNat 64 128) = keepP m := hcf.word_at (by simp [wsG, wsE])
  have hiw : ∀ i, i < 4 → word st.data.dmem (inpP m + BitVec.ofNat 64 (8 * i)) = inW m i := fun i hi =>
    hT.frame.word fun j hj h => xI (8 * i + j) (by omega) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hdw : word st.data.dmem (depthP m + BitVec.ofNat 64 0) = BitVec.ofNat 64 (depthOf m) := by
    rw [BitVec.add_zero, hT.frame.word fun j hj h => xD j hj h]
    exact toN _
  have hkb : st.data.dmem.get? (keepP m) = m.dmem.get? (keepP m) := by
    have := hT.frame (keepP m + BitVec.ofNat 64 0) (xK 0 (by decide))
    rwa [BitVec.add_zero] at this
  have aD := apartG hP hP.fD hnD (by decide)
  have aI := apartG hP hP.fI hnI (by decide)
  have aK := apartG hP hP.fK hnK (by decide)
  have dI := hpre.dI
  have dK := hpre.dK
  have iK := hpre.iK
  unfold Apart at aD aI aK dI dK iK
  unfold NoWrap at hnG hnD hnI hnK
  let E := Env.ofMachine st.data [(G m, 41720), (depthP m, 8), (inpP m, 32), (keepP m, 1)] (fun _ => 0)
    (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by env_auto
  have l144 : E.load 0 144 8 = depthP m := (load_eq (r := 0) rfl hmG (by decide)).trans w144
  have l136 : E.load 0 136 8 = inpP m := (load_eq (r := 0) rfl hmG (by decide)).trans w136
  have l128 : E.load 0 128 8 = keepP m := (load_eq (r := 0) rfl hmG (by decide)).trans w128
  have hm : Match E NC7Walks.ST st.data := by match_auto using [NC7Walks.ST] [hT.rsp, l144, l136, l128]
  ok_split yT_0 with di si sp r13 r14 r12 w112 w24 kr ww rg
  walk_leaves hp yT hwf hT.pc hm [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (120 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 120) rfl (by unfold NoWrap; omega)
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yT.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hcf0 : CallFrame m (G m) (wsG m g) st1.data := by cf_walk hcf hm1 hwf ww
  have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by
    refine ⟨fun p hp => ?_, hcf0.df, hcf0.kept⟩
    simp only [ws74, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact hcf0.words p hp
    · rw [hw1 112 (by decide), w112]
      exact (load_eq (r := 1) rfl hmD (by decide)).trans hdw
    · rw [hw1 24 (by decide), w24]
      exact (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 1 (by decide))
  have hws : InFrame (ws74 m g) := inFrame_of (by simp [ws74, wsG, wsE, wsX])
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 102400 := by show st1.data.regs.get64 .rdi = _; reg_auto []
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 1 := by show st1.data.regs.get64 .rsi = _; reg_auto []
  have hb23 : st1.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m) := by
    rw [hm1.mem 0 (G m) 41720 rfl 23 (by decide)]
    unfold memByte
    rw [yT_23]
    dsimp only
    rw [show (Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.load 3 0 1))).eval E =
      UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (E.load 3 0 1)) from rfl, byte_tz,
      load_eqN (r := 3) rfl hmK (by decide),
      BitVec.add_zero, byte1 (hmK.mono (by decide)), hkb]
    rfl
  refine calloc_step (env := E) hP hcf1 hws hpc1 hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, hZ, hF, hL⟩ := calloc_blk hcf1.kept hq (n := 102400) (by rw [hdi, hsi]; rfl)
  refine ⟨fun q hq => (hL q hq).trans (MallocKit.live_eq hf1 (reg_notG hP (by decide)) q), ?_⟩
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hD1 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st1.data.dmem := fun g' h1 h2 =>
    Done.keep hP hcf.kept (hT.done g' h1 h2) h1 (by omega) hf1 (fun q h => .inl (fr_in0 hP h (by decide))) hk1
      (MallocKit.live_eq hf1 (reg_notG hP (by decide)) _)
  have hne : ∀ g', sOf m ≤ g' → g' < g →
      word st1.data.dmem (slot m g' + BitVec.ofNat 64 8) ≠ reg st2.data .rax :=
    fun g' h1 h2 he => by
      have h0 := (hD1 g' h1 h2).blk.map 0 (by have := len_pos hP; omega)
      rw [he, hF.2.1 0 (by decide)] at h0
      exact absurd h0 (by decide)
  have hD2 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st2.data.dmem := fun g' h1 h2 =>
    Done.keep hP hkm1 (hD1 g' h1 h2) h1 (by omega) hf2 (fun q h => ax_out hP hsp1 h) hk2 (hL _ (hne g' h1 h2))
  have i0 : (Sym.load 2 0 8).eval E = inW m 0 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 0 (by decide))
  have i2 : (Sym.load 2 16 8).eval E = inW m 2 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 2 (by decide))
  have i3 : (Sym.load 2 24 8).eval E = inW m 3 := (load_eq (r := 2) rfl hmI (by decide)).trans (hiw 3 (by decide))
  refine ⟨hpc2, hT.lo, hT.hi, hcf2, hsp2, rfl, ?_, ?_, ?_, ?_, hD2, ?_, ?_, hB, hZ, fun g' h1 h2 => ?_⟩
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hT.rbx]
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl,
      show reg st1.data .r12 = _ from reg_of hm1 r12]
    exact i3
  · rw [show reg st2.data .r13 = reg st1.data .r13 from hcs .r13 rfl,
      show reg st1.data .r13 = _ from reg_of hm1 r13]
    exact i0
  · rw [show reg st2.data .r14 = reg st1.data .r14 from hcs .r14 rfl,
      show reg st1.data .r14 = _ from reg_of hm1 r14]
    exact i2
  · refine (hT.frame.trans (hf1.trans hf2)).mono fun q h => ?_
    rcases h with h | h | h
    · exact h
    · exact .inl (fr_in0 hP h (by decide))
    · exact ax_xt hP hkm1 hsp1 h
  · rw [hf2 _ (frame_notAX hP hkm1 hsp1 (by decide))]
    exact hb23
  · rw [slot_word hP hkm1 h1 (by omega) hf2 (fun q h => ax_out hP hsp1 h) (by decide)]
    exact AllocZeroed.fresh_apart hF (by decide) (hD1 g' h1 h2).blk.map (by have := len_pos hP; omega)
      (hD1 g' h1 h2).blk.nw

/-- `t74`, the registry's other entries kept. -/
theorem t74Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP : BitVec 64}
    (st : MachineState) (hA : A74 k m g sP st)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (stepX) (fun st' => ∃ uP, (∀ q, q ≠ uP → live st'.data.dmem q = live st.data.dmem q) ∧
      A80 k m g sP uP st') st := by
  have hP := hpre.toPre
  have hcf := hA.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hne : reg st.data .rax ≠ 0 := by rw [hA.rax]; exact hA.sB.ne
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 80)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.rsp]
  ok_split yA1_1 with si di sp r15 k1 k2 ra ww rg
  walk_leaves hp yA1 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  all_goals try (exfalso
                 have h0 := NC7Conds.zero_t hc1.1
                 simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h0
                 exact hne (BitVec.eq_of_toNat_eq (y := 0) h0))
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
      (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by cf_walk hcf hm1 hwf ww
  have hkm1 : Kept m.dmem st1.data.dmem := hcf1.kept
  have hws : InFrame (ws74 m g) := inFrame_of (by simp [ws74, wsG, wsE, wsX])
  have hdi : reg st1.data .rdi = BitVec.ofNat 64 102400 := by show st1.data.regs.get64 .rdi = _; reg_auto []
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 1 := by show st1.data.regs.get64 .rsi = _; reg_auto []
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 (reg_notG hP (by decide))
  have hsB1 : Blk m st1.data.dmem sP 102400 :=
    ⟨hA.sB.ne, hA.sB.nw, hA.sB.map.of_kept hk1, hA.sB.rg, hA.sB.fresh, (hl1 sP).trans hA.sB.lv⟩
  have hD1 : ∀ g', sOf m ≤ g' → g' < g → Done m g' st1.data.dmem := fun g' h1 h2 =>
    Done.keep hP hcf.kept (hA.done g' h1 h2) h1 (by have := hA.hi; omega) hf1
      (fun q h => .inl (fr_in0 hP h (by decide))) hk1 (hl1 _)
  refine calloc_step (env := E) hP hcf1 hws hpc1 hca hsp1 fun st2 hpc2 hsp2 hq hcf2 hf2 hcs =>
    .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨hB, -, hF, hL⟩ := calloc_blk hkm1 hq (n := 102400) (by rw [hdi, hsi]; rfl)
  refine ⟨fun q hq => (hL q hq).trans (hl1 q), ?_⟩
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.1.2.2.2.1
  have hsu : sP ≠ reg st2.data .rax := fun he => by
    have h0 := hsB1.map 0 (by decide)
    rw [he, hF.2.1 0 (by decide)] at h0
    exact absurd h0 (by decide)
  have hne2 : ∀ g', sOf m ≤ g' → g' < g →
      word st1.data.dmem (slot m g' + BitVec.ofNat 64 8) ≠ reg st2.data .rax := fun g' h1 h2 he => by
    have h0 := (hD1 g' h1 h2).blk.map 0 (by have := len_pos hP; omega)
    rw [he, hF.2.1 0 (by decide)] at h0
    exact absurd h0 (by decide)
  have hw2 : ∀ g', sOf m ≤ g' → g' < g → word st2.data.dmem (slot m g' + BitVec.ofNat 64 8) =
      word st.data.dmem (slot m g' + BitVec.ofNat 64 8) := fun g' h1 h2 =>
    (slot_word hP hkm1 h1 (by have := hA.hi; omega) hf2 (fun q h => ax_out hP hsp1 h) (by decide)).trans
      (slot_word hP hcf.kept h1 (by have := hA.hi; omega) hf1 (fun q h => .inl (fr_in0 hP h (by decide)))
        (by decide))
  refine ⟨hpc2, hA.lo, hA.hi, hcf2, hsp2, rfl, ?_, ?_, ?_, ?_, ?_, fun g' h1 h2 => ?_, ?_, ?_,
    ⟨hsB1.ne, hsB1.nw, hsB1.map.of_kept hk2, hsB1.rg, hsB1.fresh, (hL sP hsu).trans hsB1.lv⟩, fun i hi => ?_,
    fun g' h1 h2 => ?_, hB, ?_, fun g' h1 h2 => ?_⟩
  · rw [show reg st2.data .rbx = reg st1.data .rbx from hcs .rbx rfl]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hA.rbx]
  · rw [show reg st2.data .r12 = reg st1.data .r12 from hcs .r12 rfl]
    show st1.data.regs.get64 .r12 = _
    reg_auto [hA.r12]
  · rw [show reg st2.data .r13 = reg st1.data .r13 from hcs .r13 rfl]
    show st1.data.regs.get64 .r13 = _
    reg_auto [hA.r13]
  · rw [show reg st2.data .r14 = reg st1.data .r14 from hcs .r14 rfl]
    show st1.data.regs.get64 .r14 = _
    reg_auto [hA.r14]
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs .r15 rfl]
    show st1.data.regs.get64 .r15 = _
    reg_auto [hA.rax]
  · exact Done.keep hP hkm1 (hD1 g' h1 h2) h1 (by have := hA.hi; omega) hf2 (fun q h => ax_out hP hsp1 h) hk2
      (hL _ (hne2 g' h1 h2))
  · refine (hA.frame.trans (hf1.trans hf2)).mono fun q h => ?_
    rcases h with h | h | h
    · exact h
    · exact .inl (fr_in0 hP h (by decide))
    · exact ax_xt hP hkm1 hsp1 h
  · rw [hf2 _ (frame_notAX hP hkm1 hsp1 (by decide)), hf1 _ (notIn_fr hP (by decide) (by decide))]
    exact hA.keep
  · rw [hf2 _ fun h => blk_out hP hsB1 hi (ax_out hP hsp1 h),
      hf1 _ fun h => blk_out hP hA.sB hi (.inl (fr_in0 hP h (by decide)))]
    exact hA.sZ i hi
  · rw [hw2 g' h1 h2]
    exact hA.sD g' h1 h2
  · exact (AllocZeroed.fresh_apart hF (by decide) hsB1.map (by decide) hsB1.nw).symm
  · rw [hw2 g' h1 h2, ← slot_word hP hcf.kept h1 (by have := hA.hi; omega) hf1
      (fun q h => .inl (fr_in0 hP h (by decide))) (by decide)]
    exact AllocZeroed.fresh_apart hF (by decide) (hD1 g' h1 h2).blk.map (by have := len_pos hP; omega)
      (hD1 g' h1 h2).blk.nw

end

end X86.Pilot.NC7Rg
