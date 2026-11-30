module

public import X86.Pilot.NC7Steps21
public import X86.Pilot.NC7RgTask

/-!
# `New_call_7`'s entry and task end, the exit only after the range's last task

`t44E`: `NC7Steps21.t44` with `g + 1 = eOf m` at the exit (the walk's exit leaf has it); `entryE`: `NC7Rg.entryRg`
with the range empty at the exit. `t44SE`, `taskRgE`:
`NC7Rg.t44S` and `NC7Rg.taskRg` carrying it.
-/

namespace X86.Pilot.LBN7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3 X86.Pilot.NC7Steps21

@[expose] public section

variable [XHost] [AllocModel]

/-- **The task's end**: `t44`, the exit only when `g + 1` is the range's end. -/
theorem t44E {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP oP : BitVec 64}
    (st : MachineState) (hF : F44 k m g sP uP oP st) :
    Eventually (stepX) (fun st' => TH k m (g + 1) st' ∨ (X593 k m st' ∧ g + 1 = eOf m)) st := by
  have hP := hpre.toPre
  have pf := hF.pf
  have hcf := hF.cf
  have hkm := hcf.kept
  have h1 := pf.lo
  have h2 := pf.hi
  obtain ⟨hmG, hnG⟩ := mapG hP hkm
  obtain ⟨-, hsn, hsa, hsm0⟩ := slot_facts hP h1 h2
  have hsm := hsm0.of_kept hkm
  unfold NoWrap at hnG hsn
  unfold Apart at hsa
  have hal : outP m + BitVec.ofNat 64 (3 * g) * BitVec.ofNat 64 8 = slot m g := by
    unfold slot
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  let E := Env.ofMachine st.data [(G m, 41720), (slot m g, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have l120 : E.load 0 120 8 = outP m :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG, wsE]))
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 (lenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l24 : E.load 0 24 8 = oP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l160 : E.load 0 160 8 = BitVec.ofNat 64 (g + 1) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l152 : E.load 0 152 8 = reg m .rdx :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG, wsE]))
  have l168 : E.load 0 168 8 = BitVec.ofNat 64 (4096 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG]))
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (102400 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG]))
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := hF.rbx
  have hm : Match E SO st.data := by match_auto using [SO] [hF.rsp, l120, hbx, hal]
  ok_split yG_0 with ax bx cx dx sp k1 k2 w104 w56 w48 s0 s8 s16 ww rg
  have hcfE : CallFrame m (G m) (wsE m) st.data :=
    cf_sub hcf fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
  have he : eOf m < 2 ^ 64 := (reg m .rdx).isLt
  walk_leaves hp yG hwf hF.pc hm [] as st1 hm1 hc1 hpc1
  all_goals
    have hX : ∀ q, (∃ p ∈ [((0 : Nat), (48 : Nat), (64 : Nat)), (0, 104, 112), (1, 0, 24)], ∃ b sz,
        E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
        InRange (WB m) (WIN + 41712) q ∨ InRange (slot m g) 24 q := fun q ⟨p, hp, b, sz, hb, hb1, hb2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals simp +zetaDelta only [Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      all_goals obtain ⟨rfl, rfl⟩ := hb
      · exact .inl (fr_in0 hP (lo := 48) (n := 64) ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          (by rw [toNat_add_ofNat _ _ (by omega)]; dsimp only at hb1 hb2; omega)) (by decide))
      · exact .inl (fr_in0 hP (lo := 104) (n := 8) ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          (by rw [toNat_add_ofNat _ _ (by omega)]; dsimp only at hb1 hb2; omega)) (by decide))
      · exact .inr ((inRange_iff (by omega)).mpr (by dsimp only at hb1 hb2; omega))
    have hf1 := hm1.sameOutside_within hwf ww
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hreg : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (48 : Nat), (64 : Nat)), (0, 104, 112), (1, 0, 24)], ∃ b sz,
        E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2) := fun i hi h => by
      rcases hX _ h with h | h
      · exact not_inRange_of_apart hP.fR.symm base_nw hP.fNw hi (h.mono (by omega))
      · exact not_inRange_of_apart hP.oR.symm base_nw hP.oNw hi
          ((slot_in hP h1 h2 h).mono (Nat.mul_le_mul_left _ (by omega)))
    have hl1 := MallocKit.live_eq hf1 hreg
    have hw0 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yG.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hw1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (slot m g + BitVec.ofNat 64 o) =
        (loadSym yG.S0.mem 1 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
    have hcfE1 : CallFrame m (G m) (wsE m) st1.data :=
      CallFrame.walkA hcfE hm1 hwf ww (r := 0) rfl rfl ⟨.inl rfl, .inl rfl, .inr (Or.symm hsa), trivial⟩
    have hoX : ∀ i < 8 * lenOf m, ¬(∃ p ∈ [((0 : Nat), (48 : Nat), (64 : Nat)), (0, 104, 112), (1, 0, 24)], ∃ b sz,
        E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ (oP + BitVec.ofNat 64 i).toNat ∧
        (oP + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2) := fun i hi h => by
      rcases hX _ h with h | h
      · exact blk_out hP pf.oB hi (.inl h)
      · have := mapped_in hP.oMap ((slot_in hP h1 h2 h).mono (Nat.mul_le_mul_left _ (by omega)))
        rw [pf.oB.fresh i hi] at this
        exact absurd this (by decide)
    have hp8 : word st1.data.dmem (slot m g + BitVec.ofNat 64 8) = oP := by rw [hw1 8 (by decide), s8]; exact l24
    have hD : ∀ g', sOf m ≤ g' → g' < g + 1 → Done m g' st1.data.dmem := fun g' hg1 hg2 => by
      rcases Nat.lt_or_ge g' g with hlt | hge
      · exact Done.slotW hP hkm (pf.done g' hg1 hlt) hg1 hlt h2 hf1 hX hk1 hl1
      obtain rfl : g' = g := by omega
      refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
      · have := hw1 0 (by decide)
        rw [BitVec.add_zero] at this
        rw [this, s0]
        exact l32
      · rw [hw1 16 (by decide), s16]
        exact l32
      · rw [hp8]
        exact Blk.so pf.oB hf1 hoX (hl1 oP)
      · rw [hp8, ← pf.out j hj]
        exact hf1.word fun i hi h => hoX (8 * j + i) (by omega)
          (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
    have hfr : SameOutside m.dmem st1.data.dmem (XT m (g + 1)) := by
      refine (pf.frame.trans hf1).mono fun q hq => ?_
      rcases hq with (hq | hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl (hq.mono (Nat.mul_le_mul_left _ (by omega))))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
      · rcases hX q hq with h | h
        · exact .inl h
        · exact .inr (.inl (slot_in hP h1 h2 h))
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [hF.rsp]
    first
    | (have hc := NC7Conds.eq_t hc1.1
       have hge : g + 1 = eOf m := by
         have h3 := congrArg BitVec.toNat hc
         rw [show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl,
           show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, l160, l152, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega)] at h3
         exact h3
       refine .done _ (.inr ⟨⟨hpc1, cf_sub hcfE1 fun p hp => List.mem_append_left _ hp, hsp1, fun g' hg1 hg2 =>
         hD g' hg1 (by omega), hge ▸ hfr⟩, hge⟩))
    | (have hc := NC7Conds.eq_f hc1.1
       have hne : g + 1 ≠ eOf m := fun h => hc (by
         rw [show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl,
           show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, l160, l152]
         apply BitVec.eq_of_toNat_eq
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
         exact h)
       refine .done _ (.inl ⟨hpc1, by omega, by omega, ⟨fun p hp => ?_, hcfE1.df, hcfE1.kept⟩, hsp1, ?_, hD, hfr⟩)
       · simp only [wsG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with hp | rfl | rfl | rfl
         · exact hcfE1.words p hp
         · rw [hw0 48 (by decide), w48]
           exact l160
         · rw [hw0 56 (by decide), w56]
           val_auto [l56]
         · rw [hw0 104 (by decide), w104]
           val_auto [l104]
       · show st1.data.regs.get64 .rbx = _
         reg_auto [l168])


/-! ## The entry -/

section
open X86.Pilot.NC7Facts1 X86.Pilot.NC7Steps6 X86.Pilot.NC7Rg

/-- **The entry**: `NC7Rg.entryRg`, the exit only for an empty range. -/
theorem entryE {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (TH k m (sOf m) st ∨ (X593 k m st ∧ ¬ sOf m < eOf m)) ∧
      ∀ q, live st.data.dmem q = live m.dmem q)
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
    have hge : ¬ sOf m < eOf m := fun hlt => by
      simp only [sOf, eOf, reg] at hlt
      have := NC7Conds.nult_t hc1.1
      exact absurd hlt (by simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at this; omega)
    refine .done _ ⟨.inr ⟨⟨hpc1, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, by reg_auto [], fun g h1 h2 => ?_,
      hf1.mono fun p hp => .inl (fr_in hpre hp)⟩, hge⟩, MallocKit.live_eq hf1 (reg_notG hpre (by decide))⟩
    · simp only [wsX, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsv 0 (by decide)
      · exact hsv 1 (by decide)
      · exact hsv 2 (by decide)
      · exact hsv 3 (by decide)
      · exact hsv 4 (by decide)
      · exact hsv 5 (by decide)
      · exact hret _ hf1
    · exact absurd (Nat.lt_of_le_of_lt h1 h2) hge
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

end

open X86.Pilot.RegSnap X86.Pilot.NC7Rg X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15
  X86.Pilot.NC7Steps22 X86.Pilot.NC7Round1

variable {k : Nat} {M : MachineData} {g : Nat} {sP uP oP : BitVec 64}

theorem t44SE (hp : Placed code k) (hM : PreA M) (st : MachineState) (h : F44 k M g sP uP oP st) :
    Eventually (stepX) (fun st' => (TH k M (g + 1) st' ∨ (X593 k M st' ∧ g + 1 = eOf M)) ∧
      ∀ q, live st'.data.dmem q = live st.data.dmem q) st :=
  have hlo := h.pf.lo
  have hhi := h.pf.hi
  Eventually.mono (@t44E _ (snap st.data.dmem) _ hp _ (preA_snap hM _) _ _ _ _ st (f44_snap h))
    fun _ h => h.elim (fun h => have r := th_backS h hlo; ⟨.inl r.1, congrFun r.2.live⟩)
      fun ⟨h, he⟩ => have r := x593_backS h (by omega); ⟨.inr ⟨r.1, he⟩, congrFun r.2.live⟩

/-- **A task** with the registry's effect, the exit only after the range's last task. -/
theorem taskRgE (hp : Placed code k) (hR : RoundAll k) (hM : PreR M)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (st : MachineState) (hdm : M.dmem = st.data.dmem)
    (hT : TH k M g st) :
    Eventually (stepX) (fun st' => (TH k M (g + 1) st' ∨ (X593 k M st' ∧ g + 1 = eOf M)) ∧
      (∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) ∧
      ∃ oP, ∀ q n, live st'.data.dmem q = some n → live st.data.dmem q = some n ∨ q = oP) st := by
  have hlp := len_pos hM.toPre
  refine Eventually.bind (t58Rg hp hM.toPreA st hT hca) fun s1 ⟨sP, l1, h1⟩ => ?_
  refine Eventually.bind (t74Rg hp hM.toPreA s1 h1 hca) fun s2 ⟨uP, l2, h2⟩ => ?_
  refine Eventually.bind (inputsS hp htr hM.toPreA s2 h2) fun s3 ⟨h3, l3⟩ => ?_
  refine Eventually.bind (o238Rg hp hM.toPreA s3 h3 hca) fun s4 ⟨oP, l4, h4⟩ => ?_
  refine Eventually.bind (o285S hp hM.toPreA s4 h4) fun s5 ⟨h5, l5⟩ => ?_
  refine Eventually.bind (roundsRg hp hR hM hfr s5 h5) fun s6 ⟨h6, l6, ns, nu⟩ => ?_
  refine Eventually.mono (t44SE hp hM.toPreA s6 h6) fun s7 ⟨h7, l7⟩ => ⟨h7, ?_, oP, ?_⟩
  · have e : ∀ q, q ≠ sP → q ≠ uP → q ≠ oP → live s7.data.dmem q = live st.data.dmem q :=
      fun q hs hu ho =>
        (l7 q).trans ((l6 q hs hu).trans ((l5 q).trans ((l4 q ho).trans ((l3 q).trans ((l2 q hu).trans (l1 q hs))))))
    intro q hq
    rw [← hdm] at hq
    exact e q (blk_ne h2.sB (by decide) hq) (blk_ne h2.uB (by decide) hq) (blk_ne h4.oB (by omega) hq)
  · intro q n hq
    by_cases ho : q = oP
    · exact .inr ho
    · have hs : q ≠ sP := fun e => by rw [e, (l7 sP).trans ns] at hq; exact absurd hq (by simp)
      have hu : q ≠ uP := fun e => by rw [e, (l7 uP).trans nu] at hq; exact absurd hq (by simp)
      left
      rw [← (l7 q).trans ((l6 q hs hu).trans ((l5 q).trans ((l4 q ho).trans ((l3 q).trans ((l2 q hu).trans
        (l1 q hs))))))]
      exact hq

end

end X86.Pilot.LBN7
