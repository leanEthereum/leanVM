module

public import X86.Pilot.LayoutBuildVecHead

/-!
# `cpu::layout::build`: a task's vector, its slot (`VecOk`)

`LayoutBuildGenWalks.w419` from `AtVc` (region 1 task `j`'s slot): the null trap refuted, the slot `(tw, v, 0)`, then
back to 402 at `j + 1` or, the last task, the `skip` check (never failing) and the column loop's cursors (449,
`AtC 0`). `vecOk`: `vecHead` and `vecTail`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- The tasks' vectors with task `j` added. -/
theorem vecs_succ (vp : Nat → BitVec 64) (j w : Nat) (v : BitVec 64) :
    vecs vp j w ++ [(v, 16 * w)] = vecs (fun i => if i = j then v else vp i) (j + 1) w := by
  unfold vecs
  rw [List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, ↓reduceIte]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have : i ≠ j := Nat.ne_of_lt (List.mem_range.mp hi)
  simp [this]

theorem eqN {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  by_cases e : x = y
  · subst e
    simp
  · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun h' => e (by
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact this)
    simp [this, e]

theorem add1 (x : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

/-- A byte of the tasks' vector outside slot `j` is outside the walk's writes. -/
theorem slotOut {m : MachineData} {T a : BitVec 64} {j n : Nat} {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun p => (p.1 == 0 && decide (p.2.2 ≤ 760)) || (p.1 == 1 && decide (p.2.2 ≤ 24))) = true)
    (se : (T + BitVec.ofNat 64 (24 * j)).toNat = T.toNat + 24 * j)
    (sap : T.toNat + 24 * n ≤ (B0 m).toNat ∨ (B0 m).toNat + 760 ≤ T.toNat)
    (ha : T.toNat ≤ a.toNat ∧ a.toNat < T.toNat + 24 * n)
    (hout : a.toNat < T.toNat + 24 * j ∨ T.toNat + 24 * j + 24 ≤ a.toNat) :
    ¬∃ p ∈ lim, ∃ b sz, [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)][p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2 := by
  rintro ⟨p, hp, b, sz, hb, h1, h2⟩
  have hp' := List.all_eq_true.mp hlim p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
  rcases hp' with ⟨e, hle⟩ | ⟨e, hle⟩
  · rw [e] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega
  · rw [e] at hb
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [se] at h1 h2
    omega

section
variable [AllocModel] [XHost]

/-- **After task `j`'s slot is written**: `TS` over the tasks' vectors to `j`, the slots to `j`. -/
theorem afterSlot {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat}
    {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {j : Nat} {v : BitVec 64}
    {st : MachineState} (h : Pre D TP m) (hA : AtVc D V k m B t Pd pcap T vp j v st) {S : SState}
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hlim : lim.all (fun p => (p.1 == 0 && decide (p.2.2 ≤ 752)) || (p.1 == 1 && decide (p.2.2 ≤ 24))) = true)
    (hrg : S.regions[1]? = some 24) {d1 : MachineData}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0) 0) S d1)
    (m0 : loadSym S.mem 1 0 8 = .reg .rbp) (m8 : loadSym S.mem 1 8 8 = .reg .rax)
    (m16 : loadSym S.mem 1 16 8 = .lit 0) (cf1 : CallFrame m (F m) (ws m) d1) {L' : List (Nat × BitVec 64)}
    (fw' : WordsAt d1.dmem (F m) (fws m B ++ LT m t Pd pcap ++ L'))
    (hlimO : lim.all (fun p => p.1 == 1 || decide (p.2.2 ≤ 128) || decide (166 ≤ p.2.1)) = true) :
    TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs (fun i => if i = j then v else vp i) (j + 1) (tw t)) L'
      (DoneB t) d1 ∧ TasksB T (fun i => if i = j then v else vp i) (tw t) (j + 1) d1.dmem := by
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have jlt := hA.jlt
  have hxT : (T, 24 * nT m t) ∈ (T, 24 * nT m t) :: vecs vp j (tw t) ++ [(v, 16 * tw t)] := by simp
  obtain ⟨sm, snw, se, sap, tnone⟩ := slot_facts h hT hxT jlt
  have tO := hT.xo (T, 24 * nT m t) (List.mem_cons_of_mem _ hxT)
  obtain ⟨-, -, -, -, tg, -⟩ := tO.2 (by simp only; omega)
  dsimp only at tg
  have nb := b0n
  unfold NoWrap at nb
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  unfold Apart at tg b0g
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0) 0).WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨sm, by unfold NoWrap; rw [se]; omega⟩] [se, sap, snw, nb, jlt]
  have hf := hm1.sameOutside_within hwf hww
  -- Each written byte: the frame's top or the slot.
  have cls : ∀ a : BitVec 64, (∃ p ∈ lim, ∃ b sz,
      [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)][p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) →
      ((B0 m).toNat ≤ a.toNat ∧ a.toNat < (B0 m).toNat + 752) ∨
        (T.toNat + 24 * j ≤ a.toNat ∧ a.toNat < T.toNat + 24 * j + 24) := by
    rintro a ⟨p, hp, b, sz, hb, h1, h2⟩
    have hp' := List.all_eq_true.mp hlim p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp'
    rcases hp' with ⟨e, hle⟩ | ⟨e, hle⟩
    · rw [e] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨by omega, by omega⟩
    · rw [e] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [se] at h1 h2
      exact .inr ⟨by omega, by omega⟩
  have inB0 : ∀ a : BitVec 64, (B0 m).toNat ≤ a.toNat ∧ a.toNat < (B0 m).toNat + 752 → InRange (B0 m) 752 a :=
    fun a ha => by rw [inRange_iff (by omega)]; exact ha
  have inT : ∀ a : BitVec 64, T.toNat + 24 * j ≤ a.toNat ∧ a.toNat < T.toNat + 24 * j + 24 →
      InRange T (24 * nT m t) a := fun a ha => by rw [inRange_iff (by omega)]; omega
  have hl : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases cls _ hx with hx | hx <;> rw [e] at hx <;> omega
  have kp : Keep D m d1.dmem := ⟨(hT.bd.kp.fr.trans hf).mono fun a ha => ha.elim id fun hx => by
      rcases cls a hx with hx | hx
      · exact .inl (b0W h (inB0 a hx))
      · exact .inr (.inr (tO.none (inT a hx))), fun q hq => (hl q).trans (hT.bd.kp.lv q hq)⟩
  have ord' : OrdAt t d1.dmem (F m) := hT.ordAt.keep fun o ho => hf _ fun ⟨p, hp, b, sz, hb, h1, h2⟩ => by
    have hp' := List.all_eq_true.mp hlim p hp
    have hq := List.all_eq_true.mp hlimO p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp' hq
    have eo : (F m + BitVec.ofNat 64 o).toNat = (B0 m).toNat + (o + 8) := by
      rw [f_b0, toNat_add_ofNat _ _ (by omega)]
    rw [eo] at h1 h2
    rcases hp' with ⟨e, hle⟩ | ⟨e, hle⟩
    · rw [e] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega
    · rw [e] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [se] at h1 h2
      omega
  have ts1 := TS.keep h hT cf1 (hm1.kept hwf) hf (fun a hx => by
      rcases cls a hx with hx | hx
      · exact .inl (b0X h (inB0 a hx)).1
      · exact .inr (.inr (.inr ⟨_, hxT, inT a hx⟩))) (fun b _ _ => hl _) kp fw' ord'
  rw [List.cons_append, vecs_succ] at ts1
  refine ⟨ts1, fun i hi => ?_⟩
  by_cases e : i = j
  · subst e
    have sw : ∀ o, o + 8 ≤ 24 → word d1.dmem (T + BitVec.ofNat 64 (24 * i + o)) =
        (loadSym S.mem 1 o 8).eval (Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * i), 24)]
          (fun _ => 0) 0) := fun o ho => by
      rw [show T + BitVec.ofNat 64 (24 * i + o) = T + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact Sym.Match.word hm1 hwf (r := 1) (sz := 24) hrg rfl ho
    simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [show 24 * i = 24 * i + 0 from rfl, sw 0 (by decide), m0]
      exact hA.rbp
    · rw [sw 8 (by decide), m8]
      exact hA.rax
    · rw [sw 16 (by decide), m16]
      rfl
  · have hij : i < j := by omega
    simp only [e, ↓reduceIte]
    have kw : ∀ o, o + 8 ≤ 24 → word d1.dmem (T + BitVec.ofNat 64 (24 * i + o)) =
        word st.data.dmem (T + BitVec.ofNat 64 (24 * i + o)) := fun o ho => hf.word fun b hb hx => by
      have e2 : (T + BitVec.ofNat 64 (24 * i + o) + BitVec.ofNat 64 b).toNat = T.toNat + (24 * i + o + b) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      exact slotOut (n := nT m t) (by
        refine List.all_eq_true.mpr fun p hp => ?_
        have := List.all_eq_true.mp hlim p hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
        omega) se sap (by rw [e2]; omega) (by rw [e2]; omega) hx
    obtain ⟨h1, h2, h3⟩ := hA.tasks i hij
    refine ⟨?_, ?_, ?_⟩
    · rw [show 24 * i = 24 * i + 0 from rfl, kw 0 (by decide)]
      exact h1
    · rw [kw 8 (by decide)]
      exact h2
    · rw [kw 16 (by decide)]
      exact h3

/-- **Task `j`'s slot**: `w419` from `AtVc` to 402 at `j + 1` or, past the last task, to `AtC 0`. -/
theorem vecTail {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {j : Nat} {v : BitVec 64}
    {st : MachineState} (h : Pre D TP m) (hA : AtVc D V k m B t Pd pcap T vp j v st) :
    Eventually stepX (fun st' => (j + 1 < nT m t ∧
      AtT D V k m B t Pd pcap T (fun i => if i = j then v else vp i) (j + 1) st') ∨
      (j + 1 = nT m t ∧ AtC D V k m B t Pd pcap T (fun i => if i = j then v else vp i) 0 st')) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  have jlt := hA.jlt
  obtain ⟨tw7, tw92, sklw, sse, twid92⟩ := tw_fin ⟨t, t6⟩
  dsimp only at tw7 tw92 sklw sse twid92
  have hxT : (T, 24 * nT m t) ∈ (T, 24 * nT m t) :: vecs vp j (tw t) ++ [(v, 16 * tw t)] := by simp
  obtain ⟨sm, snw, se, sap, -⟩ := slot_facts h hT hxT jlt
  have nb := b0n
  unfold NoWrap at nb
  have hnT : nT m t = (ht m t + 4095) / 4096 := by unfold nT nChunks chunk; rfl
  have hht := ht_le (m := m) (t := t)
  have nT64 : nT m t < 2 ^ 60 := by rw [hnT]; omega
  let E := Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨sm, by unfold NoWrap; rw [se]; omega⟩] [se, sap, snw, nb, jlt]
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hr12 : st.data.regs.get64 .r12 = T + BitVec.ofNat 64 (24 * j + 16) := hA.r12
  have hm : Match E LayoutBuildGenWalks.S419 st.data := by
    match_with using [LayoutBuildGenWalks.S419] [hrsp] []
    all_goals (show st.data.regs.get64 .r12 = _
               rw [hr12, Env.base_eq (r := 1) rfl, BitVec.add_assoc, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16
                 from rfl, ← BitVec.ofNat_add])
  have fwA := hT.fw
  have ld : ∀ o w, (o, w) ∈ fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
      [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
        (80, BitVec.ofNat 64 (twid t - skipS t)), (16, BitVec.ofNat 64 (j + 1))]) → o ≤ 744 →
      E.load 0 (o + 8) 8 = w := fun o w hw ho => by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact fwA (o, w) hw
  have l88 := ld 80 (BitVec.ofNat 64 (twid t - skipS t)) (by simp) (by decide)
  have l24 := ld 16 (BitVec.ofNat 64 (j + 1)) (by simp) (by decide)
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (nT m t) := hA.rbx
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 j := hA.r15
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (skl t) := hA.r14
  ok_split LayoutBuildGenWalks.w419_ok with a_cs a_k a_sp a_m a_rg b_k b_ax b_sp b_12 b_15 b_m16 b_m8 b_m0 b_ww b_rg
    c_k c_ax c_sp c_12 c_15 c_544 c_m16 c_m8 c_m0 c_ww c_rg d_k d_ax d_bx d_cx d_dx d_sp d_12 d_14 d_15 d_80 d_544
    d_m16 d_m8 d_m0 d_ww d_rg
  walk_open hp LayoutBuildGenWalks.w419 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, andz, beq_iff_eq] at c
    exact hA.vnz (hA.rax.symm.trans c)
  · -- Back to 402.
    have c := hc1.1
    change (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx)
      (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))) = true at c
    rw [hrbx, hr15, add1, eqN (by omega) (by omega)] at c
    have hne : nT m t ≠ j + 1 := by simpa using c
    have hrg1 : LayoutBuildGenWalks.w419.S1.regions[1]? = some 24 := by rw [b_rg]; rfl
    have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
        [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
          (80, BitVec.ofNat 64 (twid t - skipS t))]))) st.data :=
      ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) fun hp' => fwA p (by
        rcases List.mem_append.mp hp' with h' | h'
        · exact List.mem_append_left _ h'
        · refine List.mem_append_right _ ?_
          rcases List.mem_append.mp h' with h' | h'
          · exact List.mem_append_left _ h'
          · refine List.mem_append_right _ ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢
            rcases h' with rfl | rfl | rfl <;> simp), hT.bd.cf.df, hk0⟩
    have cf1 := cfW2 cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LCt])
      (fun q hq _ b sz' hb => by
        simp only [List.mem_singleton] at hq
        subst hq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        decide)
    obtain ⟨ts1, tk1⟩ := afterSlot h hA b_ww (by decide) hrg1 hm1 b_m0 b_m8 b_m16
      ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
      (fun p hp => cf1.words p (List.mem_append_right _ hp)) (by decide)
    have kr : ∀ q ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => keepR' hm1 b_k hq
    refine .done _ (.inl ⟨by omega, hpc1, by omega, (hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      ?_, ?_, ?_, (kr .rbx (by simp)).trans hA.rbx, (kr .r14 (by simp)).trans hA.r14,
      (kr .r13 (by simp)).trans hA.r13, ts1, tk1⟩)
    · refine (hm1.regs .rax _ b_ax).trans ?_
      show BinOp.apply .add .W64 (E.load 0 24 8) (BitVec.ofNat 64 1) = _
      rw [l24, add1]
    · refine (hm1.regs .r15 _ b_15).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hr15, add1]
    · refine (hm1.regs .r12 _ b_12).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r12) = _
      rw [hr12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
  · exfalso
    have c := hc1.1
    change (!CmpOp.apply .ult .W64 (st.data.regs.get64 .r14) (E.load 0 88 8) &&
      !CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (E.load 0 88 8)) = true at c
    rw [hr14, l88, ultN (by omega) (by omega), eqN (by omega) (by omega)] at c
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at c
    omega
  · -- On to the columns.
    have c := hc1.2.1
    change (!CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx)
      (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))) = false at c
    rw [hrbx, hr15, add1, eqN (by omega) (by omega)] at c
    have hq : nT m t = j + 1 := by simpa using c
    have hrg0 : LayoutBuildGenWalks.w419.S3.regions[0]? = some 760 := by rw [d_rg]; rfl
    have hrg1 : LayoutBuildGenWalks.w419.S3.regions[1]? = some 24 := by rw [d_rg]; rfl
    have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
        [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (80, BitVec.ofNat 64 (twid t - skipS t)),
          (16, BitVec.ofNat 64 (j + 1))]))) st.data :=
      ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) fun hp' => fwA p (by
        rcases List.mem_append.mp hp' with h' | h'
        · exact List.mem_append_left _ h'
        · refine List.mem_append_right _ ?_
          rcases List.mem_append.mp h' with h' | h'
          · exact List.mem_append_left _ h'
          · refine List.mem_append_right _ ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢
            rcases h' with rfl | rfl | rfl <;> simp), hT.bd.cf.df, hk0⟩
    have cf1 := cfW2 cfx hm1 hwf d_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LCt])
      (fun q hq hq0 b sz' hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd rfl hq0
        · exact absurd rfl hq0
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨-, rfl⟩ := hb
          decide)
    have fw3 : ∀ o w, o + 16 ≤ 760 → loadSym LayoutBuildGenWalks.w419.S3.mem 0 (o + 8) 8 = w →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = w.eval E := fun o w ho e => by
      rw [fword hm1 hwf rfl hrg0 ho, e]
    have w72 := fw3 72 _ (by decide) d_80
    have w536 := fw3 536 _ (by decide) d_544
    have l56 := ld 48 (B.Wp + BitVec.ofNat 64 (16 * tbase t)) (by simp) (by decide)
    have l80 := ld 72 (BitVec.ofNat 64 (twid t)) (by simp) (by decide)
    have l104 := ld 96 (BitVec.ofNat 64 (ht m t)) (by simp [LT]) (by decide)
    have l232 := ld 224 (B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t))) (by simp [LCt]) (by decide)
    have l224 := ld 216 T (by simp [LCt]) (by decide)
    have l40 := ld 32 (BitVec.ofNat 64 (nrows m)) (by simp [fws]) (by decide)
    have e72 : (Sym.bin .add .W64 (.load 0 56 8) (.bin .shl .W64 (.load 0 80 8) (.lit 4))).eval E =
        B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t)) := by
      show BinOp.apply .add .W64 (E.load 0 56 8) (BinOp.apply .shl .W64 (E.load 0 80 8) (BitVec.ofNat 64 4)) = _
      rw [l56, l80, shl4 _ (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    have e536 : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval E = BitVec.ofNat 64 (nT m t) := by
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hr15, add1, hq]
    rw [e72] at w72
    rw [e536] at w536
    have fw' : WordsAt st1.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
        [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
          (536, BitVec.ofNat 64 (nT m t))])) := by
      intro p hp
      have hc : ∀ q ∈ fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
          [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (80, BitVec.ofNat 64 (twid t - skipS t)),
            (16, BitVec.ofNat 64 (j + 1))]), word st1.data.dmem (F m + BitVec.ofNat 64 q.1) = q.2 :=
        fun q hq => cf1.words q (List.mem_append_right _ hq)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | (hp | hp | hp | hp)
      · exact hc p (List.mem_append_left _ (List.mem_append.mpr hp))
      · exact hc p (by simp [hp])
      · subst hp
        exact w72
      · subst hp
        rw [hq]
        exact hc _ (by simp)
      · subst hp
        exact w536
    obtain ⟨ts1, tk1⟩ := afterSlot h hA d_ww (by decide) hrg1 hm1 d_m0 d_m8 d_m16
      ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ fw' (by decide)
    have kr : ∀ q ∈ [Reg64.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => keepR' hm1 d_k hq
    rw [← hq] at tk1 ts1
    refine .done _ (.inr ⟨hq.symm, hpc1, Nat.zero_le _,
      (hm1.regs .rsp _ d_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      ?_, (hm1.regs .rcx _ d_cx).trans l232, ?_, (hm1.regs .rbx _ d_bx).trans l104, (hm1.regs .r12 _ d_12).trans l224,
      (kr .r13 (by simp)).trans hA.r13, (hm1.regs .r15 _ d_15).trans l40, ts1, fun i hi => ?_⟩)
    · refine (hm1.regs .rdx _ d_dx).trans (l56.trans ?_)
      simp [hd]
    · refine (hm1.regs .r14 _ d_14).trans ?_
      show BinOp.apply .add .W64 (E.load 0 232 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 4)) = _
      rw [l232, hr14, shl4 _ (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold rs
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    · obtain ⟨h1, h2, h3⟩ := tk1 i hi
      exact ⟨h1, h2, h3, fun c' hc' => absurd hc' (Nat.not_lt_zero _)⟩

/-- **`VecOk`**. -/
theorem vecOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : VecOk D TP V k :=
  fun _ _ _ _ _ _ _ _ _ h hA => (vecHead hp hra h hA).bind fun _ ⟨v, h1⟩ =>
    (vecTail hp h h1).bind fun _ h2 => .done _ ⟨v, h2⟩

end

end

end X86.Pilot.LayoutBuild
