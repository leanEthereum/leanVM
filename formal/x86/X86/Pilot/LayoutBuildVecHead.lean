module

public import X86.Pilot.LayoutBuildCntAlloc

/-!
# `cpu::layout::build`: a task's vector, the allocation (`vecHead`)

`LayoutBuildGenWalks.w402` from `AtT j` (region 1 task `j`'s slot in the tasks' vector): the capacity checks and the
empty case refuted (`tw t` is neither large nor zero), `j + 1` at 16, `__rust_alloc(16 tw, 8)` (`TS.alloc`), to its
return (`AtVc`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem shl4 (x : Nat) (hx : x < 2 ^ 60) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x * 2 ^ 4 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 16 * x < 2 ^ 64 by omega)]
  omega

theorem tw_fin : ∀ t : Fin 6, 7 ≤ tw t.val ∧ tw t.val ≤ 92 ∧ skl t.val ≤ twid t.val - skipS t.val ∧
    skipS t.val + skl t.val = skipE t.val ∧ twid t.val ≤ 92 := by
  decide +kernel

section
variable [AllocModel] [XHost]

/-- The tasks' vector's words before `j`. -/
def TasksB (T : BitVec 64) (vp : Nat → BitVec 64) (w j : Nat) (d : DataMem) : Prop :=
  ∀ i < j, word d (T + BitVec.ofNat 64 (24 * i)) = BitVec.ofNat 64 w ∧
    word d (T + BitVec.ofNat 64 (24 * i + 8)) = vp i ∧ word d (T + BitVec.ofNat 64 (24 * i + 16)) = 0#64

/-- **Task `j`'s buffer allocated** (419): RAX the buffer `v`, RBP the width; `j + 1` at 16. -/
structure AtVc (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (j : Nat) (v : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 419)
  jlt : j < nT m t
  rsp : rspOf st.data = F m
  rax : reg st.data .rax = v
  vnz : v ≠ 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  r12 : reg st.data .r12 = T + BitVec.ofNat 64 (24 * j + 16)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nT m t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (skl t)
  r13 : reg st.data .r13 = layP m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (tw t)
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp j (tw t) ++ [(v, 16 * tw t)])
    (LCt m B t T ++ [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
      (80, BitVec.ofNat 64 (twid t - skipS t)), (16, BitVec.ofNat 64 (j + 1))]) (DoneB t) st.data
  tasks : TasksB T vp (tw t) j st.data.dmem

/-- The tasks' vector, owned: its slot `j` mapped, not wrapping, apart from the frame. -/
theorem slot_facts {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d : MachineData} (hT : TS D V m B t Pd pcap xs L done d) {T : BitVec 64} {n : Nat}
    (hx : (T, 24 * n) ∈ xs) {j : Nat} (hj : j < n) :
    Mapped d.dmem (T + BitVec.ofNat 64 (24 * j)) 24 ∧ T.toNat + 24 * n ≤ 2 ^ 64 ∧
      (T + BitVec.ofNat 64 (24 * j)).toNat = T.toNat + 24 * j ∧
      (T.toNat + 24 * n ≤ (B0 m).toNat ∨ (B0 m).toNat + 760 ≤ T.toNat) ∧
      (∀ i < 24 * n, m.dmem.get? (T + BitVec.ofNat 64 i) = none) := by
  obtain ⟨b0m, -, -⟩ := reg0 h
  obtain ⟨-, -, tm, tnw, -, tnone⟩ := (hT.xo (T, 24 * n) (List.mem_cons_of_mem _ hx)).2 (by simp only; omega)
  dsimp only at tm tnw tnone
  have ap := fApart tnone tnw b0m (by omega) (by decide)
  unfold NoWrap at tnw
  unfold Apart at ap
  exact ⟨tm.shift (by omega), tnw, toNat_add_ofNat _ _ (by omega), ap, tnone⟩


/-- A buffer of the turn's words through a step writing the frame's top only. -/
theorem TS.xsFrame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) {b : BitVec 64} {nb : Nat} (hb : (b, nb) ∈ xs) :
    ∀ i, 8 * i + 8 ≤ nb →
      word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  have bO := hT.xo (b, nb) (List.mem_cons_of_mem _ hb)
  obtain ⟨-, -, -, bnw, -, -⟩ := bO.2 (by simp only; omega)
  refine bufKeep bnw hf (fun a ha hb' => ?_) i hi
  have := mapAt ((reg0 h).1.mono (by decide)) ha
  rw [bO.none hb'] at this
  exact absurd this (by decide)

/-- A buffer of the turn's words through a nonnull `__rust_alloc` from the frame. -/
theorem TS.xsAlloc {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {xs : List (BitVec 64 × Nat)} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData} (hT : TS D V m B t Pd pcap xs L done d) (hsp : rspOf d = R 752 m)
    (hq : NonNull RustAlloc.Post d d') {b : BitVec 64} {nb : Nat} (hb : (b, nb) ∈ xs) :
    ∀ i, 8 * i + 8 ≤ nb →
      word d'.dmem (b + BitVec.ofNat 64 (8 * i)) = word d.dmem (b + BitVec.ofNat 64 (8 * i)) := by
  intro i hi
  have bO := hT.xo (b, nb) (List.mem_cons_of_mem _ hb)
  obtain ⟨-, -, bm, bnw, bg, -⟩ := bO.2 (by simp only; omega)
  obtain ⟨⟨-, hok, -⟩, h0⟩ := hq
  obtain ⟨hF, -, -, hfr⟩ := hok h0
  rw [(rstk h).atCall hsp] at hfr
  refine bufKeep bnw hfr (fun a hx hb' => ?_) i hi
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hF (mapAt bm hb') hx
  · exact apX bg bnw base_nw hb' hx
  · have hm' := mapAt (h.wMap.mono (by omega)) (wrW h hx)
    rw [bO.none hb'] at hm'
    exact absurd hm' (by decide)

omit [AllocModel] [XHost] in
/-- `TasksB` through a step keeping the tasks' vector's words. -/
theorem TasksB.keep {T : BitVec 64} {vp : Nat → BitVec 64} {w j n : Nat} {d d' : DataMem} (ht : TasksB T vp w j d)
    (hj : j ≤ n) (hk : ∀ i, 8 * i + 8 ≤ 24 * n →
      word d' (T + BitVec.ofNat 64 (8 * i)) = word d (T + BitVec.ofNat 64 (8 * i))) : TasksB T vp w j d' := by
  intro i hi
  obtain ⟨h1, h2, h3⟩ := ht i hi
  have k0 := hk (3 * i) (by omega)
  have k1 := hk (3 * i + 1) (by omega)
  have k2 := hk (3 * i + 2) (by omega)
  rw [show 8 * (3 * i) = 24 * i by omega] at k0
  rw [show 8 * (3 * i + 1) = 24 * i + 8 by omega] at k1
  rw [show 8 * (3 * i + 2) = 24 * i + 16 by omega] at k2
  exact ⟨k0.trans h1, k1.trans h2, k2.trans h3⟩

/-- **Task `j`'s buffer**: `w402` from `AtT j` to `__rust_alloc`'s return. -/
theorem vecHead {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {j : Nat} {st : MachineState}
    (h : Pre D TP m) (hA : AtT D V k m B t Pd pcap T vp j st) :
    Eventually stepX (fun st' => ∃ v, AtVc D V k m B t Pd pcap T vp j v st') st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  have jlt := hA.jlt
  obtain ⟨tw7, tw92, -, -, -⟩ := tw_fin ⟨t, t6⟩
  dsimp only at tw7 tw92
  obtain ⟨sm, snw, se, sap, -⟩ := slot_facts h hT (T := T) (n := nT m t) (by simp) jlt
  have nb := b0n
  unfold NoWrap at nb
  have hb0 := hN.b0
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0)
      (Host.addrOf (k + 419)).toBitVec).WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨sm, by unfold NoWrap; rw [se]; omega⟩] [se, sap, snw, nb, jlt]
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hr12 : st.data.regs.get64 .r12 = T + BitVec.ofNat 64 (24 * j + 16) := hA.r12
  have hm : Match (Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0)
      (Host.addrOf (k + 419)).toBitVec) LayoutBuildGenWalks.S402 st.data := by
    match_with using [LayoutBuildGenWalks.S402] [hrsp] []
    all_goals (show st.data.regs.get64 .r12 = _
               rw [hr12, Env.base_eq (r := 1) rfl, BitVec.add_assoc, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16
                 from rfl, ← BitVec.ofNat_add])
  have fwA := hT.fw
  have l440 : (Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0)
      (Host.addrOf (k + 419)).toBitVec).load 0 440 8 = BitVec.ofNat 64 (tw t) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 440 = 432 + 8 from rfl, ← f_b0]
    exact fwA (432, BitVec.ofNat 64 (tw t)) (by simp [LCt])
  ok_split LayoutBuildGenWalks.w402_ok with a_k a_ax a_di a_bp a_sp a_24 a_ww a_rg b_k b_ax b_di b_bp b_sp b_12 b_15
    b_m16 b_m8 b_m0 b_24 b_ww b_rg c_k c_ax c_di c_bp c_sp c_12 c_15 c_544 c_m16 c_m8 c_m0 c_24 c_ww c_rg d_k d_ax
    d_bx d_cx d_dx d_di d_bp d_sp d_12 d_14 d_15 d_80 d_544 d_m16 d_m8 d_m0 d_24 d_ww d_rg e_k e_ax e_si e_di e_bp
    e_sp e_ra e_24 e_ww e_rg
  walk_open hp LayoutBuildGenWalks.w402 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c := hc1.1
    simp only [SBool.eval, Sym.eval, l440] at c
    revert c
    obtain rfl | rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    all_goals decide
  · exfalso
    have c := hc1.2.1
    simp only [SBool.eval, Sym.eval, l440] at c
    revert c
    obtain rfl | rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    all_goals decide
  · exfalso
    have c := hc1.2.2.1
    simp only [SBool.eval, Sym.eval, l440] at c
    revert c
    obtain rfl | rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    all_goals decide
  · exfalso
    have c := hc1.2.2.1
    simp only [SBool.eval, Sym.eval, l440] at c
    revert c
    obtain rfl | rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    all_goals decide
  -- `__rust_alloc(16 tw, 8)`.
  have hrg : LayoutBuildGenWalks.w402.S4.regions[0]? = some 760 := by rw [e_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ e_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf e_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
      [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
        (80, BitVec.ofNat 64 (twid t - skipS t))]))) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (fwA p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf e_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LCt]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) :=
    ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf e_ww) hT.ordAt
  have w16 : word st1.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (j + 1) := by
    rw [fword hm1 hwf rfl hrg (o := 16) (by decide), e_24]
    exact hA.rax
  have fw1 : WordsAt st1.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
      [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
        (80, BitVec.ofNat 64 (twid t - skipS t)), (16, BitVec.ofNat 64 (j + 1))])) := by
    intro p hp
    have hc : ∀ q ∈ fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
        [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t)),
          (80, BitVec.ofNat 64 (twid t - skipS t))]), word st1.data.dmem (F m + BitVec.ofNat 64 q.1) = q.2 :=
      fun q hq => cf1.words q (List.mem_append_right _ hq)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | (hp | hp | hp | hp | hp)
    · exact hc p (List.mem_append_left _ (List.mem_append.mpr hp))
    · exact hc p (by simp [hp])
    · exact hc p (by simp [hp])
    · exact hc p (by simp [hp])
    · exact hc p (by simp [hp])
    · subst hp
      exact w16
  have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
    fw1 ord1
  have tk1 := TasksB.keep (T := T) hA.tasks (Nat.le_of_lt jlt)
    (TS.xsFrame h hT hf1 (b := T) (nb := 24 * nT m t) (by simp))
  have hdi : RustAlloc.sizeOf st1.data = 16 * tw t := by
    unfold RustAlloc.sizeOf
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ e_di]
    show (BinOp.apply .shl .W64 ((Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * j), 24)]
      (fun _ => 0) (Host.addrOf (k + 419)).toBitVec).load 0 440 8) (BitVec.ofNat 64 4)).toNat = _
    rw [l440, shl4 _ (by omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hal : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ e_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre (rstk h) hsp1 hk1 (hm1.df.trans hT.bd.cf.df) hal
  have hbp1 : reg st1.data .rbp = BitVec.ofNat 64 (tw t) := (hm1.regs .rbp _ e_bp).trans l440
  have kr1 : ∀ q ∈ [Reg64.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => keepR' hm1 e_k hq
  refine call_leaf hpc1 hra hpre1 fun st2 hpc2 hsp2 hqq => ?_
  have tk2 := tk1.keep (Nat.le_of_lt jlt) (TS.xsAlloc h ts1 hsp1 hqq (b := T) (nb := 24 * nT m t) (by simp))
  obtain ⟨ts2, hcs2⟩ := TS.alloc h ts1 (fun p hp => by
    simp only [LCt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> simp) hsp1 hdi (by omega) hqq
  exact .done _ ⟨reg st2.data .rax, hpc2, jlt, hsp2.trans (by rw [hsp1]; exact fB hN), rfl, hqq.2,
    (hcs2 .r15 rfl).trans ((kr1 .r15 (by simp)).trans hA.r15),
    (hcs2 .r12 rfl).trans ((kr1 .r12 (by simp)).trans hA.r12),
    (hcs2 .rbx rfl).trans ((kr1 .rbx (by simp)).trans hA.rbx),
    (hcs2 .r14 rfl).trans ((kr1 .r14 (by simp)).trans hA.r14),
    (hcs2 .r13 rfl).trans ((kr1 .r13 (by simp)).trans hA.r13), (hcs2 .rbp rfl).trans hbp1, ts2, tk2⟩

end

end

end X86.Pilot.LayoutBuild
