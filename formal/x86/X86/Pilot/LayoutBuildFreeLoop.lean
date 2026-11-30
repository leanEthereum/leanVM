module

public import X86.Pilot.LayoutBuildColTask
public import X86.Pilot.LayoutBuildFreeKit
public import X86.Pilot.LayoutBuildFWalks

/-!
# `cpu::layout::build`: the tasks' vectors freed (`FreeOk`, its loop)

The loop at 533 frees task `i`'s vector (capacity `tw`, never zero): cut `AtF i` (RBX task `i`'s pointer word, R14
`i`, R12 the tasks' vector; the vectors from `i` on and the tasks' vector the turn's buffers). `freeEnter`:
`LayoutBuildGenWalks.w529` from `At529` (the buffers reordered); `freeVec`: `w533` (region 1 task `i`'s slot, the
zero-capacity leaves refuted) to `free(vp i)` (`TS.free`), on to 538 (`AtF8`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Cfg X86.Pilot.LayoutBuildFWalks
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- The tasks' vectors from `i` on. -/
def vecsF (vp : Nat → BitVec 64) (i n w : Nat) : List (BitVec 64 × Nat) :=
  (List.range (n - i)).map fun j => (vp (i + j), 16 * w)

theorem vecsF_zero (vp : Nat → BitVec 64) (n w : Nat) : vecsF vp 0 n w = vecs vp n w := by
  simp [vecsF, vecs]

theorem vecsF_succ (vp : Nat → BitVec 64) {i n : Nat} (w : Nat) (h : i < n) :
    vecsF vp i n w = (vp i, 16 * w) :: vecsF vp (i + 1) n w := by
  unfold vecsF
  rw [show n - i = n - (i + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_zero]
  congr 2
  funext j
  simp only [Function.comp, Nat.succ_eq_add_one]
  rw [show i + (j + 1) = i + 1 + j by omega]

theorem vecsF_end (vp : Nat → BitVec 64) (n w : Nat) : vecsF vp n n w = [] := by
  simp [vecsF]

theorem mem_last {α : Type} {l : List α} {a : α} : a ∈ l ++ [a] :=
  List.mem_append_right _ (List.mem_singleton_self _)

section
variable [AllocModel] [XHost]

/-- The tasks' vector's words: task `j`'s capacity and pointer. -/
def TasksW (m : MachineData) (t : Nat) (T : BitVec 64) (vp : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ j < nT m t, word d (T + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 (tw t) ∧
    word d (T + BitVec.ofNat 64 (24 * j + 8)) = vp j

/-- **Task `i`'s vector next** (directive 533): RBX its pointer word, R14 `i`, R12 the tasks' vector, R13 the
layout; the vectors from `i` on and the tasks' vector the turn's buffers. -/
structure AtF (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 533)
  ilt : i < nT m t
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = T + BitVec.ofNat 64 (24 * i + 8)
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = T
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap (vecsF vp i (nT m t) (tw t) ++ [(T, 24 * nT m t)]) [(16, BitVec.ofNat 64 (nT m t))]
    (DoneT t) st.data
  tasks : TasksW m t T vp st.data.dmem

/-- **Task `i`'s vector freed** (directive 538). -/
structure AtF8 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 538)
  ilt : i < nT m t
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = T + BitVec.ofNat 64 (24 * i + 8)
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = T
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap (vecsF vp (i + 1) (nT m t) (tw t) ++ [(T, 24 * nT m t)])
    [(16, BitVec.ofNat 64 (nT m t))] (DoneT t) st.data
  tasks : TasksW m t T vp st.data.dmem

omit [AllocModel] [XHost] in
/-- The tasks' vector's words through a step keeping its words. -/
theorem TasksW.keep {m : MachineData} {t : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {d d' : DataMem}
    (hw : TasksW m t T vp d)
    (hk : ∀ i, 8 * i + 8 ≤ 24 * nT m t →
      word d' (T + BitVec.ofNat 64 (8 * i)) = word d (T + BitVec.ofNat 64 (8 * i))) :
    TasksW m t T vp d' := fun j hj => by
  have e1 := hk (3 * j) (by omega)
  have e2 := hk (3 * j + 1) (by omega)
  rw [show 8 * (3 * j) = 24 * j by omega] at e1
  rw [show 8 * (3 * j + 1) = 24 * j + 8 by omega] at e2
  exact ⟨e1.trans (hw j hj).1, e2.trans (hw j hj).2⟩

/-- **Into the loop** (529 to 533). -/
theorem freeEnter {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData}
    {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {st : MachineState}
    (h : Pre D TP m) (hA : At529 D V k m B t Pd pcap T vp st) :
    Eventually stepX (AtF D V k m B t Pd pcap T vp 0) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have hnT : nT m t = (ht m t + 4095) / 4096 := by unfold nT nChunks chunk; rfl
  have hht1 : 1 ≤ ht m t := Nat.one_le_two_pow
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E LayoutBuildGenWalks.S529 st.data := by match_with using [LayoutBuildGenWalks.S529] [hrsp] []
  ok_split LayoutBuildGenWalks.w529_ok with a_k a_ax a_bx a_sp a_14 a_m a_rg
  walk_open hp LayoutBuildGenWalks.w529 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hww : writesWithin LayoutBuildGenWalks.w529.S0 [] = true := by
    unfold writesWithin
    rw [a_m]
    rfl
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, fws, LT]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) :=
    ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf hww) hT.ordAt
  have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
    (hm1.kept hwf) hf1 (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
  have ts2 := ts1.perm (ys := vecsF vp 0 (nT m t) (tw t) ++ [(T, 24 * nT m t)]) (by
    rw [vecsF_zero]
    exact List.perm_append_comm (l₁ := [(T, 24 * nT m t)]))
  have hxT : (T, 24 * nT m t) ∈ (T, 24 * nT m t) :: vecs vp (nT m t) (tw t) := List.mem_cons_self
  have tk := TS.xsFrame h hT hf1 hxT
  have hr12 : st.data.regs.get64 .r12 = T := hA.r12
  have l24 : E.load 0 24 8 = BitVec.ofNat 64 (nT m t) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 24 = 16 + 8 from rfl, ← f_b0]
    exact hT.fw (16, _) mem_last
  refine .done _ ⟨hpc1, by omega, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_,
    (keepR' hm1 a_k (by simp)).trans hr12, (keepR' hm1 a_k (by simp)).trans hA.r13, ts2,
    TasksW.keep (fun j hj => hA.tasks j hj) tk⟩
  · refine (hm1.regs .rbx _ a_bx).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r12) = _
    rw [hr12]
    simp only [BinOp.apply, low_W64, ext_W64, Nat.mul_zero, Nat.zero_add]
    exact BitVec.add_comm _ _
  · exact hm1.regs .r14 _ a_14

/-- **Task `i`'s vector freed** (533 to 538): `w533`'s zero-capacity leaves refuted (the capacity is `tw`), its
`free(vp i)` (`TS.free`). -/
theorem freeVec {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc)
    {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64}
    {i : Nat} {st : MachineState} (h : Pre D TP m) (hA : AtF D V k m B t Pd pcap T vp i st) :
    Eventually stepX (AtF8 D V k m B t Pd pcap T vp i) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  have ilt := hA.ilt
  obtain ⟨tw7, tw92, -, -, -⟩ := tw_fin ⟨t, t6⟩
  dsimp only at tw7 tw92
  have hxT : (T, 24 * nT m t) ∈ vecsF vp i (nT m t) (tw t) ++ [(T, 24 * nT m t)] := by simp
  obtain ⟨sm, snw, se, sap, -⟩ := slot_facts h hT hxT ilt
  have nb := b0n
  unfold NoWrap at nb
  let E := Env.ofMachine st.data [(B0 m, 760), (T + BitVec.ofNat 64 (24 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 538)).toBitVec
  have sm16 : Mapped st.data.dmem (T + BitVec.ofNat 64 (24 * i)) 16 := fun j hj => sm j (by omega)
  have hwf : E.WF := by
    env_with [⟨b0m.of_kept hk0, b0n⟩, ⟨sm16, by unfold NoWrap; rw [se]; omega⟩] [se, sap, snw, nb, ilt]
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hrbx : st.data.regs.get64 .rbx = T + BitVec.ofNat 64 (24 * i + 8) := hA.rbx
  have hm : Match E SF1 st.data := by
    match_with using [SF1] [hrsp] []
    all_goals (show st.data.regs.get64 .rbx = _
               rw [hrbx, Env.base_eq (r := 1) rfl, BitVec.add_assoc, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8
                 from rfl, ← BitVec.ofNat_add])
  have tk := hA.tasks i ilt
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 (tw t) := by
    rw [load_eq (r := 1) rfl sm16 (by decide), BitVec.add_zero]
    exact tk.1
  have l8 : E.load 1 8 8 = vp i := by
    rw [load_eq (r := 1) rfl sm16 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact tk.2
  have cap0 : CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 0) = true → False := fun c => by
    have e := cmpT c
    rw [l0] at e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  ok_split wF1_ok with c_cs c_di c_sp c_ra c_ww c_rg
  walk_open hp wF1 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (cap0 hc1.1).elim
  -- `free(vp i)`.
  have hk01 := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ c_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf c_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW2 cfx hm1 hwf c_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT])
    (fun q hq hq0 _ _ _ => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hq0)
  have ord1 : OrdAt t st1.data.dmem (F m) :=
    ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf c_ww) hT.ordAt
  have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
    (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
  have tk1 := TS.xsFrame h hT hf1 hxT
  rw [vecsF_succ vp (tw t) ilt, List.cons_append] at ts1
  have hdi1 : reg st1.data .rdi = vp i := (hm1.regs .rdi _ c_di).trans l8
  have hpre1 := ts1.freePre h hsp1 (b := (vp i, 16 * tw t)) (List.mem_cons_of_mem _ List.mem_cons_self)
    (by simp only; omega) hdi1
  have hcs1 := hm1.calleeSaved c_cs
  refine call_leaf hpc1 hlibc.free hpre1 fun st2 hpc2 hsp2 hqq => ?_
  obtain ⟨ts2, tk2, hcs2⟩ := ts1.free h (by simp) hsp1 (by simp only; omega) hdi1 hqq
  have hxT2 : (T, 24 * nT m t) ∈ vecsF vp (i + 1) (nT m t) (tw t) ++ [(T, 24 * nT m t)] := by simp
  have kcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr =>
    (hcs2 r hr).trans (hcs1 r hr)
  refine .done _ ⟨hpc2, ilt, hsp2.trans (by rw [hsp1]; exact fB hN), (kcs .rbx rfl).trans hrbx,
    (kcs .r14 rfl).trans hA.r14, (kcs .r12 rfl).trans hA.r12, (kcs .r13 rfl).trans hA.r13, ts2,
    TasksW.keep hA.tasks fun j hj => (tk2 _ hxT2 j hj).trans (tk1 j hj)⟩

/-- **The tasks' vectors freed** (directive 546): R13 the layout; no turn's buffer left but the padding row. -/
structure AtG (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 546)
  rsp : rspOf st.data = F m
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap [] [(16, BitVec.ofNat 64 (nT m t))] (DoneT t) st.data

/-- **After task `i`'s `free`** (538): the next task (533) or the tasks' vector freed (546). -/
theorem afterVec {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc)
    {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64}
    {i : Nat} {st : MachineState} (h : Pre D TP m) (hA : AtF8 D V k m B t Pd pcap T vp i st) :
    Eventually stepX (fun st' => AtF D V k m B t Pd pcap T vp (i + 1) st' ∨ AtG D V k m B t Pd pcap st') st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have ilt := hA.ilt
  have hnT : nT m t = (ht m t + 4095) / 4096 := by unfold nT nChunks chunk; rfl
  have hht := ht_le (m := m) (t := t)
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 546)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E LayoutBuildGenWalks.S538 st.data := by match_with using [LayoutBuildGenWalks.S538] [hrsp] []
  have l24 : E.load 0 24 8 = BitVec.ofNat 64 (nT m t) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 24 = 16 + 8 from rfl, ← f_b0]
    exact hT.fw (16, _) mem_last
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i := hA.r14
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have hxT : (T, 24 * nT m t) ∈ vecsF vp (i + 1) (nT m t) (tw t) ++ [(T, 24 * nT m t)] := by simp
  have cnd : (!CmpOp.apply .eq .W64 (E.load 0 24 8) (BinOp.apply .add .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 1))) = decide (nT m t ≠ i + 1) := by
    rw [l24, hr14, add1, eqN (by omega) (by omega)]
    simp
  ok_split LayoutBuildGenWalks.w538_ok with a_k a_ax a_bx a_sp a_14 a_m a_rg b_k b_ax b_bx b_di b_sp b_14 b_ra b_ww
    b_rg
  walk_open hp LayoutBuildGenWalks.w538 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- Back to 533.
    have c : (!CmpOp.apply .eq .W64 (E.load 0 24 8) (BinOp.apply .add .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 1))) = true := hc1.1
    rw [cnd] at c
    have hne : nT m t ≠ i + 1 := of_decide_eq_true c
    have hww : writesWithin LayoutBuildGenWalks.w538.S0 [] = true := by
      unfold writesWithin
      rw [a_m]
      rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, fws, LT]) (by decide)
    have ord1 : OrdAt t st1.data.dmem (F m) :=
      ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf hww) hT.ordAt
    have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
      (hm1.kept hwf) hf1 (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
    refine .done _ (.inl ⟨hpc1, by omega, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_,
      (keepR' hm1 a_k (by simp)).trans hA.r12, (keepR' hm1 a_k (by simp)).trans hA.r13, ts1,
      TasksW.keep hA.tasks (TS.xsFrame h hT hf1 hxT)⟩)
    · refine (hm1.regs .rbx _ a_bx).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rbx) = _
      rw [show st.data.regs.get64 .rbx = _ from hA.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * i + 8 + 24 = 24 * (i + 1) + 8 by omega]
    · refine (hm1.regs .r14 _ a_14).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
      rw [hr14, add1]
  · -- The last task: `free` of the tasks' vector.
    have c : (!CmpOp.apply .eq .W64 (E.load 0 24 8) (BinOp.apply .add .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 1))) = false := hc1.1
    rw [cnd] at c
    have heq : nT m t = i + 1 := by simpa using c
    have hk01 := hm1.kept hwf
    have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT]) (by decide)
    have ord1 : OrdAt t st1.data.dmem (F m) :=
      ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf b_ww) hT.ordAt
    have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
      (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
    rw [show vecsF vp (i + 1) (nT m t) (tw t) = [] by rw [heq]; exact vecsF_end vp (i + 1) (tw t),
      List.nil_append] at ts1
    have hdi1 : reg st1.data .rdi = T := (hm1.regs .rdi _ b_di).trans hA.r12
    have hpre1 := ts1.freePre h hsp1 (b := (T, 24 * nT m t)) (List.mem_cons_of_mem _ List.mem_cons_self)
      (by simp only; omega) hdi1
    refine call_leaf hpc1 hlibc.free hpre1 fun st2 hpc2 hsp2 hqq => ?_
    obtain ⟨ts2, -, hcs2⟩ := ts1.free h (by simp) hsp1 (by simp only; omega) hdi1 hqq
    exact .done _ (.inr ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN),
      (hcs2 .r13 rfl).trans ((keepR' hm1 b_k (by simp)).trans hA.r13), ts2⟩)

end

end

end X86.Pilot.LayoutBuild
