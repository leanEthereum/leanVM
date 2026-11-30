module

public import X86.Pilot.LayoutBuildFreeLoop
public import X86.Pilot.LayoutBuildFWalks

/-!
# `cpu::layout::build`: the padding row freed, the next table (`FreeOk`)

`padFree`: `LayoutBuildFWalks.wF2` from `AtG` (546; the zero-capacity leaves refuted: the capacity is at least the
width) to `free` of the padding row (`TS.freePd`), to `AtH` (550); `freeTail`: `wF3` to the tables' loop head at
`t + 1` (314) or past it (558). `freeOk`: `freeEnter`, the loop (`freeVec`, `afterVec`), `padFree`, `freeTail`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildFWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps b61Offset b102Offset)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The padding row freed** (directive 550): `Body`, the frame's words, the order bytes, the outputs, the
columns to `t`. -/
structure AtH (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 550)
  t6 : t < 6
  rsp : rspOf st.data = F m
  r13 : reg st.data .r13 = layP m
  fw : WordsAt st.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])
  ord : OrdAt t st.data.dmem (F m)
  out : OutAt V m st.data.dmem B.O
  cols : ColsP (DoneT t) V m st.data.dmem B
  bd : Body D V m B st.data

/-- **`free` of the padding row** (546 to 550). -/
theorem padFree {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc)
    {m : MachineData} {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} {st : MachineState} (h : Pre D TP m)
    (hA : AtG D V k m B t Pd pcap st) : Eventually stepX (AtH D V k m B t Pd pcap) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  obtain ⟨tw7, -, -, -, -⟩ := tw_fin ⟨t, t6⟩
  dsimp only at tw7
  obtain ⟨pc1, pc2⟩ := hT.pcB
  have hp0 : pcap ≠ 0 := by unfold tw at tw7; omega
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 550)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] []
  have ld : ∀ o w, (o, w) ∈ fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))] → o ≤ 744 →
      E.load 0 (o + 8) 8 = w := fun o w hw ho => by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hT.fw (o, w) hw
  have l400 := ld 392 (BitVec.ofNat 64 pcap) (by simp [LT]) (by decide)
  have l408 := ld 400 Pd (by simp [LT]) (by decide)
  have cap0 : CmpOp.apply .eq .W64 (E.load 0 400 8) (BitVec.ofNat 64 0) = true → False := fun c => by
    have e := cmpT c
    rw [l400] at e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  ok_split wF2_ok with a_k a_ax a_di a_sp a_8 a_9 a_m a_rg b_k b_di b_sp b_ra b_ww b_rg
  walk_open hp wF2 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (cap0 hc1.2.1).elim
  · exact (cap0 hc1.2.1).elim
  have hk01 := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, fws, LT]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) :=
    ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf b_ww) hT.ordAt
  have ts1 := TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
    (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
  have hdi1 : reg st1.data .rdi = Pd := (hm1.regs .rdi _ b_di).trans l408
  have hpre1 := ts1.freePre h hsp1 (b := (Pd, 8 * pcap)) List.mem_cons_self (by simp only; omega) hdi1
  refine call_leaf hpc1 hlibc.free hpre1 fun st2 hpc2 hsp2 hqq => ?_
  obtain ⟨bd, fw, ord, out, cols, hcs2⟩ := ts1.freePd h (by simp) hsp1 hp0 hdi1 hqq
  exact .done _ ⟨hpc2, t6, hsp2.trans (by rw [hsp1]; exact fB hN),
    (hcs2 .r13 rfl).trans ((keepR' hm1 b_k (by simp)).trans hA.r13), fw, ord, out, cols, bd⟩

/-- **`AtH`'s content through a step writing the frame's top only.** -/
theorem AtH.frame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {done : Nat → Prop} {d d' : MachineData} (bd : Body D V m B d) (out : OutAt V m d.dmem B.O)
    (cols : ColsP done V m d.dmem B) (cf : CallFrame m (F m) (ws m) d') (hkd : Kept d.dmem d'.dmem)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) :
    Body D V m B d' ∧ OutAt V m d'.dmem B.O ∧ ColsP done V m d'.dmem B := by
  have gO := bd.own' (p := B.G) (n := 8 * gpn m) (by simp [Bufs.list])
  obtain ⟨-, kp, hl⟩ := memStep h gO bd.gV bd.kp hf fun a ha => b0X h ha
  have hX : BodyX m d.dmem (InRange (B0 m) 752) := fun a ha => .inl (b0X h ha).1
  have oO := bd.own' (p := B.O) (n := 200 * nrows m) (by simp [Bufs.list])
  have qO := bd.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := bd.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have hpc := bd.pc
  exact ⟨bd.keep h cf hkd hf hX (fun b _ _ => hl _) kp, OutAt.keep out fun i hi => oO.word hf hX hi,
    ColsP.keep h cols (fun j hj => qO.word hf hX (by omega)) (fun x hx => pO.word hf hX (by omega))⟩

/-- **The next table** (550 to 314, or past the last to 558). -/
theorem freeTail {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData}
    {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} {st : MachineState} (h : Pre D TP m)
    (hA : AtH D V k m B t Pd pcap st) :
    Eventually stepX
      (fun st' => (t + 1 < 6 ∧ AtL D V k m B (t + 1) st') ∨ (t + 1 = 6 ∧ At102 D V k m B st')) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk0 := hA.bd.cf.kept
  have t6 := hA.t6
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] []
  have l552 : E.load 0 552 8 = BitVec.ofNat 64 (t + 1) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 552 = 544 + 8 from rfl, ← f_b0]
    exact hA.fw (544, _) (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have cnd : (!CmpOp.apply .eq .W64 (E.load 0 552 8) (BitVec.ofNat 64 6)) = decide (t + 1 ≠ 6) := by
    rw [l552, eqN (by omega) (by omega)]
    simp
  ok_split wF3_ok with a_k a_ax a_di a_sp a_8 a_9 a_m a_rg
  have hww : writesWithin wF3.S0 [] = true := by
    unfold writesWithin
    rw [a_m]
    rfl
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))])) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hA.bd.cf.words p) (hA.fw p), hA.bd.cf.df, hk0⟩
  walk_open hp wF3 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, fws, LT]) (by decide)
    obtain ⟨bd, out, cols⟩ := AtH.frame h hA.bd hA.out hA.cols
      ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf) hf1
    have fw1 : WordsAt st1.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ [(16, BitVec.ofNat 64 (nT m t))]) :=
      fun p hp => cf1.words p (List.mem_append_right _ hp)
    have fws1 : WordsAt st1.data.dmem (F m) (fws m B) := fun p hp => fw1 p (by simp [hp])
    have ord1 : OrdAt t st1.data.dmem (F m) :=
      ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf hww) hA.ord
    have hsp1 : rspOf st1.data = F m := (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN))
    rw [doneT_eq] at cols
  · -- Back to 314.
    have c : (!CmpOp.apply .eq .W64 (E.load 0 552 8) (BitVec.ofNat 64 6)) = true := hc1.1
    rw [cnd] at c
    have hne : t + 1 ≠ 6 := of_decide_eq_true c
    refine .done _ (.inl ⟨by omega, hpc1, by omega, hsp1, (hm1.regs .rax _ a_ax).trans l552, hm1.regs .rdi _ a_di,
      hm1.regs .r8 _ a_8, hm1.regs .r9 _ a_9, (keepR' hm1 a_k (by simp)).trans hA.r13, fun p hp => ?_, ord1.1,
      out, cols, bd⟩)
    rcases List.mem_append.mp hp with hp | hp
    · exact fws1 p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact fw1 _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      · exact fw1 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · -- Past the tables.
    have c : (!CmpOp.apply .eq .W64 (E.load 0 552 8) (BitVec.ofNat 64 6)) = false := hc1.1
    rw [cnd] at c
    have heq : t + 1 = 6 := by simpa using c
    rw [heq] at cols
    exact .done _ (.inr ⟨heq, hpc1, hsp1, fws1, cols, bd⟩)

/-- The tasks' vectors' loop, from task `i` with `n` left. -/
theorem freeLoop {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc)
    {m : MachineData} (h : Pre D TP m) {B : Bufs} {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64}
    {vp : Nat → BitVec 64} :
    ∀ n i st, i + n = nT m t → AtF D V k m B t Pd pcap T vp i st →
      Eventually stepX (AtG D V k m B t Pd pcap) st
  | 0, i, _, hn, hA => absurd hA.ilt (by omega)
  | n + 1, i, st, hn, hA => (freeVec hp hlibc h hA).bind fun st1 h1 =>
    (afterVec hp hlibc h h1).bind fun st2 h2 => by
    rcases h2 with h2 | h2
    · exact freeLoop hp hlibc h n (i + 1) st2 (by omega) h2
    · exact .done _ h2

/-- **`FreeOk`**. -/
theorem freeOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) (hlibc : Alloc.Libc) :
    FreeOk D TP V k := fun m B t Pd pcap T vp st h hA =>
  (freeEnter hp h hA).bind fun st1 h1 => (freeLoop hp hlibc h (nT m t) 0 st1 (by omega) h1).bind
    fun st2 h2 => (padFree hp hlibc h h2).bind fun st3 h3 => freeTail hp h h3

end

end

end X86.Pilot.LayoutBuild
