module

public import X86.Pilot.LayoutBuildCntDiv
public import X86.Pilot.LayoutBuildCntHead

/-!
# `cpu::layout::build`: the row counts' loop (`cntLoop`)

`wC6` from 360: the count stored at `264 + 8 i` (`afterStore`), then back to 353 at `i + 1` (R14 the next order
byte) or on to 366 at `i = 5`. `cntLoop`: `cntDiv` and `cntStore` from `AtR 353 i i` to `AtR 366 6 5`; `cntAll`:
from `At347`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildCWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem eqW (i j : Nat) (hi : i < 6) (hj : j < 6) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 j) = decide (i = j) := by
  simp only [CmpOp.apply, low_W64]
  by_cases e : i = j
  · subst e
    simp
  · have : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 j := fun h' => e (by
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [this, e]

section
variable [AllocModel] [XHost]

/-- **After the count's store**: `TS`, the order's bytes, the counts to `i`. -/
theorem afterStore {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs} {t : Nat}
    {Pd : BitVec 64} {pcap i : Nat} {st : MachineState} (h : Pre D TP m) (hA : AtR D V k m B t Pd pcap 360 i i st)
    (hax : reg st.data .rax = BitVec.ofNat 64 (nRows m i)) {S : SState} (hS : stOk S = true) {d1 : MachineData}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) S d1) :
    TS D V m B t Pd pcap [] (LA B t) (DoneB t) d1 ∧
      (∀ j < 6, d1.dmem.get? (F m + BitVec.ofNat 64 (104 + j)) = some (UInt8.ofNat j)) ∧
      ∀ j < i + 1, word d1.dmem (F m + BitVec.ofNat 64 (264 + 8 * j)) = BitVec.ofNat 64 (nRows m j) := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have i6 := hA.i6
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  unfold stOk at hS
  simp only [Bool.and_eq_true] at hS
  obtain ⟨⟨hall, hww⟩, hrg⟩ := hS
  have hrg' : S.regions[0]? = some 760 := by rw [beq_iff_eq.mp hrg]; rfl
  have hk01 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem d1.dmem (InRange (B0 m + BitVec.ofNat 64 272) 48) :=
    hm1.sameOutside_range hwf hww (r := 0) (sz := 760) (lo := 272) (hi := 320) rfl (b0n.mono (by decide))
      (by decide)
  have nb := b0n
  unfold NoWrap at nb
  have e272 : (B0 m + BitVec.ofNat 64 272).toNat = (B0 m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  have hf1' : SameOutside st.data.dmem d1.dmem (InRange (B0 m) 752) := hf1.mono fun a ha => by
    rw [inRange_iff (by rw [e272]; omega), e272] at ha
    rw [inRange_iff (by omega)]
    omega
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ LA B t)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW (st := ⟨d1, 0⟩) cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LA]) (by decide)
  have ord1 : OrdAt t d1.dmem (F m) := ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf hww) hT.ordAt
  have ts1 := TS.frame h hT (d' := d1) ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
    hk01 hf1' (fun p hp => cf1.words p (List.mem_append_right _ hp)) ord1
  refine ⟨ts1, fun j hj => ?_, fun j hj => ?_⟩
  · rw [f_b0, hf1 _ fun hx => by
      rw [inRange_iff (by rw [e272]; omega), e272, toNat_add_ofNat _ _ (by omega)] at hx
      omega, ← f_b0]
    exact hA.ob j hj
  · have hw := fword hm1 hwf rfl hrg' (o := 264 + 8 * j) (by omega)
    have hs := beq_iff_eq.mp (List.all_eq_true.mp hall j (List.mem_range.mpr (by omega)))
    rw [show 264 + 8 * j + 8 = 272 + 8 * j by omega, hs] at hw
    rw [hw]
    show (if CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 j) = true then st.data.regs.get64 .rax
      else (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).load 0 (272 + 8 * j) 8) = _
    rw [show st.data.regs.get64 .rsi = BitVec.ofNat 64 i from hA.rsi, eqW i j i6 (by omega)]
    by_cases e : i = j
    · subst e
      simp only [decide_true, ↓reduceIte]
      exact hax
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), show 272 + 8 * j = 264 + 8 * j + 8 by omega, ← f_b0]
      exact hA.nr j (by omega)

/-- **The count's store** (360): back to 353 at `i + 1`, or on to 366 at `i = 5`. -/
theorem cntStore {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap i : Nat} {st : MachineState} (h : Pre D TP m)
    (hA : AtR D V k m B t Pd pcap 360 i i st) (hax : reg st.data .rax = BitVec.ofNat 64 (nRows m i)) :
    Eventually stepX (fun st' => (i < 5 ∧ AtR D V k m B t Pd pcap 353 (i + 1) (i + 1) st') ∨
      (i = 5 ∧ AtR D V k m B t Pd pcap 366 6 5 st')) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have i6 := hA.i6
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i := hA.rsi
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) S360 st.data := by
    match_with using [S360] [hrsp, hrsi] [i6]
    all_goals (show (st.data.regs.get64 .rsi).toNat < 6
               rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega))]
               exact i6)
  ok_split wC6_ok with a_k a_sp a_st b_k b_sp b_si b_14 b_st
  walk_open hp wC6 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- On to 366.
    have c : (SBool.cmp .eq .W64 (.reg .rsi) (.lit 5)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) = true := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 5) = true at c
    rw [hrsi, eqW i 5 i6 (by decide)] at c
    have i5 : i = 5 := of_decide_eq_true c
    obtain ⟨ts1, ob1, nr1⟩ := afterStore h hA hax a_st hm1
    subst i5
    have kr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => keepR' hm1 a_k hq
    exact .done _ (.inr ⟨rfl, hpc1, by decide, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (kr .rbx (by simp)).trans hA.rbx, (kr .rbp (by simp)).trans hA.rbp, (kr .r12 (by simp)).trans hA.r12,
      (kr .r13 (by simp)).trans hA.r13, (kr .rsi (by simp)).trans hA.rsi, (kr .r14 (by simp)).trans hA.r14,
      (kr .rcx (by simp)).trans hA.rcx, ts1, ob1, nr1⟩)
  · -- Back to 353.
    have c : (SBool.cmp .eq .W64 (.reg .rsi) (.lit 5)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) = false := hc1.1
    change CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 5) = false at c
    rw [hrsi, eqW i 5 i6 (by decide)] at c
    have i5 : i < 5 := by
      have := of_decide_eq_false c
      omega
    obtain ⟨ts1, ob1, nr1⟩ := afterStore h hA hax b_st hm1
    have kr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => keepR' hm1 b_k hq
    have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (i + 1) := by
      refine (hm1.regs .rsi _ b_si).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hrsi]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 (i + 1) := by
      refine (hm1.regs .r14 _ b_14).trans ?_
      show BinOp.apply .merge .W8 (st.data.regs.get64 .r14) (UnOp.apply .trunc .W8
        ((Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).load 0 (113 + (st.data.regs.get64 .rsi).toNat) 1)) = _
      rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by first | omega | (simp only [Width.bits]; omega)),
        eload1 (b := UInt8.ofNat (i + 1)) (by
        rw [Env.base_eq rfl, show 113 + i = 104 + (i + 1) + 8 by omega, ← f_b0]
        exact hA.ob (i + 1) (by omega)), show st.data.regs.get64 .r14 = BitVec.ofNat 64 i from hA.r14]
      exact merge8 ⟨i, i5⟩
    exact .done _ (.inl ⟨i5, hpc1, by omega, (hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (kr .rbx (by simp)).trans hA.rbx, (kr .rbp (by simp)).trans hA.rbp, (kr .r12 (by simp)).trans hA.r12,
      (kr .r13 (by simp)).trans hA.r13, hsi1, h14, (kr .rcx (by simp)).trans hA.rcx, ts1, ob1, nr1⟩)

/-- **The row counts' loop** from index `i`, `n` left. -/
theorem cntLoop {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} (h : Pre D TP m) (htt : TT D m) :
    ∀ n i st, i + n = 5 → AtR D V k m B t Pd pcap 353 i i st →
      Eventually stepX (AtR D V k m B t Pd pcap 366 6 5) st
  | n, i, st, hn, hA => (cntDiv hp h htt hA).bind fun st1 ⟨h1, hax⟩ => (cntStore hp h h1 hax).bind fun st2 h2 => by
    rcases h2 with ⟨hi, h2⟩ | ⟨-, h2⟩
    · match n, hn with
      | 0, hn => exact absurd hi (by omega)
      | n + 1, hn => exact cntLoop hp h htt n (i + 1) st2 (by omega) h2
    · exact .done _ h2

/-- **The row counts** from `At347` to 366. -/
theorem cntAll {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {st : MachineState} (h : Pre D TP m) (htt : TT D m)
    (hA : At347 D V k m B t Pd pcap st) : Eventually stepX (AtR D V k m B t Pd pcap 366 6 5) st :=
  (cntHead hp h hA).bind fun st1 h1 => cntLoop hp h htt 5 0 st1 rfl h1

end

end

end X86.Pilot.LayoutBuild
