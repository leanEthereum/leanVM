module

public import X86.Pilot.NC32
public import X86.Cfg.SpecWKit

/-!
# `New_call_32` (`Folded::transpose`'s pool task), every step's writes confined: the head and the element turns

The pilot's `headStep`, `iStep`, `mStep`, `innerLoop` over `wstep (Wt m)`, `Wt m` the task's frame: the range's
chunks and the stack below the return address. Every walk writes only the stack (`wF`); the `DIV` writes nothing.
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_fc11af1c X86.Pilot.NC32Walks

@[expose] public section

/-- What every step of the task may write: the range's chunks and the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop := Xr m (128 * (eOf m - sOf m))

/-- A leaf writing only stack bytes below the return address. -/
theorem wF {m : MachineData} (hpre : Pre m) {E : Env} (hE : E.regions[0]? = some (F m, 328)) {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : writesWithin S lim = true)
    (hlim : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 320)) = true) :
    ∀ a, Written E S a → Wt m a :=
  written_box h hE hlim fun _ h1 h2 =>
    .inr (inRange_of_nat (by have := hpre.kNw; unfold NoWrap at this; omega) (by omega) (by omega))

/-- The row's head writes nothing. -/
theorem wB_nil : allWithin (run code jumps [25] 18 SB) [] = true := by decide +kernel

/-- The bounds trap of element `j`'s turn writes nothing. -/
def wIW (j : Nat) : Bool :=
  match wI j with
  | some [_, b, _] => b.S.mem == []
  | _ => false

theorem wIW_ok : ∀ j < 8, wIW j = true := by decide +kernel

section
variable [XHostV]

/-- **A chunk's head**: `stride`'s quotient and remainder, `len`, to element 0's turn. -/
theorem headStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : Head k m i st) : Eventually (wstep (Wt m)) (Inner k m i 0) st := by
  have hle := hH.lt
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hH.cf.kept
  have hwm : Mapped st.data.dmem (wP m) 8 := hpre.wMap.of_kept hH.cf.kept
  have hhm : Mapped st.data.dmem (hP m) 8 := hpre.hMap.of_kept hH.cf.kept
  have wK := hpre.wK
  have hK := hpre.hK
  have wh := hpre.wh
  unfold Apart at wK hK wh
  let E := Env.ofMachine st.data [(F m, 328), (wP m, 8), (hP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hwm, hpre.wNw⟩, ⟨hhm, hpre.hNw⟩] [wK, hK, wh]
  have hw0 : E.load 0 0 8 = wP m := by
    rw [load_eq (r := 0) rfl hk (by decide)]
    exact hH.cf.words (0, wP m) (by simp [ws])
  have hm : Match E SB st.data := by match_with using [SB] [hH.rsp, hH.r10, hw0] []
  have hl1 : E.load 1 0 8 = word m.dmem (wP m) := by
    rw [load_eq (r := 1) rfl hwm (by decide), BitVec.add_zero]
    exact keep0 hpre (by omega) hH.frame hpre.wNw hpre.oW.symm hpre.wK
  have hl2 : E.load 2 0 8 = BitVec.ofNat 64 (H m) := by
    rw [load_eq (r := 2) rfl hhm (by decide), BitVec.add_zero,
      keep0 hpre (by omega) hH.frame hpre.hNw hpre.oH.symm hpre.hK]
    exact ofNat_toNat64 _
  have h8 : i * 8 < 2 ^ 64 := by have := hpre.big; omega
  ok_split wB_ok with b1k b1ax b1dx b1sp b1r14 b1m
  refine walk_thenW hp wB hwf (by walk_ret) (allWithin_cov wB wB_nil nofun) hH.pc hm
    ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · -- A zero stride: excluded.
    exfalso
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 1 0 8) (E.load 1 0 8))
      (BitVec.ofNat 64 0) = true := hc.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq, hl1] at h1
    exact hpre.wnz (by unfold W; rw [h1]; rfl)
  · obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wB_d
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hdp : (divD .W64 .r14 :: code.drop 26).IsInfixAt Host.prog (k + 25) :=
      List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 26).IsInfixAt code 25 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (written_none b1m)) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR b1dx]
      rfl
    · rw [get_low, hm1.regs .r14 _ b1r14, low_W64]
      show (E.load 1 0 8).toNat ≠ 0
      rw [hl1]
      exact hpre.wnz
    have hst : SC = S' := by
      unfold SC
      rw [lB1, hS']
      rfl
    ok_split wC_ok with c0k c0ax c0dx c0sp c0r12 c0r13 c0r14 c0r15 c0m
    refine walk_thenW hp wC hwf (by walk_ret) ⟨written_none c0m, trivial⟩ hpc2 (hst ▸ hm2)
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd : st3.data.dmem = st.data.dmem := Match.dmem_eq hm3 hwf c0m
    have hx8 : x8S.eval E = BitVec.ofNat 64 (8 * i) := by
      show BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8) = _
      rw [hH.rsi, mulN, Nat.mul_comm]
    have hk3 : ∀ q ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .r8, .r10, .r11], st3.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => kreg hm3 c0k hq
    refine ⟨hpc3, ⟨hH.ge, hH.lt, by omega, (hk3 .rcx (by simp)).trans hH.rcx, (hk3 .r8 (by simp)).trans hH.r8,
      (hk3 .r10 (by simp)).trans hH.r10, (hk3 .r11 (by simp)).trans hH.r11, (hk3 .rbx (by simp)).trans hH.rbx,
      (hk3 .rdi (by simp)).trans hH.rdi, (hk3 .rsi (by simp)).trans hH.rsi,
      (hm3.regs .rsp _ c0sp).trans (eval_ptr rfl 120), ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨fun p hp => hd ▸ hH.cf.words p hp, hm3.df.trans hH.cf.df, hd ▸ hH.cf.kept⟩,
      fun t h1 h2 => hd ▸ hH.done t h1 h2, hd ▸ hH.frame, fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩
    · rw [hm3.regs .rax _ c0ax]
      show BinOp.apply .udiv .W64 (x8S.eval E) (E.load 1 0 8) = _
      rw [hx8, udivN (by omega), hl1]
      rfl
    · rw [hm3.regs .rdx _ c0dx]
      show BinOp.apply .umod .W64 (x8S.eval E) (E.load 1 0 8) = _
      rw [hx8, umodN (by omega), hl1]
      rfl
    · rw [hm3.regs .r15 _ c0r15]
      exact hl2
    · rw [hm3.regs .r14 _ c0r14]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hH.rsi, addN]
    · rw [hm3.regs .r13 _ c0r13]
      rfl
    · rw [hm3.regs .r12 _ c0r12]
      rfl

/-- **Element `j`'s turn**: a zero element and the next turn, or past both tests. -/
theorem iStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 8)
    (st : MachineState) (hI : Inner k m i j st) :
    Eventually (wstep (Wt m)) (fun st' => Inner k m i (j + 1) st' ∨ Mid k m i j st') st := by
  obtain ⟨hpc, hb⟩ := hI
  simp only [show ¬(j = 8) by omega, ↓reduceIte] at hpc
  obtain ⟨a, b, c, hfe, ha, hbb, hc⟩ := wI_some hj
  have hbm : (b.S.mem == []) = true := by
    have h := wIW_ok j hj
    unfold wIW at h
    rw [hfe] at h
    exact h
  obtain ⟨n1, n2, n3⟩ := nums hpre hb.lt
  have hn : Mapped st.data.dmem (nP m) 8 := hpre.nMap.of_kept hb.cf.kept
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hb.cf.kept
  have nK := hpre.nK
  unfold Apart at nK
  let E := Env.ofMachine st.data [(F m, 328), (nP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hn, hpre.nNw⟩] [nK]
  have hm : Match E (SI j) st.data := by
    match_with using [SI] [hb.rsp, hb.r12, hb.rdi] []
  have hl : E.load 1 0 8 = BitVec.ofNat 64 (N m) := by
    have := hb.lt
    rw [load_eq (r := 1) rfl hn (by decide), BitVec.add_zero,
      keep0 hpre (by omega) hb.frame hpre.nNw hpre.oN.symm hpre.nK]
    exact ofNat_toNat64 _
  have hbx : E.regs .rbx = BitVec.ofNat 64 (sLen m) := hb.rbx.trans (ofNat_toNat64 _)
  have hH := cH_eval (E := E) hb.rdx hb.r13 hb.r15 (by omega) n2
  unfold iLeaf0 at ha
  unfold iLeaf1 at hbb
  unfold iLeaf2 at hc
  ok_split ha with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  ok_split hbb with b0 b1
  ok_split hc with c0 c1 c2 c3 c4 c5 c6 c7
  refine walk_thenW hp hfe hwf ⟨by simp only [a0, Stop.RetOk], by simp only [b0, Stop.RetOk],
    by simp only [c0, Stop.RetOk], trivial⟩
    ⟨wF hpre rfl a10 (by decide), written_none (beq_iff_eq.mp hbm), written_none c7, trivial⟩ hpc hm
    ⟨fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨_, hcd, _⟩ => ?_,
      fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · -- Past `len`: a zero element.
    rw [a1] at hcd
    have hge : H m ≤ rOf m i + j := by
      have := CondsOk.of_mem hcd (c := cH) (b := true) (by simp)
      rw [hH] at this
      exact of_decide_eq_true this
    have hz : ∀ o, o + 8 ≤ 328 → loadSym a.S.mem 0 o 8 = .lit 0 →
        word st'.data.dmem (F m + BitVec.ofNat 64 o) = 0 := fun o ho h => by
      rw [hm'.word hwf (r := 0) (sz := 328) (by rw [a2]; rfl) rfl ho, h]
      rfl
    have hww := hm'.sameOutside_range hwf a9 (r := 0) (sz := 328) (lo := 8 + 16 * j) (hi := 24 + 16 * j) rfl
      (hpre.kNw.mono (by omega)) (by simp)
    rw [show 24 + 16 * j - (8 + 16 * j) = 16 by omega] at hww
    refine ⟨?_, Body.next hpre hb hj (fun q hq => kreg hm' a6 hq) ((hm'.regs .rsp _ a3).trans (eval_ptr rfl 120))
      ?_ ?_ hww (hm'.kept hwf) hm'.df ?_ ?_⟩
    · rw [a0] at hpc'
      rw [show st'.pc = _ from hpc']
      unfold nx
      split <;> rename_i h <;> simp only [show (j + 1 = 8) = (j = 7) by simp, h] <;> rfl
    · rw [hm'.regs .r13 _ a5]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      rw [hb.r13, addN]
    · rw [hm'.regs .r12 _ a4]
      show BitVec.ofNat 64 (16 * j + 16) = _
      rw [show 16 * j + 16 = 16 * (j + 1) by omega]
    · rw [hz _ (by omega) a7]
      simp only [eLo, show ¬(rOf m i + j < H m) by omega, ↓reduceIte]
    · rw [hz _ (by omega) a8]
      simp only [eHi, show ¬(rOf m i + j < H m) by omega, ↓reduceIte]
  · -- The bounds trap: excluded.
    rw [b1] at hcd
    exfalso
    have hlt : rOf m i + j < H m := by
      have := CondsOk.of_mem hcd (c := cH) (b := false) (by simp)
      rw [hH] at this
      exact Nat.lt_of_not_le (of_decide_eq_false this)
    have hbd := hpre.bnd i hb.ge hb.lt j hj hlt
    unfold idx at hbd
    have := CondsOk.of_mem hcd (c := cB) (b := true) (by simp)
    rw [cB_eval hb.rax hb.rdx hb.r13 hl hbx (by omega) n3] at this
    have := of_decide_eq_true this
    omega
  · -- Past both tests.
    rw [c1] at hcd
    have hlt : rOf m i + j < H m := by
      have := CondsOk.of_mem hcd (c := cH) (b := false) (by simp)
      rw [hH] at this
      exact Nat.lt_of_not_le (of_decide_eq_false this)
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf c7
    have hk' : ∀ q ∈ .r13 :: kI, st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq => kreg hm' c6 hq
    rw [c0] at hpc'
    refine ⟨hpc', hj, ⟨hb.ge, hb.lt, hb.j8, (hk' .rcx (by simp [kI])).trans hb.rcx,
      (hk' .r8 (by simp [kI])).trans hb.r8, (hk' .r10 (by simp [kI])).trans hb.r10,
      (hk' .r11 (by simp [kI])).trans hb.r11, (hk' .rbx (by simp [kI])).trans hb.rbx,
      (hk' .rdi (by simp [kI])).trans hb.rdi, (hk' .rsi (by simp [kI])).trans hb.rsi,
      (hm'.regs .rsp _ c3).trans (eval_ptr rfl 120), (hk' .rax (by simp [kI])).trans hb.rax,
      (hk' .rdx (by simp [kI])).trans hb.rdx, (hk' .r15 (by simp [kI])).trans hb.r15,
      (hk' .r14 (by simp [kI])).trans hb.r14, (hk' .r13 (by simp [kI])).trans hb.r13,
      (hm'.regs .r12 _ c4).trans rfl, ?_, fun t h1 h2 => hd ▸ hb.done t h1 h2, hd ▸ hb.frame,
      fun t ht => hd ▸ hb.scr t ht⟩, hlt, ?_⟩
    · exact ⟨fun p hp => hd ▸ hb.cf.words p hp, hm'.df.trans hb.cf.df, hd ▸ hb.cf.kept⟩
    · rw [hm'.regs .rbp _ c5, idxS_eval hb.rax hb.rdx hb.r13 hl]
      rfl

/-- **Element `j` owned**: the source element into slot `j`, the next turn. -/
theorem mStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hM : Mid k m i j st) : Eventually (wstep (Wt m)) (Inner k m i (j + 1)) st := by
  obtain ⟨hpc, hj, hb, hlt, hbp⟩ := hM
  obtain ⟨a, hfe, ha⟩ := wJ_some hj
  have hid := hpre.bnd i hb.ge hb.lt j hj hlt
  have hle := hb.lt
  have hk : Mapped st.data.dmem (F m) 328 := hpre.kMap.of_kept hb.cf.kept
  have s0 := hpre.sNw
  have sK := hpre.sK
  have k0 := hpre.kNw
  unfold NoWrap at s0 k0
  unfold Apart at sK
  obtain ⟨A, hAd⟩ : ∃ A, A = srcP m + BitVec.ofNat 64 (16 * idx m i j) := ⟨_, rfl⟩
  have hA : A.toNat = (srcP m).toNat + 16 * idx m i j := by rw [hAd]; exact toNat_add_ofNat _ _ (by omega)
  have hsm : Mapped st.data.dmem A 16 := hAd ▸ (hpre.sMap.shift (by omega)).of_kept hb.cf.kept
  have hsn : NoWrap A 16 := hAd ▸ hpre.sNw.shift (by omega) (by omega)
  let E := Env.ofMachine st.data [(F m, 328), (A, 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hk, hpre.kNw⟩, ⟨hsm, hsn⟩] [sK, hA, hid, s0]
  have hal : BinOp.apply .add .W64 (st.data.regs.get64 .r11)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4)) = A := by
    have hidn : idx m i j < 2 ^ 64 := by omega
    rw [hb.r11, hbp, shl_ofNat _ (by decide), hAd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidn,
      show idx m i j * 2 ^ 4 = 16 * idx m i j by omega]
    rfl
  have hm : Match E (SJ j) st.data := by
    match_with using [SJ] [hb.rsp, hb.r12] []
    show _ = E.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := A) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hal
  have hw0 : word st.data.dmem A = eLo m i j := by
    rw [hAd, keepA hpre (by omega) hb.frame hpre.sNw hpre.oS.symm hpre.sK (o := 16 * idx m i j) (by omega)]
    simp only [eLo, hlt, ↓reduceIte]
  have hw8 : word st.data.dmem (A + BitVec.ofNat 64 8) = eHi m i j := by
    rw [hAd, BitVec.add_assoc, ← BitVec.ofNat_add,
      keepA hpre (by omega) hb.frame hpre.sNw hpre.oS.symm hpre.sK (o := 16 * idx m i j + 8) (by omega)]
    simp only [eHi, hlt, ↓reduceIte]
  unfold jLeaf at ha
  ok_split ha with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  refine walk_thenW hp hfe hwf ⟨by simp only [a0, Stop.RetOk], trivial⟩ ⟨wF hpre rfl a10 (by decide), trivial⟩
    hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hww := hm'.sameOutside_range hwf a9 (r := 0) (sz := 328) (lo := 8 + 16 * j) (hi := 24 + 16 * j) rfl
    (hpre.kNw.mono (by omega)) (by simp)
  rw [show 24 + 16 * j - (8 + 16 * j) = 16 by omega] at hww
  have hwd : ∀ o, o + 8 ≤ 328 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym a.S.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 328) (by rw [a2]; rfl) rfl ho
  refine ⟨?_, Body.next hpre hb hj (fun q hq => kreg hm' a6 hq) ((hm'.regs .rsp _ a3).trans (eval_ptr rfl 120))
    ?_ ?_ hww (hm'.kept hwf) hm'.df ?_ ?_⟩
  · rw [a0] at hpc'
    rw [show st'.pc = _ from hpc']
    unfold nx
    split <;> rename_i h <;> simp only [show (j + 1 = 8) = (j = 7) by simp, h] <;> rfl
  · rw [hm'.regs .r13 _ a5]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
    rw [hb.r13, addN]
  · rw [hm'.regs .r12 _ a4]
    show BitVec.ofNat 64 (16 * j + 16) = _
    rw [show 16 * j + 16 = 16 * (j + 1) by omega]
  · rw [hwd _ (by omega), a7, ← hw0]
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hsm (by decide), BitVec.add_zero]
  · rw [hwd _ (by omega), a8, ← hw8]
    exact load_eq (r := 1) rfl hsm (by decide)

/-- **A chunk's elements**: from element `j`'s turn to the copy. -/
theorem innerLoopW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hI : Inner k m i j st) : Eventually (wstep (Wt m)) (Inner k m i 8) st := by
  refine Sym.loop (Q := Inner k m i 8) (fun n st => ∃ j, n = 8 - j ∧ Inner k m i j st)
    (fun n st ⟨j, hn, hI⟩ => ?_) ⟨j, rfl, hI⟩
  by_cases h8 : j = 8
  · subst h8
    exact .done _ (.inl hI)
  · have hj8 : j < 8 := by have := hI.2.j8; omega
    refine Eventually.bindW (iStepW hp hpre hj8 st hI) fun st1 h1 => ?_
    rcases h1 with h1 | h1
    · exact .done _ (.inr ⟨8 - (j + 1), by omega, j + 1, rfl, h1⟩)
    · exact Eventually.monoW (mStepW hp hpre st1 h1) fun st2 h2 => .inr ⟨8 - (j + 1), by omega, j + 1, rfl, h2⟩

end

end

end X86.Pilot.NC32
