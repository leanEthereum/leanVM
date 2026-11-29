module

public import X86.Pilot.NC32Model

/-!
# `New_call_32`'s element turns

One turn per element `j < 8` of a chunk, by the walks `wI j` and `wJ j`: past `len` a zero element; else the bounds
test (its trap excluded by the precondition), then the source element into the scratch.
-/

namespace X86.Pilot.NC32

open X86 X86.Sym X86.Cfg X86.Code.F.New_call_32 X86.Pilot.NC32Walks

@[expose] public section

theorem kreg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem ofNat_toNat64 (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

theorem shl_ofNat (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat * 2 ^ k) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
    simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

/-- `r + j` against `len`. -/
theorem cH_eval [Labels] {E : Env} {r j h : Nat} (hdx : E.regs .rdx = BitVec.ofNat 64 r)
    (h13 : E.regs .r13 = BitVec.ofNat 64 j) (h15 : E.regs .r15 = BitVec.ofNat 64 h) (hb : r + j < 2 ^ 64)
    (hh : h < 2 ^ 64) : cH.eval E = decide (h ≤ r + j) := by
  simp only [cH, SBool.eval, Sym.eval, hdx, h13, h15, addN]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hh]
  by_cases hc : h ≤ r + j
  · simp [hc]
  · simp [hc, Nat.lt_of_not_le hc]

/-- The source index. -/
theorem idxS_eval [Labels] {E : Env} {q r j n : Nat} (hax : E.regs .rax = BitVec.ofNat 64 q)
    (hdx : E.regs .rdx = BitVec.ofNat 64 r) (h13 : E.regs .r13 = BitVec.ofNat 64 j)
    (hl : E.load 1 0 8 = BitVec.ofNat 64 n) : idxS.eval E = BitVec.ofNat 64 ((r + j) * n + q) := by
  show BinOp.apply .add .W64 (E.regs .rax) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.regs .rdx)
    (E.regs .r13)) (E.load 1 0 8)) = _
  rw [hax, hdx, h13, hl, addN, mulN, addN, Nat.add_comm]

/-- The source index against `v.len()`. -/
theorem cB_eval [Labels] {E : Env} {q r j n s : Nat} (hax : E.regs .rax = BitVec.ofNat 64 q)
    (hdx : E.regs .rdx = BitVec.ofNat 64 r) (h13 : E.regs .r13 = BitVec.ofNat 64 j)
    (hl : E.load 1 0 8 = BitVec.ofNat 64 n) (hbx : E.regs .rbx = BitVec.ofNat 64 s) (hlt : (r + j) * n + q < 2 ^ 64)
    (hs : s < 2 ^ 64) : cB.eval E = decide (s ≤ (r + j) * n + q) := by
  have hi := idxS_eval hax hdx h13 hl
  simp only [cB, SBool.eval, Sym.eval]
  rw [hi, hbx]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hs]
  by_cases hc : s ≤ (r + j) * n + q
  · simp [hc]
  · simp [hc, Nat.lt_of_not_le hc]

/-- A byte of slot `j` is a byte of the scratch and of the stack below the return address. -/
theorem scr_in {B p : BitVec 64} (hnw : NoWrap B 328) {j : Nat} (hj : j < 8)
    (h : InRange (B + BitVec.ofNat 64 (8 + 16 * j)) 16 p) :
    InRange (B + BitVec.ofNat 64 8) 128 p ∧ InRange B 320 p := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  refine ⟨?_, ?_⟩
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [inRange_iff (by omega)]
    omega

/-- A scratch word outside slot `j`, kept. -/
theorem scr_keep {B : BitVec 64} (hnw : NoWrap B 328) {d d' : DataMem} {j : Nat} (hj : j < 8)
    (hf : SameOutside d d' (InRange (B + BitVec.ofNat 64 (8 + 16 * j)) 16)) {o : Nat}
    (ho : o + 8 ≤ 8 + 16 * j ∨ 24 + 16 * j ≤ o) (ho2 : o + 8 ≤ 328) :
    word d' (B + BitVec.ofNat 64 o) = word d (B + BitVec.ofNat 64 o) := by
  unfold NoWrap at hnw
  refine hf.word fun b hb hin => ?_
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- A chunk of the range keeps its words through writes to the stack. -/
theorem row_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (F m) 320)) {t : Nat}
    (h1 : sOf m ≤ t) (h2 : t < eOf m) (h : RowOk d m t) : RowOk d' m t := by
  have hw : ∀ o, o + 8 ≤ 128 → word d' (rowA m t + BitVec.ofNat 64 o) = word d (rowA m t + BitVec.ofNat 64 o) := by
    intro o ho
    refine hf.word fun b hb => ?_
    rw [row_eq h1, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact not_inRange_of_apart (hpre.oK.mono (Nat.le_refl _) (by omega)) hpre.oNw (hpre.kNw.mono (by omega))
      (by omega)
  intro u hu
  rw [hw _ (by omega), hw _ (by omega)]
  exact h u hu

/-- **One element's turn done**: from `Body` at `j`, a state keeping the turn's registers, `j + 1` in R13 and
`16 (j + 1)` in R12, and only slot `j` of the stack written, with element `j`. -/
theorem Body.next {m : MachineData} (hpre : Pre m) {i j : Nat} {d d' : MachineData} (hb : Body m i j d) (hj : j < 8)
    (hk : ∀ q ∈ kI, d'.regs.get64 q = d.regs.get64 q) (hsp : rspOf d' = F m + BitVec.ofNat 64 120)
    (h13 : d'.regs.get64 .r13 = BitVec.ofNat 64 (j + 1)) (h12 : d'.regs.get64 .r12 = BitVec.ofNat 64 (16 * (j + 1)))
    (hf : SameOutside d.dmem d'.dmem (InRange (F m + BitVec.ofNat 64 (8 + 16 * j)) 16)) (hkp : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df) (hlo : word d'.dmem (F m + BitVec.ofNat 64 (8 + 16 * j)) = eLo m i j)
    (hhi : word d'.dmem (F m + BitVec.ofNat 64 (16 + 16 * j)) = eHi m i j) : Body m i (j + 1) d' := by
  have hF : SameOutside d.dmem d'.dmem (InRange (F m) 320) := hf.mono fun p h => (scr_in hpre.kNw hj h).2
  refine ⟨hb.ge, hb.lt, by omega, (hk .rcx (by simp [kI])).trans hb.rcx, (hk .r8 (by simp [kI])).trans hb.r8,
    (hk .r10 (by simp [kI])).trans hb.r10, (hk .r11 (by simp [kI])).trans hb.r11,
    (hk .rbx (by simp [kI])).trans hb.rbx, (hk .rdi (by simp [kI])).trans hb.rdi,
    (hk .rsi (by simp [kI])).trans hb.rsi, hsp, (hk .rax (by simp [kI])).trans hb.rax,
    (hk .rdx (by simp [kI])).trans hb.rdx, (hk .r15 (by simp [kI])).trans hb.r15,
    (hk .r14 (by simp [kI])).trans hb.r14, h13, h12, ?_, fun t h1 h2 => row_keep hpre hF h1 (by have := hb.lt; omega)
    (hb.done t h1 h2), (hb.frame.trans hF).mono fun p h => h.elim id Or.inr, fun t ht => ?_⟩
  · refine hb.cf.keep (hf.mono fun p h => (scr_in hpre.kNw hj h).1) ?_ hdf hkp
    exact words_off (ws := ws m) (lo := 8) (n := 128) hpre.kNw rfl (by decide)
  · rcases Nat.lt_or_ge t j with h | h
    · rw [scr_keep hpre.kNw hj hf (by omega) (by omega), scr_keep hpre.kNw hj hf (by omega) (by omega)]
      exact hb.scr t h
    · obtain rfl : t = j := by omega
      exact ⟨hlo, hhi⟩

/-- The numbers a turn reads. -/
theorem nums {m : MachineData} (hpre : Pre m) {i : Nat} (h2 : i < eOf m) :
    rOf m i + 8 < 2 ^ 64 ∧ H m < 2 ^ 64 ∧ sLen m < 2 ^ 64 := by
  have hb := hpre.big
  have hr : rOf m i ≤ 8 * i := Nat.mod_le _ _
  exact ⟨by omega, (word m.dmem (hP m)).isLt, (cw m 24).isLt⟩

section
variable [Host]

/-- **Element `j`'s turn**: a zero element and the next turn, or past both tests. -/
theorem iStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (hj : j < 8)
    (st : MachineState) (hI : Inner k m i j st) :
    Eventually (step1 Host.exe) (fun st' => Inner k m i (j + 1) st' ∨ Mid k m i j st') st := by
  obtain ⟨hpc, hb⟩ := hI
  simp only [show ¬(j = 8) by omega, ↓reduceIte] at hpc
  obtain ⟨a, b, c, hfe, ha, hbb, hc⟩ := wI_some hj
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
  refine walk_then hp hfe hwf ⟨by simp only [a0, Stop.RetOk], by simp only [b0, Stop.RetOk],
    by simp only [c0, Stop.RetOk], trivial⟩ hpc hm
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

end

end

end X86.Pilot.NC32
