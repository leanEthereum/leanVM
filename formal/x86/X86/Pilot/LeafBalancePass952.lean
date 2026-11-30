module

public import X86.Pilot.LeafBalancePassDefs
public import X86.Pilot.LeafBalancePW
public import X86.Pilot.LeavesVec
public import X86.Pilot.LeafBalanceRootPushKit
public import X86.Sym.Gf2

/-!
# `prove_balance`: the chunk and `r`'s splat (952 to 979)

Walk `wV`: the chunk (`chS`, `crate::chunk` of R12) at frame 648, and on `r`'s flag (frame 8's low bit) its tag byte
at 1408 and with `r` its splat (`spV`, the halves at 104 and 64 alternating) at 1440. `step952`: `P952` to `P979`;
`r952`: `R952` from the setup's rest (`S979`) and the round's rest after the pass's `dispatch` (`R1095`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-! ## The walk's values -/

theorem chS_eval [Labels] {E : Env} {n : Nat} (hr : E.regs .r12 = BitVec.ofNat 64 n) (hn : n < 2 ^ 60) :
    chS.eval E = BitVec.ofNat 64 (chunkN n) := by
  simp only [chS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hr, BitVec.ult,
    BitVec.toNat_ofNat]
  unfold chunkN
  apply BitVec.eq_of_toNat_eq
  by_cases h1 : n < 1024
  · by_cases h0 : n = 0
    · subst h0; decide
    · simp [h1, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), show ¬ n < 1 by omega]
      omega
  · simp [h1, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem chunkN_le (n : Nat) : 1 ≤ chunkN n ∧ chunkN n ≤ 1023 := by
  unfold chunkN; split <;> omega

theorem bz_eval {x : BitVec 64} (hx : x.toNat < 2 ^ 58) : BinOp.apply .bzhi .W64 x (BitVec.ofNat 64 58) = x := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show (low Width.W8 (BitVec.ofNat 64 58)).toNat = 58 from rfl]
  simp only [show (58 < Width.W64.bits) = True from by decide, ite_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 58 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem tag_eval [Labels] (E : Env) : byteOf (tagS.eval E) 0 = 1 := by
  simp only [tagS, Sym.eval, UnOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  rfl

theorem spl_eval [Labels] (E : Env) {k : Nat} (hk : k < 4) :
    (Sym.vlane spV k).eval E = if k % 2 = 0 then E.load 0 136 8 else E.load 0 96 8 :=
  LeavesVec.spW_eval E (.load 0 136 8) (.load 0 96 8) hk

/-- The walks' test of a frame byte's low bit. -/
theorem byteBit [Labels] (E : Env) {o mu : Nat} (hmu : E.load 0 o 1 = BitVec.ofNat 64 (mu % 256)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 o 1) (.lit 1)) (.lit 0)).eval E = decide (mu % 2 = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hmu]
  simp only [low, ext, Width.bits]
  have : ((BitVec.ofNat 64 (mu % 256)).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).toNat = mu % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.and_one_is_mod]
    omega
  generalize (BitVec.setWidth 8 (BitVec.ofNat 64 (mu % 256)) &&& BitVec.setWidth 8 1#64) = X at this ⊢
  have e : BitVec.setWidth 8 (BitVec.setWidth 64 X) = X := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := X.isLt
    omega
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    rw [h] at this
    simp at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [this, h]
    rfl

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- The walk's test of `r`'s flag (byte 0 of frame 8). -/
theorem rByte (hK : 32 ≤ K) (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {r : Option V}
    (hw : (word st.data.dmem (fa m 8) &&& 1#64) = (if r.isSome then 1#64 else 0#64))
    {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} (hR : R[0]? = some (b0 m, 2400)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 40 1) (.lit 1)) (.lit 0)).eval (Env.ofMachine st.data R vars ret) =
      !r.isSome := by
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  obtain ⟨m8, -⟩ := part_ok fM fN (Kept.refl _) (b := fa m 8) (n := 8)
    (by rw [fa_toNat hpre (by decide), (b0_toNat hpre hK).1]; omega)
    (by rw [fa_toNat hpre (by decide), (b0_toNat hpre hK).1]; omega)
  have hl : (Env.ofMachine st.data R vars ret).load 0 40 1 =
      BitVec.ofNat 64 ((word st.data.dmem (fa m 8)).toNat % 2 ^ 64 % 256) := by
    rw [load_eqN (r := 0) hR fM (by decide), b0_off m (by decide)]
    exact wordN1_mod m8 (Nat.mod_lt _ (by decide)) (by
      apply BitVec.eq_of_toNat_eq; have := (word st.data.dmem (fa m 8)).isLt
      simp only [BitVec.toNat_ofNat]; omega)
  rw [byteBit _ hl]
  have h2 : (word st.data.dmem (fa m 8)).toNat % 2 = if r.isSome then 1 else 0 := by
    have := congrArg BitVec.toNat hw
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
    rw [this]; cases r.isSome <;> rfl
  have h4 : (word st.data.dmem (fa m 8)).toNat % 2 ^ 64 % 2 = (word st.data.dmem (fa m 8)).toNat % 2 := by
    rw [Nat.mod_eq_of_lt (word st.data.dmem (fa m 8)).isLt]
  rw [h4, h2]
  cases r.isSome <;> rfl

/-- **`P979` from the walk's end**: the frame written in the chunk's word, the tag and the splat. -/
theorem fin979 (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (h : P952 C I k K m al be point ls lam j r L chi st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 680, 688), (0, 1440, 1441), (0, 1472, 1600)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (hpc1 : st1.pc = Host.addrOf (k + 979)) (hax : reg st1.data .rax = BitVec.ofNat 64 (chunkN (grps L 3)))
    (h14 : reg st1.data .r14 = fa m 160) (h13 : reg st1.data .r13 = fa m 864)
    (h648 : word st1.data.dmem (fa m 648) = BitVec.ofNat 64 (chunkN (grps L 3)))
    (htag : st1.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0))
    (hspl : ∀ x, r = some x → ∀ e < 8, word st1.data.dmem (fa m (1440 + 16 * e)) = FieldPowers.lo x ∧
      word st1.data.dmem (fa m (1448 + 16 * e)) = FieldPowers.hi x) :
    P979 C I k K m al be point ls lam j r L chi st1 := by
  have hown := h.own
  rw [List.append_assoc] at hown
  obtain ⟨hrc1, hrcE, hown1, hagL⟩ := frameStep hK hpre h.rc hown (by decide) (by decide) hf1 hk1 hrsp1 hrbp1 hdf1
  have hagZ : ∀ r ∈ spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j),
      Ag st.data.dmem st1.data.dmem r.1 r.2 ∧ (r.2 ≠ 0 → live st1.data.dmem r.1 = live st.data.dmem r.1) :=
    fun r hr => hagL r (List.mem_append_right _ hr)
  obtain ⟨kws, keq, keqB, ksp⟩ := keepQ (qag_fw hK hpre hf1 (by decide)) hagZ h.ws h.eq
    (fun _ hr => List.mem_append_right _ hr) (fun t' ht' => (h.sp t' ht').1)
    (fun t' ht' => List.mem_append_left _ (List.mem_map.mpr ⟨t', List.mem_range.mpr ht', rfl⟩))
  have hspE : spBlks st1.data.dmem m = spBlks st.data.dmem m := by
    unfold spBlks
    exact List.map_congr_left fun t' ht' => (ksp t' (List.mem_range.mp ht')).2.2
  refine ⟨hpc1, hrc1, hax, h14, h13, fun p hp => ?_, htag, hspl, keq,
    fun t' ht' => ⟨(ksp t' ht').1, (ksp t' ht').2.1.trans (h.sp t' ht').2⟩, ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact kws p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact h648
  · rw [hrcE, hspE, keqB, List.append_assoc]
    exact hown1

/-- **The chunk and `r`'s splat** (952 to 979). -/
theorem step952 (hK : 32 ≤ K) (hp : Placed code k) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st : MachineState} (h : P952 C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (P979 C I k K m al be point ls lam j r L chi) st := by
  have hrc := h.rc
  have hbd := hrc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S0 st.data := by match_with using [S0] [hrsp] [hal]
  have lw : ∀ o, 32 ≤ o → o + 8 ≤ 2400 → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h2, b0_off m h1]
  have hreg0 : E.regions[0]? = some (b0 m, 2400) := rfl
  have hg : grps L 3 < 2 ^ 60 := by
    have := grps_le L (t := 3) fun t' ht' => by have := rows_len hrc ht'; omega
    omega
  have hch := chS_eval (E := E) h.r12 hg
  have hcl := chunkN_le (grps L 3)
  have hbz : (Sym.bin .bzhi .W64 chS (.lit 58)).eval E = BitVec.ofNat 64 (chunkN (grps L 3)) := by
    show BinOp.apply .bzhi .W64 (chS.eval E) (BitVec.ofNat 64 58) = _
    rw [hch]; exact bz_eval (by rw [BitVec.toNat_ofNat]; omega)
  have hrb := rByte hK hpre hbd hrc.rv.1 (R := [(b0 m, 2400)]) (vars := fun _ => 0) (ret := 0) rfl
  have hf8 : fa m 1408 = b0 m + BitVec.ofNat 64 1440 := by
    rw [show (1440 : Nat) = 32 + 1408 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, b0_add]; rfl
  ok_split wV_S0 with k0 ax0 sp0 r130 r140 l0 rg0 t0 ww0
  ok_split wV_S1 with k1 ax1 sp1 r131 r141 l1 rg1 t1 ln1 ww1
  walk_open hp wV hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `r` none
    have hr : r = none := by
      have e : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 40 1) (.lit 1)) (.lit 0)).eval E = true := hc1.1
      rw [hrb] at e
      cases hr : r <;> simp_all
    have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wV.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    have hb := hm1.mem 0 (b0 m) 2400 hreg0 1440 (by decide)
    rw [memByte_eq hwf hreg0 (by decide)] at hb
    have hy := hm1.byteOf_loadSym hwf (r := 0) (o := 1440) (n := 1) hreg0 (by decide) (by decide)
      (t := 0) (by decide)
    rw [t0] at hy
    refine .done _ (fin979 hK hpre h (frR hm1 hwf ww0 (r := 0) rfl rfl) (hm1.kept hwf) (hsp1.trans (b0_add m))
      (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df hpc1 ((reg_of hm1 ax0).trans hch)
      ((reg_of hm1 r140).trans ((eval_ptr hreg0 192).trans (b0_off m (by decide))))
      ((reg_of hm1 r130).trans ((eval_ptr hreg0 896).trans (b0_off m (by decide))))
      (by have := wR 680 (by decide) (by decide); rw [l0] at this; exact this.trans hbz) ?_ ?_)
    · rw [hf8, hb, ← hy, hr]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Sym.eval]
      rfl
    · intro x hx; rw [hr] at hx; exact absurd hx (by simp)
  · -- `r` some
    have hr : r.isSome = true := by
      have e : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 40 1) (.lit 1)) (.lit 0)).eval E = false := hc1.1
      rw [hrb] at e
      simpa using e
    have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wV.S1.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg1]; rfl) rfl h2
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    have hb := hm1.mem 0 (b0 m) 2400 hreg0 1440 (by decide)
    rw [memByte_eq hwf hreg0 (by decide)] at hb
    have hy := hm1.byteOf_loadSym hwf (r := 0) (o := 1440) (n := 1) hreg0 (by decide) (by decide)
      (t := 0) (by decide)
    rw [t1, tag_eval] at hy
    have hlane : ∀ i < 16, word st1.data.dmem (fa m (1440 + 8 * i)) =
        if i % 2 = 0 then word st.data.dmem (fa m 104) else word st.data.dmem (fa m 64) := fun i hi => by
      have e1 := wR (1472 + 8 * i) (by omega) (by omega)
      have e2 := beq_iff_eq.mp (List.all_eq_true.mp (show lanesOk wV.S1 = true from ln1) i (List.mem_range.mpr hi))
      rw [show 1472 + 8 * i - 32 = 1440 + 8 * i by omega, e2, spl_eval E (by omega),
        show i % 4 % 2 = i % 2 by omega] at e1
      rw [e1]
      split
      · exact lw 136 (by decide) (by decide)
      · exact lw 96 (by decide) (by decide)
    refine .done _ (fin979 hK hpre h (frR hm1 hwf ww1 (r := 0) rfl rfl) (hm1.kept hwf) (hsp1.trans (b0_add m))
      (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df hpc1 ((reg_of hm1 ax1).trans hch)
      ((reg_of hm1 r141).trans ((eval_ptr hreg0 192).trans (b0_off m (by decide))))
      ((reg_of hm1 r131).trans ((eval_ptr hreg0 896).trans (b0_off m (by decide))))
      (by have := wR 680 (by decide) (by decide); rw [l1] at this; exact this.trans hbz) ?_ ?_)
    · rw [hf8, hb, ← hy, hr]; rfl
    · intro x hx e he
      obtain ⟨v1, v2⟩ := hrc.rv.2 x hx
      have a := hlane (2 * e) (by omega)
      have b := hlane (2 * e + 1) (by omega)
      rw [show 1440 + 8 * (2 * e) = 1440 + 16 * e by omega] at a
      rw [show 1440 + 8 * (2 * e + 1) = 1448 + 16 * e by omega] at b
      simp only [show 2 * e % 2 = 0 by omega, ↓reduceIte] at a
      simp only [show ¬((2 * e + 1) % 2 = 0) by omega, ↓reduceIte] at b
      exact ⟨a.trans v1, b.trans v2⟩

/-- **The rest of a round after the spare buffers** from the setup and the rest after the pass's `dispatch`. -/
theorem r952 {Kc Kg D : Nat} (hK : 32 ≤ K) (h979 : S979 C I k K Kc Kg D) (h1095 : R1095 C I k K Kc Kg D) :
    R952 C I k K Kc Kg D :=
  fun hp hc m hpre al be point ls lam j r L chi _ h =>
    (step952 hK hp hpre h).bind fun st1 h1 =>
      (h979 hp hc m hpre al be point ls lam j r L chi st1 h1).bind fun st2 ⟨p, h2⟩ =>
        h1095 hp hc m hpre al be point ls lam j r L chi p st2 h2

end

end

end X86.Pilot.LeafBalanceRound
