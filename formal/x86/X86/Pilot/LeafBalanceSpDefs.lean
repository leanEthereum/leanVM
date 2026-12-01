module

public import X86.Pilot.LeafBalanceRoundKit

/-!
# `prove_balance`: the spare buffers' loop (911 to 911 or 952), its cuts

Tree `t`'s turn sizes its spare buffer for the pass: `need = ((rows.len() >> 1) + 127) & -128` (`need_eq`: the
model's `spLen`), the buffer truncated when long enough, else a fresh block (`__rust_alloc`, the `filled` dispatch,
the old block freed). `SpF t`: the turn done (all but the pc), which gives `P911 (t + 1)` or the loop's exit `P952`.
`M934 t p`: back from the `filled` dispatch, the fresh block `p` owned besides the old one; `M938 t p`: the old block
gone, the header not yet written.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Code.F.Leaf_prove_balance_bdf7219a (code)

@[expose] public section

/-! ## The length a pass needs -/

theorem and_mask {n : Nat} (hn : n < 2 ^ 59) : n &&& (2 ^ 59 - 128) = 128 * (n / 128) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : 2 ^ 59 - 128 = (2 ^ 52 - 1) <<< 7 := by decide
  have e2 : 128 * (n / 128) = (n >>> 7) <<< 7 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.testBit_and, e1, e2, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight]
  by_cases h : 7 ≤ i
  · have e3 : 7 + (i - 7) = i := by omega
    rw [e3]
    by_cases h2 : i < 59
    · simp [h, show i - 7 < 52 by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h, this]
  · simp [h]

theorem nextMul_128 (x : Nat) : nextMul x 128 = 128 * ((x + 127) / 128) := by
  unfold nextMul
  split <;> omega

/-- **The length a pass needs**, as the binary computes it from the rows' length. -/
theorem need_eq {x : BitVec 64} (hx : x.toNat < 2 ^ 59) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 127) (BinOp.apply .shr .W64 x
      (BitVec.ofNat 64 1))) (BitVec.ofNat 64 (2 ^ 59 - 128)) = BitVec.ofNat 64 (nextMul (x.toNat / 2) 128) := by
  have hs : (x.ushiftRight 1).toNat = x.toNat / 2 := by
    show (x >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 127 + x.ushiftRight 1) &&& BitVec.ofNat 64 (2 ^ 59 - 128)).toNat =
    (BitVec.ofNat 64 (nextMul (x.toNat / 2) 128)).toNat
  rw [nextMul_128, BitVec.toNat_and, BitVec.toNat_add, hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 127) (by decide), Nat.mod_eq_of_lt (a := 2 ^ 59 - 128) (by decide),
    Nat.mod_eq_of_lt (a := 127 + x.toNat / 2) (by omega), Nat.add_comm 127, and_mask (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- `(need >> 6) + groups` on 64 bits. -/
theorem grp_eq {a b : Nat} (ha : a < 2 ^ 60) (hb : b < 2 ^ 60) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (b + a / 64) := by
  have hs : ((BitVec.ofNat 64 a).ushiftRight 6).toNat = a / 64 := by
    show (BitVec.ofNat 64 a >>> 6).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a).ushiftRight 6 + BitVec.ofNat 64 b).toNat = (BitVec.ofNat 64 (b + a / 64)).toNat
  rw [BitVec.toNat_add, hs, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega)]
  omega

theorem grps_succ (L : LSt) (t : Nat) : grps L (t + 1) = grps L t + spLen L t / 64 := by
  simp [grps, List.range_succ, List.map_append, List.sum_append]

theorem spLen_le (L : LSt) (t : Nat) : spLen L t ≤ (L.rows.getD t []).length / 2 + 127 := by
  unfold spLen; rw [nextMul_128]; omega

theorem grps_le (L : LSt) {t : Nat} (h : ∀ t' < t, (L.rows.getD t' []).length < 2 ^ 59) :
    grps L t ≤ t * 2 ^ 53 := by
  induction t with
  | zero => simp [grps]
  | succ t ih =>
    rw [grps_succ]
    have := ih fun t' ht' => h t' (by omega)
    have := spLen_le L t
    have := h t (by omega)
    rw [Nat.succ_mul]
    omega

/-! ## The cuts -/

section
variable [XHostV] [AllocModel]

/-- The spare buffers but tree `t`'s. -/
def spOth (d : DataMem) (m : MachineData) (t : Nat) : List (BitVec 64 × Nat) :=
  ((List.range 3).filter (· ≠ t)).map fun t' => blkR d (fa m (544 + 24 * t')) 16

/-- The frame words the loop keeps: `j`, `chi`'s pointer, `eq`'s reference, the span. -/
def spWs (d : DataMem) (m : MachineData) (point : List V) (j : Nat) : List (Nat × BitVec 64) :=
  [(16, BitVec.ofNat 64 j), (56, ptrAt d (fa m 376)), (632, eqRef m point j), (640, 32#64)]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **The loop's exit** (952): the three spare buffers sized for the pass, R12 their groups. -/
structure P952 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 952)
  rc : RC C I K m al be point ls lam j r L chi st
  r12 : reg st.data .r12 = BitVec.ofNat 64 (grps L 3)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t'
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++ spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))

/-- **Tree `t`'s turn done**, but the pc. -/
structure SpF (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (t : Nat) (st : MachineState) : Prop where
  rc : RC C I K m al be point ls lam j r L chi st
  r13 : reg st.data .r13 = BitVec.ofNat 64 (184 + 24 * t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (grps L (t + 1))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    (t' ≤ t → lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t')
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++ spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))

/-- **Back from the `filled` dispatch** of tree `t`: the fresh block `p` of the length needed owned besides the
old one, which is shorter. -/
structure M934 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (t : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 934)
  rc : RC C I K m al be point ls lam j r L chi st
  lt : t < 3
  r13 : reg st.data .r13 = BitVec.ofNat 64 (160 + 24 * t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (grps L t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (spLen L t)
  r15 : reg st.data .r15 = p
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    (t' < t → lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t')
  own : Own K m st.data.dmem ((p, 16 * spLen L t) :: (rcBlks st.data.dmem m ++ spBlks st.data.dmem m ++
    eqBlks st.data.dmem m (eqOf point j)))
  p0 : p ≠ 0
  pos : 0 < spLen L t
  big : 16 * spLen L t < 2 ^ 63
  pG : Apart p (16 * spLen L t) base size

/-- **Tree `t`'s old block gone**: the fresh one owned, the header not yet written. -/
structure M938 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (t : Nat) (p : BitVec 64) (st : MachineState) :
    Prop where
  rc : RC C I K m al be point ls lam j r L chi st
  lt : t < 3
  r13 : reg st.data .r13 = BitVec.ofNat 64 (160 + 24 * t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (grps L t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (spLen L t)
  r15 : reg st.data .r15 = p
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j)
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, t' ≠ t → VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    (t' < t → lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t')
  own : Own K m st.data.dmem ((p, 16 * spLen L t) :: (rcBlks st.data.dmem m ++ spOth st.data.dmem m t ++
    eqBlks st.data.dmem m (eqOf point j)))
  p0 : p ≠ 0
  pos : 0 < spLen L t
  big : 16 * spLen L t < 2 ^ 63
  pG : Apart p (16 * spLen L t) base size

variable {C I k K}

/-- **The next tree's turn.** -/
theorem SpF.next {m : MachineData} {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {t : Nat} {st : MachineState}
    (h : SpF C I K m al be point ls lam j r L chi t st) (ht : t < 2) (hpc : st.pc = Host.addrOf (k + 911)) :
    P911 C I k K m al be point ls lam j r L chi (t + 1) st :=
  ⟨hpc, h.rc, by omega, by rw [h.r13]; congr 1; omega, h.r12, h.r14, h.ws, h.eq,
    fun t' ht' => ⟨(h.sp t' ht').1, fun hl => (h.sp t' ht').2 (by omega)⟩, h.own⟩

/-- **The loop's exit** after the last tree. -/
theorem SpF.last {m : MachineData} {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))}
    {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {st : MachineState}
    (h : SpF C I K m al be point ls lam j r L chi 2 st) (hpc : st.pc = Host.addrOf (k + 952)) :
    P952 C I k K m al be point ls lam j r L chi st :=
  ⟨hpc, h.rc, h.r12, h.r14, h.ws, h.eq, fun t' ht' => ⟨(h.sp t' ht').1, (h.sp t' ht').2 (by omega)⟩, h.own⟩

end

end

end X86.Pilot.LeafBalanceRound
