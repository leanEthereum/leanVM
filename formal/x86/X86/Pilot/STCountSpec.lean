module

public import X86.Pilot.STKAt
public import X86.Pilot.STCountWalks
public import X86.Pilot.GPow
public import X86.Code.F.Field_g_pow_4c6df8db
public import X86.Code.F.Push_e369d0fd

/-!
# `Hints::push_count`: the model, the contract

`push_count(&mut self, name: &str, n: usize)` (`crates/aggregation/src/hints.rs`): `self.push(name, vec![count(n)])`,
`count(n) = F128::from(g_pow(n))` (`cells.rs`), `g_pow(n) = isa::g_pow(n as u32)`. The binary: `malloc(16)` (a trap on
null), `g_pow(n)` (`Field_g_pow`), the block set to `[g_pow(n), 0]`, the entry's header `{1, p, 1}` written at
`R 80 m + 16`, `Hints::push` called.

`cntW d n`: `g_pow(n)` read from `d`'s tables, as `GPow.gpowM`. `GT`: the tables data memory, apart from the stack and
the registry. `Pre.pu`: `Hints::push`'s precondition at every machine it may be called in (`KC`).
-/

namespace X86.Pilot.STCount

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STKAt

@[expose] public section

def nOf (m : MachineData) : BitVec 64 := reg m .rcx

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(40, reg m .rbx), (48, reg m .r12), (56, reg m .r13), (64, reg m .r14), (72, reg m .r15),
    (80, word m.dmem (rspOf m))]

def pushL : Label := X86.Code.F.Push_e369d0fd.sym
def gpL : Label := X86.Code.F.Field_g_pow_4c6df8db.sym

section
variable [XHostV]

/-- `g_pow(n)` read from `d`'s tables (`GPow.gpowM`). -/
def cntW (d : DataMem) (n : BitVec 64) : BitVec 64 :=
  if n.toNat % 2 ^ 32 / 65536 = 0 then word d (GPow.loT + BitVec.ofNat 64 (8 * (n.toNat % 2 ^ 32)))
  else XmulXAt.mulF64 (word d (GPow.loT + BitVec.ofNat 64 (8 * (n.toNat % 2 ^ 32 % 65536))))
    (word d (GPow.hiT + BitVec.ofNat 64 (8 * (n.toNat % 2 ^ 32 / 65536))))

theorem gpowM_eq (m : MachineData) : GPow.gpowM m = cntW m.dmem (reg m .rdi) := rfl

omit [XHostV] in
theorem tw {d d' : DataMem} {t : BitVec 64} (h : ∀ i < 524288, d'.get? (t + BitVec.ofNat 64 i) =
    d.get? (t + BitVec.ofNat 64 i)) {j : Nat} (hj : j < 65536) :
    word d' (t + BitVec.ofNat 64 (8 * j)) = word d (t + BitVec.ofNat 64 (8 * j)) :=
  word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

theorem cntW_congr {d d' : DataMem} (n : BitVec 64)
    (hl : ∀ i < 524288, d'.get? (GPow.loT + BitVec.ofNat 64 i) = d.get? (GPow.loT + BitVec.ofNat 64 i))
    (hh : ∀ i < 524288, d'.get? (GPow.hiT + BitVec.ofNat 64 i) = d.get? (GPow.hiT + BitVec.ofNat 64 i)) :
    cntW d' n = cntW d n := by
  unfold cntW
  have he : n.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  by_cases hc : n.toNat % 2 ^ 32 / 65536 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    exact tw hl (by omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc), tw hl (by omega),
      tw hh (by omega)]

variable [AllocModel]

/-- `g_pow`'s tables (window `W K m`): data memory, not wrapping, apart from each other, the window and the registry;
the matrix's bytes `GPow.mBytes`. -/
structure GT (K : Nat) (m : MachineData) : Prop where
  lM : Mapped m.dmem GPow.loT 524288
  lN : NoWrap GPow.loT 524288
  hM : Mapped m.dmem GPow.hiT 524288
  hN : NoWrap GPow.hiT 524288
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  mN : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W K m) (stack + K + 8)
  hW : Apart GPow.hiT 524288 (W K m) (stack + K + 8)
  mW : Apart GPow.mT 8 (W K m) (stack + K + 8)
  lG : Apart GPow.loT 524288 base size
  hG : Apart GPow.hiT 524288 base size
  mG : Apart GPow.mT 8 base size

/-- The machines `Hints::push` is called in: the block holding `[g_pow(n), 0]`. -/
def KC (m m1 : MachineData) (p : BitVec 64) : Prop := KAt 80 16 m m1 p (cntW m.dmem (nOf m)) 0

/-- **`push_count`'s precondition**: the stack (`Stk 408`: the frame, `Hints::push`'s 328 bytes), aligned as at a
call; `g_pow`'s tables; the hints far from the stack; `Hints::push`'s precondition at every machine it may be called
in. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk (80 + 328) m
  al : (rspOf m).toNat % 16 = 8
  gt : GT (80 + 328) m
  far : HFar (80 + 328) m
  pu : ∀ m1 p, KC m m1 p → STPush.Pre m1

/-- **`push_count`'s postcondition**: `Hints::push`'s from a machine it may be called in, data memory as it left it,
the callee-saved registers and DF the entry's. -/
def Post (m m' : MachineData) : Prop :=
  ∃ m1 p mP, KC m m1 p ∧ STPush.PostF m1 mP ∧ SameOutside mP.dmem m'.dmem (fun _ => False) ∧
    (∀ q, calleeSaved q = true → reg m' q = reg m q) ∧ m'.df = m.df

end

end

end X86.Pilot.STCount
