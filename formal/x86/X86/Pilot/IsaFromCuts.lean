module

public import X86.Pilot.IsaFromDefs
public import X86.Pilot.IsaFromWalks

/-!
# `Program::from`: the cuts, and the contract from its steps

The cuts: the instruction loop's head at `pc` (`AtH`, directive 28), the `g_pow` loop's head at exponent `i` (`AtG`,
127), the store loop's head at column `j` (`AtS`, 159: tuple slot `j - 2` next), the IV loop's head at word `w` (`AtV`,
219). What the first phase keeps is `M1`: the caller's words (`ws1`), `stacked`'s block `P` (fresh, in the registry)
holding `cur`, every byte outside the stack, the registry and the bytes that were not data memory, the registry's
entries at the entry's data memory. The IV phase keeps `ByteVecKit.Mid` over the machine `vm m d2` (the entry's
registers, the memory `d2` before `malloc(9)`), where `stacked` is complete (`M1` at `d2`).

`Steps` states the five steps (the entry to the first head, an arm, a `g_pow` turn, a store, an IV turn);
`spec_of_steps` assembles the contract from them by the loops' measures.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

section
variable [XHostV]

/-- Instruction `pc` and its `encode` parts. -/
def opM (m : MachineData) (pc : Nat) : Op := opAt m.dmem (opA m pc)
def cntM (m : MachineData) (pc : Nat) : Nat := (parts (opM m pc)).2.1
def expM (m : MachineData) (pc s : Nat) : Nat := (parts (opM m pc)).1.getD s 0
def wdM (m : MachineData) (pc q : Nat) : BitVec 64 := (parts (opM m pc)).2.2.getD q 0
def tupM (m : MachineData) (pc : Nat) : List (BitVec 64) := tupleAt m.dmem (gpD m.dmem) (progP m) pc

/-- `stacked` with instructions `< pc` stored and slots `< 3 + w` of instruction `pc`. -/
def curF (m : MachineData) (pc w i : Nat) : BitVec 64 :=
  if i % nOf m < pc ∨ (i % nOf m = pc ∧ i / nOf m < 3 + w) then stv m.dmem (gpD m.dmem) (progP m) (nOf m) i else 0

end

/-- The machine `m` with `d`'s memory and DF. -/
def vm (m d : MachineData) : MachineData := { m with dmem := d.dmem, df := d.df }

/-- The pushes and the return address, from region 0. -/
def pushW (m : MachineData) : List (Nat × BitVec 64) :=
  [(408, reg m .rbx), (416, reg m .r12), (424, reg m .r13), (432, reg m .r14), (440, reg m .r15), (448, reg m .rbp),
    (456, word m.dmem (rspOf m))]

/-- `stacked`'s header. -/
def hdrW (m : MachineData) (P : BitVec 64) : List (Nat × BitVec 64) :=
  [(256, BitVec.ofNat 64 (16 * nOf m)), (264, P), (272, BitVec.ofNat 64 (16 * nOf m))]

/-- The first phase's words: `out`, `compiled`, `prog`'s end, `stacked`'s header. -/
def ws1 (m : MachineData) (P : BitVec 64) : List (Nat × BitVec 64) :=
  pushW m ++ [(72, outOf m), (120, compOf m), (128, opA m (nOf m))] ++ hdrW m P

/-- The IV phase's words: `out`, the IV's place, `compiled`, `stacked`'s header. -/
def ws2 (m : MachineData) (P : BitVec 64) : List (Nat × BitVec 64) :=
  pushW m ++ [(64, outOf m + BitVec.ofNat 64 128), (72, outOf m), (120, compOf m)] ++ hdrW m P

section
variable [AllocModel]

/-- What may change: the stack below the return address, the registry, the bytes that were not data memory. -/
def Xk (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (K m) (stack + 1800) q ∨ InRange base size q ∨ m.dmem.get? q = none

/-- **What the first phase keeps**: the caller's words, `stacked`'s block `P` holding `cur`, the rest. -/
structure M1 (m : MachineData) (P : BitVec 64) (cur : Nat → BitVec 64) (d : MachineData) : Prop where
  cf : CallFrame m (B G m) (ws1 m P) d
  fr : SameOutside m.dmem d.dmem (Xk m)
  p0 : P ≠ 0
  fresh : Fresh m.dmem d.dmem P (128 * nOf m)
  lvP : live d.dmem P = some (128 * nOf m)
  cont : ∀ i < 16 * nOf m, word d.dmem (P + BitVec.ofNat 64 (8 * i)) = cur i
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q

variable [XHostV]

/-- **The instruction loop's head** (28) at instruction `pc`. -/
structure AtH (k : Nat) (m : MachineData) (P : BitVec 64) (pc : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 28)
  lt : pc < nOf m
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = opA m pc
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (3 * nOf m + pc)
  mid : M1 m P (curF m pc 0) st.data

/-- **The `g_pow` loop's head** (127) at exponent `i` of instruction `pc`: the exponents, the words, the words' slot,
the next instruction, the row and the tuple's first `i` powers in the frame. -/
structure AtG (k : Nat) (m : MachineData) (P : BitVec 64) (pc i : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 127)
  lt : pc < nOf m
  hi : i < cntM m pc
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = BitVec.ofNat 64 (cntM m pc)
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  el : ∀ s < cntM m pc, expM m pc s < 2 ^ 32
  ex : ∀ s < cntM m pc, wordN st.data.dmem (B G m + BitVec.ofNat 64 (84 + 4 * s)) 4 = BitVec.ofNat 64 (expM m pc s)
  wd : ∀ q < 4, word st.data.dmem (B G m + BitVec.ofNat 64 (wOff q)) = wdM m pc q
  dst : word st.data.dmem (B G m + BitVec.ofNat 64 48) = B G m + BitVec.ofNat 64 (144 + 8 * cntM m pc)
  nx : word st.data.dmem (B G m + BitVec.ofNat 64 64) = opA m (pc + 1)
  sv : word st.data.dmem (B G m + BitVec.ofNat 64 136) = BitVec.ofNat 64 (3 * nOf m + pc)
  tp : ∀ s < 13, word st.data.dmem (B G m + BitVec.ofNat 64 (144 + 8 * s)) =
    if s < i then gpD m.dmem (expM m pc s) else 0
  mid : M1 m P (curF m pc 0) st.data

/-- **The store loop's head** (159) at column `j` of instruction `pc` (slot `j - 2` next): the tuple's copy. -/
structure AtS (k : Nat) (m : MachineData) (P : BitVec 64) (pc j : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 159)
  lt : pc < nOf m
  j2 : 2 ≤ j
  j14 : j ≤ 14
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rax : reg st.data .rax = BitVec.ofNat 64 j
  rcx : reg st.data .rcx = BitVec.ofNat 64 (3 * nOf m + pc + (j - 2) * nOf m)
  rsi : reg st.data .rsi = BitVec.ofNat 64 (3 * nOf m + pc)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nOf m)
  r13 : reg st.data .r13 = opA m (pc + 1)
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  cp : ∀ s < 13, word st.data.dmem (B G m + BitVec.ofNat 64 (296 + 8 * s)) = (tupM m pc).getD s 0
  mid : M1 m P (curF m pc (j - 2)) st.data

/-- The IV's bytes after `w` words. -/
def ivB (m : MachineData) (w : Nat) : List UInt8 := tagB ++ ((stk m).take w).flatMap le8

/-- **The IV loop's head** (219) at word `w`: `stacked` complete at `d2`, the vector holding the tag and the first `w`
words' bytes, the registry's entries at `d2`'s data memory kept. -/
structure AtV (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (w : Nat) (st : MachineState) :
    Prop where
  ip : st.pc = Host.addrOf (k + 219)
  lt : w < 16 * nOf m
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * w)
  rbp : reg st.data .rbp = B G m + BitVec.ofNat 64 144
  r12 : reg st.data .r12 = B G m + BitVec.ofNat 64 280
  r13 : reg st.data .r13 = B G m + BitVec.ofNat 64 152
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (128 * nOf m)
  full : M1 m P (curF m (nOf m) 0) d2
  mid : Mid G (ws2 m P) (vm m d2) (ivB m w) st.data
  lv : ∀ q, (d2.dmem.get? q).isSome → live st.data.dmem q = live d2.dmem q

/-- **The steps**: the entry to the first head, an arm, a `g_pow` turn, a store, an IV turn. -/
structure Steps (k : Nat) : Prop where
  entry : ∀ m, Pre m → Eventually (stepX) (fun st => ∃ P, AtH k m P 0 st) ⟨m, Host.addrOf k⟩
  arm : ∀ m, Pre m → ∀ P pc st, AtH k m P pc st → Eventually (stepX) (AtG k m P pc 0) st
  gturn : ∀ m, Pre m → ∀ P pc i st, AtG k m P pc i st →
    Eventually (stepX) (fun st' => AtG k m P pc (i + 1) st' ∨ AtS k m P pc 2 st') st
  store : ∀ m, Pre m → ∀ P pc j st, AtS k m P pc j st → Eventually (stepX) (fun st' =>
    AtS k m P pc (j + 1) st' ∨ AtH k m P (pc + 1) st' ∨ ∃ d2, AtV k m P d2 0 st') st
  iv : ∀ m, Pre m → ∀ P d2 w st, AtV k m P d2 w st →
    Eventually (stepX) (fun st' => AtV k m P d2 (w + 1) st' ∨ Ret m st') st

omit [AllocModel] [XHostV] in
theorem cnt_le (m : MachineData) (pc : Nat) : cntM m pc ≤ 9 := by
  unfold cntM
  cases opM m pc <;> simp [parts]

/-- **The contract from the steps.** -/
theorem spec_of_steps {k : Nat} (hs : Steps k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  -- The `g_pow` loop: to the store loop's head.
  have hg : ∀ P pc i st, AtG k m P pc i st → Eventually (stepX) (AtS k m P pc 2) st := by
    intro P pc i st h
    refine loop (fun N st => ∃ i, N = 10 - i ∧ AtG k m P pc i st) (fun N st ⟨i, hN, hA⟩ => ?_) ⟨i, rfl, h⟩
    refine Eventually.mono (hs.gturn m hpre P pc i st hA) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.hi
      have := cnt_le m pc
      exact .inr ⟨10 - (i + 1), by omega, i + 1, rfl, h'⟩
    · exact .inl h'
  -- The store loop: to the next head or the IV's.
  have hS : ∀ P pc j st, AtS k m P pc j st → Eventually (stepX)
      (fun st' => AtH k m P (pc + 1) st' ∨ ∃ d2, AtV k m P d2 0 st') st := by
    intro P pc j st h
    refine loop (fun N st => ∃ j, N = 15 - j ∧ AtS k m P pc j st) (fun N st ⟨j, hN, hA⟩ => ?_) ⟨j, rfl, h⟩
    refine Eventually.mono (hs.store m hpre P pc j st hA) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.j14
      exact .inr ⟨15 - (j + 1), by omega, j + 1, rfl, h'⟩
    · exact .inl h'
  -- The instruction loop: to the IV's head.
  have hH : ∀ P pc st, AtH k m P pc st → Eventually (stepX) (fun st' => ∃ d2, AtV k m P d2 0 st') st := by
    intro P pc st h
    refine loop (fun N st => ∃ pc, N = nOf m - pc ∧ AtH k m P pc st) (fun N st ⟨pc, hN, hA⟩ => ?_)
      ⟨pc, rfl, h⟩
    refine Eventually.bind (hs.arm m hpre P pc st hA) fun st1 h1 => ?_
    refine Eventually.bind (hg P pc 0 st1 h1) fun st2 h2 => ?_
    refine Eventually.mono (hS P pc 2 st2 h2) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.lt
      have := hA.lt
      exact .inr ⟨nOf m - (pc + 1), by omega, pc + 1, rfl, h'⟩
    · exact .inl h'
  -- The IV loop: to the return.
  have hV : ∀ P d2 w st, AtV k m P d2 w st → Eventually (stepX) (Ret m) st := by
    intro P d2 w st h
    refine loop (fun N st => ∃ w, N = 16 * nOf m - w ∧ AtV k m P d2 w st) (fun N st ⟨w, hN, hA⟩ => ?_)
      ⟨w, rfl, h⟩
    refine Eventually.mono (hs.iv m hpre P d2 w st hA) fun st' h' => ?_
    rcases h' with h' | h'
    · have := h'.lt
      exact .inr ⟨16 * nOf m - (w + 1), by omega, w + 1, rfl, h'⟩
    · exact .inl h'
  refine Eventually.bind (hs.entry m hpre) fun st ⟨P, h0⟩ => ?_
  refine Eventually.bind (hH P 0 st h0) fun st' ⟨d2, hv⟩ => ?_
  exact hV P d2 0 st' hv

end

end

end X86.Pilot.IsaFrom
