module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser
import StackOffsetsX64.TextLookup

/-!
# The steps of the linked divides

The linked image runs `div` at three addresses outside the `stack_offsets` body. `divRows` lays them out as
Kraken directive rows `(pc, Sized Directive)`, each with its linked size:

| Address | Linked bytes | Row | Function | Path |
| --- | --- | --- | --- | --- |
| `0x400535` | `48 f7 f6` | `divq %rsi` | `__rust_alloc` | the upper half of `NEXT` nonzero |
| `0x40053e` | `f7 f6` | `divl %esi` | `__rust_alloc` | the upper half of `NEXT` zero |
| `0x400802` | `48 f7 f6` | `divq %rsi` | `drift::sort` | RDX:RAX set to `2^62` just before |

The rows of the functions around them are outside this module. Each lemma is stated for any executable that
holds, at the row's address, size-zero labels `labels` and then the row's directive
(`e.directivesAtAddress pc = labels.map (fun name => ⟨.label name, 0⟩) ++ [row]`, `[row]` for `labels = []`),
and reduces Kraken's step there to the row's directive, as `StackOffsetsX64.Body.bodyStep` does for the body.

Kraken's `div` divides the double-width dividend, EDX:EAX for `divl` and RDX:RAX for `divq`, by the source. A
zero divisor, or a quotient that does not fit in the operand width, raises `.divide_error`. Otherwise it writes
the quotient to EAX or RAX and the remainder to EDX or RDX, and leaves every status flag unconstrained
(`undefined`). Kraken's 32-bit register write zero-extends into the 64-bit register. Both manuals' DIV entries
give the same divide error, results and undefined flags: the AMD64 Architecture Programmer's Manual, Volume 3,
publication 24594 revision 3.37 (https://docs.amd.com/api/khub/documents/j44LvPXzuuXgM0WyHKQfeQ/content), and
the Intel 64 and IA-32 Architectures Software Developer's Manual, Volume 2A, order number 253666-093
(https://cdrdv2-public.intel.com/929353/253666-093-sdm-vol-2a.pdf).

`divlEsiStep` and `divqRsiStep` give the step of each form for a nonzero divisor whose quotient fits: the next
state, at `pc + size`, has the quotient in RAX, the remainder in RDX and each value of the status flags, with
the other registers and memory unchanged. `divlEsiFault` and `divqRsiFault` give the effect `.divide_error`,
after the instruction's execute request, for a zero divisor or a quotient that does not fit. The dividend and
divisor are `edxEax` and `esi` for `divl`, `rdxRax` and RSI for `divq`.

Three lemmas instantiate the step with the operands of each site:

- `allocatorDivlCursor` (`0x40053e`): with EDX zero, ESI nonzero and EAX a cursor `c`, RAX becomes `c / ESI` and
  RDX `c % ESI`.
- `allocatorDivqZeroHigh` (`0x400535`): with RDX zero and RSI nonzero, RAX becomes RAX / RSI and RDX RAX % RSI.
- `sortDivqPow62` (`0x400802`): with RAX `2^62`, RDX zero and RSI a positive `n`, RAX becomes `2^62 / n` and RDX
  `2^62 % n`.

No Lean theorem derives these rows from file bytes: the encoding replay (`replay/replay-div.sh`, which runs
`cli/DivEncodingReplay.lean`) checks that GNU as assembles each printed row to its linked bytes, and
`replay/check-image.py` checks those bytes in both linked images. These lemmas do not state that a run reaches
the sites with these operands.
-/

@[expose] public section

namespace StackOffsetsX64.DivSteps

/-- `div %esi`, two bytes: EDX:EAX divided by ESI. -/
def divlEsi : Kraken.Sized Directive := ⟨⸨dir| divl %esi⸩, 2⟩

/-- `div %rsi`, three bytes: RDX:RAX divided by RSI. -/
def divqRsi : Kraken.Sized Directive := ⟨⸨dir| divq %rsi⸩, 3⟩

/-- The three linked divide rows: `div %rsi` at `0x400535` and `div %esi` at `0x40053e` in `__rust_alloc`, and
`div %rsi` at `0x400802` in `drift::sort`. -/
def divRows : List (Int64 × Kraken.Sized Directive) :=
  [(0x400535, divqRsi), (0x40053e, divlEsi), (0x400802, divqRsi)]

/-- The dividend of `div %esi`: EDX:EAX, the low 32 bits of RDX above the low 32 bits of RAX. -/
def edxEax (regs : Reg64s) : Nat := regs.rdx.toNat % 2 ^ 32 * 2 ^ 32 + regs.rax.toNat % 2 ^ 32

/-- The divisor of `div %esi`: ESI, the low 32 bits of RSI. -/
def esi (regs : Reg64s) : Nat := regs.rsi.toNat % 2 ^ 32

/-- The dividend of `div %rsi`: RDX:RAX, RDX above RAX. -/
def rdxRax (regs : Reg64s) : Nat := regs.rdx.toNat * 2 ^ 64 + regs.rax.toNat

private theorem placedStep {e : Executable} {pc : Int64} {row : Kraken.Sized Directive} (labels : List Label)
    (placed : e.directivesAtAddress pc = labels.map (fun name => ⟨.label name, 0⟩) ++ [row]) (s : MachineData)
    (next : MachineState → Effects) :
    e.step ⟨s, pc⟩ next = @Directives.interp e.labels [row] s pc (fun pc s => next ⟨s, pc⟩) := by
  simp only [Executable.step, placed]
  exact @TextLookup.interp_labels_append e.labels labels [row] s pc _

private theorem toNat_get32 (regs : Reg64s) (r : Reg64) :
    (regs.get (.low r .W32)).toNat = (regs.get64 r).toNat % 2 ^ 32 := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]

private theorem get64 (regs : Reg64s) (r : Reg64) : regs.get (.low r .W64) = regs.get64 r := by
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.take, BitVec.drop, Width.bits]

private theorem beq_zero {w : Nat} (v : BitVec w) : (v == 0) = decide (v.toNat = 0) := by
  by_cases h : v.toNat = 0 <;> simp [h, ← BitVec.toNat_inj]

private theorem toNat_ofNat_bne (w q : Nat) : ((BitVec.ofNat w q).toNat != q) = decide (2 ^ w ≤ q) := by
  rw [BitVec.toNat_ofNat]
  by_cases h : q < 2 ^ w
  · simp [Nat.mod_eq_of_lt h, Nat.not_le.mpr h]
  · have : q % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
    simp only [Nat.not_lt.mp h, decide_true, bne_iff_ne, ne_eq]
    omega

private theorem setDiv32 (s : MachineData) (q r : Nat) :
    (s.setReg (.low .rax .W32) (BitVec.ofNat 32 q)).setReg (.low .rdx .W32) (BitVec.ofNat 32 r) =
      { s with regs := { s.regs with rax := .ofNat (q % 2 ^ 32), rdx := .ofNat (r % 2 ^ 32) } } := by
  have widen (n : Nat) : UInt64.ofBitVec ((BitVec.ofNat 32 n).setWidth 64) = .ofNat (n % 2 ^ 32) := by
    apply UInt64.toNat_inj.mp
    simp
  simp [MachineData.setReg, Reg64s.set, Reg64s.set64, widen]

private theorem divlInterp [Kraken.Labels] (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) :
    Directives.interp [divlEsi] s pc ret = .require_exec_access ⟨pc, pc + 2⟩ fun _ =>
      if (decide (esi s.regs = 0) || decide (2 ^ 32 ≤ edxEax s.regs / esi s.regs)) then .divide_error
      else .undefined fun status : StatusFlags => ret (pc + 2) { s with
        regs := { s.regs with rax := .ofNat (edxEax s.regs / esi s.regs % 2 ^ 32),
                              rdx := .ofNat (edxEax s.regs % esi s.regs % 2 ^ 32) }
        status } := by
  simp only [divlEsi, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, beq_zero, toNat_get32, toNat_ofNat_bne, Width.bits, setDiv32]
  rfl

private theorem divqInterp [Kraken.Labels] (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) :
    Directives.interp [divqRsi] s pc ret = .require_exec_access ⟨pc, pc + 3⟩ fun _ =>
      if (decide (s.regs.rsi.toNat = 0) || decide (2 ^ 64 ≤ rdxRax s.regs / s.regs.rsi.toNat)) then
        .divide_error
      else .undefined fun status : StatusFlags => ret (pc + 3) { s with
        regs := { s.regs with rax := .ofNat (rdxRax s.regs / s.regs.rsi.toNat),
                              rdx := .ofNat (rdxRax s.regs % s.regs.rsi.toNat) }
        status } := by
  have set64 (q r : Nat) :
      (s.setReg (.low .rax .W64) (BitVec.ofNat 64 q)).setReg (.low .rdx .W64) (BitVec.ofNat 64 r) =
        { s with regs := { s.regs with rax := .ofNat q, rdx := .ofNat r } } := rfl
  simp only [divqRsi, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    RegOrMem.interp, beq_zero, get64, toNat_ofNat_bne, Width.bits, set64]
  rfl

/-- The step of `div %esi` at `pc`, where `e` holds the size-zero labels `labels` and then `div %esi`, for a
nonzero ESI whose quotient of EDX:EAX fits in 32 bits. The step satisfies `post` exactly when `post` holds at
`pc + 2` with RAX the zero-extended quotient, RDX the zero-extended remainder, each value of the status flags,
and the other registers and memory unchanged. -/
theorem divlEsiStep {e : Executable} {pc : Int64} (labels : List Label)
    (placed : e.directivesAtAddress pc = labels.map (fun name => ⟨.label name, 0⟩) ++ [divlEsi])
    (s : MachineData) (nonzero : esi s.regs ≠ 0) (fits : edxEax s.regs / esi s.regs < 2 ^ 32)
    (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with
        regs := { s.regs with rax := .ofNat (edxEax s.regs / esi s.regs),
                              rdx := .ofNat (edxEax s.regs % esi s.regs) }
        status }, pc + 2⟩ := by
  have remainder : edxEax s.regs % esi s.regs < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero nonzero)) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  unfold step1
  rw [placedStep labels placed, @divlInterp e.labels]
  simp [Kraken.Effects.All, nonzero, Nat.not_le.mpr fits, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt remainder]

/-- The step of `div %esi` at `pc`, where `e` holds the size-zero labels `labels` and then `div %esi`, faults:
for a zero ESI, or a quotient of EDX:EAX by ESI that does not fit in 32 bits, the step's effect is
`.divide_error` after the instruction's execute request. -/
theorem divlEsiFault {e : Executable} {pc : Int64} (labels : List Label)
    (placed : e.directivesAtAddress pc = labels.map (fun name => ⟨.label name, 0⟩) ++ [divlEsi])
    (s : MachineData) (fault : esi s.regs = 0 ∨ 2 ^ 32 ≤ edxEax s.regs / esi s.regs)
    (next : MachineState → Effects) :
    e.step ⟨s, pc⟩ next = .require_exec_access ⟨pc, pc + 2⟩ fun _ => .divide_error := by
  rw [placedStep labels placed, @divlInterp e.labels]
  have : (decide (esi s.regs = 0) || decide (2 ^ 32 ≤ edxEax s.regs / esi s.regs)) = true := by
    simpa using fault
  simp only [this, ↓reduceIte]

/-- The step of `div %rsi` at `pc`, where `e` holds the size-zero labels `labels` and then `div %rsi`, for a
nonzero RSI whose quotient of RDX:RAX fits in 64 bits. The step satisfies `post` exactly when `post` holds at
`pc + 3` with RAX the quotient, RDX the remainder, each value of the status flags, and the other registers and
memory unchanged. -/
theorem divqRsiStep {e : Executable} {pc : Int64} (labels : List Label)
    (placed : e.directivesAtAddress pc = labels.map (fun name => ⟨.label name, 0⟩) ++ [divqRsi])
    (s : MachineData) (nonzero : s.regs.rsi.toNat ≠ 0) (fits : rdxRax s.regs / s.regs.rsi.toNat < 2 ^ 64)
    (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with
        regs := { s.regs with rax := .ofNat (rdxRax s.regs / s.regs.rsi.toNat),
                              rdx := .ofNat (rdxRax s.regs % s.regs.rsi.toNat) }
        status }, pc + 3⟩ := by
  unfold step1
  rw [placedStep labels placed, @divqInterp e.labels]
  simp [Kraken.Effects.All, nonzero, Nat.not_le.mpr fits]

/-- The step of `div %rsi` at `pc`, where `e` holds the size-zero labels `labels` and then `div %rsi`, faults:
for a zero RSI, or a quotient of RDX:RAX by RSI that does not fit in 64 bits, the step's effect is
`.divide_error` after the instruction's execute request. -/
theorem divqRsiFault {e : Executable} {pc : Int64} (labels : List Label)
    (placed : e.directivesAtAddress pc = labels.map (fun name => ⟨.label name, 0⟩) ++ [divqRsi])
    (s : MachineData) (fault : s.regs.rsi.toNat = 0 ∨ 2 ^ 64 ≤ rdxRax s.regs / s.regs.rsi.toNat)
    (next : MachineState → Effects) :
    e.step ⟨s, pc⟩ next = .require_exec_access ⟨pc, pc + 3⟩ fun _ => .divide_error := by
  rw [placedStep labels placed, @divqInterp e.labels]
  have : (decide (s.regs.rsi.toNat = 0) || decide (2 ^ 64 ≤ rdxRax s.regs / s.regs.rsi.toNat)) = true := by
    simpa using fault
  simp only [this, ↓reduceIte]

/-- The step of `div %esi` at `0x40053e` in `__rust_alloc`, after the size-zero labels `labels`, with EDX zero,
ESI nonzero and EAX a cursor `c`: the step satisfies `post` exactly when `post` holds at `0x400540` with RAX
`c / ESI`, RDX `c % ESI`, each value of the status flags, and the other registers and memory unchanged. -/
theorem allocatorDivlCursor {e : Executable} (labels : List Label)
    (placed : e.directivesAtAddress 0x40053e = labels.map (fun name => ⟨.label name, 0⟩) ++ [divlEsi])
    (s : MachineData) (cursor : Nat) (low : s.regs.rax.toNat % 2 ^ 32 = cursor)
    (high : s.regs.rdx.toNat % 2 ^ 32 = 0) (nonzero : esi s.regs ≠ 0) (post : MachineState → Prop) :
    step1 e ⟨s, 0x40053e⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with
        regs := { s.regs with rax := .ofNat (cursor / esi s.regs), rdx := .ofNat (cursor % esi s.regs) }
        status }, 0x400540⟩ := by
  have dividend : edxEax s.regs = cursor := by simp [edxEax, low, high]
  have fits : edxEax s.regs / esi s.regs < 2 ^ 32 :=
    dividend ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low ▸ Nat.mod_lt _ (by decide))
  rw [divlEsiStep labels placed s nonzero fits, dividend, show (0x40053e : Int64) + 2 = 0x400540 from rfl]

/-- The step of `div %rsi` at `0x400535` in `__rust_alloc`, after the size-zero labels `labels`, with RDX zero
and RSI nonzero: the step satisfies `post` exactly when `post` holds at `0x400538` with RAX the quotient
RAX / RSI, RDX the remainder RAX % RSI, each value of the status flags, and the other registers and memory
unchanged. -/
theorem allocatorDivqZeroHigh {e : Executable} (labels : List Label)
    (placed : e.directivesAtAddress 0x400535 = labels.map (fun name => ⟨.label name, 0⟩) ++ [divqRsi])
    (s : MachineData) (high : s.regs.rdx = 0) (nonzero : s.regs.rsi.toNat ≠ 0) (post : MachineState → Prop) :
    step1 e ⟨s, 0x400535⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with
        regs := { s.regs with rax := .ofNat (s.regs.rax.toNat / s.regs.rsi.toNat),
                              rdx := .ofNat (s.regs.rax.toNat % s.regs.rsi.toNat) }
        status }, 0x400538⟩ := by
  have dividend : rdxRax s.regs = s.regs.rax.toNat := by simp [rdxRax, high]
  have fits : rdxRax s.regs / s.regs.rsi.toNat < 2 ^ 64 :=
    dividend ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) s.regs.rax.toNat_lt
  rw [divqRsiStep labels placed s nonzero fits, dividend, show (0x400535 : Int64) + 3 = 0x400538 from rfl]

/-- The step of `div %rsi` at `0x400802` in `drift::sort`, after the size-zero labels `labels`, with RAX `2^62`,
RDX zero and RSI a positive `n`: the step satisfies `post` exactly when `post` holds at `0x400805` with RAX
`2^62 / n`, RDX `2^62 % n`, each value of the status flags, and the other registers and memory unchanged. -/
theorem sortDivqPow62 {e : Executable} (labels : List Label)
    (placed : e.directivesAtAddress 0x400802 = labels.map (fun name => ⟨.label name, 0⟩) ++ [divqRsi])
    (s : MachineData) (low : s.regs.rax = 0x4000000000000000) (high : s.regs.rdx = 0) (n : Nat)
    (divisor : s.regs.rsi.toNat = n) (positive : 1 ≤ n) (post : MachineState → Prop) :
    step1 e ⟨s, 0x400802⟩ post ↔ ∀ status : StatusFlags,
      post ⟨{ s with
        regs := { s.regs with rax := .ofNat (2 ^ 62 / n), rdx := .ofNat (2 ^ 62 % n) }
        status }, 0x400805⟩ := by
  have dividend : rdxRax s.regs = 2 ^ 62 := by simp [rdxRax, low, high]
  have fits : rdxRax s.regs / s.regs.rsi.toNat < 2 ^ 64 :=
    dividend ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [divqRsiStep labels placed s (by omega) fits, dividend, divisor,
    show (0x400802 : Int64) + 3 = 0x400805 from rfl]

end StackOffsetsX64.DivSteps
