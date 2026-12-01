module

public import X86.Spec.Frame
public import X86.Sym
public import X86.Sym.Facts
public import X86.Sym.String
public import X86.Sym.Jump
public import X86.Pilot.Memcpy
public import X86.Code.F.Memmove
public meta import X86.Code.F.Memmove
public meta import X86.Sym

/-!
# `memmove`'s contract

`memmove(dst, src, n)` (compiler_builtins, the program's own): the `n` bytes at RSI copied to RDI, which it returns in
RAX, the buffers possibly overlapping. Apart, it jumps to `memcpy`; overlapping with the destination below, `rep movsb`
forward; above, `rep movsb` backward under `std` (`rep_movsb_bw_ok`), then `cld`. The executor runs neither `std` nor
`cld` nor a `rep movsb` whose buffers overlap: the walks stop there and Kraken's semantics take the machine past.
-/

namespace X86.Pilot.Memmove

open X86.Sym

@[expose] public section

/-! ## `rep movsb` over overlapping buffers -/

/-- `rep movsb` forward copies a buffer to one starting at or below it. -/
theorem rep_loop_fw {m : MachineData} {s t : BitVec 64} {n : Nat} (hsm : Mapped m.dmem s n) (htm : Mapped m.dmem t n)
    (hsw : NoWrap s n) (htw : NoWrap t n) (hts : t.toNat ≤ s.toNat) (hn64 : n < 2 ^ 64) {post : MachineState → Prop}
    {next : MachineData → Effects} (hfin : ∀ d, Mid m s t n n d → (next d).All post) :
    ∀ c j d, Mid m s t n j d → j + c = n →
      (@MachineData.repeatString ⟨.W64⟩ movsbStep c d next).All post := by
  unfold NoWrap at *
  intro c
  induction c with
  | zero =>
    intro j d hM hjc
    obtain rfl : j = n := by omega
    exact hfin d hM
  | succ c ih =>
    intro j d hM hjc
    have hj : j < n := by omega
    show (movsbStep d (fun d' => @MachineData.repeatString ⟨.W64⟩ movsbStep c
      (@MachineData.stepString ⟨.W64⟩ d' .rcx (-1)) next)).All post
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsm j hj)
    have hsrc : d.dmem.get? (s + BitVec.ofNat 64 j) = some b := by
      rw [hM.frame _ (by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega), hb]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (htm j hj)
    have hdst : d.dmem.get? (t + BitVec.ofNat 64 j) = some y := by
      rw [hM.frame _ (by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega), hy]
    unfold movsbStep MachineData.load
    rw [Effects.All_require_read_access, stringPtr_eq, hM.rsi,
      show Mem.loadInt d.dmem (s + BitVec.ofNat 64 j) Width.W8.bytes = some (Int.ofBytes [b]) from
        loadInt_of_get? _ _ 1 (fun _ => b) fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hsrc]
    simp only
    unfold MachineData.store
    rw [Effects.All_require_write_access, stringPtr_eq, hM.rdi,
      show Mem.loadInt d.dmem (t + BitVec.ofNat 64 j) Width.W8.bytes = some (Int.ofBytes [y]) from
        loadInt_of_get? _ _ 1 (fun _ => y) fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hdst]
    simp only
    refine ih (j + 1) _ ?_ (by omega)
    have hst : ∀ q, (Mem.storeInt d.dmem (t + BitVec.ofNat 64 j) Width.W8.bytes
        (BitVec.ofInt 8 (Int.ofBytes [b])).toInt).get? q =
        if q = t + BitVec.ofNat 64 j then some b else d.dmem.get? q := fun q => by
      rw [get?_storeInt _ _ _ _ _ (by decide)]
      by_cases hq : q = t + BitVec.ofNat 64 j
      · subst hq
        simp only [BitVec.sub_self, BitVec.toNat_zero, show (0 : Nat) < Width.W8.bytes by decide, ↓reduceIte]
        have := byte_roundtrip b.toNat b.toNat_lt
        rwa [UInt8.ofNat_toNat] at this
      · have : ¬(q - (t + BitVec.ofNat 64 j)).toNat < Width.W8.bytes := fun h => hq (sub_toNat_lt_one.mp h)
        simp only [this, hq, ↓reduceIte]
    refine ⟨fun i hi => ?_, fun q hq => ?_, fun r h1 h2 h3 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [stepString_dmem]
      rw [hst]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, hb]
      · have hne : t + BitVec.ofNat 64 i ≠ t + BitVec.ofNat 64 j := fun h => by
          have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
          omega
        simp only [hne, ↓reduceIte]
        exact hM.copied i (by omega)
    · simp only [stepString_dmem]
      rw [hst]
      have hne : q ≠ t + BitVec.ofNat 64 j := fun h => hq (by
        subst h
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
      simp only [hne, ↓reduceIte]
      exact hM.frame q fun h => hq (h.mono (by omega))
    · simp only [get64_stepString, Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte]
      exact hM.regs r h1 h2 h3
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rcx, dec1 _ (by omega) (by omega)]
      congr 1
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rsi, inc1, BitVec.add_assoc, ← BitVec.ofNat_add]
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rdi, inc1, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact (steps_fields _ _ _ _ _ _ _ _).1.trans hM.status
    · exact (steps_fields _ _ _ _ _ _ _ _).2.1.trans hM.zmms
    · exact (steps_fields _ _ _ _ _ _ _ _).2.2.trans hM.df

/-- One byte of `rep movsb` under `std`. -/
def movsbStepB (d : MachineData) (next : MachineData → Effects) : Effects :=
  d.load (@MachineData.stringPtr ⟨.W64⟩ d .rsi) .W8 (fun v d =>
    d.store (@MachineData.stringPtr ⟨.W64⟩ d .rdi) v (fun d =>
      next (@MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩ d .rsi (-(Width.W8.bytes : Int))) .rdi
        (-(Width.W8.bytes : Int)))))

/-- After the top `j` of the `n` bytes, copied downward. -/
structure MidB (m : MachineData) (s t : BitVec 64) (n j : Nat) (d : MachineData) : Prop where
  copied : ∀ i < j, d.dmem.get? (t + BitVec.ofNat 64 (n - 1 - i)) = m.dmem.get? (s + BitVec.ofNat 64 (n - 1 - i))
  frame : SameOutside m.dmem d.dmem (InRange (t + BitVec.ofNat 64 (n - j)) j)
  regs : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → d.regs.get64 r = m.regs.get64 r
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (n - j)
  rsi : d.regs.get64 .rsi = s + BitVec.ofNat 64 n - BitVec.ofNat 64 (j + 1)
  rdi : d.regs.get64 .rdi = t + BitVec.ofNat 64 n - BitVec.ofNat 64 (j + 1)
  status : d.status = m.status
  zmms : d.zmms = m.zmms
  df : d.df = m.df

/-- What `rep movsb` under `std` leaves: the `n` bytes copied, RCX zero, the rest kept. -/
structure RepOutB (m : MachineData) (s t : BitVec 64) (n : Nat) (d : MachineData) : Prop where
  copied : ∀ i < n, d.dmem.get? (t + BitVec.ofNat 64 i) = m.dmem.get? (s + BitVec.ofNat 64 i)
  frame : SameOutside m.dmem d.dmem (InRange t n)
  regs : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → d.regs.get64 r = m.regs.get64 r
  df : d.df = m.df

theorem back_ptr (x : BitVec 64) {n j : Nat} (hj : j < n) :
    x + BitVec.ofNat 64 n - BitVec.ofNat 64 (j + 1) = x + BitVec.ofNat 64 (n - 1 - j) := by
  rw [show n = (n - 1 - j) + (j + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel,
    show n - 1 - j + (j + 1) - 1 - j = n - 1 - j by omega]

theorem back_step (x : BitVec 64) (j : Nat) :
    x - BitVec.ofNat 64 (j + 1) + BitVec.ofInt 64 (-(Width.W8.bytes : Int)) = x - BitVec.ofNat 64 (j + 1 + 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 (-(Width.W8.bytes : Int))).toNat = 2 ^ 64 - 1 from rfl]
  omega

/-- **The bytes of `rep movsb` under `std`, by induction on the count left**, the source below the destination. -/
theorem rep_loop_bw {m : MachineData} {s t : BitVec 64} {n : Nat} (hsm : Mapped m.dmem s n) (htm : Mapped m.dmem t n)
    (hsw : NoWrap s n) (htw : NoWrap t n) (hst : s.toNat < t.toNat) (hn64 : n < 2 ^ 64) {post : MachineState → Prop}
    {next : MachineData → Effects} (hfin : ∀ d, MidB m s t n n d → (next d).All post) :
    ∀ c j d, MidB m s t n j d → j + c = n →
      (@MachineData.repeatString ⟨.W64⟩ movsbStepB c d next).All post := by
  unfold NoWrap at *
  intro c
  induction c with
  | zero =>
    intro j d hM hjc
    obtain rfl : j = n := by omega
    exact hfin d hM
  | succ c ih =>
    intro j d hM hjc
    have hj : j < n := by omega
    show (movsbStepB d (fun d' => @MachineData.repeatString ⟨.W64⟩ movsbStepB c
      (@MachineData.stepString ⟨.W64⟩ d' .rcx (-1)) next)).All post
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsm (n - 1 - j) (by omega))
    have hsrc : d.dmem.get? (s + BitVec.ofNat 64 (n - 1 - j)) = some b := by
      rw [hM.frame _ (by
        rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega), hb]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (htm (n - 1 - j) (by omega))
    have hdst : d.dmem.get? (t + BitVec.ofNat 64 (n - 1 - j)) = some y := by
      rw [hM.frame _ (by
        rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega), hy]
    unfold movsbStepB MachineData.load
    rw [Effects.All_require_read_access, stringPtr_eq, hM.rsi, back_ptr _ hj,
      show Mem.loadInt d.dmem (s + BitVec.ofNat 64 (n - 1 - j)) Width.W8.bytes = some (Int.ofBytes [b]) from
        loadInt_of_get? _ _ 1 (fun _ => b) fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hsrc]
    simp only
    unfold MachineData.store
    rw [Effects.All_require_write_access, stringPtr_eq, hM.rdi, back_ptr _ hj,
      show Mem.loadInt d.dmem (t + BitVec.ofNat 64 (n - 1 - j)) Width.W8.bytes = some (Int.ofBytes [y]) from
        loadInt_of_get? _ _ 1 (fun _ => y) fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hdst]
    simp only
    refine ih (j + 1) _ ?_ (by omega)
    have hst' : ∀ q, (Mem.storeInt d.dmem (t + BitVec.ofNat 64 (n - 1 - j)) Width.W8.bytes
        (BitVec.ofInt 8 (Int.ofBytes [b])).toInt).get? q =
        if q = t + BitVec.ofNat 64 (n - 1 - j) then some b else d.dmem.get? q := fun q => by
      rw [get?_storeInt _ _ _ _ _ (by decide)]
      by_cases hq : q = t + BitVec.ofNat 64 (n - 1 - j)
      · subst hq
        simp only [BitVec.sub_self, BitVec.toNat_zero, show (0 : Nat) < Width.W8.bytes by decide, ↓reduceIte]
        have := byte_roundtrip b.toNat b.toNat_lt
        rwa [UInt8.ofNat_toNat] at this
      · have : ¬(q - (t + BitVec.ofNat 64 (n - 1 - j))).toNat < Width.W8.bytes := fun h =>
          hq (sub_toNat_lt_one.mp h)
        simp only [this, hq, ↓reduceIte]
    refine ⟨fun i hi => ?_, fun q hq => ?_, fun r h1 h2 h3 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [stepString_dmem]
      rw [hst']
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, hb]
      · have hne : t + BitVec.ofNat 64 (n - 1 - i) ≠ t + BitVec.ofNat 64 (n - 1 - j) := fun h => by
          have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
          omega
        simp only [hne, ↓reduceIte]
        exact hM.copied i (by omega)
    · simp only [stepString_dmem]
      rw [hst']
      have hne : q ≠ t + BitVec.ofNat 64 (n - 1 - j) := fun h => hq (by
        subst h
        rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
      simp only [hne, ↓reduceIte]
      refine hM.frame q fun h => hq ?_
      rw [inRange_add_iff (by omega)] at h ⊢
      omega
    · simp only [get64_stepString, Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte]
      exact hM.regs r h1 h2 h3
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rcx, dec1 _ (by omega) (by omega)]
      congr 1
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rsi, back_step]
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rdi, back_step]
    · exact (steps_fields _ _ _ _ _ _ _ _).1.trans hM.status
    · exact (steps_fields _ _ _ _ _ _ _ _).2.1.trans hM.zmms
    · exact (steps_fields _ _ _ _ _ _ _ _).2.2.trans hM.df

section
variable [XHostV]

/-- **`rep movsb` forward, the destination at or below the source.** -/
theorem rep_movsb_fw_ok {k : Nat} {p : Program} (hdp : (movsbD :: p).IsInfixAt Host.prog k) {m : MachineData}
    (hdf : m.df = false) {s t : BitVec 64} {n : Nat} (hs : m.regs.get64 .rsi = s) (ht : m.regs.get64 .rdi = t)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (hsm : Mapped m.dmem s n)
    (htm : Mapped m.dmem t n) (hsw : NoWrap s n) (htw : NoWrap t n) (hts : t.toNat ≤ s.toNat) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 1) ∧ RepOut m s t n st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.movs true) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  unfold MachineData.repString
  simp only [get_low64, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hW : (Width.W64 == Width.W32) = false := rfl
  simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine rep_loop_fw (j := 0) (next := fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (post := fun st => st.pc = Host.addrOf (k + 1) ∧ RepOut m s t n st.data) hsm htm hsw htw hts hn64
    (fun d hM => ⟨rfl, hM.copied, hM.frame, hM.regs, ?_, hM.rsi, hM.rdi, hM.status, hM.zmms, hM.df⟩) n m
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, fun _ _ _ _ => rfl,
    by rw [hn, Nat.sub_zero], by rw [hs, BitVec.add_zero], by rw [ht, BitVec.add_zero], rfl, rfl, rfl⟩ (by omega)
  (rw [hM.rcx, Nat.sub_self]) <;> rfl

/-- **`rep movsb` under `std`**: RSI and RDI at the buffers' last bytes, the source below the destination. -/
theorem rep_movsb_bw_ok {k : Nat} {p : Program} (hdp : (movsbD :: p).IsInfixAt Host.prog k) {m : MachineData}
    (hdf : m.df = true) {s t : BitVec 64} {n : Nat} (hs : m.regs.get64 .rsi = s + BitVec.ofNat 64 n - BitVec.ofNat 64 1)
    (ht : m.regs.get64 .rdi = t + BitVec.ofNat 64 n - BitVec.ofNat 64 1)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (hsm : Mapped m.dmem s n)
    (htm : Mapped m.dmem t n) (hsw : NoWrap s n) (htw : NoWrap t n) (hst : s.toNat < t.toNat) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 1) ∧ RepOutB m s t n st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.movs true) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [hdf, ↓reduceIte]
  unfold MachineData.repString
  simp only [get_low64, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hW : (Width.W64 == Width.W32) = false := rfl
  simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine rep_loop_bw (j := 0) (next := fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (post := fun st => st.pc = Host.addrOf (k + 1) ∧ RepOutB m s t n st.data) hsm htm hsw htw hst hn64
    (fun d hM => ⟨rfl, fun i hi => ?_, ?_, hM.regs, hM.df⟩) n m
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, fun _ _ _ _ => rfl,
    by rw [hn, Nat.sub_zero], hs, ht, rfl, rfl, rfl⟩ (by omega)
  · have h := hM.copied (n - 1 - i) (by omega)
    rwa [show n - 1 - (n - 1 - i) = i by omega] at h
  · have h := hM.frame
    rwa [Nat.sub_self, BitVec.add_zero] at h

/-- `std`. -/
def stdD : Directive := .instr (.regular .W64 .W64 .std)
/-- `cld`. -/
def cldD : Directive := .instr (.regular .W64 .W64 .cld)

/-- **`std` sets the direction flag.** -/
theorem std_ok {k : Nat} {p : Program} (hdp : (stdD :: p).IsInfixAt Host.prog k) (m : MachineData) :
    Eventually (stepX) (fun st => st = ⟨{ m with df := true }, Host.addrOf (k + 1)⟩) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  exact rfl

/-- **`cld` clears it.** -/
theorem cld_ok {k : Nat} {p : Program} (hdp : (cldD :: p).IsInfixAt Host.prog k) (m : MachineData) :
    Eventually (stepX) (fun st => st = ⟨{ m with df := false }, Host.addrOf (k + 1)⟩) ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  exact rfl

/-! ## The contract -/

open X86.Code.F.Memmove
open Memcpy (dst src len zone zone_add)

/-- The red zone and the return address (region 0). -/
def SA : SState := init [48] [(.rsp, .ptr 0 40)]

-- To the forward copy, the backward copy, or `memcpy`.
sym_walk wA := run code jumps [20, 27] 0 SA
-- After `cld`.
sym_walk wB := run code jumps [] 23 SA
-- After the forward copy.
sym_walk wC := run code jumps [] 28 SA

omit [XHostV] in
theorem wA_ok : (wA.S0.reg .rax == some (.reg .rdi) && wA.S0.reg .rcx == some (.reg .rdx) &&
    wA.S0.reg .rsi == some (.reg .rsi) && wA.S0.reg .rdi == some (.reg .rdi) && wA.S0.reg .rsp == some (.ptr 0 40) &&
    csOk wA.S0 && wA.S0.mem == [] &&
    wA.S1.reg .rax == some (.reg .rdi) && wA.S1.reg .rcx == some (.reg .rdx) &&
    wA.S1.reg .rsi == some (.bin .sub .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi)) (.lit 1)) &&
    wA.S1.reg .rdi == some (.bin .sub .W64 (.bin .add .W64 (.reg .rdi) (.reg .rdx)) (.lit 1)) &&
    wA.S1.reg .rsp == some (.ptr 0 40) && csOk wA.S1 && wA.S1.mem == [] &&
    wA.S2.reg .rdi == some (.reg .rdi) && wA.S2.reg .rsi == some (.reg .rsi) && wA.S2.reg .rdx == some (.reg .rdx) &&
    wA.S2.reg .rsp == some (.ptr 0 40) && csOk wA.S2 && wA.S2.mem == []) = true := by decide +kernel

omit [XHostV] in
theorem wB_ok : (wB.S0.reg .rax == some (.reg .rax) && wB.S0.reg .rsp == some (.ptr 0 48) && csOk wB.S0 &&
    wB.S0.mem == []) = true := by decide +kernel
omit [XHostV] in
theorem wC_ok : (wC.S0.reg .rax == some (.reg .rax) && wC.S0.reg .rsp == some (.ptr 0 48) && csOk wC.S0 &&
    wC.S0.mem == []) = true := by decide +kernel

/-- `src + n ≤ dst`, as the binary tests it. -/
def c1S : SBool := (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi)) (.reg .rdi)).or
  (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.reg .rsi)) (.reg .rdi))
/-- `dst + n ≤ src`. -/
def c2S : SBool := (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rdx) (.reg .rdi)) (.reg .rsi)).or
  (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.reg .rdi)) (.reg .rsi))
/-- Neither: the buffers overlap. -/
def ovS : SBool := .cmp .eq .W8 (.bin .or .W8
  (.bin .merge .W8 (.bin .add .W64 (.reg .rdx) (.reg .rsi)) (.ite c1S (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.bin .add .W64 (.reg .rdx) (.reg .rdi)) (.ite c2S (.lit 1) (.lit 0)))) (.lit 0)
/-- `dst ≤ src`. -/
def c3S : SBool := (SBool.cmp .ult .W64 (.reg .rdi) (.reg .rsi)).or (SBool.cmp .eq .W64 (.reg .rdi) (.reg .rsi))

omit [XHostV] in
theorem setbe_or (x y : BitVec 64) (b1 b2 : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x (if b1 then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if b2 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(b1 || b2) := by
  cases b1 <;> cases b2 <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

omit [XHostV] in
theorem le_test (a b c : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    ((a + b).ult c || (a + b == c)) = decide (a.toNat + b.toNat ≤ c.toNat) := by
  have h1 : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, h1]
  omega

omit [XHostV] in
theorem le_test' (a c : BitVec 64) : (a.ult c || (a == c)) = decide (a.toNat ≤ c.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

omit [XHostV] in
theorem bytes_of_copied {d d' : DataMem} {s t : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (t + BitVec.ofNat 64 i) = d.get? (s + BitVec.ofNat 64 i)) :
    bytesOf d' t n = bytesOf d s n := by
  unfold bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- The precondition: `memcpy`'s, but the buffers may overlap; each ends below `2^64`, as a Rust slice's end is an
address. -/
structure Pre (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dst m) (len m)
  dNw : NoWrap (dst m) (len m)
  sMap : Mapped m.dmem (src m) (len m)
  sNw : NoWrap (src m) (len m)
  dLt : (dst m).toNat + len m < 2 ^ 64
  sLt : (src m).toNat + len m < 2 ^ 64
  zMap : Mapped m.dmem (zone m) 48
  zNw : NoWrap (zone m) 48
  dz : Apart (dst m) (len m) (zone m) 48
  sz : Apart (src m) (len m) (zone m) 48
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false

/-- The postcondition: `memcpy`'s. -/
abbrev Post : MachineData → MachineData → Prop := Memcpy.Post

/-- The environment of a walk: the red zone and the return address. -/
abbrev EZ (m d : MachineData) : Env := Env.ofMachine d [(zone m, 48)] (fun _ => 0) 0

theorem match_SA {m d : MachineData} (hsp : rspOf d = rspOf m) : Match (EZ m d) SA d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (by rw [← zone_add]; rfl), trivial⟩ trivial trivial trivial

omit [XHostV] in
/-- Bytes copied into the destination keep memory's domain. -/
theorem kept_of {m d : MachineData} (hpre : Pre m)
    (hcop : ∀ i < len m, d.dmem.get? (dst m + BitVec.ofNat 64 i) = m.dmem.get? (src m + BitVec.ofNat 64 i))
    (hf : SameOutside m.dmem d.dmem (InRange (dst m) (len m))) : Kept m.dmem d.dmem := fun p hp => by
  by_cases h : InRange (dst m) (len m) p
  · have he : dst m + BitVec.ofNat 64 (p - dst m).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← he, hcop _ h]
    exact hpre.sMap _ h
  · rw [hf p h]
    exact hp

omit [XHostV] in
theorem wf_EZ {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) : (EZ m d).WF :=
  Env.wf_of ⟨⟨hpre.zMap.of_kept hk, hpre.zNw⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- **The last `retq`**, from a machine whose destination holds the source's bytes. -/
theorem finish {m d : MachineData} {S : SState} {st : MachineState} (hpre : Pre m) (hm : Match (EZ m d) S st.data)
    (hwf : (EZ m d).WF) (hax : S.reg .rax = some (.reg .rax)) (hsp : S.reg .rsp = some (.ptr 0 48)) (hcs : csOk S = true)
    (hmem : S.mem = []) (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 40 8).eval (EZ m d)))
    (hcop : ∀ i < len m, d.dmem.get? (dst m + BitVec.ofNat 64 i) = m.dmem.get? (src m + BitVec.ofNat 64 i))
    (hrax : d.regs.get64 .rax = dst m) (hf : SameOutside m.dmem d.dmem (InRange (dst m) (len m)))
    (hcsd : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r) (hdf : d.df = m.df) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data := by
  have hd : st.data.dmem = d.dmem := Match.dmem_eq hm hwf hmem
  have hk := kept_of hpre hcop hf
  have hret : word d.dmem (zone m + BitVec.ofNat 64 40) = word m.dmem (zone m + BitVec.ofNat 64 40) := by
    refine hf.word fun j hj => ?_
    have := hpre.dz; have := hpre.dNw; have := hpre.zNw
    unfold Apart NoWrap at *
    range_omega
  refine ⟨?_, (hm.regs .rsp _ hsp).trans ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc, show (Sym.load 0 40 8).eval (EZ m d) = (EZ m d).load 0 40 8 from rfl,
      load_eq rfl (hpre.zMap.of_kept hk) (by decide), hret, zone_add]
    rfl
  · show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
    rw [← zone_add, BitVec.add_assoc]
    rfl
  · rw [hd]
    exact bytes_of_copied hcop
  · exact (hm.regs .rax _ hax).trans hrax
  · rw [hd]
    exact hf.mono fun _ h => .inl h
  · exact ⟨fun r hr => (hm.calleeSaved hcs r hr).trans (hcsd r hr), hd ▸ hk, hm.df.trans hdf⟩

omit [XHostV] in
theorem rdx_eq (m : MachineData) : reg m .rdx = BitVec.ofNat 64 (len m) := by
  unfold len
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The contract**, `memcpy`'s a hypothesis. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hwf := wf_EZ hpre (d := m) fun _ h => h
  have hm := match_SA (m := m) (d := m) rfl
  have hn : len m < 2 ^ 64 := (reg m .rdx).isLt
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hax0, hcx0⟩, hsi0⟩, hdi0⟩, hsp0⟩, hcs0⟩, hm0⟩, hax1⟩, hcx1⟩, hsi1⟩, hdi1⟩, hsp1⟩, hcs1⟩,
    hm1⟩, hdi2⟩, hsi2⟩, hdx2⟩, hsp2⟩, hcs2⟩, hm2⟩ := hok
  have h1 : c1S.eval (EZ m m) = decide (len m + (src m).toNat ≤ (dst m).toNat) := by
    simp only [c1S, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    exact le_test _ _ _ (by
      have := hpre.sLt
      show (reg m .rdx).toNat + (reg m .rsi).toNat < 2 ^ 64
      unfold len src at this
      omega)
  have h2 : c2S.eval (EZ m m) = decide (len m + (dst m).toNat ≤ (src m).toNat) := by
    simp only [c2S, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    exact le_test _ _ _ (by
      have := hpre.dLt
      show (reg m .rdx).toNat + (reg m .rdi).toNat < 2 ^ 64
      unfold len dst at this
      omega)
  have h3 : c3S.eval (EZ m m) = decide ((dst m).toNat ≤ (src m).toNat) := by
    simp only [c3S, SBool.eval, CmpOp.apply, low_W64]
    exact le_test' _ _
  have hov : ovS.eval (EZ m m) = !(c1S.eval (EZ m m) || c2S.eval (EZ m m)) := setbe_or _ _ _ _
  have hlab : ∀ {i : Nat} {d : Directive} {p : Program}, (d :: p).IsInfixAt code i →
      (d :: p).IsInfixAt Host.prog (k + i) := fun h => List.IsInfixAt.trans h hp.1 (List.cons_ne_nil _ _)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun ⟨d0, pc0⟩ ⟨hm0', hc0, hpc0⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1', hc1, hpc1⟩ => ?_, fun ⟨d2, pc2⟩ ⟨hm2', hc2, hpc2⟩ => ?_, trivial⟩
  · -- Forward: the destination at or below the source.
    have hts : (dst m).toNat ≤ (src m).toNat := by
      have h : c3S.eval (EZ m m) = true := hc0.1
      rw [h3] at h
      exact of_decide_eq_true h
    simp only [Stop.Ok] at hpc0
    subst hpc0
    have hd0 : d0.dmem = m.dmem := Match.dmem_eq hm0' hwf hm0
    refine Eventually.bind (rep_movsb_fw_ok (s := src m) (t := dst m) (hlab (show (movsbD :: code.drop 28).IsInfixAt code 27 from ⟨[], by rfl⟩))
      (hm0'.df.trans hpre.df) (hm0'.regs .rsi _ hsi0) (hm0'.regs .rdi _ hdi0)
      ((hm0'.regs .rcx _ hcx0).trans (rdx_eq m)) hn (hd0 ▸ hpre.sMap) (hd0 ▸ hpre.dMap) hpre.sNw hpre.dNw hts)
      fun ⟨d2, pc2⟩ ⟨hpc2, hR⟩ => ?_
    have hcop : ∀ i < len m, d2.dmem.get? (dst m + BitVec.ofNat 64 i) = m.dmem.get? (src m + BitVec.ofNat 64 i) :=
      fun i hi => (hR.copied i hi).trans (by rw [hd0])
    have hf : SameOutside m.dmem d2.dmem (InRange (dst m) (len m)) := hd0 ▸ hR.frame
    have hsp : rspOf d2 = rspOf m :=
      (hR.regs .rsp (by decide) (by decide) (by decide)).trans ((hm0'.regs .rsp _ hsp0).trans (by rw [← zone_add]; rfl))
    have hwf2 := wf_EZ hpre (kept_of hpre hcop hf)
    have hok := wC_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax3, hsp3⟩, hcs3⟩, hm3⟩ := hok
    refine walk_then hp wC hwf2 (by walk_ret) hpc2 (match_SA hsp) ⟨fun st3 ⟨hm3', _, hpc3⟩ => .done _ ?_, trivial⟩
    exact finish hpre hm3' hwf2 hax3 hsp3 hcs3 hm3 hpc3 hcop
      ((hR.regs .rax (by decide) (by decide) (by decide)).trans (hm0'.regs .rax _ hax0)) hf
      (fun r hr => (hR.regs r (by rintro rfl; cases hr) (by rintro rfl; cases hr) (by rintro rfl; cases hr)).trans
        (hm0'.calleeSaved hcs0 r hr)) (hR.df.trans hm0'.df)
  · -- Backward: the source below the destination.
    have hst : (src m).toNat < (dst m).toNat := by
      have h : c3S.eval (EZ m m) = false := hc1.1
      rw [h3] at h
      have := of_decide_eq_false h
      omega
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hd1 : d1.dmem = m.dmem := Match.dmem_eq hm1' hwf hm1
    refine Eventually.bind (std_ok (hlab (show (stdD :: code.drop 21).IsInfixAt code 20 from ⟨[], by rfl⟩)) d1)
      fun st hst' => ?_
    subst hst'
    have hsi : d1.regs.get64 .rsi = src m + BitVec.ofNat 64 (len m) - BitVec.ofNat 64 1 := by
      rw [hm1'.regs .rsi _ hsi1]
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg m .rdx) (reg m .rsi)) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [rdx_eq, BitVec.add_comm (BitVec.ofNat 64 (len m))]
      rfl
    have hdi : d1.regs.get64 .rdi = dst m + BitVec.ofNat 64 (len m) - BitVec.ofNat 64 1 := by
      rw [hm1'.regs .rdi _ hdi1]
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg m .rdi) (reg m .rdx)) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [rdx_eq]
      rfl
    refine Eventually.bind (rep_movsb_bw_ok (m := { d1 with df := true }) (s := src m) (t := dst m)
      (hlab (show (movsbD :: code.drop 22).IsInfixAt code 21 from ⟨[], by rfl⟩)) rfl hsi hdi
      ((hm1'.regs .rcx _ hcx1).trans (rdx_eq m)) hn (hd1 ▸ hpre.sMap) (hd1 ▸ hpre.dMap) hpre.sNw hpre.dNw hst)
      fun ⟨d2, pc2⟩ ⟨hpc2, hR⟩ => ?_
    simp only at hpc2
    subst hpc2
    refine Eventually.bind (cld_ok (hlab (show (cldD :: code.drop 23).IsInfixAt code 22 from ⟨[], by rfl⟩)) d2)
      fun st hst' => ?_
    subst hst'
    have hcop : ∀ i < len m, d2.dmem.get? (dst m + BitVec.ofNat 64 i) = m.dmem.get? (src m + BitVec.ofNat 64 i) :=
      fun i hi => (hR.copied i hi).trans (by show d1.dmem.get? _ = _; rw [hd1])
    have hf : SameOutside m.dmem d2.dmem (InRange (dst m) (len m)) := hd1 ▸ hR.frame
    have hsp : rspOf d2 = rspOf m :=
      (hR.regs .rsp (by decide) (by decide) (by decide)).trans ((hm1'.regs .rsp _ hsp1).trans (by rw [← zone_add]; rfl))
    have hwf2 := wf_EZ hpre (d := { d2 with df := false }) (kept_of hpre hcop hf)
    have hok := wB_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hax3, hsp3⟩, hcs3⟩, hm3⟩ := hok
    refine walk_then hp wB hwf2 (by walk_ret) rfl (match_SA (d := { d2 with df := false }) hsp) ⟨fun st3 ⟨hm3', _, hpc3⟩ => .done _ ?_, trivial⟩
    exact finish (d := { d2 with df := false }) hpre hm3' hwf2 hax3 hsp3 hcs3 hm3 hpc3 hcop
      ((hR.regs .rax (by decide) (by decide) (by decide)).trans (hm1'.regs .rax _ hax1)) hf
      (fun r hr => (hR.regs r (by rintro rfl; cases hr) (by rintro rfl; cases hr) (by rintro rfl; cases hr)).trans
        (hm1'.calleeSaved hcs1 r hr)) hpre.df.symm
  · -- Apart: `memcpy`.
    have hap : Apart (dst m) (len m) (src m) (len m) := by
      have h : ovS.eval (EZ m m) = false := hc2.1
      rw [hov, h1, h2] at h
      simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq] at h
      unfold Apart
      omega
    simp only [Stop.Ok] at hpc2
    subst hpc2
    have hd2 : d2.dmem = m.dmem := Match.dmem_eq hm2' hwf hm2
    have e1 : dst d2 = dst m := hm2'.regs .rdi _ hdi2
    have e2 : src d2 = src m := hm2'.regs .rsi _ hsi2
    have e3 : len d2 = len m := congrArg BitVec.toNat (hm2'.regs .rdx _ hdx2)
    have e4 : rspOf d2 = rspOf m := (hm2'.regs .rsp _ hsp2).trans (by rw [← zone_add]; rfl)
    have e5 : zone d2 = zone m := by unfold zone; rw [e4]
    have pre2 : Memcpy.Pre d2 :=
      { dMap := by rw [e1, e3, hd2]; exact hpre.dMap
        dNw := by rw [e1, e3]; exact hpre.dNw
        sMap := by rw [e2, e3, hd2]; exact hpre.sMap
        sNw := by rw [e2, e3]; exact hpre.sNw
        ds := by rw [e1, e2, e3]; exact hap
        zMap := by rw [e5, hd2]; exact hpre.zMap
        zNw := by rw [e5]; exact hpre.zNw
        dz := by rw [e1, e3, e5]; exact hpre.dz
        sz := by rw [e2, e3, e5]; exact hpre.sz
        al := by rw [e4]; exact hpre.al
        df := hm2'.df.trans hpre.df }
    refine Eventually.bind (hmc d2 pre2) fun st ⟨hpcR, hspR, hpost⟩ => .done _ ⟨?_, ?_, ?_⟩
    · rw [hpcR]
      unfold retOf
      rw [hd2, e4]
    · rw [hspR, e4]
    · obtain ⟨hb, hax, hfr, hsv⟩ := hpost
      refine ⟨by rw [← e1, ← e2, ← e3, ← hd2]; exact hb, by rw [hax, e1], ?_, ?_⟩
      · rw [← hd2]
        rw [e1, e3, e5] at hfr
        exact hfr
      · exact ⟨fun r hr => (hsv.1 r hr).trans (hm2'.calleeSaved hcs2 r hr), hd2 ▸ hsv.2.1, hsv.2.2.trans hm2'.df⟩

end

end

end X86.Pilot.Memmove
