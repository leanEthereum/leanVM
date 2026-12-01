module

public import X86.Sym.Run
public import X86.Spec.Frame

/-!
# String instructions: `rep movsb`, `rep stosb`

`rep_movsb_ok`: from a machine state at a `rep movsb` (64-bit addresses), the direction flag clear, RCX bytes at RSI
copied to RDI, the buffers apart, the machine reaches the next directive with the bytes copied, RSI and RDI past them,
RCX zero, every other register, the flags and the rest of memory as they were. Kraken runs `rep movsb` as one
instruction, a recursion over the count (`MachineData.repeatString`); the proof is an induction over it, the bytes
copied so far its invariant (`Mid`). The executor stops at the instruction (a `stuck` leaf), and a proof applies this.
`rep_stosb_ok`: likewise for `rep stosb`, RCX bytes at RDI set to AL (`StosOut`).
-/

namespace X86.Sym

@[expose] public section

/-- `rep movsb` with 64-bit addresses. -/
def movsbD : Directive := .instr (.regular .W64 .W8 (.movs true))

/-- What `rep movsb` leaves: `n` bytes from `s` copied to `t`, RSI and RDI past them, RCX zero, the rest kept. -/
structure RepOut (m : MachineData) (s t : BitVec 64) (n : Nat) (d : MachineData) : Prop where
  copied : ∀ i < n, d.dmem.get? (t + BitVec.ofNat 64 i) = m.dmem.get? (s + BitVec.ofNat 64 i)
  frame : SameOutside m.dmem d.dmem (InRange t n)
  regs : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → d.regs.get64 r = m.regs.get64 r
  rcx : d.regs.get64 .rcx = 0
  rsi : d.regs.get64 .rsi = s + BitVec.ofNat 64 n
  rdi : d.regs.get64 .rdi = t + BitVec.ofNat 64 n
  status : d.status = m.status
  zmms : d.zmms = m.zmms
  df : d.df = m.df

/-- After `j` of the `n` bytes. -/
structure Mid (m : MachineData) (s t : BitVec 64) (n j : Nat) (d : MachineData) : Prop where
  copied : ∀ i < j, d.dmem.get? (t + BitVec.ofNat 64 i) = m.dmem.get? (s + BitVec.ofNat 64 i)
  frame : SameOutside m.dmem d.dmem (InRange t j)
  regs : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → d.regs.get64 r = m.regs.get64 r
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (n - j)
  rsi : d.regs.get64 .rsi = s + BitVec.ofNat 64 j
  rdi : d.regs.get64 .rdi = t + BitVec.ofNat 64 j
  status : d.status = m.status
  zmms : d.zmms = m.zmms
  df : d.df = m.df

/-- A byte loaded and stored again. -/
theorem byte_roundtrip : ∀ v < 256,
    (Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes [UInt8.ofNat v])).toInt)[0]? = some (UInt8.ofNat v) := by
  decide +kernel

theorem stringPtr_eq (d : MachineData) (r : Reg64) : @MachineData.stringPtr ⟨.W64⟩ d r = d.regs.get64 r := by
  apply BitVec.eq_of_toNat_eq
  simp [MachineData.stringPtr, Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

theorem get64_stepString (d : MachineData) (r r' : Reg64) (x : Int) :
    (@MachineData.stepString ⟨.W64⟩ d r x).regs.get64 r' =
      if r = r' then d.regs.get64 r + BitVec.ofInt 64 x else d.regs.get64 r' := by
  simp only [MachineData.stepString, Reg64s.set]
  split
  · rename_i h; subst h
    rw [get64_set64_self]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]
  · rename_i h
    exact get64_set64_ne _ _ h

@[simp] theorem stepString_status (d : MachineData) (r : Reg64) (x : Int) :
    (@MachineData.stepString ⟨.W64⟩ d r x).status = d.status := rfl
@[simp] theorem stepString_zmms (d : MachineData) (r : Reg64) (x : Int) :
    (@MachineData.stepString ⟨.W64⟩ d r x).zmms = d.zmms := rfl
@[simp] theorem stepString_df (d : MachineData) (r : Reg64) (x : Int) :
    (@MachineData.stepString ⟨.W64⟩ d r x).df = d.df := rfl
@[simp] theorem stepString_dmem (d : MachineData) (r : Reg64) (x : Int) :
    (@MachineData.stepString ⟨.W64⟩ d r x).dmem = d.dmem := rfl

/-- The fields three pointer steps after a store keep. -/
theorem steps_fields (d : MachineData) (dm : DataMem) (r1 r2 r3 : Reg64) (x1 x2 x3 : Int) :
    let d' := @MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩
      { d with dmem := dm } r1 x1) r2 x2) r3 x3
    d'.status = d.status ∧ d'.zmms = d.zmms ∧ d'.df = d.df := ⟨rfl, rfl, rfl⟩

/-- One byte of `rep movsb`: the load at RSI, the store at RDI, both pointers up one. -/
def movsbStep (d : MachineData) (next : MachineData → Effects) : Effects :=
  d.load (@MachineData.stringPtr ⟨.W64⟩ d .rsi) .W8 (fun v d =>
    d.store (@MachineData.stringPtr ⟨.W64⟩ d .rdi) v (fun d =>
      next (@MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩ d .rsi (Width.W8.bytes : Int)) .rdi
        (Width.W8.bytes : Int))))

theorem sub_toNat_lt_one {q a : BitVec 64} : (q - a).toNat < 1 ↔ q = a := by
  constructor
  · intro h
    have h1 : (q - a).toNat = 0 := by omega
    have h0 : q - a = 0#64 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
    rw [← BitVec.sub_add_cancel q a, h0, BitVec.zero_add]
  · rintro rfl
    simp

theorem dec1 (k : Nat) (hk : 0 < k) (h : k < 2 ^ 64) :
    BitVec.ofNat 64 k + BitVec.ofInt 64 (-1) = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 from rfl]
  omega

theorem inc1 (x : BitVec 64) : x + BitVec.ofInt 64 ((Width.W8.bytes : Nat) : Int) = x + 1#64 := rfl

/-- **The bytes of `rep movsb`, by induction on the count left.** -/
theorem rep_loop {m : MachineData} {s t : BitVec 64} {n : Nat} (hsm : Mapped m.dmem s n) (htm : Mapped m.dmem t n)
    (hsw : NoWrap s n) (htw : NoWrap t n) (hap : Apart s n t n) {post : MachineState → Prop}
    {next : MachineData → Effects} (hfin : ∀ d, Mid m s t n n d → (next d).All post) :
    ∀ c j d, Mid m s t n j d → j + c = n →
      (@MachineData.repeatString ⟨.W64⟩ movsbStep c d next).All post := by
  unfold NoWrap Apart at *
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

theorem get_low64 (d : MachineData) (r : Reg64) : d.regs.get (Reg.low r .W64) = d.regs.get64 r := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

variable [XHost0]

/-- **`rep movsb`**: from a state at it, the direction flag clear, the `n` bytes at RSI and at RDI mapped, apart, not
wrapping, RCX = `n`, the machine reaches the next directive with the bytes copied (`RepOut`). -/
theorem rep_movsb_ok {k : Nat} {p : Program} (hdp : (movsbD :: p).IsInfixAt Host.prog k) (hxo : ExtOkAt k)
    {m : MachineData}
    (hdf : m.df = false) {s t : BitVec 64} {n : Nat} (hs : m.regs.get64 .rsi = s) (ht : m.regs.get64 .rdi = t)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (hsm : Mapped m.dmem s n)
    (htm : Mapped m.dmem t n) (hsw : NoWrap s n) (htw : NoWrap t n) (hap : Apart s n t n) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 1) ∧ RepOut m s t n st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL hxo hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.movs true) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  unfold MachineData.repString
  simp only [get_low64, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hW : (Width.W64 == Width.W32) = false := rfl
  simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine rep_loop (j := 0) (next := fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (post := fun st => st.pc = Host.addrOf (k + 1) ∧ RepOut m s t n st.data) hsm htm hsw htw hap (fun d hM => ⟨rfl, hM.copied, hM.frame, hM.regs, ?_, hM.rsi, hM.rdi,
    hM.status, hM.zmms, hM.df⟩) n m ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl, fun _ _ _ _ => rfl,
    by rw [hn, Nat.sub_zero], by rw [hs, BitVec.add_zero], by rw [ht, BitVec.add_zero], rfl, rfl, rfl⟩ (by omega)
  (rw [hM.rcx, Nat.sub_self]) <;> rfl

/-! ## `rep stosb` -/

/-- `rep stosb` with 64-bit addresses. -/
def stosbD : Directive := .instr (.regular .W64 .W8 (.stos true))

/-- What `rep stosb` leaves: `n` bytes from `t` set to AL, RDI past them, RCX zero, the rest kept. -/
structure StosOut (m : MachineData) (t : BitVec 64) (n : Nat) (d : MachineData) : Prop where
  filled : ∀ i < n, d.dmem.get? (t + BitVec.ofNat 64 i) = some (byteOf (m.regs.get64 .rax) 0)
  frame : SameOutside m.dmem d.dmem (InRange t n)
  regs : ∀ r, r ≠ .rdi → r ≠ .rcx → d.regs.get64 r = m.regs.get64 r
  rcx : d.regs.get64 .rcx = 0
  rdi : d.regs.get64 .rdi = t + BitVec.ofNat 64 n
  status : d.status = m.status
  zmms : d.zmms = m.zmms
  df : d.df = m.df

/-- After `j` of the `n` bytes. -/
structure MidS (m : MachineData) (t : BitVec 64) (n j : Nat) (d : MachineData) : Prop where
  filled : ∀ i < j, d.dmem.get? (t + BitVec.ofNat 64 i) = some (byteOf (m.regs.get64 .rax) 0)
  frame : SameOutside m.dmem d.dmem (InRange t j)
  regs : ∀ r, r ≠ .rdi → r ≠ .rcx → d.regs.get64 r = m.regs.get64 r
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (n - j)
  rdi : d.regs.get64 .rdi = t + BitVec.ofNat 64 j
  status : d.status = m.status
  zmms : d.zmms = m.zmms
  df : d.df = m.df

/-- One byte of `rep stosb`: AL stored at RDI, RDI up one. -/
def stosbStep (d : MachineData) (next : MachineData → Effects) : Effects :=
  d.store (@MachineData.stringPtr ⟨.W64⟩ d .rdi) (d.regs.get (Reg.low .rax .W8)) (fun d =>
    next (@MachineData.stepString ⟨.W64⟩ d .rdi (Width.W8.bytes : Int)))

omit [XHost0] in
theorem byte_store : ∀ v < 256, (Int.toBytes 1 (BitVec.ofNat 8 v).toInt)[0]? = some (UInt8.ofNat v) := by
  decide +kernel

omit [XHost0] in
theorem get_low8 (d : MachineData) :
    d.regs.get (Reg.low .rax .W8) = BitVec.ofNat 8 ((d.regs.get64 .rax).toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]

omit [XHost0] in
theorem byte_low8 (x : BitVec 64) : UInt8.ofNat (x.toNat % 256) = byteOf x 0 := by
  apply UInt8.toNat.inj
  simp [byteOf, UInt8.toNat_ofNat']

omit [XHost0] in
theorem steps_fields1 (d : MachineData) (dm : DataMem) (r1 r2 : Reg64) (x1 x2 : Int) :
    let d' := @MachineData.stepString ⟨.W64⟩ (@MachineData.stepString ⟨.W64⟩ { d with dmem := dm } r1 x1) r2 x2
    d'.status = d.status ∧ d'.zmms = d.zmms ∧ d'.df = d.df := ⟨rfl, rfl, rfl⟩

omit [XHost0] in
/-- **The bytes of `rep stosb`, by induction on the count left.** -/
theorem stos_loop {m : MachineData} {t : BitVec 64} {n : Nat} (htm : Mapped m.dmem t n) (htw : NoWrap t n)
    (hn64 : n < 2 ^ 64)
    {post : MachineState → Prop} {next : MachineData → Effects} (hfin : ∀ d, MidS m t n n d → (next d).All post) :
    ∀ c j d, MidS m t n j d → j + c = n → (@MachineData.repeatString ⟨.W64⟩ stosbStep c d next).All post := by
  unfold NoWrap at htw
  intro c
  induction c with
  | zero =>
    intro j d hM hjc
    obtain rfl : j = n := by omega
    exact hfin d hM
  | succ c ih =>
    intro j d hM hjc
    have hj : j < n := by omega
    show (stosbStep d (fun d' => @MachineData.repeatString ⟨.W64⟩ stosbStep c
      (@MachineData.stepString ⟨.W64⟩ d' .rcx (-1)) next)).All post
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (htm j hj)
    have hdst : d.dmem.get? (t + BitVec.ofNat 64 j) = some y := by
      rw [hM.frame _ (by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega), hy]
    have hax : d.regs.get64 .rax = m.regs.get64 .rax := hM.regs .rax (by decide) (by decide)
    unfold stosbStep MachineData.store
    rw [Effects.All_require_write_access, stringPtr_eq, hM.rdi,
      show Mem.loadInt d.dmem (t + BitVec.ofNat 64 j) Width.W8.bytes = some (Int.ofBytes [y]) from
        loadInt_of_get? _ _ 1 (fun _ => y) fun i hi => by
          obtain rfl : i = 0 := by omega
          simpa using hdst]
    simp only
    refine ih (j + 1) _ ?_ (by omega)
    have hst : ∀ q, (Mem.storeInt d.dmem (t + BitVec.ofNat 64 j) Width.W8.bytes
        (d.regs.get (Reg.low .rax .W8)).toInt).get? q =
        if q = t + BitVec.ofNat 64 j then some (byteOf (m.regs.get64 .rax) 0) else d.dmem.get? q := fun q => by
      rw [get?_storeInt _ _ _ _ _ (by decide)]
      by_cases hq : q = t + BitVec.ofNat 64 j
      · subst hq
        simp only [BitVec.sub_self, BitVec.toNat_zero, show (0 : Nat) < Width.W8.bytes by decide, ↓reduceIte]
        rw [get_low8, hax, ← byte_low8]
        exact byte_store _ (Nat.mod_lt _ (by decide))
      · have : ¬(q - (t + BitVec.ofNat 64 j)).toNat < Width.W8.bytes := fun h => hq (sub_toNat_lt_one.mp h)
        simp only [this, hq, ↓reduceIte]
    refine ⟨fun i hi => ?_, fun q hq => ?_, fun r h1 h2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [stepString_dmem]
      rw [hst]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
      · have hne : t + BitVec.ofNat 64 i ≠ t + BitVec.ofNat 64 j := fun h => by
          have := congrArg BitVec.toNat h
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
          omega
        simp only [hne, ↓reduceIte]
        exact hM.filled i (by omega)
    · simp only [stepString_dmem]
      rw [hst]
      have hne : q ≠ t + BitVec.ofNat 64 j := fun h => hq (by
        subst h
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
      simp only [hne, ↓reduceIte]
      exact hM.frame q fun h => hq (h.mono (by omega))
    · simp only [get64_stepString, Ne.symm h1, Ne.symm h2, ↓reduceIte]
      exact hM.regs r h1 h2
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rcx, dec1 _ (by omega) (by omega)]
      congr 1
    · simp only [get64_stepString, ↓reduceIte, reduceCtorEq]
      rw [hM.rdi, inc1, BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact (steps_fields1 _ _ _ _ _ _).1.trans hM.status
    · exact (steps_fields1 _ _ _ _ _ _).2.1.trans hM.zmms
    · exact (steps_fields1 _ _ _ _ _ _).2.2.trans hM.df

/-- **`rep stosb`**: from a state at it, the direction flag clear, the `n` bytes at RDI mapped and not wrapping, RCX =
`n`, the machine reaches the next directive with the bytes AL (`StosOut`). -/
theorem rep_stosb_ok {k : Nat} {p : Program} (hdp : (stosbD :: p).IsInfixAt Host.prog k) (hxo : ExtOkAt k)
    {m : MachineData}
    (hdf : m.df = false) {t : BitVec 64} {n : Nat} (ht : m.regs.get64 .rdi = t)
    (hn : m.regs.get64 .rcx = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) (htm : Mapped m.dmem t n) (htw : NoWrap t n) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 1) ∧ StosOut m t n st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply X86.eventually_of_interpL hxo hdp
  show (@Operation.interp _ ⟨.W64⟩ .W8 (.stos true) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  simp only [hdf, Bool.false_eq_true, ↓reduceIte]
  unfold MachineData.repString
  simp only [get_low64, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hW : (Width.W64 == Width.W32) = false := rfl
  simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine stos_loop (j := 0) (next := fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (post := fun st => st.pc = Host.addrOf (k + 1) ∧ StosOut m t n st.data) htm htw hn64 (fun d hM => ⟨rfl, hM.filled,
      hM.frame, hM.regs, ?_, hM.rdi, hM.status, hM.zmms, hM.df⟩) n m ⟨fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ _ => rfl, fun _ _ _ => rfl, by rw [hn, Nat.sub_zero], by rw [ht, BitVec.add_zero], rfl, rfl, rfl⟩ (by omega)
  (rw [hM.rcx, Nat.sub_self]) <;> rfl

end

end X86.Sym
