module

public import Elf.X64.Sym
public import ProverAsm.Runtime.X64.GotSlots
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public meta import Elf.X64.Sym
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc

/-!
# `__rust_alloc` from the C library's allocator

`__rust_alloc(size, align)` (RDI, RSI) is Rust's `System` allocator in the pinned assembly. For an
alignment of at most `16` that is at most the size it tail-calls `malloc(size)`, whose block is
aligned to every power of two up to `16` that is at most the size (`MallocAligned`). Otherwise it
calls `posix_memalign(&out, max(align, 8), size)` with `out` the 8 bytes it pushed, and returns
`out` on success and a null pointer on failure.

`rustAlloc_spec` proves `RustAllocSpec` from `MallocSpec` and `PosixMemalignSpec` with `16` fewer
bytes of stack (the pushed word and `posix_memalign`'s return address). The blocks run in two
environments: `env0` of the entry state (region 0 the 24 bytes from 16 below RSP, regions 1 and 2
the GOT slots of `malloc` and `posix_memalign`), and `env2` of the state after `posix_memalign`
(region 0 `out` and the return address). The lemmas `lift_post` and `lift_handed` carry a callee's
`RtPost` and `Handed` with a smaller stack, from a state the code reached by writing its own stack,
to the entry's.
-/

namespace ProverAsm.Runtime.X64.RustAlloc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Isa.RustcRustAlloc

@[expose] public section

/-- The entry's symbolic state: region 0 the 24 bytes from 16 below RSP, regions 1 and 2 the GOT
slots of `malloc` and `posix_memalign`, holding the functions' addresses. -/
def entryS : SState :=
  ((init [24, 8, 8] [(.rsp, .ptr 0 16)]
    [("malloc@GOTPCREL", 1), ("posix_memalign@GOTPCREL", 2)]).withKnownBytes 1 0 8
      (.label "malloc")).withKnownBytes 2 0 8 (.label "posix_memalign")

/-- After `posix_memalign`: region 0 the pushed word `out` and the return address. -/
def afterS : SState := init [16] [(.rsp, .ptr 0 0)]

end

set_option Elab.async false

sym_part e0 := exec b0 entryS
sym_part e1 := exec b1 e0.out
sym_part e2 := exec b2 e0.out
sym_part e3 := exec b3 afterS
sym_part e4 := exec b4 e3.out
sym_part e5 := exec b5 e3.out

public section

/-! ## Stack arithmetic -/

theorem sub_toNat {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  omega

theorem sub16_add16 (x : BitVec 64) : x - BitVec.ofNat 64 16 + BitVec.ofInt 64 16 = x := by
  bv_omega

theorem sub16_add0 (x : BitVec 64) :
    x - BitVec.ofNat 64 16 + BitVec.ofInt 64 0 = x - BitVec.ofNat 64 16 := by bv_omega

theorem sub16_add8' (x : BitVec 64) :
    x - BitVec.ofNat 64 16 + BitVec.ofInt 64 8 = x - BitVec.ofNat 64 8 := by bv_omega

theorem sub16_add8 (x : BitVec 64) : x - BitVec.ofNat 64 16 + 8#64 = x - BitVec.ofNat 64 8 := by
  bv_omega

theorem sub8_add0 (x : BitVec 64) :
    x - BitVec.ofNat 64 8 + BitVec.ofInt 64 0 = x - BitVec.ofNat 64 8 := by bv_omega

theorem sub8_add8 (x : BitVec 64) : x - BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = x := by bv_omega

theorem sub8_add16 (x : BitVec 64) : x - BitVec.ofNat 64 8 + BitVec.ofInt 64 16 = x + 8#64 := by
  bv_omega

/-- A byte from `S` below RSP up to RSP is on the scratch stack. -/
theorem scratch_of_toNat {m : MachineData} {S : Nat} {p : BitVec 64} (hS : S ≤ (rspOf m).toNat)
    (h1 : (rspOf m).toNat - S ≤ p.toNat) (h2 : p.toNat < (rspOf m).toNat) : scratch m S p := by
  unfold scratch
  rw [inRange_iff (by rw [sub_toNat hS]; have := (rspOf m).isLt; omega), sub_toNat hS]
  omega

/-- The bounds of a byte on the scratch stack and the return address. -/
theorem toNat_of_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (hS : S ≤ (rspOf m).toNat)
    (h8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (h : scratchRet m S p) :
    (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  unfold scratchRet at h
  rw [inRange_iff (by rw [sub_toNat hS]; omega), sub_toNat hS] at h
  omega

/-- The scratch stack of a callee whose RSP is `c` below the entry's, with `Sm` bytes. -/
theorem scratch_mono {m m1 : MachineData} {S Sm c : Nat} (hS : S ≤ (rspOf m).toNat)
    (hc : c + Sm ≤ S) (hr : rspOf m1 = rspOf m - BitVec.ofNat 64 c) {p : BitVec 64}
    (hp : scratch m1 Sm p) : scratch m S p := by
  have hr' : (rspOf m1).toNat = (rspOf m).toNat - c := by rw [hr, sub_toNat (by omega)]
  unfold scratch at hp
  rw [inRange_iff (by rw [sub_toNat (by omega)]; have := (rspOf m1).isLt; omega),
    sub_toNat (by omega)] at hp
  exact scratch_of_toNat hS (by omega) (by omega)

/-- A byte unmapped after a run that keeps mapped bytes was unmapped before it. -/
theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64}
    (h : (d'.get? p).isNone) : (d.get? p).isNone := by
  cases h0 : d.get? p with
  | none => rfl
  | some _ =>
    have := hk p (by rw [h0]; rfl)
    simp_all

/-- A byte from `S` below RSP up to the return address's end is on the stack `scratchRet` names. -/
theorem scratchRet_of_toNat {m : MachineData} {S : Nat} {p : BitVec 64} (hS : S ≤ (rspOf m).toNat)
    (h8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (h1 : (rspOf m).toNat - S ≤ p.toNat)
    (h2 : p.toNat < (rspOf m).toNat + 8) : scratchRet m S p := by
  unfold scratchRet
  rw [inRange_iff (by rw [sub_toNat hS]; omega), sub_toNat hS]
  omega

/-- The bounds of a byte on the scratch stack. -/
theorem toNat_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (hS : S ≤ (rspOf m).toNat)
    (h : scratch m S p) : (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  unfold scratch at h
  rw [inRange_iff (by rw [sub_toNat hS]; have := (rspOf m).isLt; omega), sub_toNat hS] at h
  omega

/-- The stack of a callee whose RSP is `c` below the entry's, with `Sm` bytes, and its return
address are on the entry's stack. -/
theorem scratchRet_mono {m m1 : MachineData} {S Sm c : Nat} (hS : S ≤ (rspOf m).toNat)
    (h8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (hc : c + Sm ≤ S)
    (hr : rspOf m1 = rspOf m - BitVec.ofNat 64 c) {p : BitVec 64} (hp : scratchRet m1 Sm p) :
    scratchRet m S p := by
  have hr' : (rspOf m1).toNat = (rspOf m).toNat - c := by rw [hr, sub_toNat (by omega)]
  have := toNat_of_scratchRet (m := m1) (by omega) (by omega) hp
  exact scratchRet_of_toNat hS h8 (by omega) (by omega)

theorem scratch_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- A byte on the scratch stack or the return address is mapped. -/
theorem mapped_of_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (hst : StackOk m S)
    (hs : scratchRet m S p) : (m.dmem.get? p).isSome := by
  obtain ⟨hS0, hS8, hmp⟩ := hst
  have hb := toNat_of_scratchRet hS0 hS8 hs
  have e : p = rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (p.toNat + S - (rspOf m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (rspOf m - BitVec.ofNat 64 S) _ (by rw [sub_toNat hS0]; omega),
      sub_toNat hS0]
    omega
  have hi : p.toNat + S - (rspOf m).toNat < S + 8 := by omega
  rw [e]
  exact hmp _ hi

/-- The `n ≤ c + 8` bytes from `c ≤ S` below RSP are mapped in memory that keeps the entry's. -/
theorem mapped_stack {m : MachineData} {S c n : Nat} {d : DataMem} (hst : StackOk m S) (hc : c ≤ S)
    (hn : n ≤ c + 8) (hk : Kept m.dmem d) : Mapped d (rspOf m - BitVec.ofNat 64 c) n := by
  intro i hi
  have hS := hst.1
  have h8 := hst.2.1
  refine hk _ (mapped_of_scratchRet hst (scratchRet_of_toNat hS h8 ?_ ?_)) <;>
    rw [toNat_add_ofNat _ _ (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega)] <;> omega

/-- The return address's bytes are not on the scratch stack. -/
theorem not_scratch_ret {m : MachineData} {S i : Nat} (hS : S ≤ (rspOf m).toNat)
    (h8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (hi : i < 8) : ¬ scratch m S (rspOf m + BitVec.ofNat 64 i) :=
  fun h ↦ by
    have := toNat_of_scratch hS h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- The return address's bytes are on the stack `scratchRet` names. -/
theorem ret_scratchRet {m : MachineData} {S i : Nat} (hS : S ≤ (rspOf m).toNat)
    (h8 : (rspOf m).toNat + 8 ≤ 2 ^ 64) (hi : i < 8) : scratchRet m S (rspOf m + BitVec.ofNat 64 i) :=
  scratchRet_of_toNat hS h8 (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega)

/-! ## A callee's return, as the entry's -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sm : Nat} {σ σ' : RtState} {m m1 m2 m3 : MachineData}

/-- **A callee's `RtPost`, as the entry's**: the code reached the callee's entry `m1` from `m`
writing only the scratch stack, the callee's stack is inside the entry's, and what the callee
writes for the code (`G`) is on the scratch stack and not given to the runtime; the code then
returned to `m3` without writing. -/
theorem lift_post {G : BitVec 64 → Prop} (hk1 : Kept m.dmem m1.dmem)
    (hs1 : SameOutside m.dmem m1.dmem (scratch m S)) (hsc : ∀ p, scratch m1 Sm p → scratch m S p)
    (hG : ∀ p, G p → scratch m S p) (hcs : ∀ r, calleeSaved r = true → reg m1 r = reg m r)
    (hpost : RtPost rt Sm σ σ' G m1 m2) (hng : NoGift σ σ' m1) (hd3 : m3.dmem = m2.dmem)
    (hcs3 : ∀ r, calleeSaved r = true → reg m3 r = reg m2 r) :
    RtPost rt S σ σ' (fun _ ↦ False) m m3 := by
  obtain ⟨⟨hsv, hk2⟩, hinv, hla, hso, -, hgot⟩ := hpost
  refine ⟨⟨fun r hr ↦ (hcs3 r hr).trans ((hsv r hr).trans (hcs r hr)),
      fun p hp ↦ by rw [hd3]; exact hk2 p (hk1 p hp)⟩, by rw [hd3]; exact hinv,
    by rw [hd3]; exact hla, fun p hp ↦ ?_, fun p hp ↦ ?_, by rw [hd3]; exact hgot⟩
  · have hm : ¬ (m.dmem.get? p).isNone := fun h ↦ hp (.inr (.inr (.inr h)))
    have hsc' : ¬ scratch m S p := fun h ↦ hp (.inr (.inl h))
    rw [hd3, hso p ?_, hs1 p hsc']
    rintro (h | h | h | h)
    · exact hp (.inl h)
    · exact hsc' (hsc p h)
    · exact hsc' (hG p h)
    · exact hm (isNone_of_kept hk1 h)
  · rcases hng p hp with h | h
    · exact .inl h
    · exact .inr (.inl (isNone_of_kept hk1 h))

/-- A callee that gives the runtime nothing (`G` empty) gives it nothing. -/
theorem noGift_of_post (hpost : RtPost rt Sm σ σ' (fun _ ↦ False) m1 m2) : NoGift σ σ' m1 :=
  fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.resolve_right id

/-- **A callee's `Handed`, as the entry's**: a byte handed out was the runtime's or unmapped, so
not on the entry's stack, which `RtPre` keeps apart from the runtime and mapped. -/
theorem lift_handed {q : BitVec 64} {n : Nat} (hpre : RtPre rt S σ m) (hk1 : Kept m.dmem m1.dmem)
    (hd3 : m3.dmem = m2.dmem) (h : Handed Sm σ σ' (fun _ ↦ False) m1 m2 q n) :
    Handed S σ σ' (fun _ ↦ False) m m3 q n := by
  obtain ⟨hmap, hnw, hb⟩ := h
  refine ⟨by rw [hd3]; exact hmap, hnw, fun i hi ↦ ?_⟩
  obtain ⟨hsrc, hno, -⟩ := hb i hi
  have hsrc' : σ.own (q + BitVec.ofNat 64 i) ∨ (m.dmem.get? (q + BitVec.ofNat 64 i)).isNone :=
    hsrc.elim .inl fun h ↦ .inr (isNone_of_kept hk1 (h.resolve_right id))
  refine ⟨hsrc'.elim .inl (fun h ↦ .inr (.inl h)), hno, fun hs ↦ ?_⟩
  rcases hsrc' with h | h
  · exact hpre.2.2.2.1 _ hs h
  · have := mapped_of_scratchRet hpre.1 hs
    simp_all

end

/-! ## The code's conditions -/

theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

section
variable [Kraken.Labels]

/-- The entry's test failed (`je` not taken): the alignment is below `17` and at most the size. -/
theorem small_of_c0 {env : Env} {c : SBool} {l : Label} (hx : e0.exit = .cond c l)
    (h : c.eval env = false) :
    (env.regs .rsi).toNat < 17 ∧ (env.regs .rsi).toNat ≤ (env.regs .rdi).toNat := by
  cases hx
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq, setWidth_replaceLow] at h
  cases h1 : (env.regs .rsi).ult 17#64 <;>
    cases h2 : ((env.regs .rsi).ult (env.regs .rdi) || env.regs .rsi == env.regs .rdi) <;>
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h <;>
    first | exact absurd h (by decide) | skip
  simp only [BitVec.ult, decide_eq_true_eq] at h1
  simp only [BitVec.ult, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  have h17 : (17#64 : BitVec 64).toNat = 17 := rfl
  rcases h2 with h2 | h2
  · omega
  · exact ⟨by omega, Nat.le_of_eq (congrArg BitVec.toNat h2)⟩

end

/-- The 8 bytes an environment loads at region `r`'s offset `off`, when they hold the word `q`. -/
theorem load_of_word [Kraken.Labels] {env : Env} {r off : Nat} {q : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 q.toNat) : env.load r off 8 = q := by
  have hb : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) ((List.range 8).map (byteOf q)) :=
    fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      rw [h.byte hi, byteOf, Nat.pow_mul]
  rw [Env.load_of_bytesAt (by simp) hb]
  have := ofBytes_byteOf q 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this, Nat.mod_eq_of_lt q.isLt, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The test after `posix_memalign`: EAX is not zero. -/
theorem c3_eval [Kraken.Labels] {env : Env} :
    ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0)).not).eval env =
      !decide ((env.regs .rax).setWidth 32 = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext, Width.bits, BitVec.and_self]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- `posix_memalign`'s alignment `max(align, 8)`, for a power of two `align`: a power of two from
`8`, and a multiple of `align`. -/
theorem palign [Kraken.Labels] {env : Env} {ka : Nat} (ha : (env.regs .rsi).toNat = 2 ^ ka) :
    (∃ j, 3 ≤ j ∧ ((Sym.ite (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9)).not (.reg .rsi)
      (.lit 8)).eval env).toNat = 2 ^ j) ∧
    ∀ q : BitVec 64, q.toNat % ((Sym.ite (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9)).not
      (.reg .rsi) (.lit 8)).eval env).toNat = 0 → q.toNat % (env.regs .rsi).toNat = 0 := by
  have h9 : (BitVec.ofNat 64 9).toNat = 9 := rfl
  have h8 : (BitVec.ofNat 64 8).toNat = 8 := rfl
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, h9, Bool.not_eq_true',
    decide_eq_false_iff_not]
  by_cases hs : (env.regs .rsi).toNat < 9
  · have hk : ka ≤ 3 := Nat.le_of_not_lt fun hk ↦ by
      have : 2 ^ 4 ≤ 2 ^ ka := Nat.pow_le_pow_right (by decide) hk
      omega
    simp only [hs, not_true_eq_false, ↓reduceIte, h8]
    refine ⟨⟨3, Nat.le_refl _, rfl⟩, fun q hq ↦ ?_⟩
    rw [ha]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk : 2 ^ ka ∣ 2 ^ 3)
      (Nat.dvd_of_mod_eq_zero hq))
  · simp only [hs, not_false_eq_true, ↓reduceIte]
    refine ⟨⟨ka, Nat.le_of_not_lt fun hk ↦ ?_, ha⟩, fun q hq ↦ hq⟩
    have : 2 ^ ka ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end

/-! ## The run -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sm c : Nat} {σ : RtState} {m m1 : MachineData}

/-- **`RtPre` at a callee's entry** `c` below the entry's RSP, with `Sm` bytes of stack, from memory
the code changed only on the entry's scratch stack. -/
theorem rtPre_call (hpre : RtPre rt S σ m) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (scratch m S)) (hr : rspOf m1 = rspOf m - BitVec.ofNat 64 c)
    (hc : c + Sm ≤ S) : RtPre rt Sm σ m1 := by
  obtain ⟨hst, hinv, hla, hnown, hgot, hoff⟩ := hpre
  have hS := hst.1
  have h8 := hst.2.1
  have hr' : (rspOf m1).toNat = (rspOf m).toNat - c := by rw [hr, sub_toNat (by omega)]
  have hsub : ∀ p, scratchRet m1 Sm p → scratchRet m S p := fun p ↦ scratchRet_mono hS h8 hc hr
  have hnsc : ∀ p, scratchRet m S p → ¬ σ.own p := hnown
  refine ⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, rt.inv_frame σ _ _ hinv fun p ho ↦ hs p fun h ↦
      hnown p (scratch_scratchRet h) ho,
    ⟨hla.1, hla.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩,
    fun p hp ↦ hnsc p (hsub p hp),
    ⟨fun l hl ↦ ⟨(hgot.1 l hl).1.of_agree fun i hi ↦ hs _ fun h ↦
        hoff l hl i hi (scratch_scratchRet h), (hgot.1 l hl).2⟩, hgot.2⟩,
    fun l hl i hi h ↦ hoff l hl i hi (hsub _ h)⟩
  refine hk _ (mapped_of_scratchRet hst (hsub _ (scratchRet_of_toNat (by omega) (by omega) ?_ ?_))) <;>
    rw [toNat_add_ofNat _ _ (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega)] <;> omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm : Nat}

/-- **`__rust_alloc` meets `RustAllocSpec`**, from `malloc`'s and `posix_memalign`'s contracts
with `16` fewer bytes of stack. -/
theorem rustAlloc_spec (hp : Placed code k) (hmal : MallocSpec rt Sm)
    (hpm : PosixMemalignSpec rt Sm) (hS : Sm + 16 ≤ S) : RustAllocSpec rt S := by
  intro σ m hP
  obtain ⟨hpre, hpos, ⟨ka, hka⟩, hdf⟩ := hP
  have hR0 : S ≤ (rspOf m).toNat := hpre.1.1
  have hR8 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hpre.1.2.1
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hpS : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨gmw, gmnw, -⟩ := hpre.2.2.2.2.1.1 "malloc" hmS
  obtain ⟨gpw, gpnw, -⟩ := hpre.2.2.2.2.1.1 "posix_memalign" hpS
  have hgmp : Apart (gotAddr "malloc") 8 (gotAddr "posix_memalign") 8 :=
    List.pairwise_iff_getElem.mp hpre.2.2.2.2.1.2.2 0 3 (by decide) (by decide) (by decide)
  have h16 : (rspOf m - BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 16 := sub_toNat (by omega)
  have hnw0 : NoWrap (rspOf m - BitVec.ofNat 64 16) 24 := by unfold NoWrap; omega
  have hst0 : ∀ p, InRange (rspOf m - BitVec.ofNat 64 16) 24 p → scratchRet m S p := fun p h ↦ by
    rw [inRange_iff hnw0, h16] at h
    exact scratchRet_of_toNat hR0 hR8 (by omega) (by omega)
  have hap : ∀ l ∈ runtimeSyms, NoWrap (gotAddr l) 8 →
      Apart (rspOf m - BitVec.ofNat 64 16) 24 (gotAddr l) 8 := fun l hl hnw ↦
    (apart_of_not_inRange hnw hnw0 (by decide) fun i hi hin ↦
      hpre.2.2.2.2.2 l hl i hi (hst0 _ hin)).symm
  let env : Env := Env.ofMachine m [(rspOf m - BitVec.ofNat 64 16, 24), (gotAddr "malloc", 8),
    (gotAddr "posix_memalign", 8)] (fun _ ↦ 0) (Host.addrOf (k + b3Offset)).toBitVec
  have hwf : env.WF := Env.wf_of
    ⟨⟨mapped_stack hpre.1 (by omega) (by omega) fun _ h ↦ h, hnw0⟩, ⟨gmw.1, gmnw⟩, ⟨gpw.1, gpnw⟩,
      trivial⟩
    (.cons (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hap _ hmS gmnw
        · exact hap _ hpS gpnw)
      (.cons (fun e he ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact hgmp) (.cons (fun _ h ↦ nomatch h) .nil)))
  have hm : Match env entryS m :=
    ((match_ofMachine (m := m) (regions := [(rspOf m - BitVec.ofNat 64 16, 24),
      (gotAddr "malloc", 8), (gotAddr "posix_memalign", 8)]) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset)).toBitVec)
      (sregions := [24, 8, 8]) (known := [(.rsp, .ptr 0 16)])
      (labels := [("malloc@GOTPCREL", 1), ("posix_memalign@GOTPCREL", 2)]) (bounds := [])
      (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
      ⟨(sub16_add16 (rspOf m)).symm, trivial⟩
      ⟨rfl, rfl, trivial⟩ trivial trivial).withKnownBytes fun i hi ↦ by
        show m.dmem.get? (gotAddr "malloc" + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.label! "malloc").toBitVec i)
        rw [Nat.zero_add, gmw.byte hi, byteOf, Nat.pow_mul]).withKnownBytes fun i hi ↦ by
      show m.dmem.get? (gotAddr "posix_memalign" + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.label! "posix_memalign").toBitVec i)
      rw [Nat.zero_add, gpw.byte hi, byteOf, Nat.pow_mul]
  have hl0 : Kraken.label! rustAllocLabel = Host.addrOf (k + b0Offset) := hp.label rfl
  rw [hl0]
  refine exec_then (b0_in_code.trans hp.1 (by simp [b0])) e0.run hwf (by intro l h; cases h) hm
    fun s0 hm0 hpc0 ↦ ?_
  obtain ⟨c, hx0⟩ : ∃ c, e0.exit = .cond c ".LRustcRustAlloc_1" := ⟨_, rfl⟩
  rw [hx0] at hpc0
  simp only [PcOk] at hpc0
  by_cases hc : c.eval env = true
  · -- `posix_memalign(&out, max(align, 8), size)`
    simp only [hc, ↓reduceIte] at hpc0
    rw [hp.label (j := 10) rfl] at hpc0
    refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2.run hwf (fun _ _ ↦ rfl) hpc0 hm0
      fun s1 hm1 hpc1 ↦ ?_
    have hsp1 : rspOf s1.data = rspOf m - BitVec.ofNat 64 16 := by
      show s1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp (.ptr 0 0) rfl]
      exact sub16_add0 _
    have hdi1 : reg s1.data .rdi = rspOf m - BitVec.ofNat 64 8 := by
      show s1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi (.ptr 0 8) rfl]
      exact sub16_add8' _
    have hdx1 : reg s1.data .rdx = reg m .rdi := hm1.regs .rdx (.reg .rdi) rfl
    have hsi1 : reg s1.data .rsi = (Sym.ite (SBool.cmp .ult .W64 (.reg .rsi) (.lit 9)).not
        (.reg .rsi) (.lit 8)).eval env := hm1.regs .rsi _ rfl
    have hsv1 : Saved m s1.data := Match.saved hm hm1 hwf rfl (by decide)
    have hk1 : Kept m.dmem s1.data.dmem := hsv1.2
    have hwr : ∀ p, Written env e2.out p → scratch m S p := by
      rintro p ⟨w, hw, b, sz, hb, hb1, hb2⟩
      have hw' : w.r = 0 ∧ w.off + w.n ≤ 16 :=
        (by decide : ∀ w ∈ e2.out.mem, w.r = 0 ∧ w.off + w.n ≤ 16) w hw
      rw [hw'.1] at hb
      have hb' : b = rspOf m - BitVec.ofNat 64 16 := (Prod.mk.inj (Option.some.inj hb)).1.symm
      subst hb'
      rw [h16] at hb1 hb2
      exact scratch_of_toNat hR0 (by omega) (by omega)
    have hs1 : SameOutside m.dmem s1.data.dmem (scratch m S) := fun p hp ↦
      hm1.sameOutside hwf p fun h ↦ hp (hwr p h)
    have h8' : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := sub_toNat (by omega)
    have hnw8 : NoWrap (rspOf m - BitVec.ofNat 64 8) 16 := by unfold NoWrap; rw [h8']; omega
    have hout : ∀ p, InRange (rspOf m - BitVec.ofNat 64 8) 8 p → scratch m S p := fun p h ↦ by
      rw [inRange_iff (by rw [h8']; omega), h8'] at h
      exact scratch_of_toNat hR0 (by omega) (by omega)
    obtain ⟨⟨j, hj3, hj⟩, hdvd⟩ := palign (env := env) hka
    have hscm : ∀ p, scratch s1.data Sm p → scratch m S p := fun p ↦
      scratch_mono hR0 (by omega) hsp1
    refine Eventually.bind (Spec.apply (hpm σ) hpc1.1 ⟨rtPre_call hpre hk1 hs1 hsp1 (by omega),
      ⟨j, hj3, by rw [hsi1]; exact hj⟩, by rw [hdi1]; exact mapped_stack hpre.1 (by omega) (by omega) hk1,
      by rw [hdi1]; unfold NoWrap; rw [h8']; omega, fun i hi ↦ ?_, fun l hl i hi hin ↦ ?_,
      by rw [hdx1]; exact hpos, hm1.df.trans hdf⟩) fun s2 ⟨h1, h2, ⟨σ', hres⟩, hdf2⟩ ↦ ?_
    · rw [hdi1]
      have hin : InRange (rspOf m - BitVec.ofNat 64 8) 8 (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
        rw [inRange_iff (by rw [h8']; omega), toNat_add_ofNat _ _ (by rw [h8']; omega), h8']
        omega
      refine ⟨fun ho ↦ hpre.2.2.2.1 _ (scratch_scratchRet (hout _ hin)) ho, fun hsr ↦ ?_⟩
      have := toNat_of_scratchRet (m := s1.data) (by rw [hsp1, h16]; omega) (by rw [hsp1, h16]; omega) hsr
      rw [hsp1, h16, toNat_add_ofNat _ _ (by rw [h8']; omega), h8'] at this
      omega
    · rw [hdi1] at hin
      exact hpre.2.2.2.2.2 l hl i hi (scratch_scratchRet (hout _ hin))
    have hsp2 : rspOf s2.data = rspOf m - BitVec.ofNat 64 8 := by rw [h2, hsp1, sub16_add8]
    have hcommon : Saved s1.data s2.data ∧ SameOutside s1.data.dmem s2.data.dmem (fun p ↦
        σ.own p ∨ scratch s1.data Sm p ∨ InRange (reg s1.data .rdi) 8 p ∨
          (s1.data.dmem.get? p).isNone) := by
      rcases hres with ⟨-, q, hpost, -⟩ | ⟨-, hpost, -⟩
      · exact ⟨hpost.1, hpost.2.2.2.1⟩
      · refine ⟨hpost.1, fun p hp ↦ hpost.2.2.2.1 p fun h ↦ hp ?_⟩
        rcases h with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact h.elim
        · exact .inr (.inr (.inr h))
    have hret8 : ∀ i < 8, s2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hns := not_scratch_ret hR0 hR8 hi
      rw [hcommon.2 _ ?_, hs1 _ hns]
      rintro (h | h | h | h)
      · exact hpre.2.2.2.1 _ (ret_scratchRet hR0 hR8 hi) h
      · exact hns (hscm _ h)
      · rw [hdi1] at h
        exact hns (hout _ h)
      · have := hk1 _ (mapped_of_scratchRet hpre.1 (ret_scratchRet hR0 hR8 hi))
        cases hx : s1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) <;> simp_all
    have hk2 : Kept m.dmem s2.data.dmem := fun p hp ↦ hcommon.1.2 p (hk1 p hp)
    let env2 : Env := Env.ofMachine s2.data [(rspOf m - BitVec.ofNat 64 8, 16)]
    have hwf2 : env2.WF := Env.wf_of ⟨⟨mapped_stack hpre.1 (by omega) (by omega) hk2,
      hnw8⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hm2 : Match env2 afterS s2.data := match_ofMachine ⟨rfl, trivial⟩
      ⟨by
        show rspOf s2.data = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 0
        rw [hsp2, sub8_add0], trivial⟩ trivial trivial trivial
    have hpc2 : s2.pc = Host.addrOf (k + b3Offset) := h1.trans hpc1.2
    have hretm : retOf m = Int64.ofBitVec ((Sym.load 0 8 8).eval env2) := by
      have hread := hm2.read hwf2 (r := 0) (o := 8) (n := 8) rfl (by decide) (by decide)
      rw [show env2.base 0 + BitVec.ofNat 64 8 = rspOf m by
        exact sub8_add8 _,
        loadInt_congr hret8] at hread
      exact retOf_of_loadInt hread
    have hrsp4 : ∀ st : MachineState, Match env2 e4.out st.data ∨ Match env2 e5.out st.data →
        rspOf st.data = rspOf m + 8#64 := by
      intro st hst
      show st.data.regs.get64 .rsp = _
      rcases hst with hst | hst <;> rw [hst.regs .rsp (.ptr 0 16) rfl] <;>
        exact sub8_add16 _
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) e3.run hwf2 (by intro l h; cases h) hpc2 hm2
      fun s3 hm3 hpc3 ↦ ?_
    have hpc3 : s3.pc = if ((SBool.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax))
        (.lit 0)).not).eval env2 then Kraken.label! ".LRustcRustAlloc_2"
        else Host.addrOf (k + b3Offset + b3.length) := hpc3
    rw [c3_eval] at hpc3
    rcases hres with ⟨h0, q, hpost, hng, hwq, hh, hal, hl⟩ | ⟨h0, hpost, hl⟩
    · -- success: `out` holds the block
      have h0' : (env2.regs .rax).setWidth 32 = 0 := h0
      simp only [h0', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
      refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) e4.run hwf2 (by intro l h; cases h)
        hpc3 hm3 fun s4 hm4 hpc4 ↦ .done _ ⟨?_, hrsp4 s4 (.inl hm4), ⟨σ', ?_⟩, hm4.df.trans hdf2⟩
      · exact hpc4.trans hretm.symm
      have hd4 : s4.data.dmem = s2.data.dmem := hm4.dmem_eq hwf2 rfl
      have hsv4 : Saved s2.data s4.data := Match.saved hm2 hm4 hwf2 rfl (by decide)
      have hrax4 : reg s4.data .rax = q := by
        show s4.data.regs.get64 .rax = _
        rw [hm4.regs .rax (.load 0 0 8) rfl]
        refine load_of_word ?_
        show WordAt s2.data.dmem (rspOf m - BitVec.ofNat 64 8 + BitVec.ofNat 64 0) 8 q.toNat
        rw [BitVec.add_zero, ← hdi1]
        exact hwq
      rw [hrax4]
      rw [hdx1] at hh hl
      refine ⟨lift_post hk1 hs1 hscm (fun p h ↦ hout p (hdi1 ▸ h)) hsv1.1 hpost hng hd4 hsv4.1,
        .inr ⟨(hpost.2.2.1.2.2 _ (by rw [hl]; exact List.mem_cons_self ..)).2.2.1,
          lift_handed hpre hk1 hd4 hh, hdvd q (by rw [← hsi1]; exact hal), hl⟩⟩
    · -- failure: a null pointer
      have h0' : ¬ (env2.regs .rax).setWidth 32 = 0 := h0
      simp only [h0', decide_false, Bool.not_false, ↓reduceIte] at hpc3
      rw [hp.label (j := 24) rfl] at hpc3
      refine exec_at (b5_in_code.trans hp.1 (by simp [b5])) e5.run hwf2 (by intro l h; cases h)
        hpc3 hm3 fun s4 hm4 hpc4 ↦ .done _ ⟨?_, hrsp4 s4 (.inr hm4), ⟨σ', ?_⟩, hm4.df.trans hdf2⟩
      · exact hpc4.trans hretm.symm
      have hd4 : s4.data.dmem = s2.data.dmem := hm4.dmem_eq hwf2 rfl
      have hsv4 : Saved s2.data s4.data := Match.saved hm2 hm4 hwf2 rfl (by decide)
      have hrax4 : reg s4.data .rax = 0 := hm4.regs .rax (.lit 0) rfl
      rw [hrax4]
      exact ⟨lift_post hk1 hs1 hscm (G := fun _ ↦ False) (fun _ h ↦ h.elim) hsv1.1 hpost
        (noGift_of_post hpost) hd4 hsv4.1, .inl ⟨rfl, hl⟩⟩
  -- `malloc(size)`, a tail call
  simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc0
  have hsmall := small_of_c0 hx0 (by simpa using hc)
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) e1.run hwf (by intro l h; cases h)
    hpc0 hm0 fun s1 hm1 hpc1 ↦ ?_
  have hpc1 : s1.pc = Kraken.label! "malloc" := hpc1
  have hd1 : s1.data.dmem = m.dmem := hm1.dmem_eq hwf rfl
  have hsp1 : rspOf s1.data = rspOf m := by
    show s1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp (.ptr 0 16) rfl]
    exact sub16_add16 _
  have hdi1 : reg s1.data .rdi = reg m .rdi := hm1.regs .rdi (.reg .rdi) rfl
  have hsv1 : Saved m s1.data := Match.saved hm hm1 hwf rfl (by decide)
  have hk1 : Kept m.dmem s1.data.dmem := by rw [hd1]; exact fun _ h ↦ h
  have hs1 : SameOutside m.dmem s1.data.dmem (scratch m S) := fun _ _ ↦ by rw [hd1]
  have hsp1' : rspOf s1.data = rspOf m - BitVec.ofNat 64 0 := by rw [hsp1, BitVec.sub_zero]
  refine Eventually.mono (Spec.apply (hmal σ) hpc1 ⟨rtPre_call hpre hk1 hs1 hsp1' (by omega),
    by rw [hdi1]; exact hpos, hm1.df.trans hdf⟩) fun s2 ⟨h1, h2, ⟨σ', hal⟩, hdf2⟩ ↦
      ⟨?_, by rw [h2, hsp1], ⟨σ', ?_⟩, hdf2⟩
  · rw [h1]
    unfold retOf
    rw [hsp1, hd1]
  rw [hdi1] at hal
  refine ⟨lift_post (m3 := s2.data) hk1 hs1 (fun p ↦ scratch_mono hR0 (by omega) hsp1')
    (G := fun _ ↦ False) (fun _ h ↦ h.elim) hsv1.1 hal.1 (noGift_of_post hal.1) rfl
    (fun _ _ ↦ rfl), ?_⟩
  rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hh, hal', hl⟩
  · exact .inl ⟨h0, hl⟩
  refine .inr ⟨h0, lift_handed hpre hk1 rfl hh, ?_, hl⟩
  have hk4 : ka ≤ 4 := Nat.le_of_not_lt fun hk ↦ by
    have : 2 ^ 5 ≤ 2 ^ ka := Nat.pow_le_pow_right (by decide) hk
    have : (reg m .rsi).toNat < 17 := hsmall.1
    omega
  rw [hka]
  exact hal' ka hk4 (by rw [← hka]; exact hsmall.2)

end

#guard_axioms rustAlloc_spec

end ProverAsm.Runtime.X64.RustAlloc
