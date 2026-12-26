module

public import ProverAsm.Bus.X64.Products.Slots.Shape
public import ProverAsm.Bus.X64.Products.Slots.Admissible
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Calib.Run

/-!
# A slot trampoline's claim: its frame and what memory holds along it

The claim's context (`Ctx`): what `SlotJobSpec`'s precondition gives at the trampoline's entry, with
the trampoline's stack `S` holding its frame (`fr n` bytes, `fb`) and the closure's (`S'`).

- The frame as an interval of addresses (`fb_toNat`, `frame_scratch`), mapped (`frame_mapped`), apart
  from the job's bytes (`JS`, `frame_apart`).
- The worker's slot (`slotB_*`), the job's bytes mapped (`JS_mapped`).
- `MemOk`: memory after `__tls_get_addr`, the same as at the entry but on the stack, the runtime's
  memory and what was unmapped, the saved registers and the return address in place (`Saves`).
- `Mid`: memory along the claim, the expected memory `e` (the tasks' outputs so far) but in the
  stack below the saved registers (`Low`) and the slot.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus LeanVM.Parameters

@[expose] public section

/-- The frame's base: `fr n` below the entry's RSP. -/
abbrev fb (n : Nat) (m : MachineData) : BitVec 64 := stackBelow m (fr n)

/-- The job's bytes, `SlotJobSpec`'s `J`. -/
abbrev JS [Kraken.Labels] (y : SlotView) (cell : BitVec 64) (inputs W : BitVec 64 → Prop)
    (p : BitVec 64) : Prop :=
  y.J cell p ∨ RodataBytes p ∨ inputs p ∨ W p

/-- What the trampoline's proof uses of a claim's precondition, `n` `ymm`s, the closure's stack
`S'`. -/
structure Ctx [Kraken.Labels] (n S S' : Nat) (y : SlotView) (cell : BitVec 64) (tasks : Nat)
    (P : DataMem → Prop) (inputs W : BitVec 64 → Prop) (σ : RtState) (c : Claim) (m : MachineData) :
    Prop where
  hS : S' + fr n ≤ S
  hk : 3 * y.k = 4 * n
  hn : 0 < n
  st : StackOk m S
  al : (rspOf m).toNat % 16 = 8
  inv : y.Inv m.dmem
  ro : RodataIn m.dmem
  reads : Reads inputs P m.dmem
  ap : ∀ p, inputs p ∨ RodataBytes p → ¬ y.Slots p ∧ ¬ W p
  wsl : ∀ p, W p → ¬ y.Slots p
  mp : ∀ p, inputs p ∨ W p → (m.dmem.get? p).isSome
  claim : ClaimOf y.T tasks c
  cw : WordAt m.dmem cell 8 c.worker
  cellNW : cell.toNat + 8 ≤ 2 ^ 64
  J : ∀ p, scratchRet m S p → ¬ JS y cell inputs W p
  offRt : ∀ p, JS y cell inputs W p ∨ scratchRet m S p → ¬ σ.own p ∧ GotApart p 1
  rdi : reg m .rdi = y.data
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  df : m.df = false

/-- The constants are not empty. -/
theorem rodata_pos : ∀ t ∈ productsRodata, 0 < t.2.length := by decide

/-- The saved registers, in their words of the frame (`b0`'s pushes). -/
def Saves (n : Nat) (m : MachineData) (d : DataMem) : Prop :=
  WordAt d (fb n m + BitVec.ofNat 64 (fr n - 48)) 8 (reg m .rbx).toNat ∧
    WordAt d (fb n m + BitVec.ofNat 64 (fr n - 40)) 8 (reg m .r12).toNat ∧
    WordAt d (fb n m + BitVec.ofNat 64 (fr n - 32)) 8 (reg m .r13).toNat ∧
    WordAt d (fb n m + BitVec.ofNat 64 (fr n - 24)) 8 (reg m .r14).toNat ∧
    WordAt d (fb n m + BitVec.ofNat 64 (fr n - 16)) 8 (reg m .r15).toNat ∧
    WordAt d (fb n m + BitVec.ofNat 64 (fr n - 8)) 8 (reg m .rbp).toNat

/-- Memory `d` after `__tls_get_addr`, from `m`, the runtime at `σ`: the same as `m`'s but on the
stack, the runtime's memory and what was unmapped; the mapped memory kept; the saved registers and
the return address in place. -/
structure MemOk (n S : Nat) (σ : RtState) (m : MachineData) (d : DataMem) : Prop where
  same : ∀ p, ¬ scratch m S p → ¬ σ.own p → (m.dmem.get? p).isSome → d.get? p = m.dmem.get? p
  kept : KeptOff σ.own m.dmem d
  saves : Saves n m d
  ret : ∀ j < 8, d.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)

/-- The trampoline's stack below its saved registers. -/
def Low (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 S) (S - 48) p

/-- Memory along the claim: the expected memory `e` but in `Low` and the worker's slot, `e`'s
mapped memory kept. -/
def Mid (S : Nat) (y : SlotView) (w : Nat) (m : MachineData) (e d : DataMem) : Prop :=
  SameOutside e d (fun p ↦ Low m S p ∨ y.SlotB w p) ∧ Kept e d

end

public section

/-- A word written byte by byte reads back. -/
theorem wordAt_of_bytesAt {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf x))) : WordAt d a 8 x.toNat := by
  refine wordAt_of_digits x.isLt fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

theorem ofNat_wordOf {d : DataMem} {a x : BitVec 64} {n : Nat} (h : WordAt d a n x.toNat) :
    BitVec.ofNat 64 (wordOf d a n) = x := by
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem reg_of_keepsAll [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    {rs : List Reg64} (hregs : ∀ r v, S.reg r = some v → reg m r = v.eval env)
    (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) : reg m r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hregs r _ this

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at *
  omega

/-- Two ranges, the second's bytes none in the first, are apart. -/
theorem apart_of_not_inRange {a b : BitVec 64} {N n : Nat} (ha : a.toNat + N ≤ 2 ^ 64)
    (hN : 0 < N) (hn : 0 < n) (h : ∀ i < n, ¬ InRange a N (b + BitVec.ofNat 64 i)) :
    Apart a N b n := by
  unfold Apart
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · refine h 0 hn ?_
    rw [Sym.inRange_iff ha, BitVec.add_zero]
    omega
  · refine h (a.toNat - b.toNat) (by omega) ?_
    rw [Sym.inRange_iff ha, Sym.toNat_add_ofNat _ _ (by omega)]
    omega

theorem inRange_self_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add hn hi

theorem inRange_add_lt {a : BitVec 64} {n j : Nat} (hj : j < n) (h64 : j < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  exact hj

theorem fr_mod (n : Nat) : fr n % 16 = 0 := by unfold fr; omega

/-- `j` bytes into a callee's stack `S'`, `F` below the caller's RSP `a`, is `S - F - S' + j` bytes
into the caller's stack `S`. -/
theorem stack_shift {a : BitVec 64} {S F S' j : Nat} (h : F + S' ≤ S) (hS : S < 2 ^ 64) :
    a - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F - S' + j) =
      a - BitVec.ofNat 64 F - BitVec.ofNat 64 S' + BitVec.ofNat 64 j := by
  have e1 : BitVec.ofNat 64 (S - F - S' + j) =
      BitVec.ofNat 64 S - BitVec.ofNat 64 F - BitVec.ofNat 64 S' + BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add, BitVec.ofNat_sub_ofNat_of_le, BitVec.ofNat_sub_ofNat_of_le] <;> omega
  rw [e1]
  bv_omega

section
variable [Kraken.Labels] {n S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}

theorem Ctx.fr_le (hx : Ctx n S S' y cell tasks P inputs W σ c m) : fr n ≤ S := by
  have := hx.hS; omega

theorem Ctx.rsp_ge (hx : Ctx n S S' y cell tasks P inputs W σ c m) : S ≤ (rspOf m).toNat := hx.st.1

theorem Ctx.rsp_lt (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    (rspOf m).toNat + 8 ≤ 2 ^ 64 := hx.st.2.1

theorem Ctx.fb_toNat (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    (fb n m).toNat = (rspOf m).toNat - fr n :=
  ProverX64V3Clmul.Calib.stackBelow_toNat (by have := hx.rsp_ge; have := hx.fr_le; omega)

/-- A frame address as a number. -/
theorem Ctx.fb_add_toNat (hx : Ctx n S S' y cell tasks P inputs W σ c m) {o : Nat}
    (ho : o < fr n + 8) : (fb n m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - fr n + o := by
  have := hx.rsp_ge
  have := hx.rsp_lt
  have := hx.fr_le
  rw [Sym.toNat_add_ofNat _ _ (by rw [hx.fb_toNat]; omega), hx.fb_toNat]

omit [Kraken.Labels] in
/-- `scratchRet` as an interval of addresses. -/
theorem scratchRet_iff {m : MachineData} {S : Nat} (hs : StackOk m S) {p : BitVec 64} :
    scratchRet m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8 := by
  have := hs.1
  have := hs.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
/-- `scratch` as an interval of addresses. -/
theorem scratch_iff {m : MachineData} {S : Nat} (hs : StackOk m S) {p : BitVec 64} :
    scratch m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat := by
  have := hs.1
  have := hs.2.1
  unfold scratch
  rw [Sym.inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `Low` as an interval of addresses. -/
theorem low_iff (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64} :
    Low m S p ↔ (rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - 48 := by
  have := hx.rsp_ge
  have := hx.rsp_lt
  have := hx.fr_le
  have : 48 ≤ fr n := by unfold fr; omega
  unfold Low
  rw [Sym.inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A job byte is off the stack. -/
theorem Ctx.JS_off (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64}
    (hp : JS y cell inputs W p) : ¬ ((rspOf m).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 8) :=
  fun h ↦ hx.J p ((scratchRet_iff hx.st).mpr h) hp

/-- The frame is mapped. -/
theorem Ctx.frame_mapped (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    Mapped m.dmem (fb n m) (fr n + 8) := fun i hi ↦ by
  have := hx.rsp_ge
  have := hx.rsp_lt
  have := hx.fr_le
  have h := hx.st.2.2 (S - fr n + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fr n + i) =
    fb n m + BitVec.ofNat 64 i by unfold fb stackBelow; bv_omega] at h

theorem Ctx.frame_noWrap (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    (fb n m).toNat + (fr n + 8) ≤ 2 ^ 64 := by
  have := hx.rsp_ge
  have := hx.rsp_lt
  have := hx.fr_le
  rw [hx.fb_toNat]; omega

/-- A frame byte is no job byte. -/
theorem Ctx.frame_notJS (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64}
    (hp : InRange (fb n m) (fr n + 8) p) : ¬ JS y cell inputs W p := fun hj ↦ by
  have := hx.rsp_ge
  have := hx.fr_le
  rw [Sym.inRange_iff hx.frame_noWrap, hx.fb_toNat] at hp
  exact hx.JS_off hj ⟨by omega, by omega⟩

/-- A region of job bytes is apart from the frame. -/
theorem Ctx.frame_apart (hx : Ctx n S S' y cell tasks P inputs W σ c m) {a : BitVec 64} {k : Nat}
    (hk : 0 < k) (h : ∀ i < k, JS y cell inputs W (a + BitVec.ofNat 64 i)) :
    Apart (fb n m) (fr n + 8) a k :=
  apart_of_not_inRange hx.frame_noWrap (by omega) hk fun i hi hin ↦ hx.frame_notJS hin (h i hi)

/-! ### The worker's slot -/

theorem Ctx.stride (hx : Ctx n S S' y cell tasks P inputs W σ c m) : 8 + 24 * y.k ≤ y.stride :=
  hx.inv.2.2.2.1

theorem Ctx.slots_lt (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    y.slots.toNat + y.stride * y.T < 2 ^ 64 := hx.inv.2.2.1

/-- The slot's bytes, `8 + 32 n` of them. -/
theorem Ctx.slotB_len (hx : Ctx n S S' y cell tasks P inputs W σ c m) : 8 + 24 * y.k = 8 + 32 * n := by
  have := hx.hk; omega

theorem Ctx.slot_toNat (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    (y.slot c.worker).toNat = y.slots.toNat + y.stride * c.worker := by
  have h1 := hx.slots_lt
  have h2 := hx.claim.2.2
  have : y.stride * c.worker ≤ y.stride * y.T := Nat.mul_le_mul_left _ (by omega)
  simp only [SlotView.slot, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Ctx.slot_lt (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    (y.slot c.worker).toNat + (8 + 32 * n) ≤ 2 ^ 64 := by
  have h1 := hx.slots_lt
  have h2 := hx.claim.2.2
  have h3 := hx.stride
  have : y.stride * c.worker + y.stride ≤ y.stride * y.T := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
  rw [hx.slot_toNat, ← hx.slotB_len]
  omega

/-- A byte of the worker's slot is a slot byte. -/
theorem Ctx.slotB_slots (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64}
    (h : y.SlotB c.worker p) : y.Slots p := SlotView.slotB_in hx.stride hx.claim.2.2 h

theorem Ctx.slotB_JS (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64}
    (h : y.SlotB c.worker p) : JS y cell inputs W p := .inl (.inl (hx.slotB_slots h))

theorem Ctx.slotB_add (hx : Ctx n S S' y cell tasks P inputs W σ c m) {i : Nat}
    (hi : i < 8 + 32 * n) : y.SlotB c.worker (y.slot c.worker + BitVec.ofNat 64 i) := by
  unfold SlotView.SlotB
  rw [hx.slotB_len]
  exact inRange_self_add hi (by have := hx.slot_lt; omega)

/-- The job's bytes are mapped. -/
theorem Ctx.JS_mapped (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64}
    (hp : JS y cell inputs W p) : (m.dmem.get? p).isSome := by
  have hof : ∀ {a : BitVec 64} {k : Nat}, Mapped m.dmem a k → InRange a k p →
      (m.dmem.get? p).isSome := fun hm h ↦ by
    have := hm _ h
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rcases hp with (h | ⟨w, hw, h⟩ | h | h) | h | h | h
  · exact hof hx.inv.2.1 h
  · exact hof ((hx.inv.1 w hw).1.1) h
  · exact hof hx.inv.2.2.2.2.1.1 h
  · exact hof hx.cw.1 h
  · obtain ⟨t, ht, hin⟩ := h
    obtain ⟨tb, htb, rfl⟩ := List.mem_map.mp ht
    have hm : Mapped m.dmem (Kraken.label! tb.1).toBitVec tb.2.length := fun i hi ↦ by
      rw [(hx.ro tb htb).1 i hi]; rfl
    exact hof hm hin
  · exact hx.mp p (.inl h)
  · exact hx.mp p (.inr h)

theorem Ctx.slot_mapped (hx : Ctx n S S' y cell tasks P inputs W σ c m) :
    Mapped m.dmem (y.slot c.worker) (8 + 32 * n) := fun _ hi ↦
  hx.JS_mapped (hx.slotB_JS (hx.slotB_add hi))

/-- A region of bytes outside the slots is apart from the worker's slot. -/
theorem Ctx.slot_apart (hx : Ctx n S S' y cell tasks P inputs W σ c m) {a : BitVec 64} {k : Nat}
    (hk : 0 < k) (h : ∀ i < k, ¬ y.Slots (a + BitVec.ofNat 64 i)) :
    Apart (y.slot c.worker) (8 + 32 * n) a k :=
  apart_of_not_inRange hx.slot_lt (by omega) hk fun i hi hin ↦ h i hi (hx.slotB_slots (by
    unfold SlotView.SlotB; rw [hx.slotB_len]; exact hin))

/-! ### Memory along the claim -/

/-- A job byte is in no `Low`. -/
theorem Ctx.JS_notLow (hx : Ctx n S S' y cell tasks P inputs W σ c m) {p : BitVec 64}
    (hp : JS y cell inputs W p) : ¬ Low m S p := fun h ↦ by
  rw [low_iff hx] at h
  exact hx.JS_off hp ⟨h.1, by omega⟩

/-- A job byte after `__tls_get_addr` is as at the claim's start. -/
theorem Ctx.JS_dT (hx : Ctx n S S' y cell tasks P inputs W σ c m) {dT : DataMem}
    (hT : MemOk n S σ m dT) {p : BitVec 64} (hp : JS y cell inputs W p) : dT.get? p = m.dmem.get? p :=
  hT.same p (fun h ↦ hx.JS_off hp (by rw [scratch_iff hx.st] at h; omega))
    (hx.offRt p (.inl hp)).1 (hx.JS_mapped hp)

/-- A frame byte is not the runtime's. -/
theorem Ctx.frame_off (hx : Ctx n S S' y cell tasks P inputs W σ c m) {o : Nat} (ho : o < fr n + 8) :
    ¬ σ.own (fb n m + BitVec.ofNat 64 o) := by
  have := hx.rsp_ge
  have := hx.rsp_lt
  have := hx.fr_le
  refine (hx.offRt _ (.inr ?_)).1
  rw [scratchRet_iff hx.st, hx.fb_add_toNat ho]
  omega

/-- A word of the view is a job byte. -/
theorem word_JS {y : SlotView} {cell : BitVec 64} {inputs W : BitVec 64 → Prop}
    {a : BitVec 64} {v : Nat} (h : (a, v) ∈ y.words) {i : Nat} (hi : i < 8) :
    JS y cell inputs W (a + BitVec.ofNat 64 i) :=
  .inl (.inr (.inl ⟨_, h, inRange_self_add hi (by decide)⟩))

end

end

end ProverAsm.Bus.X64.Products.Tramp
