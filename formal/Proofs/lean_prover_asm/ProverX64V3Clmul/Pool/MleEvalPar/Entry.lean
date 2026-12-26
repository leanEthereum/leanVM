module

public import ProverX64V3Clmul.Pool.MleEvalPar.TrampExec
public import ProverX64V3Clmul.Pool.MleEvalPar.Contract
public import ProverX64V3Clmul.Runtime.Common
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Pool.GPowers.Seed
public import ProverAsm.Runtime.Hole

/-!
# The trampoline's entry and its call of `__tls_get_addr` (x86-64)

The frame (`fb`, the 152 bytes below the entry's RSP), the claim's facts the proof uses (`Ctx`),
the regions after the call (`regs1`, well formed: `env1_wf`), 192-bit words as three qwords
(`lane_of_wordAt24`), and `entry_run`: the prologue and the call of `__tls_get_addr` on
`WORKER_ID`'s `tls_index` (`TlsGetAddrSpec`), back at `b1` with RAX the thread's block, the
pushes in place (`Saves`), memory as at the entry outside the stack, the runtime's memory and what
was unmapped and the hole left unmapped (`MemOk`), and the runtime's state `σ'` after the call.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime
open ProverX64V3Clmul.Calib (stackBelow_toNat)

@[expose] public section

/-- The trampoline's frame: the 152 bytes below the entry's RSP. -/
abbrev fb (m : MachineData) : BitVec 64 := stackBelow m 152

/-- The callee-saved registers the prologue pushes, in their words of the frame. -/
def Saves (m : MachineData) (d : DataMem) : Prop :=
  WordAt d (fb m + 104#64) 8 (reg m .rbx).toNat ∧ WordAt d (fb m + 112#64) 8 (reg m .r12).toNat ∧
    WordAt d (fb m + 120#64) 8 (reg m .r13).toNat ∧ WordAt d (fb m + 128#64) 8 (reg m .r14).toNat ∧
    WordAt d (fb m + 136#64) 8 (reg m .r15).toNat ∧ WordAt d (fb m + 144#64) 8 (reg m .rbp).toNat

/-- Memory `d` in a run from `m`, the runtime at `σ`: the same as `m`'s outside the stack, the
runtime's memory, what was unmapped and the slot at `sl`; the mapped memory but the runtime's kept; the saved
registers and the return address in place; no byte of the hole unmapped at `m` mapped. -/
structure MemOk (S : Nat) (σ : RtState) (W : BitVec 64 → Prop) (m : MachineData) (d : DataMem) :
    Prop where
  same : ∀ p, ¬ scratch m S p → ¬ σ.own p → (m.dmem.get? p).isSome → ¬ W p →
    d.get? p = m.dmem.get? p
  kept : KeptOff σ.own m.dmem d
  saves : Saves m d
  ret : ∀ j < 8, d.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)
  hole : ∀ p, InHole p → (m.dmem.get? p).isNone → (d.get? p).isNone

/-- Memory `d` in a run from `m`, on the claim's own bytes: its job's bytes as at `m`, but for the other workers' slots; its
stack and the job's bytes mapped; the saved registers and the return address in place. After `__tls_get_addr` a claim that
runs beside others knows no more. -/
structure MemIn [Kraken.Labels] (S : Nat) (y : MleLayout) (cell : BitVec 64) (w : Nat) (m : MachineData) (d : DataMem) :
    Prop where
  same : ∀ p, MleJ y cell p → ¬ y.Slots p ∨ InRange (y.slot w) 32 p → d.get? p = m.dmem.get? p
  kept : ∀ p, scratchRet m S p ∨ MleJ y cell p → (d.get? p).isSome
  saves : Saves m d
  ret : ∀ j < 8, d.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)

/-- `Rd` and `Wr` hold what the trampoline of a claim of worker `w`, entered at `m`, accesses: the job's bytes but the other
workers' slots; its stack and its worker's slot. -/
structure MleIn [Kraken.Labels] (S : Nat) (y : MleLayout) (cell : BitVec 64) (w : Nat) (m : MachineData)
    (Rd Wr : BitVec 64 → Prop) : Prop where
  rd : ∀ p, MleJ y cell p → ¬ y.Slots p → Rd p
  slot : ∀ p, InRange (y.slot w) 32 p → Rd p ∧ Wr p
  stk : ∀ p, scratchRet m S p → Rd p ∧ Wr p

/-- What the trampoline's proof uses of a claim's precondition. -/
structure Ctx [Kraken.Labels] (S S' : Nat) (y : MleLayout) (cell : BitVec 64)
    (m : MachineData) (c : Claim) : Prop where
  hS : S' + 152 ≤ S
  st : StackOk m S
  al : (rspOf m).toNat % 16 = 8
  inv : MleInv y m.dmem
  claim : ClaimOf y.T y.rows c
  cw : WordAt m.dmem cell 8 c.worker
  cellNW : cell.toNat + 8 ≤ 2 ^ 64
  cellSl : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i)
  J : ∀ p, scratchRet m S p → ¬ MleJ y cell p
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  df : m.df = false

/-- The regions after `__tls_get_addr`: the frame, the environment's words, the view, the
worker's `WORKER_ID`, the word `cl`, the worker's slot. -/
def regs1 (m : MachineData) (y : MleLayout) (cell : BitVec 64) (w : Nat) : List (BitVec 64 × Nat) :=
  [(fb m, 160), (y.data, 16), (y.s, 24), (cell, 8), (y.cl, 8), (y.slot w, 32)]

end

public section

theorem fb_toNat {m : MachineData} (h : 152 ≤ (rspOf m).toNat) :
    (fb m).toNat = (rspOf m).toNat - 152 :=
  stackBelow_toNat h

/-- A byte at offset `o < 160` of the frame is in the trampoline's stack, `S ≥ 152`. -/
theorem frame_inStack {m : MachineData} {S : Nat} (hst : StackOk m S) (hS : 152 ≤ S) {o : Nat}
    (ho : o < 160) : scratchRet m S (fb m + BitVec.ofNat 64 o) := by
  have h1 := hst.1
  have h2 := hst.2.1
  unfold scratchRet InRange fb stackBelow
  bv_omega

theorem frame_inStack' {m : MachineData} {S : Nat} (hst : StackOk m S) (hS : 152 ≤ S)
    {p : BitVec 64} (hp : InRange (fb m) 160 p) : scratchRet m S p := by
  have h1 := hst.1
  have h2 := hst.2.1
  unfold scratchRet InRange fb stackBelow at *
  bv_omega

theorem frame_scratch {m : MachineData} {S : Nat} (hst : StackOk m S) (hS : 152 ≤ S)
    {p : BitVec 64} (hp : InRange (fb m) 152 p) : scratch m S p := by
  have h1 := hst.1
  have h2 := hst.2.1
  unfold scratch InRange fb stackBelow at *
  bv_omega

/-- Two ranges, the second's bytes none in the first, are apart. -/
theorem apart_of_not_inRange {a b : BitVec 64} {N n : Nat} (ha : a.toNat + N ≤ 2 ^ 64)
    (hN : 0 < N) (hn : 0 < n)
    (h : ∀ i < n, ¬ InRange a N (b + BitVec.ofNat 64 i)) : Apart a N b n := by
  unfold Apart
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · refine h 0 hn ?_
    rw [inRange_iff ha, BitVec.add_zero]
    omega
  · refine h (a.toNat - b.toNat) (by omega) ?_
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

/-- An 8-byte write's bytes are its value's word. -/
theorem wordAt_of_bytesAt {d : DataMem} {a x : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf x))) : WordAt d a 8 x.toNat := by
  refine wordAt_of_digits x.isLt fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

theorem ofNat_wordOf {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    BitVec.ofNat 64 (wordOf d a 8) = x := by
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem reg_of_keepsAll [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    {rs : List Reg64} (hregs : ∀ r v, S.reg r = some v → reg m r = v.eval env)
    (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) : reg m r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hregs r _ this


section
variable [Kraken.Labels] {S S' : Nat} {y : MleLayout} {cell : BitVec 64}
  {m : MachineData} {c : Claim}

omit [Kraken.Labels] in
theorem inRange_self_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add hn hi

/-- A byte of a word of `y.words` is a job byte. -/
theorem word_inJ {a : BitVec 64} {v : Nat} (h : (a, v) ∈ y.words) {i : Nat} (hi : i < 8) :
    MleJ y cell (a + BitVec.ofNat 64 i) :=
  .inr (.inr (.inl ⟨_, h, inRange_self_add hi (by decide)⟩))

/-- The bytes of `n` consecutive words of `y.words` from `a` are job bytes. -/
theorem words_inJ {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, ∃ v, (a + BitVec.ofNat 64 (8 * j), v) ∈ y.words) {i : Nat} (hi : i < 8 * n) :
    MleJ y cell (a + BitVec.ofNat 64 i) := by
  obtain ⟨v, hv⟩ := h (i / 8) (by omega)
  have := word_inJ (cell := cell) hv (i := i % 8) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this

theorem slot_lt (hx : Ctx S S' y cell m c) : (y.slot c.worker).toNat + 32 ≤ 2 ^ 64 := by
  have h1 := hx.inv.ok.slots_lt
  have h2 := hx.claim.2.2
  simp only [MleLayout.slot, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_mapped (hx : Ctx S S' y cell m c) : Mapped m.dmem (y.slot c.worker) 32 := fun i hi ↦ by
  have h1 := hx.inv.ok.slots_lt
  have h2 := hx.claim.2.2
  have := hx.inv.slots_mapped (128 * c.worker + i) (by omega)
  rwa [MleLayout.slot, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A job byte is mapped. -/
theorem J_mapped (hx : Ctx S S' y cell m c) {p : BitVec 64} (hp : MleJ y cell p) :
    (m.dmem.get? p).isSome := by
  have hinv := hx.inv
  have hof : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → InRange a n p →
      (m.dmem.get? p).isSome := fun hm h ↦ by
    have := hm _ h
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rcases hp with h | h | ⟨w, hw, h⟩ | h | h | h | h
  · exact hof hinv.slots_mapped h
  · rcases h with h | h | h
    · exact hof hinv.high_mapped h
    · exact hof hinv.low_mapped h
    · exact hof hinv.table_mapped h
  · exact hof (hinv.words w hw).1 h
  · exact hof hinv.lv_byte.1 h
  · exact hof hinv.const_mapped h
  · exact hof hinv.tls_mapped h
  · exact hof hx.cw.1 h

theorem frame_mapped (hx : Ctx S S' y cell m c) : Mapped m.dmem (fb m) 160 := fun i hi ↦ by
  have hst := hx.st
  have h1 := hst.1
  have h2 := hst.2.1
  have hS := hx.hS
  have := hst.2.2 (S - 152 + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 152 + i) =
    fb m + BitVec.ofNat 64 i by unfold fb stackBelow; bv_omega] at this

/-- Frame bytes are no job bytes. -/
theorem frame_notJ (hx : Ctx S S' y cell m c) {p : BitVec 64} (hp : InRange (fb m) 160 p) :
    ¬ MleJ y cell p := hx.J p (frame_inStack' hx.st (by have := hx.hS; omega) hp)

/-- A region of job bytes is apart from the frame. -/
theorem frame_apart (hx : Ctx S S' y cell m c) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, MleJ y cell (a + BitVec.ofNat 64 i)) : Apart (fb m) 160 a n := by
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hS := hx.hS
  exact apart_of_not_inRange (by unfold fb stackBelow; bv_omega) (by decide) hn
    fun i hi hin ↦ frame_notJ hx hin (h i hi)

/-- A region of bytes outside the slots is apart from the worker's slot. -/
theorem slot_apart' (hx : Ctx S S' y cell m c) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, ¬ y.Slots (a + BitVec.ofNat 64 i)) : Apart (y.slot c.worker) 32 a n :=
  apart_of_not_inRange (slot_lt hx) (by decide) hn
    fun i hi hin ↦ h i hi (slot_in hx.inv.ok hx.claim.2.2 hin)

omit [Kraken.Labels] in
theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at *
  omega

/-- What the job's invariant names is no slot. -/
theorem inv_notSlot {d : DataMem} (h : MleInv y d) {q : BitVec 64} (hq : (∃ w ∈ y.words, InRange w.1 8 q) ∨
    InRange y.lvp 1 q ∨ InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q) : ¬ y.Slots q := by
  have hrel : ∀ a : BitVec 64, a + BitVec.ofNat 64 (q - a).toNat = q := fun a ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rcases hq with ⟨w, hw, hq⟩ | hq | hq | hq
  · exact hrel w.1 ▸ (h.words_apart w hw).2 (q - w.1).toNat (by unfold InRange at hq; omega)
  · obtain rfl : q = y.lvp := by unfold InRange at hq; bv_omega
    exact h.lv_apart
  · exact hrel (addrOf mleConst) ▸ h.const_apart (q - addrOf mleConst).toNat (by unfold InRange at hq; omega)
  · exact hrel (addrOf mleTlsIndex) ▸ h.tls_apart (q - addrOf mleTlsIndex).toNat (by unfold InRange at hq; omega)

/-- What the job's invariant names is of the job. -/
theorem inv_inJ {q : BitVec 64} (hq : (∃ w ∈ y.words, InRange w.1 8 q) ∨ InRange y.lvp 1 q ∨
    InRange (addrOf mleConst) 16 q ∨ InRange (addrOf mleTlsIndex) 16 q) : MleJ y cell q := by
  rcases hq with h | h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))

/-- **The invariant needs only the bytes it names, and the job's bytes mapped.** -/
theorem mleInv_of_mapped {d d' : DataMem} (h : MleInv y d)
    (hm : ∀ p, y.Slots p ∨ y.Reads p ∨ InRange (addrOf mleConst) 16 p ∨ InRange (addrOf mleTlsIndex) 16 p →
      (d'.get? p).isSome)
    (ha : ∀ p, ((∃ w ∈ y.words, InRange w.1 8 p) ∨ InRange y.lvp 1 p ∨ InRange (addrOf mleConst) 16 p ∨
      InRange (addrOf mleTlsIndex) 16 p) → d'.get? p = d.get? p) : MleInv y d' := by
  have h1 := h.ok.slots_lt
  have h2 := h.ok.hp_lt
  have h3 := h.ok.wp_lt
  have h4 := h.ok.tp_lt
  exact ⟨fun w hw ↦ (h.words w hw).of_agree fun i hi ↦ ha _ (.inl ⟨w, hw, inRange_ofNat hi (by decide)⟩),
    h.lv_byte.of_agree fun i hi ↦ ha _ (.inr (.inl (inRange_ofNat hi (by decide)))), h.ok,
    fun i hi ↦ hm _ (.inl (inRange_ofNat hi (by omega))),
    fun i hi ↦ hm _ (.inr (.inl (.inl (inRange_ofNat hi (by omega))))),
    fun i hi ↦ hm _ (.inr (.inl (.inr (.inl (inRange_ofNat hi (by omega)))))),
    fun i hi ↦ hm _ (.inr (.inl (.inr (.inr (inRange_ofNat hi (by omega)))))),
    fun i hi ↦ hm _ (.inr (.inr (.inl (inRange_ofNat hi (by decide))))),
    h.const_val.of_agree fun i hi ↦ ha _ (.inr (.inr (.inl (inRange_ofNat hi (by decide))))), h.const_aligned,
    h.words_apart, h.lv_apart, h.const_apart, fun i hi ↦ hm _ (.inr (.inr (.inr (inRange_ofNat hi (by decide))))),
    h.tls_noWrap, h.tls_off.of_agree fun i hi ↦ ha _ (.inr (.inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_ofNat (by omega) (by decide))))), h.tls_apart, h.groups_noWrap⟩

/-- `MemIn` keeps the job's invariant. -/
theorem MemIn.inv {w : Nat} {d : DataMem} (hT : MemIn S y cell w m d) (h : MleInv y m.dmem) : MleInv y d :=
  mleInv_of_mapped h (fun p hp ↦ hT.kept p (.inr (by
    rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact inv_inJ (.inr (.inr (.inl hp)))
    · exact inv_inJ (.inr (.inr (.inr hp)))))) fun p hp ↦ hT.same p (inv_inJ hp) (.inl (inv_notSlot h hp))

/-- What a run alone knows of memory is enough. -/
theorem MemOk.toIn {σ : RtState} {d : DataMem} (h : MemOk S σ (fun _ ↦ False) m d) (hx : Ctx S S' y cell m c)
    (hoff : ∀ p, scratchRet m S p ∨ MleJ y cell p → ¬ σ.own p) : MemIn S y cell c.worker m d where
  same p hp _ := h.same p (fun hs ↦ hx.J p (BarFix.toRet hs) hp) (hoff p (.inr hp)) (J_mapped hx hp) id
  kept p hp := h.kept p (hoff p hp) (hp.elim (LocalJob.mapped_at hx.st.2.2) (J_mapped hx))
  saves := h.saves
  ret := h.ret

/-- **The environment after `__tls_get_addr` is well formed**, in a memory where the claim's stack and the job's bytes are
mapped. -/
theorem env1_wf (hx : Ctx S S' y cell m c) {st : MachineData}
    (hk : ∀ p, scratchRet m S p ∨ MleJ y cell p → (st.dmem.get? p).isSome) (ret : BitVec 64) :
    ({ Env.ofMachine st (regs1 m y cell c.worker) (fun _ ↦ 0) ret with roRegions := [1, 2, 3, 4] } :
      Env).WFRo := by
  have hinv := hx.inv
  obtain ⟨hgd, hgs, -, -, -⟩ := hinv.groups_noWrap
  have hwd : ∀ j < 2, ∃ v, (y.data + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    · exact ⟨y.s.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.cl.toNat, by simp [MleLayout.words]⟩
  have hws : ∀ j < 3, ∃ v, (y.s + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    · exact ⟨y.slots.toNat, by simp [MleLayout.words]⟩
    · exact ⟨1, by simp [MleLayout.words]⟩
    · exact ⟨y.T, by simp [MleLayout.words]⟩
  have hwc : ∀ j < 1, ∃ v, (y.cl + BitVec.ofNat 64 (8 * j), v) ∈ y.words := fun j hj ↦ by
    interval_cases j
    exact ⟨y.mc.toNat, by simp [MleLayout.words]⟩
  have Jd : ∀ i < 16, MleJ y cell (y.data + BitVec.ofNat 64 i) := fun i hi ↦ words_inJ hwd hi
  have Js : ∀ i < 24, MleJ y cell (y.s + BitVec.ofNat 64 i) := fun i hi ↦ words_inJ hws hi
  have Jc : ∀ i < 8, MleJ y cell (cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inr (.inr (.inr (inRange_self_add hi (by decide)))))))
  have Jl : ∀ i < 8, MleJ y cell (y.cl + BitVec.ofNat 64 i) := fun i hi ↦ words_inJ hwc hi
  have Jsl : ∀ i < 32, MleJ y cell (y.slot c.worker + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (slot_in hinv.ok hx.claim.2.2 (inRange_self_add hi (by decide)))
  have hmJ : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, MleJ y cell (a + BitVec.ofNat 64 i)) →
      Mapped st.dmem a n := fun h i hi ↦ hk _ (.inr (h i hi))
  -- Bytes of the words are not the slots.
  have hnsl : ∀ {a : BitVec 64} {n : Nat} {k : Nat}, (∀ j < k, ∃ v, (a + BitVec.ofNat 64 (8 * j), v) ∈ y.words) →
      n ≤ 8 * k → ∀ i < n, ¬ y.Slots (a + BitVec.ofNat 64 i) := fun h hn i hi ↦ by
    obtain ⟨v, hv⟩ := h (i / 8) (by omega)
    have := (hinv.words_apart _ hv).2 (i % 8) (Nat.mod_lt _ (by decide))
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  have hfrNW : (fb m).toNat + 160 ≤ 2 ^ 64 := by
    have h1 := hx.st.1
    have h2 := hx.st.2.1
    have hS := hx.hS
    unfold fb stackBelow
    bv_omega
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (.inl (frame_inStack hx.st (by have := hx.hS; omega) hi)), hfrNW⟩, ⟨hmJ Jd, hgd⟩,
    ⟨hmJ Js, hgs⟩, ⟨hmJ Jc, hx.cellNW⟩, ⟨hmJ Jl, (hinv.words_apart (y.cl, y.mc.toNat) (by simp [MleLayout.words])).1⟩,
    ⟨hmJ Jsl, slot_lt hx⟩, trivial⟩ ?_
  intro r r' b b' n n' hro hne h1 h2
  have hr : r < 6 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 6 := (List.getElem?_eq_some_iff.mp h2).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
  interval_cases r <;> interval_cases r' <;>
    simp only [Env.ofMachine_regions, regs1, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
    first
    | exact absurd rfl hne
    | exact (hro (by decide)).elim
    | exact frame_apart hx (by decide) Jd
    | exact frame_apart hx (by decide) Js
    | exact frame_apart hx (by decide) Jc
    | exact frame_apart hx (by decide) Jl
    | exact frame_apart hx (by decide) Jsl
    | exact apart_symm (frame_apart hx (by decide) Jsl)
    | exact slot_apart' hx (by decide) (hnsl hwd (by decide))
    | exact slot_apart' hx (by decide) (hnsl hws (by decide))
    | exact slot_apart' hx (by decide) hx.cellSl
    | exact slot_apart' hx (by decide) (hnsl hwc (by decide))

/-- Its regions are within what the trampoline may access. -/
theorem env1_in {Rd Wr : BitVec 64 → Prop} (hx : Ctx S S' y cell m c) (ha : MleIn S y cell c.worker m Rd Wr) {st : MachineData}
    (ret : BitVec 64) :
    EnvIn Rd Wr ({ Env.ofMachine st (regs1 m y cell c.worker) (fun _ ↦ 0) ret with roRegions := [1, 2, 3, 4] } : Env) := by
  have hw : ∀ {a : BitVec 64} {n : Nat}, (∀ j < n, ∃ v, (a + BitVec.ofNat 64 (8 * j), v) ∈ y.words) →
      ∀ i < 8 * n, Rd (a + BitVec.ofNat 64 i) := fun h i hi ↦ by
    obtain ⟨v, hv⟩ := h (i / 8) (by omega)
    have := (hx.inv.words_apart _ hv).2 (i % 8) (Nat.mod_lt _ (by decide))
    refine ha.rd _ (words_inJ h hi) ?_
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  refine EnvIn.of ⟨rwIn fun i hi ↦ ha.stk _ (frame_inStack hx.st (by have := hx.hS; omega) hi),
    roIn (ro := [1, 2, 3, 4]) (by decide) (hw (n := 2) fun j hj ↦ ?_),
    roIn (ro := [1, 2, 3, 4]) (by decide) (hw (n := 3) fun j hj ↦ ?_),
    roIn (ro := [1, 2, 3, 4]) (by decide) fun i hi ↦
      ha.rd _ (.inr (.inr (.inr (.inr (.inr (.inr (inRange_self_add hi (by decide)))))))) (hx.cellSl i hi),
    roIn (ro := [1, 2, 3, 4]) (by decide) (hw (n := 1) fun j hj ↦ ?_),
    rwIn fun i hi ↦ ha.slot _ (inRange_self_add hi (by decide)), trivial⟩
  · interval_cases j
    · exact ⟨y.s.toNat, by simp [MleLayout.words]⟩
    · exact ⟨y.cl.toNat, by simp [MleLayout.words]⟩
  · interval_cases j
    · exact ⟨y.slots.toNat, by simp [MleLayout.words]⟩
    · exact ⟨1, by simp [MleLayout.words]⟩
    · exact ⟨y.T, by simp [MleLayout.words]⟩
  · interval_cases j
    exact ⟨y.mc.toNat, by simp [MleLayout.words]⟩

end

/-! ## Words of 192 bits -/

/-- A 24-byte word is three 8-byte words. -/
theorem wordOf24 (d : DataMem) (a : BitVec 64) :
    wordOf d a 24 = wordOf d a 8 + 2 ^ 64 * wordOf d (a + 8#64) 8 +
      2 ^ 128 * wordOf d (a + 16#64) 8 := by
  rw [show 24 = 8 + 16 from rfl, GPowers.wordOf_add, show 16 = 8 + 8 from rfl, GPowers.wordOf_add,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  norm_num
  ring

/-- **Lane `j` of a 192-bit word stored at `a`** is the 8-byte word at `a + 8 j`. -/
theorem lane_of_wordAt24 {d : DataMem} {a : BitVec 64} {v : BitVec 192} (h : WordAt d a 24 v.toNat)
    (j : Nat) (hj : j < 3) :
    BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 * j)) 8) = v.extractLsb' (64 * j) 64 := by
  have h0 := GPowers.wordOf_lt d a 8
  have h1 := GPowers.wordOf_lt d (a + 8#64) 8
  have h2 := GPowers.wordOf_lt d (a + 16#64) 8
  have hv := h.2
  rw [wordOf24] at hv
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, ← hv]
  interval_cases j <;> simp only [Nat.mul_zero, BitVec.add_zero, Nat.mul_one, Nat.shiftRight_eq_div_pow] <;>
    norm_num at h0 h1 h2 ⊢ <;> omega

/-! ## The entry, to the return of `__tls_get_addr` -/

section
variable [Host] {k : Nat}

/-- The machine `st1` at the call of `__tls_get_addr`, back at `next`: the saved registers in the frame, memory as at the
entry `m` off the frame's 152 bytes. -/
structure AtCall [Kraken.Labels] (y : MleLayout) (m : MachineData) (next : Int64) (st1 : MachineState) : Prop where
  pc : st1.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st1.data = next
  rsp : rspOf st1.data = fb m + 8#64
  rbx : reg st1.data .rbx = reg m .rdx
  rdi : reg st1.data .rdi = addrOf mleTlsIndex
  r12 : reg st1.data .r12 = y.s
  r14 : reg st1.data .r14 = y.data
  r15 : reg st1.data .r15 = reg m .rsi
  same : ∀ p, ¬ InRange (fb m) 152 p → st1.data.dmem.get? p = m.dmem.get? p
  kept : Kept m.dmem st1.data.dmem
  saves : Saves m st1.data.dmem
  df : st1.data.df = m.df

/-- **The prologue**: from the entry, the six pushes, to the call of `__tls_get_addr` on `WORKER_ID`'s `tls_index`. -/
theorem entry_pro {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {S : Nat} (hS152 : 152 ≤ S) {y : MleLayout}
    {m : MachineData} (hst : StackOk m S) (hrdi : reg m .rdi = y.data) (hinv : MleInv y m.dmem)
    (hJ : ∀ p, scratchRet m S p → ¬ InRange y.data 16 p) (hRd : ∀ i < 16, Rd (y.data + BitVec.ofNat 64 i))
    (hRf : ∀ i < 160, Rd (fb m + BitVec.ofNat 64 i) ∧ Wr (fb m + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (AtCall y m (Host.addrOf (k + b1Offset))) ⟨m, Kraken.label! mleTrampoline⟩ := by
  have hr1 := hst.1
  have hr2 := hst.2.1
  obtain ⟨hgd, -, -, -, -⟩ := hinv.groups_noWrap
  have hwords : ∀ {a : BitVec 64} {v : Nat}, (a, v) ∈ y.words → WordAt m.dmem a 8 v :=
    fun h ↦ hinv.words _ h
  have hw0 : WordAt m.dmem y.data 8 y.s.toNat := hwords (by simp [MleLayout.words])
  have hw1 : WordAt m.dmem (y.data + 8#64) 8 y.cl.toNat := hwords (by simp [MleLayout.words])
  have hfb := fb_toNat (m := m) (by omega)
  -- The environment at the entry: the frame and the environment's two words.
  let ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let env : Env := { Env.ofMachine m [(fb m, 160), (y.data, 16)] (fun _ ↦ 0) ret0 with
    roRegions := [1] }
  have hfm : Mapped m.dmem (fb m) 160 := fun i hi ↦ by
    have := hst.2.2 (S - 152 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 152 + i) =
      fb m + BitVec.ofNat 64 i by unfold fb stackBelow; bv_omega] at this
  have hdm : Mapped m.dmem y.data 16 := fun i hi ↦ by
    rcases Nat.lt_or_ge i 8 with h | h
    · exact hw0.1 i h
    · have := hw1.1 (i - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  have hap : Apart (fb m) 160 y.data 16 :=
    apart_of_not_inRange (by omega) (by decide) (by decide) fun i hi h ↦
      hJ _ (frame_inStack' hst hS152 h) (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, show (fb m).toNat + 160 ≤ 2 ^ 64 by omega⟩, ⟨hdm, hgd⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r = 0 := by
      have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_singleton] at hro
      omega
    subst hr
    have hr' : r' = 1 := by
      have : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      omega
    subst hr'
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hm : Match env entryS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m = fb m + BitVec.ofInt 64 152
      unfold fb stackBelow
      bv_omega
    · show reg m .rdi = y.data + BitVec.ofInt 64 0
      rw [hrdi]
      exact (BitVec.add_zero _).symm
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hentry : Kraken.label! mleTrampoline = Host.addrOf (k + b0Offset) := by
    rw [show mleTrampoline = entryLabel from rfl, hp.label entry_at,
      show entryOffset = b0Offset by decide]
  rw [hentry]
  refine exec_atIn hk0 e0.run hwf (EnvIn.of ⟨rwIn hRf, roIn (ro := [1]) (by decide) hRd, trivial⟩) (fun _ _ ↦ rfl) rfl hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hx, hrbx, hrdi1, hrsp, hr12, hr14, hr15, hkeep, hmem⟩ := e0_out
  rw [hx] at hpc1
  have hb0 : env.regions[0]? = some (fb m, 160) := rfl
  have hrsp1 : rspOf st1.data = fb m + 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp]
    rfl
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
  -- The entry block writes only the frame's 152 bytes.
  have hso1 : ∀ p, ¬ InRange (fb m) 152 p → st1.data.dmem.get? p = m.dmem.get? p := by
    intro p hp
    refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;>
      · rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
  -- The saved registers.
  have hsave : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 160 →
      (∀ i < 8, findWrite 0 (o + i) e0.out.mem = some (.reg r, i)) →
      WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 (reg m r).toNat := fun o r ho hw ↦
    wordAt_of_bytesAt (hm1.bytesAt_write hb0 ho hw)
  have hsv1 : Saves m st1.data.dmem := by
    refine ⟨hsave 104 .rbx (by decide) ?_, hsave 112 .r12 (by decide) ?_, hsave 120 .r13 (by decide) ?_,
      hsave 128 .r14 (by decide) ?_, hsave 136 .r15 (by decide) ?_, hsave 144 .rbp (by decide) ?_⟩ <;>
      (rw [hmem]; decide)
  refine .done _ ⟨hpc1.1, by rw [hpc1.2, Nat.add_assoc, b0_next], hrsp1, ?_, ?_, ?_, ?_, ?_, hso1, hk1, hsv1, hm1.df⟩
  · show st1.data.regs.get64 .rbx = _
    rw [hm1.regs _ _ hrbx]
    rfl
  · show st1.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]
    rfl
  · show st1.data.regs.get64 .r12 = _
    rw [hm1.regs _ _ hr12]
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (by
      rw [show env.base 1 + BitVec.ofNat 64 0 = y.data from BitVec.add_zero _]
      exact hw0)
  · show st1.data.regs.get64 .r14 = _
    rw [hm1.regs _ _ hr14]
    exact BitVec.add_zero _
  · show st1.data.regs.get64 .r15 = _
    rw [hm1.regs _ _ hr15]
    rfl

omit [Host] in
/-- The stack of a call from the frame's bottom, `S'` bytes, is the trampoline's. -/
theorem call_stack {S S' : Nat} (hS : S' + 152 ≤ S) {m d : MachineData} (hst : StackOk m S)
    (hrsp : rspOf d = fb m + 8#64) (hk : ∀ p, scratchRet m S p → (d.dmem.get? p).isSome) :
    StackOk d S' ∧ ∀ p, scratchRet d S' p → scratchRet m S p := by
  have h1 := hst.1
  have h2 := hst.2.1
  have hscr : ∀ p, scratchRet d S' p → scratchRet m S p := fun p hp ↦ by
    unfold scratchRet InRange at *
    rw [hrsp] at hp
    unfold fb stackBelow at hp
    bv_omega
  exact ⟨⟨by rw [hrsp]; unfold fb stackBelow; bv_omega, by rw [hrsp]; unfold fb stackBelow; bv_omega,
    fun j hj ↦ hk _ (hscr _ (inRange_self_add hj (by omega)))⟩, hscr⟩

/-- **The prologue and the call of `__tls_get_addr`**: from the entry, the six pushes and the
call of `__tls_get_addr` on `WORKER_ID`'s `tls_index`, which returns to `b1` with RAX the thread's
block `tb`, some runtime state `σ'` in memory. -/
theorem entry_run (hp : Placed code k) {rt : Runtime} {S S' : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr")
    (hS : S' + 152 ≤ S) {y : MleLayout} {σ : RtState} {m : MachineData}
    (hst : StackOk m S) (hrdi : reg m .rdi = y.data) (hinv : MleInv y m.dmem)
    (hoff : ∀ p, scratchRet m S p → ¬ σ.own p ∧ GotApart p 1)
    (hJ : ∀ p, scratchRet m S p → ¬ InRange y.data 16 p ∧ ¬ InRange (addrOf mleTlsIndex) 16 p)
    (hrt : RtAt rt σ m.dmem) (hdf : m.df = false) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧
      rspOf st.data = fb m + 16#64 ∧ reg st.data .rbx = reg m .rdx ∧
      reg st.data .r15 = reg m .rsi ∧ reg st.data .r14 = y.data ∧ reg st.data .r12 = y.s ∧
      reg st.data .rax = tb ∧ MemOk S σ (fun _ ↦ False) m st.data.dmem ∧ st.data.df = false ∧
      ∃ σ', rt.Inv σ' st.data.dmem ∧ LiveApart σ' st.data.dmem ∧ GotSlots σ' st.data.dmem ∧
        σ'.live = σ.live ∧ (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧ SameThreads σ σ')
      ⟨m, Kraken.label! mleTrampoline⟩ := by
  have hS152 : 152 ≤ S := by omega
  have hr1 := hst.1
  have hr2 := hst.2.1
  have hfb := fb_toNat (m := m) (by omega)
  have hfm : Mapped m.dmem (fb m) 160 := fun i hi ↦ by
    have := hst.2.2 (S - 152 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 152 + i) =
      fb m + BitVec.ofNat 64 i by unfold fb stackBelow; bv_omega] at this
  refine Eventually.bind (entry_pro (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hp hS152 hst hrdi hinv
    (fun p hp ↦ (hJ p hp).1) (fun _ _ ↦ trivial) fun _ _ ↦ ⟨trivial, trivial⟩).step1 fun st1 hc ↦ ?_
  have hrsp1 := hc.rsp
  have hrdi1' := hc.rdi
  have hk1 := hc.kept
  have hso1 := hc.same
  have hsv1 := hc.saves
  have hframe : ∀ p, InRange (fb m) 152 p → scratchRet m S p := fun p h ↦
    frame_inStack' hst hS152 (by unfold InRange at h ⊢; omega)
  have hscr : ∀ p, InRange (fb m) 152 p → scratch m S p := fun p h ↦ frame_scratch hst hS152 h
  -- `__tls_get_addr`'s stack is the trampoline's.
  have hscr1 : ∀ p, scratchRet st1.data S' p → scratchRet m S p := by
    intro p hp
    unfold scratchRet InRange at *
    rw [hrsp1] at hp
    unfold fb stackBelow at hp
    bv_omega
  have hnscr1 : ∀ p, (fb m + 8#64).toNat ≤ p.toNat → ¬ scratch st1.data S' p := by
    intro p hp h
    unfold scratch InRange at h
    rw [hrsp1] at h
    unfold fb stackBelow at hp h
    bv_omega
  have hstk1 : StackOk st1.data S' := (call_stack hS hst hrsp1 fun p hp ↦ hk1 _ (LocalJob.mapped_at hst.2.2 hp)).1
  have hgotFr : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (fb m) 152 (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi h ↦ (hoff _ (hframe _ h)).2 l hl i hi (by simp [InRange])
  have hpre : RtPre rt S' σ st1.data :=
    ⟨hstk1, rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hso1 p fun h ↦ (hoff p (hframe p h)).1 hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk1,
      fun p hp ↦ (hoff p (hscr1 p hp)).1,
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 (fun p hp ↦ hso1 p hp) hgotFr,
      fun l hl i hi h ↦ (hoff _ (hscr1 _ h)).2 l hl i hi (by simp [InRange])⟩
  have htlsFr : ∀ i < 16, ¬ InRange (fb m) 152 (addrOf mleTlsIndex + BitVec.ofNat 64 i) :=
    fun i hi h ↦ (hJ _ (hframe _ h)).2 (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  have hdf1 : st1.data.df = false := hc.df.trans hdf
  have hspec := ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ
  refine Eventually.bind (Spec.apply hspec hc.pc ⟨hpre, by rw [hrdi1']; exact fun i hi ↦ hk1 _ (hinv.tls_mapped i hi),
    by rw [hrdi1']; exact hinv.tls_noWrap, hdf1⟩) fun st2 ⟨hpc2, hrsp2, ⟨σ', hpost, hkl, hrax, hhk2⟩, hdf2⟩ ↦ ?_
  have hthr := hpost.2.2.2.2.2.2
  obtain ⟨hsv, hinv', hlive', hso2, hown', hgot'⟩ := hpost
  -- Bytes at or above `fb + 8` that are the trampoline's are kept by the call.
  have hkeep2 : ∀ p, (fb m + 8#64).toNat ≤ p.toNat → ¬ σ.own p → (st1.data.dmem.get? p).isSome →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp ho hs ↦
    hso2 p fun h ↦ by
      rcases h with h | h | h | h
      · exact ho h
      · exact hnscr1 p hp h
      · exact h
      · rw [Option.isNone_iff_eq_none] at h; rw [h] at hs; exact absurd hs (by decide)
  have hfr8 : ∀ o, 8 ≤ o → o < 160 → (fb m + 8#64).toNat ≤ (fb m + BitVec.ofNat 64 o).toNat :=
    fun o h1 h2 ↦ by unfold fb stackBelow; bv_omega
  have hframeKeep : ∀ o, 8 ≤ o → o < 160 →
      st2.data.dmem.get? (fb m + BitVec.ofNat 64 o) = st1.data.dmem.get? (fb m + BitVec.ofNat 64 o) :=
    fun o h1 h2 ↦ hkeep2 _ (hfr8 o h1 h2) (hoff _ (frame_inStack hst hS152 h2)).1
      (hk1 _ (hfm o h2))
  have hword2 : ∀ o v, 8 ≤ o → o + 8 ≤ 160 → WordAt st1.data.dmem (fb m + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (fb m + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hframeKeep (o + i) (by omega) (by omega)
  have hrsp2' : rspOf st2.data = fb m + 16#64 := by
    rw [hrsp2, hrsp1, BitVec.add_assoc]
    rfl
  have hreg : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := fun r hr ↦ hsv.1 r hr
  have htlsW : WordAt st1.data.dmem (addrOf mleTlsIndex + 8#64) 8 0 :=
    hinv.tls_off.of_agree fun i hi ↦ hso1 _ fun h ↦ htlsFr (8 + i) (by omega) (by
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)
  refine .done _ ⟨hpc2.trans hc.ret, hrsp2', (hreg .rbx rfl).trans hc.rbx, (hreg .r15 rfl).trans hc.r15,
    (hreg .r14 rfl).trans hc.r14, (hreg .r12 rfl).trans hc.r12, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hdf2,
    σ', hinv', hlive', hgot'.1, hkl, fun p hp ↦ ?_, hthr⟩
  · rw [hrax, hrdi1', htlsW.2]
    exact BitVec.add_zero _
  · intro p hns ho hs _
    have hnf : ¬ InRange (fb m) 152 p := fun h ↦ hns (hscr p h)
    rw [hso2 p fun h ↦ ?_, hso1 p hnf]
    rcases h with h | h | h | h
    · exact ho h
    · refine hns ?_
      unfold scratch InRange at h ⊢
      rw [hrsp1] at h
      unfold fb stackBelow at h
      have := hst.1
      have := hst.2.1
      bv_omega
    · exact h
    · rw [Option.isNone_iff_eq_none, hso1 p hnf] at h
      rw [h] at hs
      exact absurd hs (by decide)
  · exact fun p ho hp ↦ hsv.2 _ (fun h ↦ h.elim ho False.elim) (hk1 p hp)
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hsv1
    exact ⟨hword2 104 _ (by decide) (by decide) s1, hword2 112 _ (by decide) (by decide) s2,
      hword2 120 _ (by decide) (by decide) s3, hword2 128 _ (by decide) (by decide) s4,
      hword2 136 _ (by decide) (by decide) s5, hword2 144 _ (by decide) (by decide) s6⟩
  · intro j hj
    have e : rspOf m + BitVec.ofNat 64 j = fb m + BitVec.ofNat 64 (152 + j) := by
      unfold fb stackBelow; bv_omega
    rw [e, hframeKeep _ (by omega) (by omega), hso1 _ fun h ↦ by
      unfold InRange fb stackBelow at h; bv_omega]
  · intro p hp hn
    have hnf : ¬ InRange (fb m) 152 p := fun h ↦ by
      have hs := hfm.isSome_of_inRange (show InRange (fb m) 160 p by unfold InRange at h ⊢; omega)
      rw [Option.isNone_iff_eq_none.mp hn] at hs
      cases hs
    exact hhk2 p hp (by rw [hso1 p hnf]; exact hn)
  · rcases hown' p hp with h | h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [Option.isNone_iff_eq_none] at h ⊢
      by_contra hc
      have := hk1 p (by rw [Option.isSome_iff_ne_none]; exact hc)
      rw [h] at this
      exact absurd this (by decide)
    · exact h.elim

end

end

end ProverX64V3Clmul.Pool.MleEvalPar
