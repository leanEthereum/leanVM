module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head16Exec

/-!
# `fold_group::<16>`'s head: to the slot loop, and the slot's checks (x86-64)

The frame's base `base m0` is `2784` below the entry's RSP. The slot loop's state (`Loop i`, the
slot `i < 2` next): RSP the frame's `8`, RAX the frame's `2224`, RBX slot `i`'s columns (the frame's
`1712 + 512 i`), CL odd on the first pass only, R15 `i`, R8 `start`, RSI `committed`'s length, RBP
`committed`, R12 the slots, R13 `n`, R14 `out`; the `BitFold`'s address at the frame's `8`, the
pushes, the columns of the slots before `i`; memory the entry's outside the scratch stack.

- `stepA`: the prologue, the `memset` of the columns, to the loop's head (`AtHead 0`).
- `stepL1`: the slot's bounds checks (`wL1`), a stop or the slot's first load (`AtLoad i`).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup.H16

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.FoldGroup
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- The frame's base: `2784` below the entry's RSP. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - 2784#64

/-- Slot `i`'s word index. -/
def idx (slots : List Nat) (n start i : Nat) : Nat := slots.getD i 0 * n + start

/-- **The frame's invariant** in the slot loop and after it, the first `c` columns stored: RSP the
frame's `8`, RBP `committed`, R12 the slots, R13 `n`, R14 `out`; the `BitFold`'s address at the
frame's `8`, the pushes; memory the entry's outside the scratch stack. -/
structure Inv [Host] (S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (c : Nat) (st : MachineState) : Prop where
  pre : FoldGroupPre 16 S ws cs n slots start out m0
  rsp : rspOf st.data = base m0 + 8#64
  rbp : reg st.data .rbp = reg m0 .rsi
  r12 : reg st.data .r12 = reg m0 .r8
  r13 : reg st.data .r13 = reg m0 .rcx
  r14 : reg st.data .r14 = out
  fp : WordAt st.data.dmem (base m0 + 8#64) 8 (reg m0 .rdi).toNat
  pushes : ∀ q ∈ pushWrites, WordAt st.data.dmem (base m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat
  cols : ∀ j < c, ∀ q < 64,
    st.data.dmem.get? (base m0 + BitVec.ofNat 64 (1712 + 64 * j + q)) =
      some (colsOf 16 cs.toArray n slots start j q)
  same : SameOutside m0.dmem st.data.dmem (scratch m0 S)
  mapped : Kept m0.dmem st.data.dmem
  df : st.data.df = false

/-- **The slot loop's state** before slot `i < 2`: the invariant with the slots before `i`, RAX the
frame's `2224`, RBX slot `i`'s columns, CL odd on the first pass only, R15 `i`, R8 `start`, RSI
`committed`'s length. -/
structure Loop [Host] (S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop
    extends Inv S ws cs n slots start out m0 (8 * i) st where
  lt : i < 2
  rax : reg st.data .rax = base m0 + 2224#64
  rbx : reg st.data .rbx = base m0 + BitVec.ofNat 64 (1712 + 512 * i)
  rcx : low .W8 (reg st.data .rcx) = if i = 0 then 1#8 else 0#8
  r15 : reg st.data .r15 = BitVec.ofNat 64 i
  r8 : reg st.data .r8 = BitVec.ofNat 64 start
  rsi : reg st.data .rsi = BitVec.ofNat 64 cs.length

/-- At the slot loop's head. -/
def AtHead [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  Loop S ws cs n slots start out m0 i st ∧ st.pc = Host.addrOf (k + 26)

/-- At slot `i`'s first load: RDI its word index, its 64 words inside `committed`. -/
def AtLoad [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (i : Nat) (st : MachineState) : Prop :=
  Loop S ws cs n slots start out m0 i st ∧ st.pc = Host.addrOf (k + 35) ∧
    reg st.data .rdi = BitVec.ofNat 64 (idx slots n start i) ∧
    idx slots n start i + 64 ≤ cs.length

end

public section

/-! ## The frame -/

/-- The frame's facts from the entry's: its base as a number, the stack arguments not wrapping,
and its `2800` bytes (to the stack argument `out`) mapped. -/
theorem frame_facts {S S' : Nat} (hS : frame 16 + S' ≤ S) {ws : List E} {cs : List K} {n : Nat}
    {slots : List Nat} {start : Nat} {out : BitVec 64} {m0 : MachineData} [Kraken.Labels]
    (hpre : FoldGroupPre 16 S ws cs n slots start out m0) :
    2784 + S' ≤ S ∧ (rspOf m0).toNat + 24 ≤ 2 ^ 64 ∧ S ≤ (rspOf m0).toNat ∧
      (base m0).toNat = (rspOf m0).toNat - 2784 ∧ Mapped m0.dmem (base m0) 2800 := by
  obtain ⟨nib, hst, -, -, -, -, -, -, ⟨-, htop24, -, -, -, hout⟩, -⟩ := hpre
  have hS16 : 2784 + S' ≤ S := by have := hS; simp only [frame] at this; omega
  have hrspS := hst.1
  have hbase : (base m0).toNat = (rspOf m0).toNat - 2784 := KeccakGkr.toNat_sub_of_le (by omega)
  have hR8 : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := addN (by omega)
  refine ⟨hS16, htop24, hrspS, hbase, fun i hi ↦ ?_⟩
  by_cases h : i < 2792
  · exact stack_mapped hst (a := 2784) (n := 2792) (by omega) (le_refl _) i h
  · have := hout.1 (i - 2792) (by omega)
    rwa [show rspOf m0 + 8#64 + BitVec.ofNat 64 (i - 2792) = base m0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [addN (a := rspOf m0 + 8#64) (by omega), hR8, addN (a := base m0) (by omega), hbase]
      omega] at this

/-- A byte the call reads (`ReadFp`) and not of the arguments is off the frame and the stack
arguments. -/
theorem read_off {S S' : Nat} {m0 : MachineData} (hst : StackOk m0 S)
    (htop24 : (rspOf m0).toNat + 24 ≤ 2 ^ 64) (hS16 : 2784 + S' ≤ S)
    (hbase : (base m0).toNat = (rspOf m0).toNat - 2784) {p : BitVec 64}
    (h1 : ¬ scratchRet m0 S p) (h2 : ¬ InRange (rspOf m0 + 8#64) 16 p) :
    ¬ ((base m0).toNat - S' ≤ p.toNat ∧ p.toNat < (base m0).toNat + 2800) := by
  have := off_frame hst htop24 h1 h2
  have := hst.1
  omega

/-- A byte of the slots' array is off the frame. -/
theorem slot_off {S S' : Nat} {m0 : MachineData} (hst : StackOk m0 S) (hS16 : 2784 + S' ≤ S)
    (hbase : (base m0).toNat = (rspOf m0).toNat - 2784) {p : BitVec 64}
    (h1 : ¬ scratchRet m0 S p) :
    ¬ ((base m0).toNat - S' ≤ p.toNat ∧ p.toNat < (base m0).toNat + 2792) := by
  rw [KeccakGkr.scratchRet_iff hst.1 hst.2.1] at h1
  have := hst.1
  omega

/-- A byte written over a register's low byte is its low byte. -/
theorem low8_replaceLow (x : BitVec 64) (b : BitVec 8) : low .W8 (x.replaceLow b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 8 := hi
  simp only [low, Width.bits, BitVec.getLsbD_setWidth, BitVec.replaceLow, BitVec.drop, hi', decide_true,
    Bool.true_and, show i < 64 by omega]
  have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ ↦ rfl
  rw [e, BitVec.getLsbD_append]
  simp [hi']

/-- An offset from the frame's `8`. -/
theorem base_add (m0 : MachineData) (x : Nat) :
    base m0 + 8#64 + BitVec.ofNat 64 x = base m0 + BitVec.ofNat 64 (8 + x) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- A value's `BitVec` from its number. -/
theorem eq_ofNat {x : BitVec 64} {v : Nat} (h : x.toNat = v) : x = BitVec.ofNat 64 v := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The invariant, carried over a block that keeps memory, the direction flag, RSP and the
registers it names. -/
theorem Inv.of_same [Host] {S : Nat} {ws : List E} {cs : List K} {n : Nat} {slots : List Nat}
    {start : Nat} {out : BitVec 64} {m0 : MachineData} {c : Nat} {st st' : MachineState}
    (h : Inv S ws cs n slots start out m0 c st)
    (hmem : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) (hdf : st'.data.df = st.data.df)
    (hrsp : rspOf st'.data = rspOf st.data)
    (hregs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg st'.data r = reg st.data r) :
    Inv S ws cs n slots start out m0 c st' where
  pre := h.pre
  rsp := hrsp.trans h.rsp
  rbp := (hregs .rbp (by simp)).trans h.rbp
  r12 := (hregs .r12 (by simp)).trans h.r12
  r13 := (hregs .r13 (by simp)).trans h.r13
  r14 := (hregs .r14 (by simp)).trans h.r14
  fp := h.fp.of_agree fun _ _ ↦ hmem _
  pushes q hq := (h.pushes q hq).of_agree fun _ _ ↦ hmem _
  cols j hj q hq := (hmem _).trans (h.cols j hj q hq)
  same a ha := (hmem a).trans (h.same a ha)
  mapped a ha := by rw [hmem]; exact h.mapped a ha
  df := hdf.trans h.df

/-- The loop's state, carried over a block that keeps memory, the direction flag, RSP and the
registers the loop reads. -/
theorem Loop.of_same [Host] {S : Nat} {ws : List E} {cs : List K} {n : Nat} {slots : List Nat}
    {start : Nat} {out : BitVec 64} {m0 : MachineData} {i : Nat} {st st' : MachineState}
    (h : Loop S ws cs n slots start out m0 i st)
    (hmem : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a) (hdf : st'.data.df = st.data.df)
    (hrsp : rspOf st'.data = rspOf st.data)
    (hregs : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rbp, .r8, .r12, .r13, .r14, .r15],
      reg st'.data r = reg st.data r) :
    Loop S ws cs n slots start out m0 i st' where
  toInv := h.toInv.of_same hmem hdf hrsp fun r hr ↦ hregs r (by simp at hr ⊢; tauto)
  lt := h.lt
  rax := (hregs .rax (by simp)).trans h.rax
  rbx := (hregs .rbx (by simp)).trans h.rbx
  rcx := by rw [hregs .rcx (by simp)]; exact h.rcx
  r15 := (hregs .r15 (by simp)).trans h.r15
  r8 := (hregs .r8 (by simp)).trans h.r8
  rsi := (hregs .rsi (by simp)).trans h.rsi

variable [Host] {k S S' : Nat}

/-! ## To the loop -/

/-- **From the entry to the slot loop's head**: the prologue, the spills, the `memset` of the
columns (`wA`), `start` and the length reloaded (`wR`). -/
theorem stepA (hp : Placed C k) (hdk : DfKept) (hS : frame 16 + S' ≤ S) (hset : MemsetSpec S')
    {ws : List E} {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64}
    {m0 : MachineData} (hpre : FoldGroupPre 16 S ws cs n slots start out m0) :
    Eventually (step1 Host.exe) (fun st ↦ AtHead k S ws cs n slots start out m0 0 st)
      ⟨m0, Kraken.label! (label 16)⟩ := by
  have hpre' := hpre
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre'
  obtain ⟨hlen, htop24, hnw, hsl, hr9, hout⟩ := hargs
  obtain ⟨hS16, -, hrspS, hbase, hfrM⟩ := frame_facts hS hpre
  have hB : ∀ x, x ≤ 2800 → (base m0 + BitVec.ofNat 64 x).toNat = (base m0).toNat + x :=
    fun x hx ↦ addN (by omega)
  have hgotOff : ∀ i < 8, ¬ ((base m0).toNat - S' ≤ (gotAddr "memset" + BitVec.ofNat 64 i).toNat ∧
      (gotAddr "memset" + BitVec.ofNat 64 i).toNat < (base m0).toNat + 2800) := fun i hi ↦ by
    have hd : DataFp 16 (reg m0 .rdi) nib (reg m0 .rsi) cs.length (gotAddr "memset" + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr (.inr (inRange_off (by decide) hi))))
    exact read_off hst htop24 hS16 hbase (hrd _ (.inl hd)).1 fun h ↦ hargD _ (.inl h) hd
  -- the walk `wA`
  let env : Env := { Env.ofMachine m0 [(base m0, 2800), (gotAddr "memset", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 21)).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := by
    have hBN : NoWrap (base m0) 2800 := by unfold NoWrap; omega
    refine Env.wf_of_ro ⟨⟨hfrM, hBN⟩, ⟨hgot.1, hgotN⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    show Apart (base m0) 2800 (gotAddr "memset") 8
    exact apart_of_outside (by decide) (by decide) (by omega) fun i hi h ↦ hgotOff i hi (by omega)
  have hm0 : Match env { init [2800, 8] [(.rsp, .ptr 0 2784)] [] [] [(gotS, 1, 0)] with
      roRegions := [1] } m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf m0 = base m0 + BitVec.ofInt 64 2784
      rw [show BitVec.ofInt 64 2784 = 2784#64 from rfl, base, BitVec.sub_add_cancel]
    · show (Kraken.Labels.label! "memset@GOTPCREL").toBitVec = gotAddr "memset" + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  have hm : Match env sA m0 := hm0.withKnownBytes fun i hi ↦ by
    have := get?_of_wordAt (env := env) (r := 1) (o := 0)
      (x := (Kraken.Labels.label! "memset").toBitVec)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgot) hi
    exact this
  have hpc0 : Kraken.label! (label 16) = Host.addrOf (k + 0) :=
    hp.label (l := label 16) (j := 0) (by decide)
  refine Eventually.bind (walk_df hp hdk wA hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf
    exact (rfl : (Host.addrOf (k + 21)).toBitVec = _)) hpc0 hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  obtain ⟨hrsp1, hrdi1, hrdx1, hrsi1, hrbp1, hr121, hr131, hr141, hrbx1, hr151, hwr1, hin1⟩ := wA_call
  have hb0 : env.base 0 = base m0 := rfl
  have hkept1 : Kept m0.dmem st1.data.dmem := hm1.kept_ro hwf
  -- the writes of `wA`: the spills and the pushes
  have hw1 : ∀ q ∈ pushWrites ++ spillWrites,
      WordAt st1.data.dmem (base m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat := by
    intro q hq
    have hq8 : q.2 + 8 ≤ 2800 := by
      simp only [pushWrites, spillWrites, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact wordAt_of_byteOfs (hm1.bytesAt_write (b := base m0) (sz := 2800) rfl hq8 (hwr1 q hq))
  have hsame1 : ∀ a, ¬ ((base m0).toNat ≤ a.toNat ∧ a.toNat < (base m0).toNat + 2784) →
      st1.data.dmem.get? a = m0.dmem.get? a := by
    intro a ha
    refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ha ?_
    obtain ⟨hr, hn⟩ := hin1 w hw
    rw [hr] at hb
    cases hb
    omega
  -- the call of `memset`
  have hrspB : rspOf st1.data = base m0 := by
    show reg st1.data .rsp = _
    rw [reg_ptr0 hm1 hrsp1, hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hS'M : Mapped st1.data.dmem (base m0 - BitVec.ofNat 64 S') (S' + 1712 + 1024) := by
    have := stack_mapped hst (a := 2784 + S') (n := S' + 2736) (by omega) (by omega)
    rw [show rspOf m0 - BitVec.ofNat 64 (2784 + S') = base m0 - BitVec.ofNat 64 S' by
      apply BitVec.eq_of_toNat_eq
      rw [KeccakGkr.toNat_sub_of_le (by omega), KeccakGkr.toNat_sub_of_le (by omega)]
      omega] at this
    exact fun i hi ↦ hkept1 _ (this i hi)
  refine memset_leaf (env := env) hset hpc1 hrspB (by rw [reg_ptr0 hm1 hrdi1, hb0]; rfl)
    (by rw [reg_lit hm1 hrdx1]; rfl) (by rw [reg_lit hm1 hrsi1]; rfl) (by decide) (by omega)
    (by omega) hS'M (hdf1.trans hdf) fun st2 hpc2 hrsp2 _ hso2 hsv2 hkept2 hdf2 ↦ ?_
  have h21 : ∀ x, x < 1712 ∨ (2736 ≤ x ∧ x ≤ 2800) →
      st2.data.dmem.get? (base m0 + BitVec.ofNat 64 x) =
        st1.data.dmem.get? (base m0 + BitVec.ofNat 64 x) := fun x hx ↦
    hso2 _ (by rw [hB x (by omega)]; omega) (by rw [hB x (by omega)]; omega)
  have hw2 : ∀ q ∈ pushWrites ++ spillWrites,
      WordAt st2.data.dmem (base m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat := by
    intro q hq
    have hq8 : q.2 + 8 ≤ 32 ∨ (2736 ≤ q.2 ∧ q.2 + 8 ≤ 2784) := by
      simp only [pushWrites, spillWrites, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine (hw1 q hq).of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h21 _ (by omega)
  -- the walk `wR`
  let env2 : Env := { Env.ofMachine st2.data [(base m0, 2800)] with roRegions := [] }
  have hwf2 : env2.WFRo := by
    have hBN : NoWrap (base m0) 2800 := by unfold NoWrap; omega
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hkept2 _ (hkept1 _ (hfrM i hi)), hBN⟩, trivial⟩ ?_
    intro q q' b b' n n' _ hne h1 h2
    have hq : q < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hq' : q' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm2 : Match env2 sR st2.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st2.data = base m0 + BitVec.ofInt 64 8
    rw [hrsp2]
    rfl
  refine (walk_df hp hdk wR hwf2 (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) hpc2 hm2).mono fun st3 ⟨lf, hlf, hh, hdf3⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm3, -, hpc3⟩ := hh
  obtain ⟨hmem3, hrsp3, hrax3, hrcx3, hr83, hrsi3, hkeep3⟩ := wR_head
  have hsame3 : ∀ a, st3.data.dmem.get? a = st2.data.dmem.get? a := fun a ↦
    hm3.get?_mem0_ro hwf2 fun ⟨w, hw, _⟩ ↦ by rw [hmem3] at hw; cases hw
  have hb2 : env2.base 0 = base m0 := rfl
  have hw3 : ∀ q ∈ pushWrites ++ spillWrites,
      WordAt st3.data.dmem (base m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat := fun q hq ↦
    (hw2 q hq).of_agree fun _ _ ↦ hsame3 _
  have hload : ∀ (r : Reg64) (o : Nat), (r, o) ∈ spillWrites → env2.load 0 o 8 = reg m0 r :=
    fun r o h ↦ load_of_wordAt (env := env2) (r := 0) (o := o) (hw2 (r, o) (by simp [h]))
  have hkept : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
      reg st3.data r = reg st1.data r := fun r hr ↦
    (Match.reg_kept hm3 hkeep3 hr).trans (hsv2 r (by simp at hr; rcases hr with rfl | rfl | rfl |
      rfl | rfl | rfl <;> rfl))
  refine ⟨⟨⟨hpre, (rsp_ptr8 hm3 hrsp3).trans (by rw [hb2]), ?_, ?_, ?_, ?_, ?_, ?_,
    fun j hj ↦ absurd hj (by omega), ?_, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpc3⟩
  · rw [hkept .rbp (by simp)]
    exact hm1.regs .rbp _ hrbp1
  · rw [hkept .r12 (by simp)]
    exact hm1.regs .r12 _ hr121
  · rw [hkept .r13 (by simp)]
    exact hm1.regs .r13 _ hr131
  · -- R14: `out`, the stack argument
    rw [hkept .r14 (by simp)]
    refine (hm1.regs .r14 _ hr141).trans ?_
    refine load_of_wordAt (env := env) (r := 0) (o := 2792) ?_
    show WordAt m0.dmem (base m0 + BitVec.ofNat 64 2792) 8 out.toNat
    rw [show base m0 + BitVec.ofNat 64 2792 = rspOf m0 + 8#64 by
      apply BitVec.eq_of_toNat_eq
      rw [hB 2792 (by decide), addN (by omega)]
      omega]
    exact hout
  · have := hw3 (.rdi, 8) (by simp [spillWrites])
    exact this
  · exact fun q hq ↦ hw3 q (List.mem_append_left _ hq)
  · -- memory outside the scratch stack
    intro a ha
    rw [KeccakGkr.scratch_iff hrspS] at ha
    rw [hsame3, hso2 a (by omega) (by omega), hsame1 a (by omega)]
  · exact fun a ha ↦ by rw [hsame3]; exact hkept2 a (hkept1 a ha)
  · rw [hdf3, hdf2]
  · rw [reg_ptr0 hm3 hrax3, hb2]
    rfl
  · rw [hkept .rbx (by simp), reg_ptr0 hm1 hrbx1, hb0]
    rfl
  · have : reg st3.data .rcx = _ := hm3.regs .rcx _ hrcx3
    rw [this]
    simp only [Sym.eval, BinOp.apply, low8_replaceLow]
    rfl
  · rw [hkept .r15 (by simp)]
    exact reg_lit hm1 hr151
  · refine (hm3.regs .r8 _ hr83).trans ?_
    show env2.load 0 24 8 = _
    rw [hload .r9 24 (by simp [spillWrites])]
    exact eq_ofNat hr9
  · refine (hm3.regs .rsi _ hrsi3).trans ?_
    show env2.load 0 16 8 = _
    rw [hload .rdx 16 (by simp [spillWrites])]
    exact eq_ofNat hrdx

/-! ## The slot's checks -/

omit [Host] in
/-- The slot's index, as the walks compute it: `r8 + slot · r13`, slot `i`'s word index. -/
theorem idx_eval [Kraken.Labels] {env : Env} {sl nn st0 : Nat} (h8 : env.regs .r8 = BitVec.ofNat 64 st0)
    (h13 : env.regs .r13 = BitVec.ofNat 64 nn) (hl : env.load 1 0 8 = BitVec.ofNat 64 sl) :
    idxS.eval env = BitVec.ofNat 64 (sl * nn + st0) := by
  simp only [idxS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h8, h13, hl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.add_comm]

/-- **The slot's bounds checks** (`wL1`): a stop, or the slot's first load with its 64 words inside
`committed`. -/
theorem stepL1 (hp : Placed C k) (hdk : DfKept) (hS : frame 16 + S' ≤ S) {ws : List E}
    {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64} {m0 : MachineData}
    {i : Nat} {st : MachineState} (h : AtHead k S ws cs n slots start out m0 i st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ AtLoad k S ws cs n slots start out m0 i st') st := by
  obtain ⟨hL, hpc⟩ := h
  have hpre' := hL.pre
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre'
  obtain ⟨hlen, htop24, hnw, hsl, hr9, hout⟩ := hargs
  obtain ⟨hS16, -, hrspS, hbase, hfrM⟩ := frame_facts hS hL.pre
  have hi := hL.lt
  have hlen2 : slots.length = 2 := hlen
  have hil : i < slots.length := by omega
  have hnw16 : (reg m0 .r8).toNat + 16 ≤ 2 ^ 64 := by have := hnw; unfold NoWrap at this; omega
  set a := off (reg m0 .r8) (8 * i) with ha
  have haN : a.toNat = (reg m0 .r8).toNat + 8 * i := addN (by omega)
  -- the slot's bytes: arguments, so off the scratch stack and the frame
  have hslotArg : ∀ j < 8, ArgsFp 16 m0 (a + BitVec.ofNat 64 j) := fun j hj ↦ .inr ⟨by decide, by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), addN (by omega), haN]
    show _ ∧ _ < _ + 8 * (16 / 8)
    omega⟩
  have hslotS : ∀ j < 8, ¬ scratchRet m0 S (a + BitVec.ofNat 64 j) := fun j hj ↦
    (hrd _ (.inr (hslotArg j hj))).1
  have hslotW : WordAt st.data.dmem a 8 (slots.getD i 0) :=
    (UsizeAt.wordAt (hsl i hil)).of_agree fun j hj ↦ hL.same _ fun hc ↦
      hslotS j hj (scratchRet_of_scratch' hc)
  have hslLt : slots.getD i 0 < 2 ^ 64 := (hsl i hil).1
  have hidxLt : idx slots n start i < 2 ^ 64 := hslot _ (by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil])
  -- the walk
  let env : Env := { Env.ofMachine st.data [(base m0, 200), (a, 8)] with roRegions := [1] }
  have hBN : NoWrap (base m0) 200 := by unfold NoWrap; omega
  have hfr : Mapped st.data.dmem (base m0) 200 := fun j hj ↦ hL.mapped _ (hfrM j (by omega))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfr, hBN⟩, ⟨hslotW.1, show NoWrap a 8 by unfold NoWrap; omega⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    show Apart (base m0) 200 a 8
    exact apart_of_outside (by decide) (by decide) (by omega) fun j hj h ↦
      slot_off hst hS16 hbase (hslotS j hj) (by omega)
  have hm : Match env sL1 st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf st.data = base m0 + BitVec.ofInt 64 8
      rw [hL.rsp]
      rfl
    · show reg st.data .r12 + reg st.data .r15 * 8#64 = a + BitVec.ofInt 64 0
      rw [hL.r12, hL.r15, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ha, off,
        show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hb0 : env.base 0 = base m0 := rfl
  have hidxE : idxS.eval env = BitVec.ofNat 64 (idx slots n start i) := by
    refine idx_eval hL.r8 (hL.r13.trans (eq_ofNat hrcx)) (load_of_wordAt ?_)
    show WordAt st.data.dmem (a + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (slots.getD i 0)).toNat
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hslLt]
    exact hslotW
  refine Eventually.bind (walk_df hp hdk wL1 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  obtain ⟨hA, hB⟩ := wL1_states
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh
  · obtain ⟨-, hrsp1, -⟩ := hA
    exact Eventually.mono (stopAt hp wP15 (by simp [stopEntries]) (by decide) hBN hpc1
      ((rsp_ptr8 hm1 hrsp1).trans (by rw [hb0])) fun j hj ↦ hm1.kept_ro hwf _ (hfr j hj))
      fun _ h ↦ .inl h
  · obtain ⟨-, hrsp1, -⟩ := hB
    exact Eventually.mono (stopAt hp wP18 (by simp [stopEntries]) (by decide) hBN hpc1
      ((rsp_ptr8 hm1 hrsp1).trans (by rw [hb0])) fun j hj ↦ hm1.kept_ro hwf _ (hfr j hj))
      fun _ h ↦ .inl h
  · obtain ⟨hmem1, hrsp1, hrdi1, hkeep1⟩ := hB
    have hcsLt : cs.length < 2 ^ 64 := by rw [← hrdx]; exact (reg m0 .rdx).isLt
    have hfits := fits_of_conds (a := .reg .rsi) (b := idxS) (env := env) hL.rsi hidxE hcsLt
      hidxLt hc
    have hsame : ∀ a, st1.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
      hm1.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
    refine .done _ (.inr ⟨hL.of_same hsame (hdf1) ((rsp_ptr8 hm1 hrsp1).trans ?_)
      fun r hr ↦ Match.reg_kept hm1 hkeep1 hr, hpc1, (hm1.regs .rdi _ hrdi1).trans hidxE, hfits⟩)
    rw [hL.rsp]
    rfl

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup.H16
