module

public import ProverAsm.Keccak.X64.HashMany.Prologue
public import ProverAsm.Keccak.X64.HashManyIn
public import ProverAsm.Keccak.X64.ScalarIn

/-!
# `hash_many`'s accesses: its cuts' regions within them

The run of `hash_many_from_state_uninit` is proved under any step relation `tr` to which a step
within `hashManyRd` and `hashManyWr` lifts (`Lift`), its calls of `keccak_f` and `memcpy` by their
contracts as calls of a run under `tr` (`KfR`, `McR`), each with its accesses within `hash_many`'s.
`hash_many_spec` takes `tr` the machine's step, `hash_many_specIn` the confined one (`step0In`).

A walk from a cut stays within the cut's regions (`At2.walkR`), so a cut's regions must lie within
`hash_many`'s accesses (`Cut.In`). Every cut has the regions of `frameC` first, then its own:
`cut_in` gives `Cut.In` from the facts of the extra regions.

- region 0, the pushes and the return address (ghost 17): the entry's stack;
- region 1, the state (ghost 2, RCX), read-only;
- regions 2 to 8, the tables and `memcpy`'s GOT slot (their labels, `Match.labels`), read-only;
- region 9, the aligned frame (ghost 40, `alignedBase`): the entry's stack;
- the extra ones: blocks and words of the inputs (`data_rd`), read-only; the return address's slot
  below the frame (`slot_wr`); slices of `out` (`out_wr`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverAsm.Runtime
open LeanVM.Parameters LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **A step relation `hash_many`'s run goes under**, entered from `m0`: each instruction within
`hashManyRd` and `hashManyWr` (`lift`), and the callees' contracts as `SpecR tr`, each called
within them. `step1` with `HashManyCallees` is one (`hash_many_spec`), `step0In` with
`keccakF_specIn` another (`hash_many_specIn`). -/
structure Run [Host] (S : Nat) (m0 : MachineData) (tr : MachineState → (MachineState → Prop) → Prop) :
    Prop where
  lift : ∀ s P, step1Acc (hashManyRd S m0) (hashManyWr S m0) Host.exe s P → tr s P
  kf : SpecR tr (Kraken.label! keccakFSym)
    (fun m ↦ KeccakFPre m ∧ (∀ q, Scalar.keccakFRd m q → hashManyRd S m0 q) ∧
      ∀ q, Scalar.keccakFWr m q → hashManyWr S m0 q)
    KeccakFPost
  mc : SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ m.df = false ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q → hashManyRd S m0 q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → hashManyWr S m0 q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-! ## Bytes within `hash_many`'s accesses -/

theorem inRange_of_toNat {B q : BitVec 64} {N : Nat} (h1 : B.toNat ≤ q.toNat)
    (h2 : q.toNat < B.toNat + N) : InRange B N q := by
  unfold InRange
  have := B.isLt
  rw [BitVec.toNat_sub]
  omega

section
variable [Kraken.Labels] {S : Nat} {m0 : MachineData}

/-- A byte `hash_many` writes, it may read. -/
theorem rd_of_wr {q : BitVec 64} (h : hashManyWr S m0 q) : hashManyRd S m0 q := .inl h

/-- **A byte of the entry's stack**, from `hashManyStack S` below RSP to the return address. -/
theorem stack_wr (hpre : HashManyPre S m0) {q : BitVec 64}
    (h1 : (rspOf m0).toNat - hashManyStack S ≤ q.toNat) (h2 : q.toNat < (rspOf m0).toNat + 8) :
    hashManyWr S m0 q := by
  obtain ⟨-, ⟨hnR, -, -⟩, -⟩ := hpre
  have hR := (rspOf m0).isLt
  have e : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat = (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact .inl (inRange_of_toNat (by rw [e]; omega) (by rw [e]; omega))

/-- **The `n` bytes from `b`** within the entry's stack. -/
theorem stack_bytes (hpre : HashManyPre S m0) {b : BitVec 64} {n : Nat} (hnw : b.toNat + n ≤ 2 ^ 64)
    (h1 : (rspOf m0).toNat - hashManyStack S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    ∀ i < n, hashManyWr S m0 (b + BitVec.ofNat 64 i) := fun i hi => by
  have := toNat_add_ofNat b i (by omega)
  exact stack_wr hpre (by omega) (by omega)

/-- **Bytes of the inputs**, `n` from offset `o`. -/
theorem data_rd {o n : Nat} (ho : o + n ≤ (reg m0 .rsi).toNat) :
    ∀ i < n, hashManyRd S m0 (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inr (.inl (inRange_base_add (by omega)))

omit [Kraken.Labels] in
/-- **Bytes of `out`**, `n` from offset `o`. -/
theorem out_wr {o n : Nat} (ho : o + n ≤ (reg m0 .r9).toNat) :
    ∀ i < n, hashManyWr S m0 (reg m0 .r8 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inr (inRange_base_add (by omega))

/-- The stack's numbers: the aligned frame and the callees' stack below it inside the entry's
stack. -/
theorem stack_nums (hpre : HashManyPre S m0) :
    hashManyStack S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧
      (rspOf m0).toNat - hashManyStack S + 9 + max Keccak.keccakFStack S ≤ (alignedBase m0).toNat ∧
      (alignedBase m0).toNat + 3136 ≤ (rspOf m0).toNat - 48 := by
  obtain ⟨-, ⟨hnR, hR8, -⟩, -⟩ := hpre
  obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact ⟨hnR, hR8, by omega, hb2⟩

/-- **The return address's slot below the aligned frame**, the callees' return address. -/
theorem slot_wr (hpre : HashManyPre S m0) :
    ∀ i < 8, hashManyWr S m0 (alignedBase m0 - BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have e : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  exact stack_bytes hpre (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)

/-- **A callee's stack**, `n' ≤ n + 8` bytes from `n` below RSP the slot below the aligned frame
(its return address in the slot), `n ≤ max keccakFStack S`. -/
theorem callee_wr (hpre : HashManyPre S m0) {m : MachineData}
    (hrsp : rspOf m = alignedBase m0 - BitVec.ofNat 64 8) {n n' : Nat}
    (hn : n ≤ max Keccak.keccakFStack S) (hn' : n' ≤ n + 8) {q : BitVec 64}
    (hq : InRange (rspOf m - BitVec.ofNat 64 n) n' q) : hashManyWr S m0 q := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have e : (rspOf m - BitVec.ofNat 64 n).toNat = (alignedBase m0).toNat - 8 - n := by
    rw [hrsp, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := (alignedBase m0).isLt
    omega
  unfold InRange at hq
  have h := BitVec.toNat_sub q (rspOf m - BitVec.ofNat 64 n)
  have := q.isLt
  rw [e] at h
  exact stack_wr hpre (by omega) (by omega)

/-- **`n` bytes of the aligned frame from offset `o`.** -/
theorem frame_wr (hpre : HashManyPre S m0) {o n : Nat} (ho : o + n ≤ 3136) {q : BitVec 64}
    (hq : InRange (alignedBase m0 + BitVec.ofNat 64 o) n q) : hashManyWr S m0 q := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have e : (alignedBase m0 + BitVec.ofNat 64 o).toNat = (alignedBase m0).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  unfold InRange at hq
  have h := BitVec.toNat_sub q (alignedBase m0 + BitVec.ofNat 64 o)
  have := q.isLt
  rw [e] at h
  exact stack_wr hpre (by omega) (by omega)

/-- **A byte of the inputs**, of the `n` from offset `o`. -/
theorem data_in {o n : Nat} (ho : o + n ≤ (reg m0 .rsi).toNat) {q : BitVec 64}
    (hq : InRange (reg m0 .rdi + BitVec.ofNat 64 o) n q) : hashManyRd S m0 q := by
  refine .inr (.inl ?_)
  unfold InRange at hq ⊢
  have hlt := (reg m0 .rsi).isLt
  rw [show q - reg m0 .rdi = q - (reg m0 .rdi + BitVec.ofNat 64 o) + BitVec.ofNat 64 o by
    bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
  omega

/-- A byte of a table of `hash_many`. -/
theorem table_rd {t : Label × List UInt8} (ht : t ∈ hashManyTables) {i : Nat} (hi : i < t.2.length) :
    hashManyRd S m0 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
  .inr (.inr (.inr (.inl ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, inRange_base_add hi⟩)))

/-- A byte of the round constants. -/
theorem rc_rd {q : BitVec 64} (hq : InRange Scalar.rcAt 192 q) : hashManyRd S m0 q :=
  .inr (.inr (.inr (.inl ⟨_, List.mem_map.mpr ⟨(Keccak.rcLabel, Keccak.rcBytes),
    by simp [hashManyTables], rfl⟩, by dsimp only; rw [len_rc]; exact hq⟩)))

end

/-! ## The cuts' regions -/

theorem frame_lab :
    frameC.labels.lookup Keccak.rcLabel = some 2 ∧ frameC.labels.lookup ".LCPI203_0" = some 3 ∧
      frameC.labels.lookup ".LCPI203_1" = some 4 ∧ frameC.labels.lookup ".LCPI203_2" = some 5 ∧
      frameC.labels.lookup ".LCPI203_3" = some 6 ∧ frameC.labels.lookup ".LCPI203_4" = some 7 ∧
      frameC.labels.lookup (gotLabel "memcpy") = some 8 := by
  decide +kernel

section
variable [Host] {S k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's regions within `hash_many`'s accesses**: the entry's (`rsE`), then `X` from region 9,
given `X`'s bytes. -/
theorem cut_inE (hpre : HashManyPre S m0) (hA : At2 k m0 48 Out H c P g st) {X : List (Nat × Nat)}
    (hrs : c.rs = rsE ++ X) (hlab : c.labels = frameC.labels) (hro : ∀ r ∈ roE, r ∈ c.ro)
    (hX : ∀ (j : Nat) (p : Nat × Nat), X[j]? = some p → ∀ i < p.2,
      hashManyRd S m0 (g p.1 + BitVec.ofNat 64 i) ∧
        (9 + j ∉ c.ro → hashManyWr S m0 (g p.1 + BitVec.ofNat 64 i))) :
    c.In (hashManyRd S m0) (hashManyWr S m0) g := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hlb : ∀ l r, frameC.labels.lookup l = some r →
      (c.envAt k g st.data).base r = (Kraken.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by show c.labels.lookup l = _; rw [hlab]; exact h)
  obtain ⟨l2, l3, l4, l5, l6, l7, l8⟩ := frame_lab
  intro r b n hb i hi
  have hnw := hA.wf.noWrap r b n hb
  have hbase : (c.envAt k g st.data).base r = b := Env.base_eq hb
  obtain ⟨q, hq, rfl, rfl⟩ := region_of hb
  rw [hrs] at hq
  have ro : ∀ r ∈ roE, r ∉ c.ro → hashManyWr S m0 (g q.1 + BitVec.ofNat 64 i) :=
    fun r hr h => absurd (hro r hr) h
  have tab : ∀ (t : Label × List UInt8) (j : Nat), t ∈ hashManyTables →
      frameC.labels.lookup t.1 = some j → (c.envAt k g st.data).base j = g q.1 → i < t.2.length →
      hashManyRd S m0 (g q.1 + BitVec.ofNat 64 i) := fun t j ht hl hb hi => by
    rw [← hb, hlb _ _ hl]; exact table_rd ht hi
  match r, hq, hbase with
  | 0, hq, _ =>
    simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    have e : (g 17).toNat = (rspOf m0).toNat - 48 := by
      rw [hA.fixed.base_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : hashManyStack S = 48 + 32 + 3136 + 8 + max Keccak.keccakFStack S := rfl
      omega
    have hw := stack_bytes hpre hnw (by dsimp only; rw [e]; omega) (by dsimp only; rw [e]; omega) i hi
    exact ⟨.inl hw, fun _ => hw⟩
  | 1, hq, _ =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    have e : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
    refine ⟨?_, ro 1 (by decide)⟩
    dsimp only at hi ⊢
    rw [e]
    exact .inr (.inr (.inl (inRange_base_add hi)))
  | 2, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    exact ⟨tab (Keccak.rcLabel, Keccak.rcBytes) 2 (by simp [hashManyTables]) l2 hb (by dsimp only at hi ⊢; rw [len_rc]; exact hi),
      ro 2 (by decide)⟩
  | 3, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    exact ⟨tab (".LCPI203_0", Keccak.rot8Shuffle) 3 (by simp [hashManyTables]) l3 hb
      (by dsimp only at hi ⊢; rw [len_rot8]; exact hi), ro 3 (by decide)⟩
  | 4, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    exact ⟨tab (".LCPI203_1", Keccak.rot56Shuffle) 4 (by simp [hashManyTables]) l4 hb
      (by dsimp only at hi ⊢; rw [len_rot56]; exact hi), ro 4 (by decide)⟩
  | 5, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    exact ⟨tab (".LCPI203_2", wordsBytes [0x8000000000000000]) 5 (by simp [hashManyTables]) l5 hb
      (by dsimp only at hi ⊢; rw [len_w1]; exact hi), ro 5 (by decide)⟩
  | 6, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    exact ⟨tab (".LCPI203_3", wordsBytes [keccakRC.getD 22 0]) 6 (by simp [hashManyTables]) l6 hb
      (by dsimp only at hi ⊢; rw [len_w1]; exact hi), ro 6 (by decide)⟩
  | 7, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    exact ⟨tab (".LCPI203_4", wordsBytes [keccakRC.getD 23 0]) 7 (by simp [hashManyTables]) l7 hb
      (by dsimp only at hi ⊢; rw [len_w1]; exact hi), ro 7 (by decide)⟩
  | 8, hq, hb =>
    simp only [rsE, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hq
    subst hq
    refine ⟨?_, ro 8 (by decide)⟩
    dsimp only at hi hb ⊢
    rw [← hb, hlb _ _ l8]
    exact .inr (.inr (.inr (.inr (inRange_base_add hi))))
  | j + 9, hq, _ =>
    simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ] at hq
    rw [show j + 9 = 9 + j by omega]
    exact hX j q hq i hi

/-- **A cut's regions within `hash_many`'s accesses**: `frameC`'s, then `X` from region 10, given
`X`'s bytes. -/
theorem cut_in (hpre : HashManyPre S m0) (hA : At2 k m0 48 Out H c P g st) {X : List (Nat × Nat)}
    (hrs : c.rs = frameC.rs ++ X) (hlab : c.labels = frameC.labels) (hro : ∀ r ∈ roE, r ∈ c.ro)
    (h40 : g 40 = alignedBase m0)
    (hX : ∀ (j : Nat) (p : Nat × Nat), X[j]? = some p → ∀ i < p.2,
      hashManyRd S m0 (g p.1 + BitVec.ofNat 64 i) ∧
        (10 + j ∉ c.ro → hashManyWr S m0 (g p.1 + BitVec.ofNat 64 i))) :
    c.In (hashManyRd S m0) (hashManyWr S m0) g := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  refine cut_inE hpre hA (X := (40, 3136) :: X) (by rw [hrs, frameC_rs]; simp) hlab hro
    fun j p hp i hi => ?_
  match j, hp with
  | 0, hp =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    dsimp only at hi ⊢
    have hw := stack_bytes hpre (b := alignedBase m0) (n := 3136) (by omega) (by omega) (by omega) i hi
    rw [h40]
    exact ⟨.inl hw, fun _ => hw⟩
  | j + 1, hp =>
    simp only [List.getElem?_cons_succ] at hp
    rw [show 9 + (j + 1) = 10 + j by omega]
    exact hX j p hp i hi

/-- `cut_in` for a cut with `frameC`'s regions alone. -/
theorem cut_in0 (hpre : HashManyPre S m0) (hA : At2 k m0 48 Out H c P g st)
    (hrs : c.rs = frameC.rs) (hlab : c.labels = frameC.labels) (hro : ∀ r ∈ roE, r ∈ c.ro)
    (h40 : g 40 = alignedBase m0) : c.In (hashManyRd S m0) (hashManyWr S m0) g :=
  cut_in hpre hA (X := []) (by rw [hrs, List.append_nil]) hlab hro h40 fun _ _ h => by simp at h

/-- **A cut of the inputs' slices**: `frameC`'s regions, then read-only slices of the inputs. -/
theorem in_data (hpre : HashManyPre S m0) (hA : At2 k m0 48 Out H c P g st) {X : List (Nat × Nat)}
    (hrs : c.rs = frameC.rs ++ X) (hlab : c.labels = frameC.labels) (hro : ∀ r ∈ roE, r ∈ c.ro)
    (h40 : g 40 = alignedBase m0)
    (hX : ∀ (j : Nat) (p : Nat × Nat), X[j]? = some p → 10 + j ∈ c.ro ∧
      ∃ o, g p.1 = reg m0 .rdi + BitVec.ofNat 64 o ∧ o + p.2 ≤ (reg m0 .rsi).toNat) :
    c.In (hashManyRd S m0) (hashManyWr S m0) g :=
  cut_in hpre hA hrs hlab hro h40 fun j p hp i hi => by
    obtain ⟨hr, o, he, ho⟩ := hX j p hp
    rw [he]
    exact ⟨data_rd ho i hi, fun h => absurd hr h⟩

/-- **A cut of the callees' return slot**: `frameC`'s regions, the slot below the aligned frame
(ghost 64), then slices of `out`. -/
theorem in_slot (hpre : HashManyPre S m0) (hA : At2 k m0 48 Out H c P g st) {X : List (Nat × Nat)}
    (hrs : c.rs = frameC.rs ++ (64, 8) :: X) (hlab : c.labels = frameC.labels)
    (hro : ∀ r ∈ roE, r ∈ c.ro) (h40 : g 40 = alignedBase m0)
    (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8)
    (hX : ∀ (j : Nat) (p : Nat × Nat), X[j]? = some p →
      ∃ o, g p.1 = reg m0 .r8 + BitVec.ofNat 64 o ∧ o + p.2 ≤ (reg m0 .r9).toNat) :
    c.In (hashManyRd S m0) (hashManyWr S m0) g :=
  cut_in hpre hA hrs hlab hro h40 fun j p hp i hi => by
    match j, hp with
    | 0, hp =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      dsimp only at hi ⊢
      rw [h64]
      have hw := slot_wr hpre i hi
      exact ⟨.inl hw, fun _ => hw⟩
    | j + 1, hp =>
      simp only [List.getElem?_cons_succ] at hp
      obtain ⟨o, he, ho⟩ := hX j p hp
      rw [he]
      have hw := out_wr (S := S) ho i hi
      exact ⟨.inl hw, fun _ => hw⟩

end

end

end ProverAsm.Keccak.X64.HashMany
