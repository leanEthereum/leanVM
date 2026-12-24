module

public import ProverX64V3Clmul.Ntt.HandOver.Basic
public import ProverX64V3Clmul.Ntt.Transform.ValGaJob

/-!
# `DeepPass::in_place`'s closure: its arguments, regions and invariant

`DArgs` holds `DeepInPlaceSpec`'s arguments: the plan, the window, the environment's and the captures'
addresses, the table, the sink and the job's heap. Its regions `rs` and its invariant `Inv` are the contract's,
the window `win` apart.

- `E`: the invariant's clauses on the job's regions and the window's mapping (the environment, the captures,
  the table, `twiddle`'s tables, `SCRATCH`'s `tls_index`, the window mapped, the sink's call slot);
  `inv_iff`: the invariant is `E`, the sink's invariant and the heap off the regions;
- `E.of_agree`: `E` moves to memory that agrees on `rs` and maps the window;
- `E.rs_mapped`: under `E` every byte of `rs` is mapped.

Every byte `rs` names is one the closure reads (assembly lines 250735 to 251078): the environment's word, the
two words it points to, the captures' word, the view's three words, the ten captures, the words they point to
(`a8`'s two: the sink's environment and vtable), the defer byte, `log_task`'s byte, the table, the tables, the
`tls_index` and the sink's `call` slot.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.HandOver (usize_mapped usize_mapped0 inRange_base)
open ProverX64V3Clmul.Ntt.Transform (Agree Agree.of_region Agree.sub Agree.usizeAt Agree.bytesAt Agree.ksAt
  Agree.vecAt)

@[expose] public section

/-- **`DeepInPlaceSpec`'s arguments**: the plan `p`, `log_task` `lt`, the window of `held` rows from
`firstRow` at `w`, the defer flag; the environment's word `env` holding `e`, the captures' word `clp`, the
captures `cl`, the view `view`; the table at `ntt` with its buffers `ev`, `tb`; the captures' targets `a0` to
`a9` (`a3` the table); the sink with its job; the job's heap `H`. -/
structure DArgs where
  p : Plan
  lt : Nat
  firstRow : Nat
  held : Nat
  defer : Bool
  env : BitVec 64
  e : BitVec 64
  clp : BitVec 64
  cl : BitVec 64
  view : BitVec 64
  w : BitVec 64
  ntt : BitVec 64
  ev : BitVec 64
  tb : BitVec 64
  a0 : BitVec 64
  a1 : BitVec 64
  a2 : BitVec 64
  a4 : BitVec 64
  a5 : BitVec 64
  a6 : BitVec 64
  a7 : BitVec 64
  a8 : BitVec 64
  a9 : BitVec 64
  sink : Option (Sink × SinkJob)
  H : DataMem → List (BitVec 64 × Nat)

/-- Two offsets in a row are their sum. -/
theorem off_off (a : BitVec 64) (o o' : Nat) : off (off a o) o' = off a (o + o') := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

namespace DArgs

variable (x : DArgs)

/-- The window's words. -/
def win : BitVec 64 × Nat := winRegion x.w x.p.numNtts x.held

section
variable [Kraken.Labels]

/-- The job's regions but the window (`DeepInPlaceSpec`'s `rs`). -/
def rs : List (BitVec 64 × Nat) :=
  [(x.env, 8), (x.e, 16), (x.clp, 8), (x.view, 24), (x.cl, 80), (x.a0, 8), (x.a1 + 80#64, 1),
    (x.a2, 8), (x.a4, 8), (x.a5, 8), (x.a6, 8), (x.a7, 8), (x.a8, 8), (x.a9, 8)] ++
    nttRegions x.ntt x.ev x.tb x.p.logD ++ tableRegions transformTables ++
    tlsIndexRegions [addrOf scratchTlsIndexLabel] ++
    (x.sink.map fun s ↦ (s.1.vtable + BitVec.ofNat 64 vtableCall, 8)).toList ++
    (x.sink.map fun _ ↦ (x.a8 + 8#64, 8)).toList

/-- **The job's invariant** (`DeepInPlaceSpec`'s). -/
def Inv (d : DataMem) : Prop :=
  ChunksEnvAt d x.env x.e x.clp x.cl x.view x.w (x.p.numNtts * 2 ^ x.lt) (x.held * x.p.numNtts) ∧
    DeepCapsAt d x.cl x.ntt x.a0 x.a1 x.a2 x.a4 x.a5 x.a6 x.a7 x.a8 x.a9 x.p x.lt x.firstRow (x.sink.map (·.1))
      x.defer ∧
    NttAt d x.ntt x.ev x.tb x.p.logD ∧ (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
    TlsIndexAt d (addrOf scratchTlsIndexLabel) ∧
    Mapped d x.w (8 * (x.held * x.p.numNtts)) ∧ ∀ s ∈ x.sink, SinkInv s.1 s.2 x.H (x.rs ++ [x.win]) d

/-- **The invariant's clauses on the job's regions**, and the window mapped. -/
def E (d : DataMem) : Prop :=
  ChunksEnvAt d x.env x.e x.clp x.cl x.view x.w (x.p.numNtts * 2 ^ x.lt) (x.held * x.p.numNtts) ∧
    DeepCapsAt d x.cl x.ntt x.a0 x.a1 x.a2 x.a4 x.a5 x.a6 x.a7 x.a8 x.a9 x.p x.lt x.firstRow (x.sink.map (·.1))
      x.defer ∧
    NttAt d x.ntt x.ev x.tb x.p.logD ∧ (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
    TlsIndexAt d (addrOf scratchTlsIndexLabel) ∧
    Mapped d x.w (8 * (x.held * x.p.numNtts)) ∧ ∀ s ∈ x.sink, VtableSlotAt d s.1.vtable vtableCall s.1.entry

variable {x}

/-- **The invariant is `E`, the sink's invariant and its heap off the regions.** -/
theorem inv_iff {d : DataMem} :
    x.Inv d ↔ x.E d ∧ (∀ s ∈ x.sink, s.2.Inv d) ∧
      ∀ s ∈ x.sink, ∀ b ∈ x.H d, ∀ i < b.2, ¬ InRegions (x.rs ++ [x.win]) (b.1 + BitVec.ofNat 64 i) :=
  ⟨fun ⟨a, b, c, e, f, g, k⟩ ↦ ⟨⟨a, b, c, e, f, g, fun s hs ↦ (k s hs).1⟩, fun s hs ↦ (k s hs).2.1,
      fun s hs ↦ (k s hs).2.2⟩,
    fun ⟨⟨a, b, c, e, f, g, k⟩, l, n⟩ ↦ ⟨a, b, c, e, f, g, fun s hs ↦ ⟨k s hs, l s hs, n s hs⟩⟩⟩

/-- With a sink `s`, its `call` slot and `a8`'s second word are regions. -/
theorem mem_rs_sink {s : Sink × SinkJob} (hs : s ∈ x.sink) :
    (s.1.vtable + BitVec.ofNat 64 vtableCall, 8) ∈ x.rs ∧ (x.a8 + 8#64, 8) ∈ x.rs := by
  rw [Option.mem_def] at hs
  constructor <;> simp [DArgs.rs, hs]

/-- **`E` moves** to memory that agrees on the job's regions and maps the window. -/
theorem E.of_agree {d d' : DataMem} (hi : x.E d) (hag : ∀ p, InRegions x.rs p → d'.get? p = d.get? p)
    (hwin : Mapped d' x.w (8 * (x.held * x.p.numNtts))) : x.E d' := by
  have R : ∀ r ∈ x.rs, Agree d d' r.1 r.2 := fun r hr ↦ Agree.of_region fun q hq ↦ hag q ⟨r, hr, hq⟩
  have U : ∀ {r : BitVec 64 × Nat} {o n : Nat}, r ∈ x.rs → o + 8 ≤ r.2 → UsizeAt d (off r.1 o) n →
      UsizeAt d' (off r.1 o) n := fun hr ho hu ↦ ((R _ hr).sub ho).usizeAt hu
  have U0 : ∀ {r : BitVec 64 × Nat} {n : Nat}, r ∈ x.rs → 8 ≤ r.2 → UsizeAt d r.1 n → UsizeAt d' r.1 n :=
    fun hr ho hu ↦ Agree.usizeAt hu fun i hi ↦ R _ hr i (by omega)
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, ⟨hcl, ha0, ha1, ha2, ha4, ha5, ha6, ha7, ha8, ha9, hsv⟩,
    ⟨⟨hnv, hnk⟩, hnv2, hnk2⟩, htab, htls, -, hvt⟩ := hi
  have mN : (x.ntt, nttBytes) ∈ x.rs := by simp [DArgs.rs, nttRegions]
  have aI := R (addrOf scratchTlsIndexLabel, 16) (by simp [DArgs.rs, tlsIndexRegions])
  refine ⟨⟨U0 (r := (x.env, 8)) (by simp [DArgs.rs]) le_rfl he, U0 (r := (x.e, 16)) (by simp [DArgs.rs])
      (by simp) he0, U (r := (x.e, 16)) (by simp [DArgs.rs]) le_rfl he8,
      U0 (r := (x.clp, 8)) (by simp [DArgs.rs]) le_rfl hc, U0 (r := (x.view, 24)) (by simp [DArgs.rs])
      (by simp) hv0, U (r := (x.view, 24)) (by simp [DArgs.rs]) (by simp) hv8,
      U (r := (x.view, 24)) (by simp [DArgs.rs]) le_rfl hv16⟩,
    ⟨fun q hq ↦ U (r := (x.cl, 80)) (by simp [DArgs.rs]) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) (hcl q hq),
      U0 (r := (x.a0, 8)) (by simp [DArgs.rs]) le_rfl ha0,
      Agree.bytesAt ha1 (R (x.a1 + 80#64, 1) (by simp [DArgs.rs])),
      U0 (r := (x.a2, 8)) (by simp [DArgs.rs]) le_rfl ha2, U0 (r := (x.a4, 8)) (by simp [DArgs.rs]) le_rfl ha4,
      U0 (r := (x.a5, 8)) (by simp [DArgs.rs]) le_rfl ha5, U0 (r := (x.a6, 8)) (by simp [DArgs.rs]) le_rfl ha6,
      U0 (r := (x.a7, 8)) (by simp [DArgs.rs]) le_rfl ha7, U0 (r := (x.a8, 8)) (by simp [DArgs.rs]) le_rfl ha8,
      U0 (r := (x.a9, 8)) (by simp [DArgs.rs]) le_rfl ha9,
      fun s hs ↦ by
        obtain ⟨s', hs', rfl⟩ := Option.mem_map.mp hs
        exact Agree.usizeAt (hsv _ hs) (R _ (mem_rs_sink hs').2)⟩,
    ⟨⟨Agree.vecAt hnv fun i hi ↦ R _ mN i (by unfold nttBytes; omega),
        Agree.ksAt hnk (R (x.ev, 8 * (nttEvals x.p.logD).length) (by simp [DArgs.rs, nttRegions]))⟩,
      Agree.vecAt hnv2 ((R _ mN).sub (by unfold nttBytes; omega)),
      Agree.ksAt hnk2 fun i hi ↦ R (x.tb, tableBytes * x.p.logD) (by simp [DArgs.rs, nttRegions]) i (by
        rwa [ProverX64V3Clmul.Ntt.Transform.length_nttTables', ← Nat.mul_assoc] at hi)⟩,
    fun t ht ↦ Agree.bytesAt (htab t ht) (R _ (by
      simp only [DArgs.rs, List.mem_append]
      exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨t, ht, rfl⟩)))))),
    ⟨fun i hi ↦ by rw [aI i hi]; exact htls.1 i hi, htls.2.1,
      ProverAsm.Runtime.WordAt.of_agree htls.2.2 fun i hi ↦ (aI.sub (o := 8) (m := 8) (by omega)) i hi⟩,
    hwin, fun s hs ↦ ⟨(hvt s hs).1.of_agree fun i hi ↦ R _ (mem_rs_sink hs).1 i hi, (hvt s hs).2⟩⟩

/-- **Every byte of the job's regions is mapped** under `E`. -/
theorem E.rs_mapped {d : DataMem} (hi : x.E d) {q : BitVec 64} (hq : InRegions x.rs q) :
    (d.get? q).isSome := by
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, ⟨hcl, ha0, ha1, ha2, ha4, ha5, ha6, ha7, ha8, ha9, hsv⟩,
    ⟨⟨hnv, hnk⟩, hnv2, hnk2⟩, htab, htls, -, hvt⟩ := hi
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨e, hi'⟩ := inRange_base hin
  rw [← e]
  generalize (q - r.1).toNat = i at hi'
  have z : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d a n → UsizeAt d (off a 0) n := fun h ↦ by
    simpa [off] using h
  have ksM : ∀ {a : BitVec 64} {xs : List K}, KsAt d a xs → i < 8 * xs.length → (d.get? (a + BitVec.ofNat 64 i)).isSome :=
    fun h hl ↦ by
      rw [h.2 i (by rwa [ProverAsm.Commit.X64.Twiddle.length_flatMap_toBytes])]
      rfl
  simp only [DArgs.rs, nttRegions, tlsIndexRegions, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl)) | hr) | rfl) | hr) | hr
  · exact usize_mapped0 he hi'
  · by_cases h8 : i < 8
    · exact usize_mapped0 he0 h8
    · exact usize_mapped he8 (by omega) (by simp at hi'; omega)
  · exact usize_mapped0 hc hi'
  · simp only at hi'
    by_cases h8 : i < 8
    · exact usize_mapped0 hv0 h8
    · by_cases h16 : i < 16
      · exact usize_mapped hv8 (by omega) h16
      · exact usize_mapped hv16 (by omega) (by omega)
  · simp only at hi'
    have C : ∀ o v, (o, v) ∈ [(0, x.a0.toNat), (8, x.a1.toNat), (16, x.a2.toNat), (24, x.ntt.toNat),
        (32, x.a4.toNat), (40, x.a5.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat),
        (72, x.a9.toNat)] → o ≤ i → i < o + 8 → (d.get? (x.cl + BitVec.ofNat 64 i)).isSome :=
      fun o v hm h1 h2 ↦ usize_mapped (hcl (o, v) hm) h1 h2
    by_cases h : i < 8
    · exact C 0 x.a0.toNat (by simp) (by omega) h
    by_cases h : i < 16
    · exact C 8 x.a1.toNat (by simp) (by omega) h
    by_cases h : i < 24
    · exact C 16 x.a2.toNat (by simp) (by omega) h
    by_cases h : i < 32
    · exact C 24 x.ntt.toNat (by simp) (by omega) h
    by_cases h : i < 40
    · exact C 32 x.a4.toNat (by simp) (by omega) h
    by_cases h : i < 48
    · exact C 40 x.a5.toNat (by simp) (by omega) h
    by_cases h : i < 56
    · exact C 48 x.a6.toNat (by simp) (by omega) h
    by_cases h : i < 64
    · exact C 56 x.a7.toNat (by simp) (by omega) h
    by_cases h : i < 72
    · exact C 64 x.a8.toNat (by simp) (by omega) h
    · exact C 72 x.a9.toNat (by simp) (by omega) (by omega)
  · exact usize_mapped0 ha0 hi'
  · have hi0 : i = 0 := by simp at hi'; omega
    subst hi0
    rw [show x.a1 + 80#64 + BitVec.ofNat 64 0 = off x.a1 80 + BitVec.ofNat 64 0 from rfl, ha1 0 (by simp)]
    rfl
  · exact usize_mapped0 ha2 hi'
  · exact usize_mapped0 ha4 hi'
  · exact usize_mapped0 ha5 hi'
  · exact usize_mapped0 ha6 hi'
  · exact usize_mapped0 ha7 hi'
  · exact usize_mapped0 ha8 hi'
  · exact usize_mapped0 ha9 hi'
  · -- the table's two `Vec`s, `nttBytes` bytes
    obtain ⟨c1, u0, u8, u16, -⟩ := hnv
    obtain ⟨c2, v0, v8, v16, -⟩ := hnv2
    rw [off_off] at v8 v16
    have h48 : i < 48 := hi'
    by_cases h8 : i < 8
    · exact usize_mapped0 u0 h8
    by_cases h16 : i < 16
    · exact usize_mapped u8 (by omega) h16
    by_cases h24 : i < 24
    · exact usize_mapped u16 (by omega) h24
    by_cases h32 : i < 32
    · exact usize_mapped v0 (by omega) h32
    by_cases h40 : i < 40
    · exact usize_mapped v8 (by omega) h40
    · exact usize_mapped v16 (by omega) (by omega)
  · exact ksM hnk hi'
  · exact ksM hnk2 (by rw [ProverX64V3Clmul.Ntt.Transform.length_nttTables', ← Nat.mul_assoc]; exact hi')
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    show (d.get? (addrOf t.1 + BitVec.ofNat 64 i)).isSome
    rw [htab t ht i hi']
    rfl
  · exact htls.1 i hi'
  · cases hs : x.sink with
    | none => rw [hs] at hr; cases hr
    | some s =>
      rw [hs] at hr
      simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hr
      subst hr
      exact (hvt s (by rw [hs]; rfl)).1.1 i hi'
  · cases hs : x.sink with
    | none => rw [hs] at hr; cases hr
    | some s =>
      rw [hs] at hr
      simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hr
      subst hr
      exact usize_mapped0 (hsv s.1 (by rw [hs]; rfl)) hi'

end

end DArgs

end

end ProverX64V3Clmul.Ntt.Deep
