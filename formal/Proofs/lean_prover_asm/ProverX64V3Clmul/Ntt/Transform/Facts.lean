module

public import ProverX64V3Clmul.Ntt.Transform.Cuts
public import ProverAsm.Commit.X64.Mem
public import ProverAsm.Commit.X64.StandardWords
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Bus.X64.Kit
public import ProverX64V3Clmul.Runtime.Join

/-!
# `transform`'s call: its arguments, the outer memory, the entry

A call of `transform` (`Call`): the runtime, the pool, the arguments, the sink's job and the entry's
data `m0`, with `TransformPre` (`Pre`). The cuts' regions are the frame, the stack argument, the window's
header, the table's header, the source, the result and `TOPOLOGY`'s 20 bytes (`Call.regs`); every
other byte is the outer memory (`Call.Out`), which the cuts do not constrain: the facts state what
memory holds there. The heap part of a cut is the source's bytes the walks write (`Call.heap`): its tag up to the
transpose, its 32 bytes after.

`entry_at`: the entry's data is at the entry cut.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat wfro_of inRange_add)

set_option Elab.async false

@[expose] public section

/-- **A call of `transform`**, in the laid out program `exe`: the runtime `rt` with `S` bytes of stack (the
sink's calls `Ss`), at `σ`; the pool of `T`
threads at `pool`, its workers at `wp`, the dispatcher's `WORKER_ID` at `cell`, the scratches `sc`;
the arguments `a`; the sink's job `j`, its bytes `J` and heap `H`; the entry's data `m0`. -/
structure Call where
  rt : Runtime
  exe : Executable
  S : Nat
  Ss : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  a : TransformArgs
  j : SinkJob
  J : BitVec 64 → Prop
  H : DataMem → List (BitVec 64 × Nat)
  m0 : MachineData

namespace Call

variable [Kraken.Labels] (c : Call)

/-- The cuts' regions: the frame and the stack argument above it, the window's header, the table's
header, the source, the result, `TOPOLOGY`'s 20 bytes. -/
def regs : List (BitVec 64 × Nat) :=
  [(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 16), (reg c.m0 .rdx, 33), (reg c.m0 .rsi, 48),
    (reg c.m0 .r8, 32), (reg c.m0 .rdi, 48), (addrOf topologyLabel, 20)]

/-- **The outer memory**: every byte but the cuts' regions. -/
def Out (p : BitVec 64) : Prop := ¬ InRegions c.regs p

/-- **The heap part of cut `i`**: the source's tag up to the transpose's dispatch's head (`c291`), whose words `8` to
`32` no walk writes before; the source's 32 bytes after. -/
def heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun i _ p => InRange (reg c.m0 .r8) (if i ≤ 291 then 8 else 32) p

variable {c}

omit [Kraken.Labels] in
/-- The heap part of a cut is in the source's 32 bytes. -/
theorem heap_src {i : Nat} {g : Nat → BitVec 64} {p : BitVec 64} (h : c.heap i g p) :
    InRange (reg c.m0 .r8) 32 p := by
  unfold heap InRange at *
  split at h <;> omega

end Call

/-- **The precondition**, with the frame's bytes of stack. -/
structure Pre [Kraken.Labels] (c : Call) : Prop where
  pre : TransformPre c.exe c.rt c.S c.Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0
  stack : fsz ≤ c.S

/-- The regions of `TransformPre`'s list after the tables: those of the dispatches `transform` inlines
(`inlineDispatchRegions`) and `SCRATCH`'s `tls_index`. -/
abbrev trInl [Kraken.Labels] (sc : Scratches) : List (BitVec 64 × Nat) :=
  inlineDispatchRegions sc transformVtables ++ tlsIndexRegions [addrOf scratchTlsIndexLabel]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz labs0

section
variable [Host] {k : Nat}

theorem g0_17 {m0 : MachineData} : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg {m0 : MachineData} (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 fsz r

theorem g0_18 {m0 : MachineData} : g0 m0 18 = addrOf topologyLabel := by
  unfold g0 entryG
  rw [dite_eq_left (by decide)]
  rfl

/-- The entry's regions. -/
theorem entry_regions {m0 d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdx, 33), (reg m0 .rsi, 48), (reg m0 .r8, 32),
        (reg m0 .rdi, 48), (addrOf topologyLabel, 20)] := by
  show [(g0 m0 17, fsz + 8), (g0 m0 Reg64.rdx.idx, 33), (g0 m0 Reg64.rsi.idx, 48), (g0 m0 Reg64.r8.idx, 32),
    (g0 m0 Reg64.rdi.idx, 48), (g0 m0 18, 20)] = _
  rw [g0_17, g0_reg, g0_reg, g0_reg, g0_reg, g0_18]


end

section
variable [Kraken.Labels]

/-! ## The precondition's parts -/

namespace Pre

variable {c : Call} (h : Pre c)
include h

theorem df : c.m0.df = false := h.pre.1

theorem stackOk : StackOk c.m0 c.S := h.pre.2.2.1.1

theorem topo : TopologyAt c.T c.m0.dmem := h.pre.2.2.2.1.1

/-- A row is at most `4096` words, the transpose's tile. -/
theorem num_le : c.a.numNtts ≤ 4096 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, h⟩ := h.pre
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The job's heap's blocks hold no byte of the pool's memory at the entry. -/
theorem heap_pool : ∀ b ∈ c.H c.m0.dmem, ∀ q, InRange b.1 b.2 q → ¬ PoolMem c.pool c.wp c.T c.m0.dmem q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, h⟩ := h.pre
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The arguments' part of the precondition. -/
theorem args : ∃ ev tb, NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧
    reg c.m0 .rdx = c.a.win ∧
    WindowAt c.m0.dmem c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow ∧
    (reg c.m0 .rcx).toNat = c.a.start ∧ 1 ≤ c.a.start ∧ c.a.start ≤ c.a.N ∧ c.a.N ≤ 63 ∧
    reg c.m0 .r8 = c.a.src ∧ UsizeAt c.m0.dmem c.a.src 3 ∧ UsizeAt c.m0.dmem (off c.a.src 8) c.a.msgPtr.toNat ∧
    UsizeAt c.m0.dmem (off c.a.src 16) c.a.msg.length ∧ UsizeAt c.m0.dmem (off c.a.src 24) c.a.nLanes ∧
    c.a.msg.length = c.a.nLanes * 2 ^ (c.a.N - c.a.start) ∧ 0 < c.a.nLanes ∧ c.a.nLanes ≤ c.a.numNtts ∧
    Mapped c.m0.dmem (off (rspOf c.m0) 8) 8 ∧ Mapped c.m0.dmem (reg c.m0 .rdi) 48 ∧
    Regions c.σ c.m0 c.S ((off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables ++ trInl c.sc)) ∧
    SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc ((off (rspOf c.m0) 8, 8) ::
      (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables ++
        trInl c.sc)) c.m0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hntt, hrdx, hwin, hrcx, hs1, hsN, hN63, -, -, -, hr8, h0, h8, h16,
    h24, -, hlen, hnl0, hnlN, -, -, hmap8, -, -, hmapres, hR, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  exact ⟨ev, tb, hntt, hrdx, hwin, hrcx, hs1, hsN, hN63, hr8, h0, h8, h16, h24, hlen, hnl0, hnlN, hmap8, hmapres,
    hR, hSA⟩

/-- **The sink's words at the entry**: its environment in R9, its vtable the stack argument. -/
theorem sink : reg c.m0 .r9 = c.a.sink.data ∧ stackArg c.m0 1 = c.a.sink.vtable.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h9, -, -,
    hva, -⟩ := h.pre
  exact ⟨h9, hva⟩

end Pre

end

end

@[expose] public section

/-! ## Bytes -/

theorem apart_of_sub {a b x : BitVec 64} {n m k : Nat} (h : Apart a n b m) (hx : a.toNat ≤ x.toNat)
    (hk : x.toNat + k ≤ a.toNat + n) : Apart x k b m := by
  unfold Apart at *
  omega

theorem usize_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) {i : Nat} (hi : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
  rfl

/-- Bytes `o` to `o + 8` of `a` mapped from a `usize` at `off a o`. -/
theorem usize_mapped_off {d : DataMem} {a : BitVec 64} {o n : Nat} (h : UsizeAt d (off a o) n) {i : Nat}
    (hi : o ≤ i) (hi' : i < o + 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := usize_mapped h (i := i - o) (by omega)
  rwa [show off a o + BitVec.ofNat 64 (i - o) = a + BitVec.ofNat 64 i by
    simp only [off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hi]] at this


/-! ## The entry's regions -/

section
variable [Host] {k : Nat} {c : Call}

/-- **The entry's regions**: not wrapping, data memory at the entry, pairwise apart. -/
theorem Pre.entry_facts (h : Pre c) :
    let rs : List (BitVec 64 × Nat) := [(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg c.m0 .rdx, 33),
      (reg c.m0 .rsi, 48), (reg c.m0 .r8, 32), (reg c.m0 .rdi, 48), (addrOf topologyLabel, 20)]
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped c.m0.dmem x.1 x.2) ∧ rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  obtain ⟨ev, tb, hntt, hrdx, hwin, -, -, -, -, hr8, h0, h8, h16, h24, -, -, -, -, hmapres, ⟨hall, hpw⟩, hSA⟩ :=
    h.args
  obtain ⟨hS0, hS1, hSm⟩ := h.stackOk
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have hlo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S := toNat_sub_ofNat hS0
  have hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz := toNat_sub_ofNat (by omega)
  -- the arguments' regions among `Regions`'
  have mem : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, r ∈ ((off (rspOf c.m0) 8, 8) ::
      (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables ++
        trInl c.sc)) := fun r hr =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hr))
  have mres : (reg c.m0 .rdi, 48) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions]
  have mwin : (reg c.m0 .rdx, windowBytes) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions, hrdx]
  have msrc : (reg c.m0 .r8, 32) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions, hr8]
  have mntt : (reg c.m0 .rsi, nttBytes) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by
    simp [TransformArgs.regions, nttRegions]
  have ores := hall _ (mem _ mres)
  have owin := hall _ (mem _ mwin)
  have osrc := hall _ (mem _ msrc)
  have ontt := hall _ (mem _ mntt)
  -- the four arguments' regions, pairwise apart
  have hA : (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 :=
    ((List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_cons.mp hpw).2).1).1)
  have h4 : [(reg c.m0 .rdi, 48), (reg c.m0 .rdx, windowBytes), (reg c.m0 .r8, 32), (reg c.m0 .rsi, nttBytes)].Pairwise
      fun x y => Apart x.1 x.2 y.1 y.2 := by
    refine hA.sublist ?_
    simp only [TransformArgs.regions, nttRegions, List.cons_append, List.nil_append, hrdx, hr8]
    exact .cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (List.nil_sublist _))))))
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at h4
  obtain ⟨⟨a_rw, a_rs, a_rn⟩, ⟨a_ws, a_wn⟩, a_sn⟩ := h4
  -- `TOPOLOGY`'s bytes: a dispatch reads them, so they are off the stack and none of the regions
  have topo : ∀ q, InRange (addrOf topologyLabel) 20 q →
      ¬ scratchRet c.m0 c.S q ∧ ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, ¬ InRange r.1 r.2 q :=
    fun q hq => by
      obtain ⟨hs, -, -, hn⟩ := hSA.2.2.2 q (.inr (.inl hq))
      exact ⟨hs, fun r hr hin => hn ⟨r, List.mem_append_right _ (mem r hr), hin⟩⟩
  have tnw : NoWrap (addrOf topologyLabel) 20 := hSA.2.1
  have tap : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, 0 < r.2 → NoWrap r.1 r.2 →
      Apart r.1 r.2 (addrOf topologyLabel) 20 := fun r hr hn hnw =>
    Fragment.apart_of_disjoint hn (by decide) hnw tnw fun q h1 h2 => (topo q h2).2 r hr h1
  -- the frame, inside the stack
  have fap : ∀ {x : BitVec 64} {n : Nat}, Apart x n (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) →
      Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) x n := fun hx => by
    have := ProverAsm.Commit.X64.Apart.symm hx
    unfold Apart at this ⊢
    rw [hlo] at this
    rw [hfr]
    omega
  have ftp : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) (addrOf topologyLabel) 20 :=
    Fragment.apart_of_disjoint (by decide) (by decide) (by unfold NoWrap; rw [hfr]; omega) tnw fun q h1 h2 => by
      refine (topo q h2).1 ?_
      unfold scratchRet
      rw [inRange_iff (by rw [hfr]; omega), hfr] at h1
      rw [inRange_iff (by rw [hlo]; omega), hlo]
      omega
  refine ⟨?_, ?_⟩
  · simp only [rs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hfr]; omega, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩,
      ⟨osrc.1.1, fun i hi => ?_⟩, ⟨ores.1.1, hmapres⟩, ⟨tnw, fun i hi => ?_⟩⟩
    · have := hSm (c.S - fsz + i) (by omega)
      rwa [show rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S - fsz + i) =
        rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by rw [hfr]; omega), hfr]
          omega] at this
    · have := owin.1.1
      unfold NoWrap at this ⊢
      simp only [windowBytes] at this
      omega
    · rw [hrdx]
      obtain ⟨w0, w8, w16, w24, w32, -⟩ := hwin
      rcases Nat.lt_or_ge i 8 with hi8 | hi8
      · exact usize_mapped w0 hi8
      rcases Nat.lt_or_ge i 16 with hi16 | hi16
      · exact usize_mapped_off w8 hi8 hi16
      rcases Nat.lt_or_ge i 24 with hi24 | hi24
      · exact usize_mapped_off w16 hi16 hi24
      rcases Nat.lt_or_ge i 32 with hi32 | hi32
      · exact usize_mapped_off w24 hi24 hi32
      · have := w32 0 (by decide)
        rwa [show off c.a.win 32 + BitVec.ofNat 64 0 = c.a.win + BitVec.ofNat 64 i by
          simp only [off]; rw [BitVec.add_zero]; congr 2; omega] at this
    · exact ontt.1.1
    · obtain ⟨⟨⟨cap, u0, u8, u16, -⟩, -⟩, ⟨cap', v0, v8, v16, -⟩, -⟩ := hntt
      rcases Nat.lt_or_ge i 8 with hi8 | hi8
      · exact usize_mapped u0 hi8
      rcases Nat.lt_or_ge i 16 with hi16 | hi16
      · exact usize_mapped_off u8 hi8 hi16
      rcases Nat.lt_or_ge i 24 with hi24 | hi24
      · exact usize_mapped_off u16 hi16 hi24
      rcases Nat.lt_or_ge i 32 with hi32 | hi32
      · exact usize_mapped_off (o := 24) v0 hi24 hi32
      rcases Nat.lt_or_ge i 40 with hi40 | hi40
      · have := usize_mapped_off (a := off (reg c.m0 .rsi) 24) (o := 8) v8 (i := i - 24) (by omega) (by omega)
        rwa [show off (reg c.m0 .rsi) 24 + BitVec.ofNat 64 (i - 24) = reg c.m0 .rsi + BitVec.ofNat 64 i by
          simp only [off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this
      · have := usize_mapped_off (a := off (reg c.m0 .rsi) 24) (o := 16) v16 (i := i - 24) (by omega) (by omega)
        rwa [show off (reg c.m0 .rsi) 24 + BitVec.ofNat 64 (i - 24) = reg c.m0 .rsi + BitVec.ofNat 64 i by
          simp only [off]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega] at this
    · rw [hr8]
      rcases Nat.lt_or_ge i 8 with hi8 | hi8
      · exact usize_mapped h0 hi8
      rcases Nat.lt_or_ge i 16 with hi16 | hi16
      · exact usize_mapped_off h8 hi8 hi16
      rcases Nat.lt_or_ge i 24 with hi24 | hi24
      · exact usize_mapped_off h16 hi16 hi24
      · exact usize_mapped_off h24 hi24 (by omega)
    · obtain ⟨perf, eff, ⟨t0, -⟩, ⟨t8, -⟩, ⟨t16, -⟩, -⟩ := h.topo
      rcases Nat.lt_or_ge i 8 with hi8 | hi8
      · exact t0 i hi8
      rcases Nat.lt_or_ge i 16 with hi16 | hi16
      · have := t8 (i - 8) (by omega)
        rwa [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 (i - 8) = addrOf topologyLabel + BitVec.ofNat 64 i by
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
          congr 2; omega] at this
      · have := t16 (i - 16) (by omega)
        rwa [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 (i - 16) =
            addrOf topologyLabel + BitVec.ofNat 64 i by
          rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
          congr 2; omega] at this
  · have apR : ∀ {x : BitVec 64} {n : Nat}, Apart x n (reg c.m0 .rdx) windowBytes → Apart x n (reg c.m0 .rdx) 33 :=
      fun h => by unfold Apart at *; simp only [windowBytes] at h; omega
    have apL : ∀ {x : BitVec 64} {n : Nat}, Apart (reg c.m0 .rdx) windowBytes x n → Apart (reg c.m0 .rdx) 33 x n :=
      fun h => by unfold Apart at *; simp only [windowBytes] at h; omega
    have sy := @ProverAsm.Commit.X64.Apart.symm
    simp only [rs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true]
    exact ⟨⟨apR (fap owin.1.2), fap ontt.1.2, fap osrc.1.2, fap ores.1.2, ftp⟩,
      ⟨apL a_wn, apL a_ws, sy (apR a_rw), apL (tap _ mwin (by simp) owin.1.1)⟩,
      ⟨sy a_sn.1, sy a_rn, tap _ mntt (by simp) ontt.1.1⟩,
      ⟨sy a_rs, tap _ msrc (by simp) osrc.1.1⟩, tap _ mres (by simp) ores.1.1, fun _ h => h.elim⟩

/-- **The entry's environment is well formed.** -/
theorem Pre.entry_wf (h : Pre c) : (entry.envAt k (g0 c.m0) c.m0).WFRo := by
  obtain ⟨h1, h2⟩ := h.entry_facts
  rw [← entry_regions (k := k) (d := c.m0)] at h1 h2
  exact wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2) h2


/-- **At the entry.** -/
theorem Pre.entry_at (h : Pre c) :
    At2 k c.m0 fsz c.Out (c.heap 0) entry (fun _ _ => True) (g0 c.m0) ⟨c.m0, Host.addrOf k⟩ := by
  have hreg := entry_regions (k := k) (m0 := c.m0) (d := c.m0)
  obtain ⟨-, -, -, -, -, -, -, -, -, hr8, h0, -⟩ := h.args
  refine At2.entry2 h.entry_wf (fun w hw i hi => ?_) (fun r b n hr i hi hout => hout ?_) trivial
  · simp only [entryW, entryWT, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have hb : (entry.envAt k (g0 c.m0) c.m0).base 3 = reg c.m0 .r8 :=
        Env.base_eq (n := 32) (by rw [hreg]; rfl)
      show c.m0.dmem.get? ((entry.envAt k (g0 c.m0) c.m0).base 3 + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (BitVec.ofNat 64 3) i)
      rw [hb, hr8, Nat.zero_add]
      exact ProverAsm.Bus.X64.bytes_of_usizeAt h0 i hi
    · have hb : (entry.envAt k (g0 c.m0) c.m0).base 5 = addrOf topologyLabel :=
        Env.base_eq (n := 20) (by rw [hreg]; rfl)
      obtain ⟨perf, eff, -, -, t16, -⟩ := h.topo
      have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp t16 i hi
      show c.m0.dmem.get? ((entry.envAt k (g0 c.m0) c.m0).base 5 + BitVec.ofNat 64 (16 + i)) =
        some (byteOf (BitVec.ofNat 64 0) i)
      rw [hb, show addrOf topologyLabel + BitVec.ofNat 64 (16 + i) =
        addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i by
          rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add], this]
      congr 1
      have hi4 : i < 4 := hi
      match i, hi4 with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
  · have hr' : (entry.envAt k (g0 c.m0) c.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hin : ∀ {x : BitVec 64} {m : Nat}, (x, m) ∈ c.regs → i < m → InRegions c.regs (x + BitVec.ofNat 64 i) :=
      fun hx him => ⟨_, hx, inRange_add _ him⟩
    match r, hr' with
    | 0, hr' => cases hr'; exact hin List.mem_cons_self (by simp only [fsz] at hi ⊢; omega)
    | 1, hr' => cases hr'; exact hin (by simp [Call.regs]) hi
    | 2, hr' => cases hr'; exact hin (by simp [Call.regs]) hi
    | 3, hr' => cases hr'; exact hin (by simp [Call.regs]) hi
    | 4, hr' => cases hr'; exact hin (by simp [Call.regs]) hi
    | 5, hr' => cases hr'; exact hin (by simp [Call.regs]) hi
    | _ + 6, hr' => simp at hr'

end
end

end ProverX64V3Clmul.Ntt.Transform
