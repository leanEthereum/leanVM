module

public import ProverAsm.Layout.TableFill.Call
public import ProverAsm.Layout.TableFill.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Commit.X64.Mem
public import ProverX64V3Clmul.Runtime.Publish

/-!
# A fill's frame and its regions at the entry

A fill entered with `TableFillPre` (`Entry`), its frame `O.fsz` bytes below the entry's RSP (`fb`, region `0`, with
the return address), its callees' stack below that. The outer memory (`Out`) is the runtime's and the stack below the
frame: `__tls_get_addr` writes nothing else. A byte off the call's stack and none of the runtime's (`Off`) is no outer
memory and no byte of the frame; every region of the cuts but the frame is such bytes (`off_reads`, `off_ws`,
`off_static`, `off_got`). `entry_at`: the entry state at the entry's cut (`c0`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Bus.X64.LayoutTables (rsp_sub GotSlots.byte apart_of_pt bytes_of_usizeAt)
open ProverAsm.Commit.X64 (InRange.exists inRange_add inRange_sub not_inRange_of_apart')

@[expose] public section

/-! ## Data memory -/

section
variable {d : DataMem}

theorem usize_mapped {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 := fun i hi => by
  rw [bytes_of_usizeAt h i hi]; rfl

/-- Words at `8 j`, `j < n`, map `8 n` bytes. -/
theorem words_mapped {a : BitVec 64} {n : Nat} (h : ∀ j < n, Mapped d (off a (8 * j)) 8) : Mapped d a (8 * n) :=
  fun i hi => by
    have := h (i / 8) (by omega) (i % 8) (by omega)
    rwa [addr_add, show 8 * (i / 8) + i % 8 = i by omega] at this

/-- The context's 96 bytes are data memory. -/
theorem ctx_mapped {c : BitVec 64} {kind : ProverAsm.Model.Witness.Tables.TableKind} {a : FillArgs}
    (h : FillCtxAt d c kind a) : Mapped d c 96 := by
  obtain ⟨⟨pp, ⟨cap, h0, h8, h16, -⟩, -⟩, ⟨ta, h24, -⟩, ⟨ma, h32, -⟩, ⟨gb, h40, h48, -⟩, ⟨pb, h56, h64, -⟩,
    ⟨ib, h72, h80, -⟩, h88⟩ := h
  refine words_mapped (n := 12) fun j hj => ?_
  have h0' : UsizeAt d (off c (8 * 0)) cap := by simpa using h0
  interval_cases j
  exacts [usize_mapped h0', usize_mapped h8, usize_mapped h16, usize_mapped h24, usize_mapped h32, usize_mapped h40,
    usize_mapped h48, usize_mapped h56, usize_mapped h64, usize_mapped h72, usize_mapped h80, usize_mapped h88]

/-- The table's rows' count's word in the trace, and the 32 bytes of its rows' header not wrapping around. -/
theorem rows_word {ta : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {cnt : Nat}
    (h : TraceAt d ta tr bc cnt) (kind : ProverAsm.Model.Witness.Tables.TableKind) :
    NoWrap (off ta (traceRowsOff kind)) 32 ∧ ∃ v, UsizeAt d (off (off ta (traceRowsOff kind)) 24) v := by
  obtain ⟨hx, hm, hs, hd, hj, hk, -⟩ := h
  have h0 : off ta 0 = ta := BitVec.add_zero ta
  cases kind with
  | arith isXor =>
    cases isXor
    · exact ⟨hm.1, _, hm.2.1⟩
    · show NoWrap (off ta 0) 32 ∧ ∃ v, UsizeAt d (off (off ta 0) 24) v
      rw [h0]; exact ⟨hx.1, _, hx.2.1⟩
  | set => exact ⟨hs.1, _, hs.2.1⟩
  | deref => exact ⟨hd.1, _, hd.2.1⟩
  | jump => exact ⟨hj.1, _, hj.2.1⟩
  | keccak => exact ⟨hk.1, _, hk.2.1⟩

theorem lookup_none {l : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ l, q.1 ≠ j) : l.lookup j = none := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨a, v⟩ := q
    have ha : a ≠ j := h _ List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from by simpa using fun e => ha e.symm]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem length_flatMap_toBytes (l : List LeanVM.Parameters.K) :
    (l.flatMap LeanVM.Parameters.K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, LeanVM.Parameters.K.toBytes,
      LeanVM.Protocol.KeccakHash.wordBytes]
    simp
    omega

/-- `F64` words are data memory. -/
theorem ks_mapped {a : BitVec 64} {xs : List LeanVM.Parameters.K} (h : KsAt d a xs) : Mapped d a (8 * xs.length) := fun i hi => by
  have hl := length_flatMap_toBytes xs
  rw [h.2 i (by omega)]; rfl

/-- The windows' slices are data memory. -/
theorem windows_mapped {o : BitVec 64} {ws : List (BitVec 64 × Nat)} (h : WindowsAt d o ws) :
    Mapped d o (16 * ws.length) := by
  have : 16 * ws.length = 8 * (2 * ws.length) := by omega
  rw [this]
  refine words_mapped fun j hj => ?_
  obtain ⟨h1, h2⟩ := h (j / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · rw [show 8 * j = 16 * (j / 2) by omega]; exact usize_mapped h1
  · rw [show 8 * j = 16 * (j / 2) + 8 by omega]; exact usize_mapped h2

end

section
variable [Kraken.Labels]

/-- The fill's outer memory: the runtime's, and the stack below the frame. -/
def Out (O : Offs) (c : Call) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - O.fsz) p

/-- The frame's base, 8 bytes below the head's RSP. -/
abbrev fb (O : Offs) (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 O.fsz

/-- A byte off the call's stack (and its return address) and none of the runtime's. -/
def Off (c : Call) (p : BitVec 64) : Prop := ¬ c.σ.own p ∧ ¬ scratchRet c.m0 c.S p

/-- **A step that writes the frame only**: data memory kept, memory changed only in the frame's `fsz` bytes. -/
def FrameStep (O : Offs) (c : Call) (d d' : MachineData) : Prop :=
  d'.df = d.df ∧ Kept d.dmem d'.dmem ∧
    SameOutside d.dmem d'.dmem fun q => (fb O c).toNat ≤ q.toNat ∧ q.toNat < (fb O c).toNat + O.fsz

/-- **Memory since the entry**, up to the dispatch: the direction flag clear, data memory kept, memory changed only on
the call's stack and in the bytes the fill writes. -/
def MemAt (c : Call) (d : MachineData) : Prop :=
  d.df = false ∧ Kept c.m0.dmem d.dmem ∧
    ∀ p, ¬ scratchRet c.m0 c.S p → ¬ InRegions c.ws p → d.dmem.get? p = c.m0.dmem.get? p

section
variable {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

theorem fb_toNat : (fb O c).toNat = (rspOf c.m0).toNat - O.fsz := rsp_sub (by have := he.rtPre.1.1; omega)

theorem frame_nw : NoWrap (fb O c) (O.fsz + 8) := by
  have := he.rtPre.1.1
  have := he.rtPre.1.2.1
  unfold NoWrap; rw [fb_toNat he hS]; omega

/-- The frame is the call's stack. -/
theorem frame_ret {q : BitVec 64} (h : InRange (fb O c) (O.fsz + 8) q) : scratchRet c.m0 c.S q := by
  have h0 := he.rtPre.1.1
  unfold scratchRet
  exact inRange_sub h (by rw [fb_toNat he hS, rsp_sub h0]; omega) (by rw [fb_toNat he hS, rsp_sub h0]; omega)

/-- The frame is no outer memory. -/
theorem frame_not_out {q : BitVec 64} (h : InRange (fb O c) (O.fsz + 8) q) : ¬ Out O c q := by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  rintro (ho | hb)
  · exact he.rtPre.2.2.2.1 q (frame_ret he hS h) ho
  · rw [inRange_iff (frame_nw he hS), fb_toNat he hS] at h
    rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0] at hb
    omega

/-- The frame's bytes are data memory. -/
theorem frame_mapped : Mapped c.m0.dmem (fb O c) (O.fsz + 8) := fun i hi => by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  have := he.rtPre.1.2.2 (c.S - O.fsz + i) (by omega)
  have e : rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S - O.fsz + i) = fb O c + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [rsp_sub h0]; omega), rsp_sub h0, toNat_add_ofNat _ _ (by rw [fb_toNat he hS]; omega),
      fb_toNat he hS]
    omega
  rwa [e] at this

/-- A byte off the call's stack is no outer memory. -/
theorem Off.not_out {q : BitVec 64} (h : Off c q) : ¬ Out O c q := by
  have h0 := he.rtPre.1.1
  rintro (ho | hb)
  · exact h.1 ho
  · exact h.2 (inRange_sub hb (le_refl _) (by omega))

/-- A byte off the call's stack is no byte of the frame. -/
theorem Off.not_frame {q : BitVec 64} (h : Off c q) : ¬ InRange (fb O c) (O.fsz + 8) q :=
  fun hf => h.2 (frame_ret he hS hf)

/-- A range off the call's stack is apart from the frame. -/
theorem frame_apart {b : BitVec 64} {n : Nat} (hn : 0 < n) (h : ∀ i < n, Off c (b + BitVec.ofNat 64 i)) :
    Apart (fb O c) (O.fsz + 8) b n :=
  apart_of_pt (by omega) hn fun i hi j hj e => (h j hj).not_frame he hS (e ▸ inRange_add _ hi)

/-- **A callee's stack is the call's**: a callee entered at the frame's base with `Sr` bytes of stack. -/
theorem scratchRet_callee {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) {d : MachineData} (hd : rspOf d = fb O c)
    {p : BitVec 64} (h : scratchRet d Sr p) : scratchRet c.m0 c.S p := by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  have hfb := fb_toNat he hS (O := O)
  unfold scratchRet at h ⊢
  have e1 : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - O.fsz - Sr := by
    rw [hd, rsp_sub (by omega), hfb]
  refine inRange_sub h (by rw [e1, rsp_sub h0]; omega) (by rw [e1, rsp_sub h0]; omega)

/-- **The runtime at a callee's entry**: the entry's, in memory kept and as at the entry but on the call's stack and
the bytes the fill writes, the callee entered at the frame's base with `Sr` bytes of stack. -/
theorem rtPre_callee {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) {d : MachineData} (hd : rspOf d = fb O c)
    (hk : Kept c.m0.dmem d.dmem)
    (hsame : ∀ p, ¬ scratchRet c.m0 c.S p → ¬ InRegions c.ws p → d.dmem.get? p = c.m0.dmem.get? p) :
    RtPre c.rt Sr c.σ d := by
  obtain ⟨hstk, hinv, hla, hown, hgot, hgos⟩ := he.rtPre
  have h0 := hstk.1
  have h1 := hstk.2.1
  have hfb := fb_toNat he hS (O := O)
  have notOwnWs : ∀ p, c.σ.own p → ¬ InRegions c.ws p := fun p ho ⟨r, hr, hin⟩ => by
    obtain ⟨⟨hnw, -⟩, hro, -⟩ := he.reg (List.mem_append_left _ (List.mem_append_left _ hr)) (pos_of_inRange hin)
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact hro i hi ho
  have gotWs : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRegions c.ws (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi ⟨r, hr, hin⟩ =>
      (he.reg (List.mem_append_left _ (List.mem_append_left _ hr)) (pos_of_inRange hin)).2.2 l hl i hi hin
  have same_own : ∀ p, c.σ.own p → d.dmem.get? p = c.m0.dmem.get? p := fun p ho =>
    hsame p (fun hs => hown p hs ho) (notOwnWs p ho)
  have same_got : ∀ l ∈ runtimeSyms, ∀ i < 8, d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi =>
    hsame _ (hgos l hl i hi) (gotWs l hl i hi)
  refine ⟨⟨by rw [hd, hfb]; omega, by rw [hd, hfb]; omega, fun i hi => ?_⟩, c.rt.inv_frame _ _ _ hinv same_own,
    ⟨hla.1, hla.2.1, fun b hb => ⟨fun i hi => hk _ ((hla.2.2 b hb).1 i hi), (hla.2.2 b hb).2⟩⟩,
    fun p hp => hown p (scratchRet_callee he hS hSr hd hp),
    ⟨fun l hl => ⟨(hgot.1 l hl).1.of_agree (same_got l hl), (hgot.1 l hl).2⟩, hgot.2⟩,
    fun l hl i hi hs => hgos l hl i hi (scratchRet_callee he hS hSr hd hs)⟩
  have hs : scratchRet d Sr (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) := by
    unfold scratchRet
    exact inRange_add _ hi
  have := scratchRet_callee he hS hSr hd hs
  unfold scratchRet at this
  obtain ⟨j, hj, e⟩ := InRange.exists this
  rw [e]
  exact hk _ (hstk.2.2 j hj)

/-- **Memory since the entry** across a step that writes the frame only. -/
theorem MemAt.step {d d' : MachineData} (h : MemAt c d) (hs : FrameStep O c d d') : MemAt c d' := by
  refine ⟨hs.1.trans h.1, h.2.1.trans hs.2.1, fun p h1 h2 => (hs.2.2 p fun hf => h1 ?_).trans (h.2.2 p h1 h2)⟩
  exact frame_ret he hS ((inRange_iff (frame_nw he hS)).mpr ⟨hf.1, by omega⟩)

omit hS in
/-- Memory at the entry. -/
theorem MemAt.entry : MemAt c c.m0 := ⟨he.df, fun _ h => h, fun _ _ _ => rfl⟩

omit hS in
theorem stack_nw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  unfold NoWrap; rw [rsp_sub h0]; omega

omit hS in
/-- **The `tls_index`'s bytes** are off the stack and none of the bytes the fill writes. -/
theorem tls_off {i : Nat} (hi : i < 16) :
    ¬ scratchRet c.m0 c.S (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) ∧
      ¬ InRegions c.ws (addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 i) := by
  have hmem : (addrOf inTaskTlsIndexLabel, 16) ∈ c.ws ++ vtR ++ tlR := by simp [tlR, ProverAsm.Statement.tlsIndexRegions]
  obtain ⟨⟨hnw, hap⟩, -, -⟩ := he.reg hmem (Nat.succ_pos _)
  refine ⟨not_inRange_of_apart' hap hnw (stack_nw he) (inRange_add _ hi), fun ⟨r, hr, hin⟩ => ?_⟩
  have hr' : r ∈ c.ws ++ vtR := List.mem_append_left _ hr
  have hap2 := rel_filter_append he.regions.2 hr' (r' := (addrOf inTaskTlsIndexLabel, 16))
    (by simp [tlR, ProverAsm.Statement.tlsIndexRegions]) (pos_of_inRange hin) (Nat.succ_pos _)
  obtain ⟨⟨hnw2, -⟩, -, -⟩ := he.reg (List.mem_append_left _ hr') (pos_of_inRange hin)
  exact not_inRange_of_apart' hap2 hnw2 hnw hin (inRange_add _ hi)

omit hS in
/-- The context's bytes are off the stack. -/
theorem off_reads {p : BitVec 64} (h : c.a.reads p) : Off c p :=
  ⟨(he.readsOff p h).1, (he.readsOff p h).2.1⟩

omit hS in
/-- The bytes the fill writes, the vtables and the `tls_index` are off the stack. -/
theorem off_ws {r : BitVec 64 × Nat} (hr : r ∈ c.ws ++ vtR ++ tlR) {i : Nat} (hi : i < r.2) :
    Off c (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := he.reg hr (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  exact ⟨hown i hi, not_inRange_of_apart' hap hnw (stack_nw he) (inRange_add _ hi)⟩

omit hS in
/-- The statics a dispatch reads are off the stack. -/
theorem off_static {q : BitVec 64} (h : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q) : Off c q :=
  ⟨(he.shared.2.2.2 q h).2.1, (he.shared.2.2.2 q h).1⟩

omit hS in
/-- The runtime's GOT slots are off the stack. -/
theorem off_got {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : Off c (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨(he.rtPre.2.2.2.2.1.1 l hl).2.2 i hi, he.rtPre.2.2.2.2.2 l hl i hi⟩

end

end

/-- **The entry's regions but the frame are off the stack**: the context's 96 bytes, the windows' slices, the
read-only data at their labels. -/
theorem static_off [Kraken.Labels] {O : Offs} {c : Call} (he : Entry c) (hn : O.nCols = c.n) (hpos : 0 < O.nCols) :
    ∀ r ∈ [(reg c.m0 .rsi, 96), (reg c.m0 .rdx, 16 * O.nCols), (addrOf topologyLabel, 20),
      (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8), (gotAddr "syscall", 8), (gotAddr "memcpy", 8)],
      0 < r.2 ∧ ∀ i < r.2, Off c (r.1 + BitVec.ofNat 64 i) := by
  have hsy : "syscall" ∈ runtimeSyms := by decide
  have hmc : "memcpy" ∈ runtimeSyms := by decide
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp, fun i hi => off_reads he (he.ctxReads i hi)⟩
  · exact ⟨by omega, fun i hi => off_reads he (he.wslReads i (by rw [← hn]; exact hi))⟩
  · exact ⟨by simp, fun i hi => off_static he (.inr (.inl (inRange_add _ hi)))⟩
  · exact ⟨by simp, fun i hi => off_static he (.inr (.inr (.inl (inRange_add _ hi))))⟩
  · exact ⟨by simp, fun i hi => off_static he (.inr (.inr (.inr (.inr (inRange_add _ hi)))))⟩
  · exact ⟨by simp, fun i hi => off_got he hsy hi⟩
  · exact ⟨by simp, fun i hi => off_got he hmc hi⟩

/-! ## The entry -/

/-- The entry's regions: the frame, the context's 96 bytes, the windows' slices, the read-only data at their labels. -/
theorem c0_regions [Kraken.Labels] (O : Offs) (os : List Nat) (m0 : MachineData) :
    (c0 O os).regions (entryG m0 O.fsz labs) =
      [(rspOf m0 - BitVec.ofNat 64 O.fsz, O.fsz + 8), (reg m0 .rsi, 96), (reg m0 .rdx, 16 * O.nCols),
        (addrOf topologyLabel, 20), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8),
        (gotAddr "syscall", 8), (gotAddr "memcpy", 8)] :=
  rfl

section
variable [Host] {k : Nat} {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **The entry**, at `c0`: the frame, the context, the windows' slices and the read-only data, apart from the outer
memory; the frame's words at `os` as they are. -/
theorem entry_at (hn : O.nCols = c.n) (hn0 : 0 < O.nCols) {os : List Nat} (hos : ∀ o ∈ os, o + 8 ≤ O.fsz + 8)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : P (entryG c.m0 O.fsz labs) c.m0) :
    At2 k c.m0 O.fsz (Out O c) H (c0 O os) P (entryG c.m0 O.fsz labs) ⟨c.m0, Host.addrOf k⟩ := by
  have hR := c0_regions O os c.m0
  let env := (c0 O os).envAt k (entryG c.m0 O.fsz labs) c.m0
  have hL : env.regions = (c0 O os).regions (entryG c.m0 O.fsz labs) := rfl
  have hpool := he.ready.2.1.pool
  have hgot := he.rtPre.2.2.2.2.1.1
  have hsy : "syscall" ∈ runtimeSyms := by decide
  have hmc : "memcpy" ∈ runtimeSyms := by decide
  have pool_mapped : Mapped c.m0.dmem (addrOf poolLabel) 12 := fun j hj => by
    by_cases h8 : j < 8
    · exact hpool.1.1 j h8
    · have := hpool.2.1.1 (j - 8) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  have offR := static_off he hn hn0
  have base : ∀ r b n, ((c0 O os).regions (entryG c.m0 O.fsz labs))[r]? = some (b, n) → env.base r = b :=
    fun r b n h => Env.base_eq (env := env) (r := r) (n := n) (by rw [hL]; exact h)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ?_ ?_
    · show AllOf _ ((c0 O os).regions (entryG c.m0 O.fsz labs))
      rw [hR]
      exact ⟨⟨frame_mapped he hS, frame_nw he hS⟩, ⟨ctx_mapped he.ctxAt, he.ctxNw⟩,
        ⟨by rw [hn, ← he.winLen]; exact windows_mapped he.winAt, by rw [hn]; exact he.wslNw⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped he.ready.1, he.shared.2.1⟩, ⟨pool_mapped, he.shared.2.2.1⟩,
        ⟨hpool.2.2.2.2.2.2.2.2.2.2.2.2.1, he.panic.1.1⟩, ⟨(hgot _ hsy).1.1, (hgot _ hsy).2.1⟩,
        ⟨(hgot _ hmc).1.1, (hgot _ hmc).2.1⟩, trivial⟩
    · intro r r' b b' n n' hro hne hb hb'
      have hro' : env.roRegions = [1, 2, 3, 4, 5, 6, 7] := rfl
      rw [hro'] at hro
      rw [hL, hR] at hb hb'
      match r, r', hb, hb' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, r'' + 1, hb, hb' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [List.getElem?_cons_succ] at hb'
        obtain ⟨hpos, hoff⟩ := offR _ (List.mem_of_getElem? hb')
        exact frame_apart he hS hpos hoff
      | r + 1, _, hb, _ =>
        exfalso
        have : 7 ≤ r := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hro; omega
        rw [List.getElem?_eq_none (by simp; omega)] at hb
        cases hb
  refine At2.entry2 hwf (fun w hw i hi => ?_) (fun r b n hr i hi => ?_) hP
  · show c.m0.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i)
    simp only [List.mem_append, labWords, selfWords, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | ⟨o, ho, rfl⟩
    · obtain ⟨perf, eff, -, -, h16, -⟩ := he.ready.1
      rw [base 3 _ 20 (by rw [hR]; rfl), ← addr_add, WordAt.byte h16 hi]
      simp [Sym.byteOf, Sym.eval]
    · rw [base 4 _ 12 (by rw [hR]; rfl), ← addr_add, WordAt.byte hpool.2.1 hi]
      simp [Sym.byteOf, Sym.eval]
    · rw [base 5 _ 8 (by rw [hR]; rfl), Nat.zero_add, WordAt.byte hpool.2.2.2.2.2.2.2.2.2.2.2.2 hi]
      simp [Sym.byteOf, Sym.eval]
    · rw [base 6 _ 8 (by rw [hR]; rfl), Nat.zero_add, GotSlots.byte he.rtPre.2.2.2.2.1 hsy hi]
      rfl
    · rw [base 7 _ 8 (by rw [hR]; rfl), Nat.zero_add, GotSlots.byte he.rtPre.2.2.2.2.1 hmc hi]
      rfl
    · have hb0 := base 0 _ (O.fsz + 8) (by rw [hR]; rfl)
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
        (frame_mapped he hS (o + i) (by have := hos o ho; simp at hi; omega))
      show _ = some (Sym.byteOf (env.load 0 o 8) i)
      rw [byteOf_load (by simpa using hi) (by decide)]
      show _ = some ((c.m0.dmem.get? (env.base 0 + BitVec.ofNat 64 (o + i))).getD 0)
      rw [hb0, hv]
      rfl
  · have hr' : ((c0 O os).regions (entryG c.m0 O.fsz labs))[r]? = some (b, n) := hr
    rw [hR] at hr'
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      exact frame_not_out he hS (inRange_add _ hi)
    | r'' + 1, hr' =>
      rw [List.getElem?_cons_succ] at hr'
      exact ((offR _ (List.mem_of_getElem? hr')).2 i hi).not_out he hS

end

/-! ## The head -/

/-- The head's regions, the entry's and the three new ones. -/
theorem c1_regions [Kraken.Labels] (O : Offs) (i : Nat) (fw : List Write) (m0 : MachineData)
    (g' : Nat → BitVec 64) (hlow : ∀ j < 23, g' j = entryG m0 O.fsz labs j) :
    (c1 O i fw).regions g' =
      [(rspOf m0 - BitVec.ofNat 64 O.fsz, O.fsz + 8), (reg m0 .rsi, 96), (reg m0 .rdx, 16 * O.nCols),
        (addrOf topologyLabel, 20), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8),
        (gotAddr "syscall", 8), (gotAddr "memcpy", 8), (g' 23, 8), (g' 24, 8 * O.nCols), (g' 25, 8)] := by
  show (rsH O).map (fun p => (g' p.1, p.2)) = _
  simp only [rsH, List.map_cons, List.map_nil, hlow 17 (by decide), hlow 4 (by decide), hlow 3 (by decide),
    hlow 18 (by decide), hlow 19 (by decide), hlow 20 (by decide), hlow 21 (by decide), hlow 22 (by decide)]
  rfl

/-- The head's aliases hold in `env` when its loads of the context are the new regions' bases. -/
theorem aliasH_ok [Kraken.Labels] {O : Offs} {env : Env}
    (h8 : env.load 1 24 8 = env.base 8 + BitVec.ofInt 64 (-(O.rowsLen : Int)))
    (h9 : env.load 1 8 8 = env.base 9 + BitVec.ofInt 64 0)
    (h10 : env.base 1 + BitVec.ofInt 64 96 = env.base 10 + BitVec.ofInt 64 0) :
    ∀ q ∈ aliasH O, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [aliasH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  exacts [h8, h9, h10]

section
variable [Host] {k : Nat} {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **The head's new regions are fresh** (`Fresh2` from `8`): the trace's rows' count's word (ghost `23`), the
padding row (`24`) and `filled` (`25`), at the head's data `d` (memory kept from the entry). -/
theorem head_fresh (hn : O.nCols = c.n) (hn0 : 0 < O.nCols) (hpad : c.kind.padding.size = O.nCols)
    (hrows : O.rowsLen = traceRowsOff c.kind + 24) {i : Nat} {fw : List Write} {g' : Nat → BitVec 64}
    (hlow : ∀ j < 23, g' j = entryG c.m0 O.fsz labs j) {ta pp : BitVec 64}
    (hta : UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat) (htr : TraceAt c.m0.dmem ta c.a.trace c.a.bytecodeCount c.a.counts)
    (hpp : UsizeAt c.m0.dmem (off c.ctx 8) pp.toNat) (hks : KsAt c.m0.dmem pp c.kind.padding.toList)
    (g23 : g' 23 = ta + BitVec.ofNat 64 O.rowsLen) (g24 : g' 24 = pp) (g25 : g' 25 = c.ctx + BitVec.ofNat 64 96)
    {d : MachineData} (hk' : Kept c.m0.dmem d.dmem) :
    Fresh2 c.m0 d (Out O c) (c1 O i fw) g' 8 := by
  have hR' := c1_regions O i fw c.m0 g' hlow
  have hro := he.rowsReads ta hta
  rw [← hrows] at hro
  have hpr := he.padReads pp hpp
  rw [hpad] at hpr
  have hm10 : (off c.ctx 96, 8) ∈ c.ws ++ vtR ++ tlR := by simp [Call.ws]
  have hw10 : (off c.ctx 96, 8) ∈ c.ws := by simp [Call.ws]
  have hF : ∀ q, c.a.reads q → ¬ InRange (off c.ctx 96) 8 q := fun q h hin =>
    (he.readsOff q h).2.2.1 ⟨_, hw10, hin⟩
  -- the new regions' bytes
  have r8 : ∀ j < 8, Off c (g' 23 + BitVec.ofNat 64 j) ∧ c.a.reads (g' 23 + BitVec.ofNat 64 j) := fun j hj => by
    rw [g23, addr_add]
    exact ⟨off_reads he (hro j hj), hro j hj⟩
  have r9 : ∀ j < 8 * O.nCols, Off c (g' 24 + BitVec.ofNat 64 j) ∧ c.a.reads (g' 24 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [g24]; exact ⟨off_reads he (hpr j hj), hpr j hj⟩
  have r10 : ∀ j < 8, Off c (g' 25 + BitVec.ofNat 64 j) ∧ InRange (off c.ctx 96) 8 (g' 25 + BitVec.ofNat 64 j) :=
    fun j hj => by rw [g25]; exact ⟨off_ws he hm10 hj, inRange_add _ hj⟩
  -- the entry's regions but the frame: off the stack, apart from `filled`
  have old : ∀ r ∈ [(reg c.m0 .rsi, 96), (reg c.m0 .rdx, 16 * O.nCols), (addrOf topologyLabel, 20),
      (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8), (gotAddr "syscall", 8), (gotAddr "memcpy", 8),
      (g' 23, 8), (g' 24, 8 * O.nCols)],
      ∀ j < r.2, Off c (r.1 + BitVec.ofNat 64 j) ∧ ¬ InRange (off c.ctx 96) 8 (r.1 + BitVec.ofNat 64 j) := by
    have st : ∀ q, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q → Off c q ∧ ¬ InRange (off c.ctx 96) 8 q :=
      fun q h => ⟨off_static he h, fun hin => (he.shared.2.2.2 q h).2.2.2
        ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hw10)), hin⟩⟩
    have got : ∀ l ∈ runtimeSyms, ∀ j < 8, Off c (gotAddr l + BitVec.ofNat 64 j) ∧
        ¬ InRange (off c.ctx 96) 8 (gotAddr l + BitVec.ofNat 64 j) :=
      fun l hl j hj => ⟨off_got he hl hj, (he.reg hm10 (Nat.succ_pos _)).2.2 l hl j hj⟩
    intro r hr j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨off_reads he (he.ctxReads j hj), hF _ (he.ctxReads j hj)⟩
    · have := he.wslReads j (by rw [← hn]; exact hj)
      exact ⟨off_reads he this, hF _ this⟩
    · exact st _ (.inr (.inl (inRange_add _ hj)))
    · exact st _ (.inr (.inr (.inl (inRange_add _ hj))))
    · exact st _ (.inr (.inr (.inr (.inr (inRange_add _ hj)))))
    · exact got _ (by decide) j hj
    · exact got _ (by decide) j hj
    · exact ⟨(r8 j hj).1, hF _ (r8 j hj).2⟩
    · exact ⟨(r9 j hj).1, hF _ (r9 j hj).2⟩
  have hnw10 : NoWrap (g' 25) 8 := by rw [g25]; exact (he.reg hm10 (Nat.succ_pos _)).1.1
  have hfa : ∀ {b : BitVec 64} {n : Nat}, 0 < n → (∀ j < n, Off c (b + BitVec.ofNat 64 j)) →
      Apart b n (rspOf c.m0 - BitVec.ofNat 64 O.fsz) (O.fsz + 8) :=
    fun hn h => ProverAsm.Commit.X64.Apart.symm (frame_apart he hS hn h)
  have sep10 : ∀ {b : BitVec 64} {n : Nat}, 0 < n →
      (∀ j < n, ¬ InRange (off c.ctx 96) 8 (b + BitVec.ofNat 64 j)) → Apart (g' 25) 8 b n :=
    fun hn h => ProverAsm.Bus.X64.LayoutTables.apart_of_sep (Q := InRange (off c.ctx 96) 8) (by decide) hn
      (fun j hj => (r10 j hj).2) h
  have sepTo10 : ∀ {b : BitVec 64} {n : Nat}, 0 < n →
      (∀ j < n, ¬ InRange (off c.ctx 96) 8 (b + BitVec.ofNat 64 j)) → Apart b n (g' 25) 8 :=
    fun hn h => ProverAsm.Commit.X64.Apart.symm (sep10 hn h)
  let oldL : List (BitVec 64 × Nat) := [(reg c.m0 .rsi, 96), (reg c.m0 .rdx, 16 * O.nCols),
    (addrOf topologyLabel, 20), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8), (gotAddr "syscall", 8),
    (gotAddr "memcpy", 8), (g' 23, 8), (g' 24, 8 * O.nCols)]
  have hR2 : (c1 O i fw).regions g' = (rspOf c.m0 - BitVec.ofNat 64 O.fsz, O.fsz + 8) :: (oldL ++ [(g' 25, 8)]) :=
    hR'
  have oldPos : ∀ r ∈ oldL, 0 < r.2 := by
    intro r hr
    simp only [oldL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  -- a region of the head other than the frame and `filled`
  have other : ∀ r2 b2 n2, r2 ≠ 0 → r2 ≠ 10 → ((c1 O i fw).regions g')[r2]? = some (b2, n2) → (b2, n2) ∈ oldL := by
    intro r2 b2 n2 h0 h10 hb2
    rw [hR2] at hb2
    obtain ⟨r3, rfl⟩ : ∃ r3, r2 = r3 + 1 := ⟨r2 - 1, by omega⟩
    rw [List.getElem?_cons_succ] at hb2
    by_cases h9 : r3 < 9
    · rw [List.getElem?_append_left (by simp [oldL]; omega)] at hb2
      exact List.mem_of_getElem? hb2
    · rw [List.getElem?_append_right (by simp [oldL]; omega)] at hb2
      have : r3 - oldL.length ≠ 0 := by simp [oldL]; omega
      obtain ⟨r4, hr4⟩ : ∃ r4, r3 - oldL.length = r4 + 1 := ⟨r3 - oldL.length - 1, by omega⟩
      rw [hr4] at hb2
      simp at hb2
  have frame0 : ∀ b2 n2, ((c1 O i fw).regions g')[0]? = some (b2, n2) →
      b2 = rspOf c.m0 - BitVec.ofNat 64 O.fsz ∧ n2 = O.fsz + 8 := fun b2 n2 h => by
    rw [hR2] at h; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  have at10 : ∀ b2 n2, ((c1 O i fw).regions g')[10]? = some (b2, n2) → b2 = g' 25 ∧ n2 = 8 := fun b2 n2 h => by
    rw [hR'] at h; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  intro r hr b n hb
  have hb' := hb
  rw [hR'] at hb'
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 8 := ⟨r - 8, by omega⟩
  match j, hb' with
  | 0, hb' =>
    simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨hnw, v, hv⟩ := rows_word htr c.kind
    have hb8 : g' 23 = off (off ta (traceRowsOff c.kind)) 24 := by rw [g23, hrows, off, off, addr_add]
    refine ⟨by rw [hb8]; exact fun j hj => hk' _ (usize_mapped hv j hj), ?_, ?_,
      fun _ j hj => (r8 j hj).1.not_out he hS, fun h => by cases h⟩
    · rw [hb8]; unfold NoWrap at hnw ⊢
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    · intro r2 b2 n2 hne hb2 hro2
      have hro2' : r2 ∉ [1, 2, 3, 4, 5, 6, 7, 8, 9] := by simpa [c1, roH] using hro2
      by_cases h0 : r2 = 0
      · subst h0; obtain ⟨rfl, rfl⟩ := frame0 _ _ hb2
        exact hfa (by decide) fun j hj => (r8 j hj).1
      · have h10 : r2 = 10 := by
          by_contra h10
          have := other r2 b2 n2 h0 h10 hb2
          rw [hR'] at hb2
          by_cases hl : r2 < 11
          · simp at hro2'; omega
          · have hlt := (List.getElem?_eq_some_iff.mp hb2).1; simp at hlt; omega
        subst h10; obtain ⟨rfl, rfl⟩ := at10 _ _ hb2
        exact sepTo10 (by decide) fun j hj => hF _ (r8 j hj).2
  | 1, hb' =>
    simp only [Nat.reduceAdd, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨by rw [g24]; exact fun j hj => hk' _ (ks_mapped hks j (by rw [Array.length_toList, hpad]; exact hj)),
      by rw [g24]; have := hks.1; rwa [Array.length_toList, hpad] at this, ?_,
      fun _ j hj => (r9 j hj).1.not_out he hS, fun h => by cases h⟩
    intro r2 b2 n2 hne hb2 hro2
    have hro2' : r2 ∉ [1, 2, 3, 4, 5, 6, 7, 8, 9] := by simpa [c1, roH] using hro2
    by_cases h0 : r2 = 0
    · subst h0; obtain ⟨rfl, rfl⟩ := frame0 _ _ hb2
      exact hfa (by omega) fun j hj => (r9 j hj).1
    · have h10 : r2 = 10 := by
        by_contra h10
        have := other r2 b2 n2 h0 h10 hb2
        rw [hR'] at hb2
        by_cases hl : r2 < 11
        · simp at hro2'; omega
        · have hlt := (List.getElem?_eq_some_iff.mp hb2).1; simp at hlt; omega
      subst h10; obtain ⟨rfl, rfl⟩ := at10 _ _ hb2
      exact sepTo10 (by omega) fun j hj => hF _ (r9 j hj).2
  | 2, hb' =>
    simp only [Nat.reduceAdd, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨by rw [g25]; exact fun j hj => hk' _ (he.wsMapped _ hw10 j hj), hnw10, ?_,
      fun _ j hj => (r10 j hj).1.not_out he hS, fun h => by cases h⟩
    intro r2 b2 n2 hne hb2 _
    by_cases h0 : r2 = 0
    · subst h0; obtain ⟨rfl, rfl⟩ := frame0 _ _ hb2
      exact hfa (by decide) fun j hj => (r10 j hj).1
    · have hmem := other r2 b2 n2 h0 (by omega) hb2
      exact sep10 (oldPos _ hmem) fun j hj => (old _ hmem j hj).2
  | j + 3, hb' =>
    have hlt := (List.getElem?_eq_some_iff.mp hb').1; simp at hlt; omega

/-- **The head**, from the entry's walk's leaf: the trace's rows' count's word, the padding row and `filled` new
regions (`σ1`), each apart from the outer memory and from the regions it must be apart from. -/
theorem head_at (hn : O.nCols = c.n) (hn0 : 0 < O.nCols) (hpad : c.kind.padding.size = O.nCols)
    (hrows : O.rowsLen = traceRowsOff c.kind + 24) {os : List Nat} {Pe : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (c0 O os) Pe (entryG c.m0 O.fsz labs)
      ⟨c.m0, Host.addrOf k⟩)
    {S : SState} {st' : MachineState} (hm : Match ((c0 O os).envAt k (entryG c.m0 O.fsz labs) c.m0) S st'.data)
    {i : Nat} {fw : List Write} (hpc : st'.pc = Host.addrOf (k + i)) {ex : List (Nat × Sym)}
    (hex : ∀ q ∈ ex, 26 ≤ q.1)
    (hok : edgeOk2 (σ1 O ++ ex) (c0 O os) (c1 O i fw) 8 S [(0, 0, O.fsz)] = true)
    (hcov : [(0, 0, O.fsz)].all (covered (σ1 O ++ ex) [] (c0 O os) (c1 O i fw)) = true)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP : FrameStep O c c.m0 st'.data → P' (gOf (σ1 O ++ ex) ((c0 O os).envAt k (entryG c.m0 O.fsz labs) c.m0))
      st'.data) :
    At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (c1 O i fw) P'
      (gOf (σ1 O ++ ex) ((c0 O os).envAt k (entryG c.m0 O.fsz labs) c.m0)) st' := by
  let env := (c0 O os).envAt k (entryG c.m0 O.fsz labs) c.m0
  let g' := gOf (σ1 O ++ ex) env
  have hlow : ∀ j < 23, g' j = entryG c.m0 O.fsz labs j := fun j hj => by
    show (sv (σ1 O ++ ex) j).eval env = _
    rw [sv, lookup_none fun q hq => ?_]
    · rfl
    · rcases List.mem_append.mp hq with hq | hq
      · simp only [σ1, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp <;> omega
      · have := hex q hq; omega
  have hR := c0_regions O os c.m0
  have hL : env.regions = (c0 O os).regions (entryG c.m0 O.fsz labs) := rfl
  have hbase1 : env.base 1 = reg c.m0 .rsi := Env.base_eq (n := 96) (by rw [hL, hR]; rfl)
  obtain ⟨⟨pp, ⟨cap, -, hpp, -⟩, hks⟩, ⟨ta, hta, htr⟩, -⟩ := he.ctxAt
  have hload : ∀ {o : Nat} {x : BitVec 64}, UsizeAt c.m0.dmem (off c.ctx o) x.toNat → env.load 1 o 8 = x :=
    fun {o x} h => ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun t ht => by
      rw [hbase1]
      have := bytes_of_usizeAt h t ht
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have g23 : g' 23 = ta + BitVec.ofNat 64 O.rowsLen := by
    show (sv (σ1 O ++ ex) 23).eval env = _
    simp only [sv, σ1, List.cons_append, List.lookup, beq_self_eq_true, Option.getD_some, Sym.eval, BinOp.apply,
      low_W64, ext_W64]
    rw [hload hta]
  have g24 : g' 24 = pp := by
    show (sv (σ1 O ++ ex) 24).eval env = _
    simp only [sv, σ1, List.cons_append, List.lookup]
    exact hload hpp
  have g25 : g' 25 = c.ctx + BitVec.ofNat 64 96 := by
    show (sv (σ1 O ++ ex) 25).eval env = _
    simp only [sv, σ1, List.cons_append, List.lookup]
    rfl
  have hR' := c1_regions O i fw c.m0 g' hlow
  have hfr := head_fresh he hS hn hn0 hpad hrows (i := i) (fw := fw) hlow hta htr hpp hks g23 g24 g25 (hm.kept_ro hA.wf)
  -- the context's bytes at the leaf are the entry's
  have hww : writesWithin S [(0, 0, O.fsz)] = true := by
    have h := hok
    simp only [edgeOk2, Bool.and_eq_true] at h
    exact h.1.1.2
  have hso := hm.sameOutside_within hA.wf hww
  have keepOff : ∀ q, Off c q → st'.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => hso q fun hin => by
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hin
    rw [List.mem_singleton] at hp
    subst hp
    rw [hL, hR] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    change (fb O c).toNat + 0 ≤ q.toNat at h1
    change q.toNat < (fb O c).toNat + O.fsz at h2
    exact hq.not_frame he hS ((inRange_iff (frame_nw he hS)).mpr ⟨by omega, by omega⟩)
  let envB := (c1 O i fw).envAt k g' st'.data
  have hLB : envB.regions = (c1 O i fw).regions g' := rfl
  have bB : ∀ r b n, ((c1 O i fw).regions g')[r]? = some (b, n) → envB.base r = b :=
    fun r b n h => Env.base_eq (env := envB) (n := n) (by rw [hLB]; exact h)
  have ldB : ∀ {o : Nat} {x : BitVec 64}, o + 8 ≤ 96 → UsizeAt c.m0.dmem (off c.ctx o) x.toNat → envB.load 1 o 8 = x :=
    fun {o x} ho h => ProverAsm.Bus.X64.LayoutTables.load_of_bytes fun t ht => by
      rw [bB 1 _ 96 (by rw [hR']; rfl)]
      show st'.data.dmem.get? _ = _
      rw [keepOff _ (by rw [addr_add]; exact off_reads he (he.ctxReads _ (by omega)))]
      have := bytes_of_usizeAt h t ht
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hal : ∀ q ∈ (c1 O i fw).aliases, q.1.eval envB = envB.base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    aliasH_ok (O := O)
      (by rw [ldB (by decide) hta, bB 8 _ 8 (by rw [hR']; rfl), g23, BitVec.ofInt_neg, BitVec.ofInt_natCast,
        BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero])
      (by rw [ldB (by decide) hpp, bB 9 _ _ (by rw [hR']; rfl), g24]; exact (BitVec.add_zero _).symm)
      (by rw [bB 1 _ 96 (by rw [hR']; rfl), bB 10 _ 8 (by rw [hR']; rfl), g25,
        show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hcv : ∀ a, InLim env ((c0 O os).dirty ++ [(0, 0, O.fsz)]) a ∨ False → InLim envB (c1 O i fw).dirty a ∨ False :=
    covered_cov (ex := []) (fun _ _ => rfl) hcov (fun _ h => h)
  exact At2.next (B := c1 O i fw) (σ := σ1 O ++ ex) (p := 8) (lim := [(0, 0, O.fsz)])
    (H' := fun _ _ => False) hA hm hpc hok hfr hal (fun q hq => by cases hq) (fun a h => hcv a h)
    (hP ⟨hm.df, hm.kept_ro hA.wf, fun q hq => hso q fun hin => hq (by
      obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hin
      rw [List.mem_singleton] at hp
      subst hp
      rw [hL, hR] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simpa using h1, h2⟩)⟩)

end

end

end ProverAsm.Layout.TableFill
