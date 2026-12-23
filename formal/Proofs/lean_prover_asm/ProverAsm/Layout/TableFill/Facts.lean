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

omit hS in
theorem stack_nw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have h0 := he.rtPre.1.1
  have h1 := he.rtPre.1.2.1
  unfold NoWrap; rw [rsp_sub h0]; omega

omit hS in
/-- The context's bytes are off the stack. -/
theorem off_reads {p : BitVec 64} (h : c.a.reads p) : Off c p :=
  ⟨(he.readsOff p h).1, (he.readsOff p h).2.1⟩

omit hS in
/-- The bytes the fill writes, the vtables and the `tls_index` are off the stack. -/
theorem off_ws {r : BitVec 64 × Nat} (hr : r ∈ c.ws ++ vtR ++ tlR) {i : Nat} (hi : i < r.2) :
    Off c (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := he.regions.1 r hr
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

end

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
  have offR : ∀ r ∈ [(reg c.m0 .rsi, 96), (reg c.m0 .rdx, 16 * O.nCols), (addrOf topologyLabel, 20),
      (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8), (gotAddr "syscall", 8), (gotAddr "memcpy", 8)],
      0 < r.2 ∧ ∀ i < r.2, Off c (r.1 + BitVec.ofNat 64 i) := by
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

end ProverAsm.Layout.TableFill
