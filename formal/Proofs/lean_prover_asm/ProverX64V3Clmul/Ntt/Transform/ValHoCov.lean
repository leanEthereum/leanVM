module

public import ProverX64V3Clmul.Ntt.Transform.ValHoJobAt

/-!
# What the hand-over's dispatch may change

`KitAt.cov` and `KitAt.keep` for the hand-over's output's bytes (`Call.hoBf`). The transpose's `Call.kit_cov` takes
an output with no safe byte off the window's words (`Call.ArgSafe`); the hand-over's output holds the sink's bytes
`J`, which can be safe bytes. Here the output must only be off the cuts' argument regions (`Call.ArgR`: the stack
argument, the window's header, the table's header, the source and the result): `kit_covR`, `kit_keepR`.

`Call.hoBf_argR`: the hand-over's output is off those regions. The source and the result are `transformWrites`,
off `J` by `TransformPre`; a `SCRATCH` cell is in no region (`Call.ArgSafe`); a `Fresh` byte of the output is off
them by `hFA`. Named hypotheses:
- `hJA`: `J` off the stack argument, the window's header and the table's header (the held draft R1'(a) rev 3's
  (4): `J` off `TransformPre`'s regions);
- `hFA`: `Fresh` holds no mapped byte of those regions (rev 3's (3));
- `hHA`: the heap's blocks at the head off those regions (rev 3's (4) at the entry; at the head an invariant
  `Call.HeapAt` does not carry yet).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Kraken.Labels]

/-- **The cuts' argument regions** but the frame: the stack argument, the window's header, the table's header, the
source and the result. -/
def Call.ArgR (c : Call) (q : BitVec 64) : Prop :=
  InRange (off (rspOf c.m0) 8) 8 q ∨ InRange (reg c.m0 .rdx) 33 q ∨ InRange (reg c.m0 .rsi) 48 q ∨
    InRange (reg c.m0 .r8) 32 q ∨ InRange (reg c.m0 .rdi) 48 q

end

section
variable [Host] {c : Call}

/-- **What a dispatch of `transform`'s may change** lies in region `0`'s `624` bytes or the outer memory, for a site
whose slots are below `632` and an output `Bf` off the call's stack, the shared bytes and the cuts' argument
regions (`Call.ArgR`). -/
theorem Call.kit_covR (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 632) {w0 : Nat} {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : HeadInv K (c.kctx w0) σc lines d) {Bf : BitVec 64 → Prop}
    (hbf : ∀ q, Bf q → ¬ K.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q)
    (hBfR : ∀ q, Bf q → c.ArgR q → False) {g : Nat → BitVec 64} (h17 : g 17 = c.tpB) :
    ∀ q, KitW K (c.kctx w0) σc lines Bf d q → InRange (g 17) 624 q ∨ c.Out q := by
  intro q hW
  by_cases h6 : InRange (g 17) 624 q
  · exact .inl h6
  refine .inr fun ⟨r, hr, hin⟩ ↦ ?_
  have hsl' : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz := fun s hs ↦ by have := hsl s hs; omega
  have argC : ∀ (hq : c.ArgR q), False := fun hq ↦
    (h.regs_arg hq).1.notKitW hS hK hsl' hd hI (fun hb ↦ hBfR q hb hq) hW
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- region `0`: `transform`'s return address or the stack argument
    rw [h17] at h6
    have hj : 624 ≤ (q - c.tpB).toNat := by unfold InRange at h6; omega
    have hj' : (q - c.tpB).toNat < 640 := hin
    by_cases hj2 : (q - c.tpB).toNat < 632
    · have hq : q = (c.kctx w0).base + BitVec.ofNat 64 ((q - c.tpB).toNat + 8) := by
        rw [show (c.kctx w0).base = kbase (fun _ ↦ c.tpB) from rfl, kbase_off]
        exact ProverAsm.Runtime.eq_add_off.symm
      exact frameTop_notKitW hI hsl hbf (by omega) (by rw [hK]; omega) (hq ▸ hW)
    · refine argC (.inl ?_)
      rw [← Call.tpB_632]
      exact inRange_shift (by decide) (by omega) (by omega)
  · exact argC (.inr (.inl hin))
  · exact argC (.inr (.inr (.inl hin)))
  · exact argC (.inr (.inr (.inr (.inl hin))))
  · exact argC (.inr (.inr (.inr (.inr hin))))
  · exact topo_notKitW hI hsl' hbf hin hW

/-- **A dispatch of `transform`'s keeps the source's tag word and `TOPOLOGY`'s `Once` word**, for an output off the
call's stack, the shared bytes and the cuts' argument regions. -/
theorem Call.kit_keepR (h : Pre c) (hS : fsz + 8 ≤ c.S) {K : DispSite} (hK : K.fsz = 640)
    (hsl : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ K.fsz) {w0 : Nat} {bs : List Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hd : c.DoneAt bs σc lines d)
    (hI : HeadInv K (c.kctx w0) σc lines d) {Bf : BitVec 64 → Prop}
    (hbf : ∀ q, Bf q → ¬ K.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines d.dmem q)
    (hBfR : ∀ q, Bf q → c.ArgR q → False) {src : BitVec 64} (hsrc : src = reg c.m0 .r8) :
    ∀ q, InRange src 8 q ∨ InRange (addrOf topologyLabel + 16#64) 4 q → ¬ KitW K (c.kctx w0) σc lines Bf d q := by
  rintro q (hq | hq)
  · subst hsrc
    have hA : c.ArgR q := .inr (.inr (.inr (.inl (by unfold InRange at hq ⊢; omega))))
    exact (h.regs_arg hA).1.notKitW hS hK hsl hd hI (fun hb ↦ hBfR q hb hA)
  · have hnw := hI.pub.topoNw
    unfold NoWrap topoBytes at hnw
    obtain ⟨h1, h2⟩ := inRange_unshift (o := 16) (by omega) hq
    exact topo_notKitW hI hsl hbf (by unfold InRange topoBytes; omega)

/-- **The hand-over's output is off the cuts' argument regions**: the sink's bytes (off the source and the result by
`TransformPre`, off the other three by `hJA`), the head's heap (`hHA`), the `SCRATCH` cells (in no region), and its
`Fresh` bytes (mapped at the entry, off `Fresh` by `hFA`). -/
theorem Call.hoBf_argR (h : Pre c)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q) {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hHA : ∀ q, ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q → ¬ c.ArgR q) :
    ∀ q, c.hoBf σc lines d q → c.ArgR q → False := by
  obtain ⟨-, -, -, -, -, -, hwJ, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, hr8, -⟩ := h.pre
  intro q hq hA
  have hs := (h.regs_arg hA).1
  rcases hq with hJ | hH | ⟨i, hi, hc⟩ | ⟨hfr, -⟩
  · obtain ⟨n1, n2, n3⟩ := hJA q hJ
    rcases hA with h1 | h1 | h1 | h1 | h1
    · exact n1 h1
    · exact n2 h1
    · exact n3 h1
    · rw [hr8] at h1
      exact hwJ q (wr_tw (.inr (.inr h1))) hJ
    · exact hwJ q (wr_tw (.inl h1)) hJ
  · exact hHA q hH hA
  · exact hs.noScr.1 i hi hc
  · exact hFA q hA hs.mapped hfr

end

end

end ProverX64V3Clmul.Ntt.Transform
