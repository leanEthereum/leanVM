module

public import ProverX64V3Clmul.Runtime.DispKit.JoinWalk
public import ProverX64V3Clmul.Runtime.DispKit.Join

/-!
# Inline pool dispatches: the dispatch's end (x86-64)

`done_of`: whichever way a dispatch went (the pool's path, the trampoline's call, no task), the
machine at `DispSite.done` is at the dispatch's end (`AtDoneK`), when the publication kept memory as
`PubKeep` says (to the call's entry `m`), the call (`m → m'`) stepped the runtime and wrote only its
stack (the frame's lowest `16` bytes and the callees' stack below the frame), the pool's bytes
`X`, the output's bytes `Bf` and the memory the runtime may change, and the join (`m' → st`) wrote
only `IN_TASK` (cleared) and the `Pool`, leaving the pool between two dispatches.

`rtStep_refl` gives the call of a dispatch with no task: nothing.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

/-- The head's slots are among the site's slots. -/
@[expose] public def hslotsOk (K : DispSite) : Bool := K.hslots.all fun s ↦ decide (s ∈ K.slots)

public section

variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {lines : Nat → BitVec 64 × Nat}
  {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The runtime stepped by nothing.** -/
theorem rtStep_refl {d : MachineData} (hI : HeadInv K c σc lines d) :
    RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σc lines d d :=
  ⟨hI.rt, hI.tls, fun i hi _ hp ↦ .inr (.inr ⟨i, hi, hp⟩), fun _ hb _ ↦ hb, fun _ hp ↦ .inl hp,
    fun _ hb hn ↦ absurd hb hn, rfl, rfl⟩

omit [Host] in
/-- A frame byte from region `0`'s `16`: on the call's stack, in neither the frame's lowest `16`
bytes nor the callees' stack below the frame. -/
theorem frame_hi (hf : FrameOk K c) {o : Nat} (h16 : 16 ≤ o) (ho : o < K.fsz) :
    K.Stk c (c.base + BitVec.ofNat 64 o) ∧
      ¬ InRange c.base 16 (c.base + BitVec.ofNat 64 o) ∧
      ¬ InRange c.lo (c.S - 8) (c.base + BitVec.ofNat 64 o) := by
  have := hf.top
  have hb : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := hf.base_add (by omega)
  refine ⟨hf.frame_stack ho, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h
    omega
  · have := (hf.out_stack h).2
    omega

omit [Host] in
/-- The frame's lowest `16` bytes are the frame's. -/
theorem low_frame {q : BitVec 64} (hf : FrameOk K c) (h : InRange c.base 16 q) :
    InRange c.base K.fsz q := by
  have := hf.f16
  unfold InRange at h ⊢; omega

/-- **What a call from the frame keeps**: a byte of the call's stack off the frame's lowest `16`
bytes and the callees' stack, when the call writes only its stack there, the pool's bytes `X`, the
output's bytes (`Bf`, off the call's stack) and the memory the runtime may change. -/
theorem call_keeps (hh : AtHeadK K k c σc lines n sh)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q)
    {m m' : MachineData} (hkm : Kept sh.data.dmem m.dmem) {S : Nat} {X : BitVec 64 → Prop}
    (hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q))
    (hS : ∀ q, scratch m S q → InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q)
    (hX : ∀ q, X q → 2 ≤ c.X.T ∧ InRange c.X.p poolBytes q) {q : BitVec 64}
    (hq : K.Stk c q) (h16 : ¬ InRange c.base 16 q) (hlo : ¬ InRange c.lo (c.S - 8) q) :
    m'.dmem.get? q = m.dmem.get? q := by
  have hI := hh.inv
  have hstS : ¬ c.X.Shared lines sh.data.dmem q := hI.stackX q hq
  refine hs2 q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact (hS q hx).elim h16 hlo
  · exact hstS (.inl (.inl ⟨(hX q hx).1, (hX q hx).1, .inl (hX q hx).2⟩))
  · exact (hBf q hx).1 hq
  · rcases hx with hx | hx | ⟨i, hi, hin⟩
    · exact hI.stkOwn q hq hx
    · exact not_isNone_of_isSome (hkm q (hI.stkMapped q hq)) hx
    · exact hstS (.inl (.inr (.inr ⟨i, hi, hin⟩)))

/-- **The dispatch's end**, from the head's `d0`: memory to the call's entry `m` changed only in
`PubSet`, the frame's bytes off `DispW` kept; the call (`m → m'`); memory to `st` changed only in
`W3 ⊆ PubSet`, the frame's bytes off `DispW` kept. -/
theorem done_of {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {m m' : MachineData} {st : MachineState} (hk1 : Kept sh.data.dmem m.dmem)
    (hs1 : SameOutside sh.data.dmem m.dmem (PubSet K c sh.data))
    (hfr1 : ∀ q, ¬ DispW K c sh.data q → InRange c.base K.fsz q →
      m.dmem.get? q = sh.data.dmem.get? q)
    {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} (hst : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m m')
    (hk2 : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem m'.dmem) {S : Nat} {X : BitVec 64 → Prop}
    (hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q))
    (hS : ∀ q, scratch m S q → InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q)
    (hX : ∀ q, X q → 2 ≤ c.X.T ∧ InRange c.X.p poolBytes q)
    (hval : Val σc lines σ' lines' m m') (hk3 : Kept m'.dmem st.data.dmem) {W3 : BitVec 64 → Prop}
    (hs3 : SameOutside m'.dmem st.data.dmem W3) (hW3 : ∀ q, W3 q → PubSet K c sh.data q)
    (hfr3 : ∀ q, ¬ DispW K c sh.data q → InRange c.base K.fsz q →
      st.data.dmem.get? q = m'.dmem.get? q)
    (hslots : ∀ s ∈ K.hslots,
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c sh.data).toNat)
    (hit : st.data.dmem.get? c.X.it = some 0)
    (hpool : 2 ≤ c.X.T → PoolAt c.X.p c.X.wp c.X.T st.data.dmem ∧
      ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v)
    (harr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q →
      st.data.dmem.get? q = sh.data.dmem.get? q)
    (hpc : st.pc = Host.addrOf (k + K.done)) (hrsp : rspOf st.data = c.base + 16#64)
    (hdf : st.data.df = false) (hregs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c sh.data) :
    AtDoneK K k c σc lines Bf Val sh.data σ' lines' st := by
  set d0 := sh.data with hd0
  -- A byte of `PubSet` off the frame is `DispW`'s.
  have hPS : ∀ q, PubSet K c d0 q → ¬ InRange c.base K.fsz q → DispW K c d0 q := fun q hq hin ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact absurd hq hin
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
  have hkm : Kept d0.dmem m.dmem := hk1
  have hs2' : SameOutside m.dmem m'.dmem (fun q ↦ InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q ∨
      (2 ≤ c.X.T ∧ InRange c.X.p poolBytes q) ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q) :=
    fun q hq ↦ hs2 q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · rcases hS q hx with h' | h'
        · exact hq (.inl h')
        · exact hq (.inr (.inl h'))
      · exact hq (.inr (.inr (.inl (hX q hx))))
      · exact hq (.inr (.inr (.inr (.inl hx))))
      · exact hq (.inr (.inr (.inr (.inr hx))))
  have hsame : SameOutside d0.dmem st.data.dmem
      (fun q ↦ DispW K c d0 q ∨ Bf q ∨ RtMem σc c.X.T lines d0.dmem q) := fun q hq ↦ by
    have hnD : ¬ DispW K c d0 q := fun h ↦ hq (.inl h)
    have e2 := hs2' q fun hx ↦ by
      rcases hx with hx | hx | hx | hx | hx
      · exact hq (.inl (.inr (.inl hx)))
      · exact hq (.inl (.inr (.inr (.inr (.inr hx)))))
      · exact hq (.inl (.inr (.inr (.inr (.inl ⟨hx.1, hx.1, .inl hx.2⟩)))))
      · exact hq (.inr (.inl hx))
      · rcases hx with hx | hx | hx
        · exact hq (.inr (.inr (.inl hx)))
        · exact hq (.inr (.inr (.inr (.inl (isNone_of_kept hkm hx)))))
        · exact hq (.inr (.inr (.inr (.inr hx))))
    by_cases hin : InRange c.base K.fsz q
    · exact (hfr3 q hnD hin).trans (e2.trans (hfr1 q hnD hin))
    · exact (hs3 q fun hw ↦ hnD (hPS q (hW3 q hw) hin)).trans
        (e2.trans (hs1 q fun hw ↦ hnD (hPS q hw hin)))
  have hkst : KeptOff (RtMem σc c.X.T lines d0.dmem) d0.dmem st.data.dmem := fun q hq hm ↦
    hk3 q (hk2 q (fun h ↦ hq (h.imp_right fun h ↦ h.imp_left (isNone_of_kept hkm))) (hkm q hm))
  refine ⟨hpc, hrsp, hdf, hregs, hslots, ⟨hkst, hsame⟩, m, m', hval, fun q hq ↦ ?_,
    ⟨hk1, hs1, hfr1, hst, hk2, hs2', hk3, fun q hq ↦ hs3 q fun hw ↦ hq (hW3 q hw), hfr3, hpool,
      hit, harr⟩⟩
  by_cases hin : InRange c.base K.fsz q
  · exact hfr3 q hq hin
  · exact hs3 q fun hw ↦ hq (hPS q (hW3 q hw) hin)

end

end ProverX64V3Clmul.DispKit
