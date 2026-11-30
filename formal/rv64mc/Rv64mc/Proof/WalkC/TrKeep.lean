/-
  Rv64mc.Proof.WalkC.TrKeep

  **The transcript kept across stores into a buffer allocated in `walk`.** `TranscriptAt.keep` (and track P8's
  `trAt_keep`) ask the heap below the current `NEXT` kept, which a store into a buffer `walk` allocated breaks (the
  column claims' spare capacity, a claim pushed in `S5` or `S7`). The transcript reads its `360` bytes in `walk`'s
  frame, the `Proof`'s `48` bytes (the argument `a3`, owned at the entry: allocated before it or in a caller's frame)
  and the objects the proof's vectors point to. The transcript's proof `t.proof` need not be the argument's `pf`
  (`PathAt` reads a leaf index modulo `2^64`), but both are read through the same headers from the same address, so
  their buffers coincide (`LiveVecAt.keep2`, `PathAt.keep2`, `PhaseAt.keep2`, `ProofAt.keep2`): every object of
  `t.proof` lies where `pf`'s does, below the entry's `NEXT` (`ProofBodyAt`'s `Live` at the entry). So a memory
  agreeing with the state below the entry's `NEXT`, at and above `top` and on the transcript's bytes keeps it
  (`trAt_keepE`).

  ## Main results

  * `LiveVecAt.keep2`, `PathAt.keep2`, `PhaseAt.keep2`, `ProofAt.keep2`, `trAt_keepP`, `trAt_keepE`
-/

import Rv64mc.Proof.WalkC.Defs

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Ctx BaseM tr)
open Rv64mc.Spec.Walk.Execution (PreAl)

variable {env : Env}

section Pair

/-! ## Two values read through the same headers -/

variable {m M X : MachineState}

/-- **`M` agrees with `m`, and `X` with `M`, below `m`'s `NEXT`**, `NEXT` no lower in `X` than in `M`. -/
structure Below (env : Env) (m M X : MachineState) : Prop where
  mM : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b
  MX : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b
  next : (env.next M).toNat ≤ (env.next X).toNat

theorem Below.keeps (h : Below env m M X) {a : Word} {n : Nat} (hl : env.Live m a n) : Keeps M X a n :=
  fun b hb => h.MX b (by have := hb.2; unfold Env.Live at hl; omega)

theorem Below.keeps0 (h : Below env m M X) {a : Word} {n : Nat} (hl : env.Live m a n) : Keeps m M a n :=
  fun b hb => h.mM b (by have := hb.2; unfold Env.Live at hl; omega)

/-- **A vector read at `m` and at `M` through the same header** has one pointer and one length; it is kept by `X`
    keeping its header and its elements. -/
theorem LiveVecAt.keep2 {α β : Type} {size : Nat} {E1 : MachineState → Word → List α → Prop}
    {E2 : MachineState → Word → List β → Prop} {a : Word} {xs : List α} {ys : List β}
    (h1 : LiveVecAt env size E1 m a xs) (h2 : LiveVecAt env size E2 M a ys)
    (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64) (hmM : Keeps m M a Layouts.Vec.byteSize)
    (hMX : Keeps M X a Layouts.Vec.byteSize) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (he : ∀ ptr, env.Live m ptr (size * ys.length) → xs.length = ys.length → E1 m ptr xs → E2 M ptr ys →
      E2 X ptr ys) :
    LiveVecAt env size E2 X a ys := by
  obtain ⟨p1, c1, v1, l1⟩ := h1
  obtain ⟨p2, c2, v2, l2⟩ := h2
  have hp : p2 = p1 := by
    rw [← v1.ptr_eq, ← v2.ptr_eq]; unfold vecPtr; exact keeps_get hmM ha (by decide)
  have hl : xs.length = ys.length := by
    have e : vecLen M a = vecLen m a := by unfold vecLen; exact keeps_get hmM ha (by decide)
    rw [v1.len_eq, v2.len_eq] at e
    have e' := congrArg BitVec.toNat e
    have := v1.len_le
    have := v1.cap_lt
    have := v2.len_le
    have := v2.cap_lt
    simp only [BitVec.toNat_ofNat] at e'
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), eq_comm] at e'
  subst hp
  refine ⟨p2, c2, v2.keep ha hMX (he p2 (by rw [← hl]; exact l1) hl v1.elems), ?_⟩
  unfold Env.Live at l2 ⊢
  omega

/-- **Arrays of one length read at `m` and at `M`**, kept element by element. -/
theorem ArrayAt.keep2 {α β : Type} {size : Nat} {El1 : MachineState → Word → α → Prop}
    {El2 : MachineState → Word → β → Prop} {ptr : Word} {xs : List α} {ys : List β} (hl : xs.length = ys.length)
    (h1 : ArrayAt size El1 m ptr xs) (h2 : ArrayAt size El2 M ptr ys)
    (he : ∀ k (hk : k < ys.length), El1 m (ptr + BitVec.ofNat 64 (size * k)) (xs[k]'(hl ▸ hk)) →
      El2 M (ptr + BitVec.ofNat 64 (size * k)) ys[k] → El2 X (ptr + BitVec.ofNat 64 (size * k)) ys[k]) :
    ArrayAt size El2 X ptr ys :=
  fun k hk => he k hk (h1 k (hl ▸ hk)) (h2 k hk)

theorem keepBytesB (h : Below env m M X) {a : Word} {bs : List (BitVec 8)} (hb : BytesAt M a bs)
    (hl : env.Live m a bs.length) : BytesAt X a bs := by
  refine hb.keep fun k hk => ?_
  have hk' : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by have := hb.1; omega)
  apply getByte_congr
  apply h.MX
  rw [toNat_alignToDword, hk']
  unfold Env.Live at hl
  omega

/-- **A `MerklePath` read at `m` and at `M`** at an address live at `m`. -/
theorem PathAt.keep2 (h : Below env m M X) {a : Word} {o1 o2 : Opening} (h1 : PathAt env m a o1)
    (h2 : PathAt env M a o2) (hl : env.Live m a Layouts.MerklePath.byteSize) : PathAt env X a o2 := by
  have hnl := (env.next m).isLt
  have hl' := hl
  unfold Env.Live at hl'
  simp only [Layouts.MerklePath.byteSize] at hl'
  obtain ⟨a1, b1, -⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  have lv : ∀ o, o + 24 ≤ 56 → env.Live m (a + BitVec.ofNat 64 o) Layouts.Vec.byteSize := fun o ho =>
    live_sub hl (by simp only [Layouts.MerklePath.byteSize, Layouts.Vec.byteSize]; omega)
  have nw : ∀ o, o + 24 ≤ 56 → (a + BitVec.ofNat 64 o).toNat + Layouts.Vec.byteSize < 2 ^ 64 := fun o ho => by
    rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  refine ⟨LiveVecAt.keep2 a1 a2 (nw _ (by decide)) (h.keeps0 (lv _ (by decide))) (h.keeps (lv _ (by decide))) h.next
      fun ptr hlv _ _ hw => hw.keep (h.keeps hlv),
    LiveVecAt.keep2 b1 b2 (nw _ (by decide)) (h.keeps0 (lv _ (by decide))) (h.keeps (lv _ (by decide))) h.next
      fun ptr hlv hln w1 w2 => ArrayAt.keep2 hln w1 w2 fun k hk _ hd =>
        ⟨hd.1, keepBytesB h hd.2 (by rw [hd.1]; exact ArrayAt.live_elem hlv hk)⟩, ?_⟩
  rw [h.MX _ (by
    have := live_sub (k := Layouts.MerklePath.leaf_index) (j := 8) hl (by decide); unfold Env.Live at this; omega)]
  exact c2

/-- **A phase read at `m` and at `M`** through a header live at `m`. -/
theorem PhaseAt.keep2 (h : Below env m M X) {a : Word} {p1 p2 : List Opening} (h1 : PhaseAt env m a p1)
    (h2 : PhaseAt env M a p2) (hl : env.Live m a Layouts.Vec.byteSize) : PhaseAt env X a p2 :=
  LiveVecAt.keep2 h1 h2 (by have := (env.next m).isLt; unfold Env.Live at hl; omega) (h.keeps0 hl) (h.keeps hl)
    h.next fun _ hlv hln w1 w2 => ArrayAt.keep2 hln w1 w2 fun _ hk q1 q2 =>
      PathAt.keep2 h q1 q2 (ArrayAt.live_elem hlv hk)

/-- **A `Proof` read at `m` and at `M` at one address**, its `48` bytes kept by `M` and `X`. -/
theorem ProofAt.keep2 (h : Below env m M X) {q : Word} {pf P : Proof} (h1 : ProofAt env m q pf)
    (h2 : ProofAt env M q P) (hmM : Keeps m M q Layouts.Proof.byteSize) (hMX : Keeps M X q Layouts.Proof.byteSize) :
    ProofAt env X q P := by
  obtain ⟨hn, s1, o1⟩ := h1
  obtain ⟨-, s2, o2⟩ := h2
  simp only [Layouts.Proof.byteSize, Layouts.Proof.stream, Layouts.Proof.merkle_openings] at hn hmM hMX s1 s2 o1 o2 ⊢
  have h24 : (q + BitVec.ofNat 64 24).toNat = q.toNat + 24 := toNat_add_ofNat (by omega)
  have h24' : (q + BitVec.ofNat 64 Layouts.Proof.merkle_openings).toNat = q.toNat + 24 := h24
  have h24'' : (q + 24#64).toNat = q.toNat + 24 := h24
  refine ⟨hn, LiveVecAt.keep2 s1 s2 (by simp only [Layouts.Vec.byteSize]; simp; omega)
      (hmM.mono (by simp) (by simp [Layouts.Vec.byteSize])) (hMX.mono (by simp) (by simp [Layouts.Vec.byteSize]))
      h.next fun _ hlv _ _ he => he.keep (h.keeps hlv),
    LiveVecAt.keep2 o1 o2 (by simp only [Layouts.Vec.byteSize]; omega)
      (hmM.mono (by omega) (by simp only [Layouts.Vec.byteSize]; omega))
      (hMX.mono (by omega) (by simp only [Layouts.Vec.byteSize]; omega)) h.next
      fun _ hlv hln w1 w2 => ArrayAt.keep2 hln w1 w2 fun _ hk q1 q2 => PhaseAt.keep2 h q1 q2
        (ArrayAt.live_elem hlv hk)⟩

end Pair

/-- **A transcript kept** by a memory keeping its bytes, its proof given at the new memory. -/
theorem trAt_keepP {M X : MachineState} {a : Word} {t : Model.TState} (ht : TranscriptAt env M a t)
    (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hk : Keeps M X a Layouts.Transcript.byteSize)
    (hp : ProofAt env X (M.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof)) t.proof) :
    TranscriptAt env X a t := by
  obtain ⟨hb1, hb2, hs, -, hap, h1, h2, h3⟩ := ht
  simp only [Layouts.Transcript.byteSize, Layouts.Transcript.sponge, Layouts.Transcript.proof,
    Layouts.Transcript.stream_offset, Layouts.Transcript.opening_offset, Layouts.Transcript.checked] at *
  have get : ∀ k, k + 8 ≤ 360 → X.getMem (a + BitVec.ofNat 64 k) = M.getMem (a + BitVec.ofNat 64 k) :=
    fun k hkn => keeps_get hk ha hkn
  refine ⟨hb1, hb2, hs.keep (by simpa using (by omega : a.toNat + 328 < 2 ^ 64)) ?_, ?_, ?_,
    by rw [get _ (by decide)]; exact h1, by rw [get _ (by decide)]; exact h2, ?_⟩
  · simpa using hk.mono (a' := a) (n' := 328) (by simp) (by omega)
  · rw [get _ (by decide)]; exact hp
  · rw [get _ (by decide)]; exact hap
  · rw [getByte_congr]; exact h3
    have h352 : (a + 352#64).toNat = a.toNat + 352 := toNat_add_ofNat (by omega)
    apply hk
    constructor <;> rw [toNat_alignToDword, h352] <;> omega

/-- **The transcript at `tr top` kept by a memory agreeing with the state below the entry's `NEXT`, at and above
    `top` and on the transcript's `360` bytes**, `NEXT` no lower: what a store into a buffer `walk` allocated keeps.
    From the entry's `Ctx` and `PreAl` (the argument's `Proof` owned, its objects allocated before the entry) and
    `BaseM` (the state's frame from the entry, the transcript's proof the argument). -/
theorem trAt_keepE {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {bc : Model.BytecodeRust}
    {pi : List (BitVec 8)} {pf : Proof} {t : Model.TState} (hC : Ctx env top regs m)
    (hAl : PreAl env bc pi pf regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hT : TranscriptAt env M (tr top) t) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hlo : ∀ b : Word, b.toNat < (env.next m).toNat → X.getMem b = M.getMem b)
    (hhi : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (htr : ∀ b : Word, top.toNat ≤ b.toNat + 1112 → b.toNat + 752 < top.toNat → X.getMem b = M.getMem b) :
    TranscriptAt env X (tr top) t := by
  have hlay := env.layout
  have hS := hC.hS
  have etr : (tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB.2.2.2
  have hf0 : env.Frame top (WalkT.Out regs m) m M := hB.1.1
  have hnm : (env.next m).toNat ≤ env.heapEnd.toNat := by have := hB.1.1.1; have := hB.1.1.2.1; omega
  have hpO := hC.pO
  unfold Env.Owned at hpO
  simp only [Layouts.Proof.byteSize] at hpO
  obtain ⟨hPre, -⟩ := hAl
  obtain ⟨-, -, -, -, -, -, -, hPB, -, -, hAp⟩ := hPre
  have hRA : ∀ b, InRange (regs .x13) Layouts.Proof.byteSize b → ¬ WalkT.Out regs m b := fun b h1 h2 => by
    unfold WalkT.Out InRange at h2
    unfold InRange at h1
    unfold Apart at hAp
    simp only [Layouts.Proof.byteSize, Layouts.ResultSummary.byteSize] at h1 h2 hAp
    omega
  have hK : HeapKept env m M := HeapKept.of_frame hf0 hnm fun b hb => by
    unfold WalkT.Out InRange at hb
    have := hC.wS.lt
    omega
  have hKq : Keeps m M (regs .x13) Layouts.Proof.byteSize := by
    rcases hpO.1 with h | h
    · exact hf0.keeps_live hnm (by unfold Env.Live; simp only [Layouts.Proof.byteSize]; omega) hRA
    · exact hf0.keeps_above (by omega) h hRA
  have hKX : Keeps M X (regs .x13) Layouts.Proof.byteSize := fun b hb => by
    unfold InRange at hb
    simp only [Layouts.Proof.byteSize] at hb
    rcases hpO.1 with h | h
    · exact hlo b (by omega)
    · exact hhi b (by omega)
  have hPA : ProofAt env m (regs .x13) pf := ⟨by simp only [Layouts.Proof.byteSize]; omega, hPB.1, hPB.2⟩
  have hBl : Below env m M X := ⟨hK.2, hlo, hn⟩
  have e328 : tr top + BitVec.ofNat 64 Layouts.Transcript.proof = tr top + 328#64 := rfl
  have hP := hT.proof
  rw [e328, h328] at hP
  refine trAt_keepP hT (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => htr b ?_ ?_) ?_
  · unfold InRange at hb; rw [etr] at hb; omega
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; rw [etr] at hb; omega
  · rw [e328, h328]
    exact ProofAt.keep2 hBl hPA hP hKq hKX

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.trAt_keepE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.trAt_keepE
