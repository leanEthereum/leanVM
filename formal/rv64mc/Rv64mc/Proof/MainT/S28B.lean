/-
  Rv64mc.Proof.MainT.S28B

  `main`'s part `S28` from label 47 (`I47`): `Input::digest` (5) of the public input into `sp + 0x98`, the stream's
  length read from the input, its buffer by the guest crate's `try_allocate_in` (its error to `handle_error`), then
  `I64` with `M0` the memory at label 47. Each call goes through a wrapper whose precondition and postcondition are
  sealed (`DigP`, `DigQ`, `TaP`, `TaQ`), proved at the call by one lemma each (`digP_at`, `taP_at`).

  ## Main definitions

  * `DigP`, `DigQ`, `TaP`, `TaQ`

  ## Main results

  * `digW`, `taW`, `digP_at`, `taP_at`, `mbuf_of_taQ`, `s28b`, `s28`
-/

import Rv64mc.Proof.MainT.S28A
import Rv64mc.Proof.Runtime.TryAllocateInT

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT SretWin OkBuf)
open Rv64mc.Proof.Runtime.InputDigestT (InputDigestBSpecT ReaderB DigestPreT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots BcT)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-! ## Sealed wrappers -/

/-- `Input::digest`'s precondition with `ReaderB`, sealed. -/
@[irreducible] def DigP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  DigestPreT env regs m ∧ ReaderB env (regs .x11) m

/-- `Input::digest`'s postcondition with `ReaderB`, sealed. -/
@[irreducible] def DigQ (env : Env) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ReaderB env (regs .x11) m'

theorem digW {p : Lprog (Op Reg) Reg} {j need : Nat} (h : InputDigestBSpecT env p j need) :
    HoldsT env p j need (DigP env) (DigQ env) DigestOut AbortStop := by
  unfold DigP DigQ; exact h

theorem DigQ.get {regs r' : Reg → Word} {m m' : MachineState} (h : DigQ env regs m r' m') :
    ReaderB env (regs .x11) m' := by
  unfold DigQ at h; exact h

/-- The guest crate's `try_allocate_in`'s precondition, sealed. -/
@[irreducible] def TaP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TryAllocRv64Pre env regs m ∧ SretWin env regs m

/-- The guest crate's `try_allocate_in`'s postcondition, sealed. -/
@[irreducible] def TaQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  TryAllocRv64Post env regs m r' m' ∧ OkBuf env (regs .x13).toNat regs m'

theorem taW {p : Lprog (Op Reg) Reg} {j need : Nat} (h : TryAllocRv64SpecT env p j need) :
    HoldsT env p j need (TaP env) (TaQ env) TryAllocOut AbortStop := by
  unfold TaP TaQ; exact h

/-- `Input::digest`'s precondition at `main`'s call at label 50: the result at `sp + 0x98`, the reader at
    `sp + 0x48`. -/
theorem digP_at {top : Word} {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551352#64) (h11 : R .x11 = top + 18446744073709551272#64)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hend : env.heapEnd = 0x78000000#64) (hRB : ReaderB env (top + 18446744073709551272#64) M) : DigP env R M := by
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e352 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlay := env.layout
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  have ha := toNat_alignToDword (top + 18446744073709551352#64)
  have hq := hRB.2.2.2
  unfold DigP DigestPreT DigestPre
  rw [h2, h10, h11]
  refine ⟨⟨⟨by omega, by simp only [Layouts.Input.byteSize]; omega, by omega,
    by simp only [Layouts.Digest.byteSize]; omega, fun b hb hb' => ?_, by omega⟩,
    .inr ⟨by omega, by simp only [Layouts.Digest.byteSize]; omega⟩, by omega, hRB.1⟩, hRB⟩
  unfold InRange at hb hb'
  simp only [Layouts.Input.byteSize, Layouts.Digest.byteSize] at hb hb'
  omega

/-- `try_allocate_in`'s precondition at `main`'s calls: the result at `sp + 0xe8`, alignment `8`, size `s`. -/
theorem taP_at {top : Word} {R : Reg → Word} {M : MachineState} (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551432#64) (h12 : R .x12 = 8#64) (hs : 0 < (R .x13).toNat)
    (hs' : (R .x13).toNat < 2 ^ 63) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) : TaP env R M := by
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold TaP TryAllocRv64Pre SretWin
  rw [h2, h10, h12]
  simp only [tryAllocBytes]
  exact ⟨⟨⟨.inr (by omega), by omega⟩, by decide, by decide, hs, hs'⟩, .inr ⟨by omega, by omega⟩,
    by omega⟩

theorem taPtrAt_eq (a : Word) : taPtrAt a = a + 16#64 := rfl

/-- **The buffer `try_allocate_in` returned** on `Ok`, `MBuf` after any memory whose `NEXT` was at most the call's. -/
theorem mbuf_of_taQ {regs r' : Reg → Word} {m m' M0 : MachineState} {a : Word} {s : Nat} (h : TaQ env regs m r' m')
    (h10 : regs .x10 = a) (h13 : (regs .x13).toNat = s) (htag : m'.getMem a = 0#64)
    (hg : (env.next M0).toNat ≤ (env.next m).toNat) :
    MBuf env M0 m' (m'.getMem (a + 16#64)) (s * (regs .x11).toNat) := by
  unfold TaQ TryAllocRv64Post at h
  rw [h10, taPtrAt_eq] at h
  obtain ⟨-, h1 | ⟨-, -, hf, h8⟩⟩ := h.1 htag
  · exact .inl (by rw [← h13, Nat.mul_comm]; exact h1.1)
  · rw [← h13, Nat.mul_comm (regs .x13).toNat]
    exact .inr ⟨hg.trans hf.1, hf.2, h8⟩

/-- **After `main`'s call of `Input::digest` at label 50**: the saved slots, `Grow` from any earlier memory, the
    frame's words other than the result's and the reader's kept, `NEXT` within the heap. -/
theorem dig_ret {ret top : Word} {regs R' : Reg → Word} {m M M0 m1 : MachineState}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hf : env.Frame (top + 18446744073709551200#64) (DigestOut R' M) M m1)
    (hst : env.Static m1)
    (hc : m1.code = M.code) (h10 : R' .x10 = top + 18446744073709551352#64)
    (h11 : R' .x11 = top + 18446744073709551272#64) (hg : Grow env M0 M) :
    Mem env ret top regs m m1 ∧ Grow env M0 m1 ∧
      (∀ a : Word, top.toNat - 416 ≤ a.toNat →
        (a.toNat < top.toNat - 344 ∨ (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 264) ∨
          top.toNat - 232 ≤ a.toNat) → m1.getMem a = M.getMem a) ∧
      (env.next m1).toNat ≤ env.heapEnd.toNat := by
  have hlay := env.layout
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e352 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : (inputLenAt (top + 18446744073709551272#64)).toNat = top.toNat - 336 := by
    have : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
      simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ a, DigestOut R' M a → (top.toNat - 264 ≤ a.toNat ∧ a.toNat < top.toNat - 232) ∨
      a.toNat = top.toNat - 344 ∨ a.toNat = top.toNat - 336 := fun a ha => by
    unfold DigestOut InRange at ha
    rw [h10, h11, e1] at ha
    have hA := toNat_alignToDword (top + 18446744073709551352#64)
    simp only [Layouts.Digest.byteSize] at ha
    rcases ha with ha | ha | ha
    · omega
    · subst ha; omega
    · subst ha; omega
  obtain ⟨hM1, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := hout a ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hc hst
  refine ⟨hM1, hg.frame hf (by have := hM.1.2.1; have := hg.1; omega)
    (fun a ha => by have := hout a ha; have := hM.1.2.1; have := hg.1; omega),
    fun a ha hr => rd a ha fun ho => by have := hout a ho; omega, hf.2.1⟩

/-- **After `main`'s call of `try_allocate_in`** with the result at `sp + 0xe8`: the saved slots, `Grow` from any
    earlier memory, the frame's words other than the result's kept, `NEXT` within the heap. -/
theorem ta_ret {ret top : Word} {regs R' : Reg → Word} {m M M0 m1 : MachineState}
    (hM : Mem env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hf : env.Frame (top + 18446744073709551200#64) (TryAllocOut R' M) M m1) (hst : env.Static m1)
    (hc : m1.code = M.code) (h10 : R' .x10 = top + 18446744073709551432#64) (hg : Grow env M0 M) :
    Mem env ret top regs m m1 ∧ Grow env M0 m1 ∧
      (∀ a : Word, top.toNat - 416 ≤ a.toNat → (a.toNat < top.toNat - 184 ∨ top.toNat - 160 ≤ a.toNat) →
        m1.getMem a = M.getMem a) ∧
      (env.next m1).toNat ≤ env.heapEnd.toNat := by
  have hlay := env.layout
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hout : ∀ a, TryAllocOut R' M a → top.toNat - 184 ≤ a.toNat ∧ a.toNat < top.toNat - 160 := fun a ha => by
    unfold TryAllocOut InRange at ha
    rw [h10] at ha
    simp only [tryAllocBytes] at ha
    omega
  obtain ⟨hM1, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := hout a ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hc hst
  refine ⟨hM1, hg.frame hf (by have := hM.1.2.1; have := hg.1; omega)
    (fun a ha => by have := hout a ha; have := hM.1.2.1; have := hg.1; omega),
    fun a ha hr => rd a ha fun ho => by have := hout a ho; omega, hf.2.1⟩

/-- **`S28` from label 47**: `Input::digest`, the stream's length, its buffer, then `I64`; or the abort. -/
theorem s28b (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA needE : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hnE : 416 + needE ≤ need) (hdig : InputDigestBSpecT env p L.digest.idx needD)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhalt : Aborts env p L.halt.idx 0) (herr : Aborts env p L.handleError.idx needE) :
    MPart env p i need 94 I47 [(128, I64)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g64 : Goes env p i Q ret top rest regs m 128 I64 := houts (128, I64) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hdig' := digW hdig
  have hta' := taW hta
  obtain ⟨words, -, hend⟩ := hC
  obtain ⟨hR, hM, hRB, hBc, hnx⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR houts hdig hta
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR'
  rv_symT hp stop [102] with [hL, hlim] using [hdig']
  · exact digP_at rfl rfl rfl hlim htop hal hend hRB
  obtain ⟨hM1, hG1, rd1, hnx1⟩ := dig_ret hM hlim htop hal hret1_14 hret1_15 hret1_17 rfl rfl (Grow.refl M)
  have hRB1 : ReaderB env (top + 18446744073709551272#64) m1 := hret1_16.get
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have hq := hRB1.2
  rw [e1] at hq
  obtain ⟨hq0, hq8, hql⟩ := hq
  have hst1 : env.Static m1 := hret1_15
  have hW1 : Windows env (top + 18446744073709551200#64) m1 := (hW.after hM1.2.1 hM1.1.1).callee (by omega)
  clear hret1_14 hret1_16 hW' hst hdig'
  rv_symT hp stop [128] with [hL, hlim] using [hta', hhalt, herr]
  · exact taP_at rfl rfl rfl (by show 0 < (16#64).toNat; decide) (by show (16#64).toNat < 2 ^ 63; decide) hlim htop hal
  · exact hret2_14.2.1
  obtain ⟨hM2, hG2, rd2, -⟩ := ta_ret hM1 hlim htop hret2_14 hret2_15 hret2_17 rfl hG1
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  have k272 : m2.getMem (top + 18446744073709551272#64) = m1.getMem (top + 18446744073709551272#64) :=
    rd2 _ (by omega) (.inl (by omega))
  have k280 : m2.getMem (top + 18446744073709551280#64) = m1.getMem (top + 18446744073709551280#64) :=
    rd2 _ (by omega) (.inl (by omega))
  have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
    rw [BitVec.add_assoc]; rfl
  have hB : MBuf env M m2 (m2.getMem (top + 18446744073709551448#64))
      (16 * (m1.getMem (m1.getMem (top + 18446744073709551272#64))).toNat) := by
    have := mbuf_of_taQ (M0 := M) (a := top + 18446744073709551432#64) (s := 16) hret2_16 rfl rfl hc hG1.1
    rw [e448] at this; exact this
  refine g64 _ _ ⟨M, ⟨rfl, hM2, hRB1.of_eq (by rw [e1]; exact k272) (by rw [e2]; exact k280), hBc, hG2,
    fun b h1 h2 => ?_, hnx⟩, k272.symm, k280.symm, hc_1, hB⟩
  rw [rd2 b (by omega) (.inl (by omega)), rd1 b (by omega) (.inr (.inl ⟨by omega, by omega⟩))]

/-- **`S28`**: from `I28`, `Bytecode::new`'s error returns `1`; otherwise the bytecode moved, `Input::digest`, the
    stream's buffer, then `I64`; or the abort. -/
theorem s28 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needA needE : Nat} (hnD : 416 + needD ≤ need) (hnA : 416 + needA ≤ need)
    (hnE : 416 + needE ≤ need) (hdig : InputDigestBSpecT env p L.digest.idx needD)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhalt : Aborts env p L.halt.idx 0) (herr : Aborts env p L.handleError.idx needE) :
    S28 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  refine s28a p i L hp (by omega) hstop hstk hal hW h2 hC fun o ho => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · exact s28b p i L hp hL hnD hnA hnE hdig hta hhalt herr hstop hstk hal hW h2 hC fun o' ho' => by
      simp only [List.mem_singleton] at ho'
      subst ho'
      exact houts _ (by simp)
  · exact houts _ (by simp)

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.s28' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.s28
