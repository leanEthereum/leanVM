/-
  Rv64mc.Proof.Bus.BusBalW.Mid.S1

  The middle's first join and its lemmas: `MidV` from `C2InvFB` (`midV_of`: the buffers' footprints from `C2Inv`'s
  vectors and the slices' lengths), `Kv` and the transcript across a store into the frame (`kv_set`, `tr_kv`), the
  share's and the sumcheck's results read from their sealed posts (`nsQ_ok`, `nsQ_err`, `scQ_ok`, `scQ_err`), the
  run after them (`after_run`); `S1F`, `BusBalT.BS1Inv` with the values after the bytecode's sumcheck
  (instruction 298).

  ## Main definitions

  * `S1F`, `EqStatic`

  ## Main results

  * `liveE_of_vecOk`, `midV_of`, `kv_set`, `tr_kv`, `tr_set`, `nsQ_ok`, `nsQ_err`, `scQ_ok`, `scQ_err`, `after_run`,
    `fresh_pt`, `nones_at`, `eqs_at`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Calls
import Rv64mc.Proof.Bus.BusBalW.Mid.Run
import Rv64mc.Proof.Bus.GkrW.EntryLem

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BS1Inv C2Inv)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link d_c96_2ea9ab91_words)

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- A slice's length from its elements. -/
theorem len_lt {q : Word} {xs : List E} (h : EListAt M q (xs.map Model.limbs)) : xs.length < 2 ^ 64 := by
  have := h.1
  simp only [List.length_map, Layouts.E.byteSize] at this
  omega

/-- **A buffer's footprint** from its header's words `VecOk` and its length. -/
theorem liveE_of_vecOk {c q l : Word} {xs : List E} (h : VecOk env M c q l)
    (hl : l = BitVec.ofNat 64 (xs.map Model.limbs).length) (hx : xs.length < 2 ^ 64) :
    LiveE env M q (16 * xs.length) := by
  obtain ⟨hb, hle, -⟩ := h
  rw [hl, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at hle
  rcases hb with h0 | ⟨-, hL, -⟩
  · exact .inl (by omega)
  · right; unfold Env.Live at hL ⊢; omega

/-- **`MidV` at the share** from `C2InvFB`. -/
theorem midV_of {R : Reg → Word} (h : C2InvFB env a ret top regs m R M) :
    C2Inv env ret top regs m R M ∧ ∃ v tc, a.G = (fromShare a.l a.bc v).run tc ∧ TrF env a regs M tc ∧
      MidV env a top M v := by
  obtain ⟨⟨hC2, v, tc, hG, hT, hV, hcl, i1, i2, i3, i4⟩, hbl⟩ := h
  have hC2' := hC2
  have hV' := hV
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hW, -, -, ⟨c, hs⟩, hM, -⟩ := hC2'
  obtain ⟨hw, -, -, ⟨-, -, htv⟩, hm, -⟩ := hV'
  refine ⟨hC2, v, tc, hG, hT, hV, hcl, i1, i2, i3, i4, fun j hj => (hbl j hj).1, ?_, ?_, ?_,
    fun j hj => (hbl j hj).2⟩
  · exact liveE_of_vecOk (GkrT.vecOk_of hW) (by rw [← Runtime.VecHdrT.vecLen_eq]; exact hw.1) (len_lt hw.2)
  · exact liveE_of_vecOk hs htv.1 (len_lt htv.2)
  · exact liveE_of_vecOk (GkrT.vecOk_of hM) (by rw [← Runtime.VecHdrT.vecLen_eq]; exact hm.1) (len_lt hm.2)

/-- **`Kv` across a store into the frame** at `top + c`, outside the value words. -/
theorem kv_set (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    {c v : Word} (hc : 18446744073709550464 ≤ c.toNat) (hvw : ¬ VW top (top + c)) :
    Kv env top X (X.setMem (top + c) v) := by
  have hl := env.layout
  have e := top_sub (top := top) (by omega) (c := c) (by omega)
  unfold Kv
  rw [BusBalT.next_slot hlim hc]
  refine ⟨le_refl _, fun x hx => MachineState.getMem_setMem_ne fun hxe => ?_⟩
  subst hxe
  rcases hx with hx | hx
  · rw [e] at hx; omega
  · exact hvw hx

/-- A frame word `top + c` (`top - k`) outside the value words. -/
theorem not_vw {c : Word} {k : Nat} (ht : 1152 ≤ top.toNat) (e : (top + c).toNat = top.toNat - k) (hk : k ≤ 1152)
    (h : (k ≤ 592 ∨ 864 < k) ∧ (k ≤ 888 ∨ 968 < k) ∧ (k ≤ 984 ∨ 992 < k)) : ¬ VW top (top + c) := by
  unfold VW
  rw [e]
  omega

/-- The value words lie in the frame's words a middle part keeps. -/
theorem vw_rng {x : Word} (h : VW top x) :
    (top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 984) ∨
      (top.toNat - 968 ≤ x.toNat ∧ x.toNat < top.toNat - 592) ∨
      (top.toNat - 576 ≤ x.toNat ∧ x.toNat < top.toNat - 440) := by
  unfold VW at h
  generalize top.toNat = t at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 992 ≤ 1152) t) h1, h2⟩
  · exact .inr (.inl ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide : 592 ≤ 888) t)⟩)
  · exact .inr (.inl ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 864 ≤ 968) t) h1, h2⟩)

/-- **The transcript kept** in `Y` from `X` with `BaseM`: the heap below `NEXT` and the words at or above `top`
    kept, `NEXT` no lower. -/
theorem tr_kv {Y : MachineState} {tj : Model.TState} (hA : PreA env a regs m) (h2 : regs .x2 = top)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hB : BaseM env ret top regs m X)
    (hT : TranscriptAt env X (regs .x12) tj) (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (hk : ∀ b : Word, (b.toNat < (env.next X).toNat ∨ top.toNat ≤ b.toNat) → Y.getMem b = X.getMem b) :
    TranscriptAt env Y (regs .x12) tj := by
  have hl := hC.lts hlim
  have hq := hA.1.2.1
  rw [h2] at hq
  have hpa : proofAddr X (regs .x12) = proofAddr m (regs .x12) := hB.2.2.2
  have hnn := hB.1.1.1
  have hTt := hC.hT
  refine hT.keep (by simp only [Layouts.Transcript.byteSize]; omega)
    (fun b hb => hk b (.inr (by unfold InRange at hb; omega))) (fun b hb => hk b ?_)
    ⟨hn, fun b hb => hk b (.inl hb)⟩
  unfold InRange at hb
  unfold proofAddr at hpa
  rw [hpa] at hb
  unfold ProofSafe proofAddr at hq
  rcases hq with hq | hq
  · exact .inl (by unfold Env.Live at hq; simp only [Layouts.Proof.byteSize] at hq hb; omega)
  · exact .inr (by simp only [Layouts.Proof.byteSize] at hb; omega)

/-- **The transcript across a store into the frame** at `top + c`. -/
theorem tr_set (hA : PreA env a regs m) (h2 : regs .x2 = top) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hB : BaseM env ret top regs m X) {tj : Model.TState}
    (hT : TranscriptAt env X (regs .x12) tj) {c v : Word} (hc : 18446744073709550464 ≤ c.toNat) :
    TranscriptAt env (X.setMem (top + c) v) (regs .x12) tj := by
  have hl := env.layout
  have hnX := hB.1.1.2.1
  have e := top_sub (top := top) (by omega) (c := c) (by omega)
  refine tr_kv hA h2 hC (by omega) hB hT (by rw [BusBalT.next_slot hlim hc]) fun b hb =>
    MachineState.getMem_setMem_ne fun hbe => ?_
  subst hbe
  rw [e] at hb
  omega

/-- **The share returned `Ok`** (the slot's tag `0`): the mirror's value and state, its limbs at the slot, the
    transcript at the next state. -/
theorem nsQ_ok {t t1 : Model.TState} {share : E} {r r' : Reg → Word} {M' m' : MachineState} {S : Word}
    (hQ : NsPostF env ret top regs m t r M' r' m') (e10 : r .x10 = S) (e11 : r .x11 = regs .x12)
    (hs : ∀ x t', Model.TM.nextScalar.run t = some (x, t') → x = share ∧ t' = t1) (h0 : m'.getMem S = 0#64) :
    Model.TM.nextScalar.run t = some (share, t1) ∧ m'.getMem (S + 8#64) = (Model.limbs share).1 ∧
      m'.getMem (S + 16#64) = (Model.limbs share).2 ∧ TranscriptAt env m' (regs .x12) t1 := by
  cases h : Model.TM.nextScalar.run t with
  | none => rw [ns_noneF hQ e10 h] at h0; exact absurd h0 (by decide)
  | some q =>
    obtain ⟨x, t'⟩ := q
    obtain ⟨rfl, rfl⟩ := hs x t' h
    obtain ⟨-, h1, h2, hT⟩ := ns_someF hQ e10 e11 h
    exact ⟨rfl, h1, h2, hT⟩

/-- **The share returned `Err`** (the slot's tag not `0`): the mirror fails. -/
theorem nsQ_err {t : Model.TState} {r r' : Reg → Word} {M' m' : MachineState} {S : Word}
    (hQ : NsPostF env ret top regs m t r M' r' m') (e10 : r .x10 = S) (e11 : r .x11 = regs .x12)
    (h0 : m'.getMem S ≠ 0#64) : Model.TM.nextScalar.run t = none := by
  cases h : Model.TM.nextScalar.run t with
  | none => rfl
  | some q => exact absurd (ns_someF hQ e10 e11 h).1 h0

/-- **The sumcheck returned `Ok`** (the slot's first word not the niche): the mirror's point, claim and state. -/
theorem scQ_ok {t : Model.TState} {cl : E} {deg : Nat} {eqs : List (Option E)} {r r' : Reg → Word}
    {M' m' : MachineState} {S : Word} (hQ : ScbPostF env ret top regs m t cl deg eqs r M' r' m') (e10 : r .x10 = S)
    (e11 : r .x11 = regs .x12) (hc : m'.getMem S ≠ 18446744073709551615#64) :
    ∃ pt c t2, (Model.TM.sumcheck cl deg eqs).run t = some ((pt, c), t2) ∧
      Rv64mc.Spec.Multilinear.FreshVecE env M' m' S pt ∧ m'.getMem (S + 24#64) = (Model.limbs c).1 ∧
      m'.getMem (S + 32#64) = (Model.limbs c).2 ∧ TranscriptAt env m' (regs .x12) t2 := by
  cases h : (Model.TM.sumcheck cl deg eqs).run t with
  | none => exact absurd (sc_noneF hQ e10 h) hc
  | some q =>
    obtain ⟨⟨pt, c⟩, t2⟩ := q
    exact ⟨pt, c, t2, rfl, sc_someF hQ e10 e11 h⟩

/-- **The sumcheck returned `Err`** (the slot's first word the niche): the mirror fails. -/
theorem scQ_err {t : Model.TState} {cl : E} {deg : Nat} {eqs : List (Option E)} {r r' : Reg → Word}
    {M' m' : MachineState} {S : Word} (hQ : ScbPostF env ret top regs m t cl deg eqs r M' r' m') (e10 : r .x10 = S)
    (e11 : r .x11 = regs .x12) (hc : m'.getMem S = 18446744073709551615#64) :
    (Model.TM.sumcheck cl deg eqs).run t = none := by
  cases h : (Model.TM.sumcheck cl deg eqs).run t with
  | none => rfl
  | some q =>
    obtain ⟨⟨pt, c⟩, t2⟩ := q
    obtain ⟨⟨ptr, cap, hV, -⟩, -⟩ := sc_someF hQ e10 e11 h
    have e := hV.cap_eq
    rw [Runtime.VecHdrT.vecCap_eq] at e
    rw [e] at hc
    have := hV.cap_lt
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega

/-- **The run from the share** once the share and the sumcheck returned. -/
theorem after_run {l : Model.LayoutRust} {bc : Model.BytecodeRust} {v : V1} {tc t1 t2 : Model.TState} {share c : E}
    {pt : List E} (h1 : Model.TM.nextScalar.run tc = some (share, t1))
    (h2 : (Model.TM.sumcheck share 3 (List.replicate 4 none)).run t1 = some ((pt, c), t2)) :
    (fromShare l bc v).run tc = (afterSc l bc v share pt c).run t2 := by
  rw [fromShare_run, h1, Option.bind_some, h2, Option.bind_some]

/-- **The bytecode's sumcheck's static `eq_factors`** (`[None; 4]`): between the heap's end and `NEXT`'s address,
    and its twelve words in the static data. -/
def EqStatic (env : Env) (L : Link) : Prop :=
  InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
    DataRef.InData env [(L.d_c96_2ea9ab91, d_c96_2ea9ab91_words)]

/-- `n` `None`s at a static table of zero words (`Keccak.VerifyLayerW.optionsAt_nones`'s argument). -/
theorem nones_at {d : DataRef} {ws : List Word} {n : Nat} (hw : DataRef.Words env d ws) (hs : env.Static M)
    (hl : 3 * n ≤ ws.length) (hz : ∀ k < 3 * n, ws.getD k 0 = 0#64) (hn : (d.hi + d.lo).toNat + 24 * n < 2 ^ 64) :
    Sumcheck.OptionsAt M (d.hi + d.lo) (List.replicate n none) := by
  refine ⟨by simp only [List.length_replicate, Layouts.OptionE.byteSize]; omega, fun k hk ↦ ?_⟩
  simp only [List.length_replicate] at hk
  simp only [List.getElem_replicate, OptionEAt, Layouts.OptionE.byteSize, Layouts.OptionE.tagOffset,
    Layouts.OptionE.None.tag, BitVec.add_zero]
  have := hw.get hs (3 * k) (by omega)
  rw [show 8 * (3 * k) = 24 * k by omega] at this
  rw [this, ← List.getD_eq_getElem _ 0 (by omega), hz _ (by omega)]

/-- `EqStatic`'s slice, in any memory with the static data. -/
theorem eqs_at {L : Link} (h : EqStatic env L) (hs : env.Static M) :
    Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none) := by
  refine nones_at (h.2.words (List.mem_singleton_self _)) hs (by decide)
    (fun k hk => ?_) ?_
  · interval_cases k <;> rfl
  · have := h.1; unfold InStatic at this; simp only [Layouts.OptionE.byteSize] at this
    have := env.nextAddr.isLt; omega

/-- **The sumcheck's point** at its slot `S`, of length `4`: its elements at the slot's pointer, its buffer none or
    allocated. -/
theorem fresh_pt {M' m' : MachineState} {S : Word} {pt : List E}
    (h : Rv64mc.Spec.Multilinear.FreshVecE env M' m' S pt) (hl : vecLen m' S = 4#64) :
    pt.length = 4 ∧ EListAt m' (m'.getMem (S + 8#64)) (pt.map Model.limbs) ∧
      LiveE env m' (m'.getMem (S + 8#64)) (16 * pt.length) := by
  obtain ⟨ptr, cap, hV, hf⟩ := h
  have ep := hV.ptr_eq
  rw [Runtime.VecHdrT.vecPtr_eq] at ep
  rw [ep]
  have e := hV.len_eq
  rw [hl, List.length_map] at e
  have hle : pt.length ≤ cap := by simpa only [List.length_map] using hV.len_le
  have := hV.cap_lt
  have hn : pt.length = 4 := by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine ⟨hn, hV.elems, ?_⟩
  rcases hf with h0 | ⟨-, hf⟩
  · exact .inl (by omega)
  · right; unfold Env.Live; simp only [Layouts.E.byteSize] at hf; omega

/-- **After the bytecode's sumcheck, with values** (instruction 298): `BS1Inv`; the run from there (`afterSc` at the
    share, the sumcheck's point and claim), the transcript at `tc`, `MidV`, the share's limbs at `sp + 0x230`,
    `sp + 0x238`, the claim's at `sp + 0xb0`, `sp + 0xa8`, the point's four elements at `x19`. -/
def S1F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BS1Inv env ret top regs m R M ∧ ∃ v share pt c tc,
    a.G = (afterSc a.l a.bc v share pt c).run tc ∧ TrF env a regs M tc ∧ MidV env a top M v ∧
    M.getMem (top + 18446744073709551024#64) = (Model.limbs share).1 ∧
    M.getMem (top + 18446744073709551032#64) = (Model.limbs share).2 ∧
    M.getMem (top + 18446744073709550640#64) = (Model.limbs c).1 ∧
    M.getMem (top + 18446744073709550632#64) = (Model.limbs c).2 ∧
    pt.length = 4 ∧ EListAt M (R .x19) (pt.map Model.limbs) ∧ LiveE env M (R .x19) (16 * pt.length)

end Rv64mc.Proof.Bus.BusBalW.Mid
