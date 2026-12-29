module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Copy
public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Call

/-!
# `decode_hint`'s arm `AllocArm`: what its loop's edges share

The frame's `Vec` read by the walks (`load_vec`, `load4_vec`); a byte of the sizes' block, the
runtime's at the entry or not data memory there (`handed_byte`), so apart from every region of
the function's (`blk_apart`); the runtime and the hole across a leaf that writes the block
(`rt9`); `AllocArm`'s hint and block from the frame's `Vec` (`alloc_hint`); the edge into the
loop (`sz_next`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq inLim_ent inLim_not_got)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf vecBlock)
open ProverAsm.Model.End.Repr (VecBody elemAddr)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept)

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {c : Cut2} {ex : List (BitVec 64 × Nat)}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-! ## The frame's `Vec` -/

omit [Host] in
theorem vecA_add (m0 : MachineData) (o : Nat) :
    vecA m0 + BitVec.ofNat 64 o = rspOf m0 - BitVec.ofNat 64 frameSize + BitVec.ofNat 64 (32 + o) :=
  addr_add _ 32 o

/-- **A word of the frame's `Vec`** as a walk loads it. -/
theorem load_vec {E : Env} (hreg : E.regions = regs8 m0 ++ ex) {o : Nat} (j : Nat)
    (ho : o = 32 + 8 * j) :
    (Sym.load 0 o 8).eval E = BitVec.ofNat 64 (fieldOf E.mem0 (vecA m0) j) := by
  subst ho
  show E.load 0 (32 + 8 * j) 8 = _
  rw [Callees.load8, Env.base_eq (n := frameSize + 8) (by rw [hreg]; rfl)]
  unfold fieldOf
  rw [vecA_add]

/-- **A `u32` of the frame's `Vec`** as a walk loads it. -/
theorem load4_vec {E : Env} (hreg : E.regions = regs8 m0 ++ ex) {o' : Nat} (o : Nat)
    (ho : o' = 32 + o) :
    ((Sym.load 0 o' 4).eval E).toNat = wordOf E.mem0 (vecA m0 + BitVec.ofNat 64 o) 4 := by
  subst ho
  show (E.load 0 (32 + o) 4).toNat = _
  rw [load4, Env.base_eq (n := frameSize + 8) (by rw [hreg]; rfl), vecA_add, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (wordOf_lt_pow _ _ 4) (by decide))

omit [Host] in
/-- The `Vec`'s capacity from its two `u32`. -/
theorem cap_halves (d : DataMem) (m0 : MachineData) :
    wordOf d (vecA m0 + BitVec.ofNat 64 0) 4 % 2 ^ 32 +
      wordOf d (vecA m0 + BitVec.ofNat 64 4) 4 % 2 ^ 32 * 2 ^ 32 = fieldOf d (vecA m0) 0 := by
  have h := u64_split d (vecA m0) 0
  unfold u64At u32At at h
  have e : ∀ x : Nat, x < 256 ^ 4 → x % 2 ^ 32 = x := fun x hx ↦ Nat.mod_eq_of_lt hx
  unfold fieldOf
  rw [e _ (wordOf_lt_pow _ _ 4), e _ (wordOf_lt_pow _ _ 4)]
  simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
  exact h.symm

/-! ## The sizes' block -/

omit [Host] in
/-- **A byte of a block handed out from the entry**: the runtime's at the entry or not data
memory there. -/
theorem handed_byte {Sx : Nat} {σ1 : RtState} {d : MachineData} {q : BitVec 64} {n : Nat}
    (hH : Handed Sx σ0 σ1 (fun _ ↦ False) m0 d q n) {a : BitVec 64} (ha : InRange q n a) :
    σ0.own a ∨ Unm m0 a := by
  obtain ⟨i, hi, rfl⟩ := Callees.inRange_exists' hH.2.1 ha
  rcases (hH.2.2 i hi).1 with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

omit [Host] in
/-- Such a byte is none of the function's bytes at the entry. -/
theorem not_ent_of {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) (he : Ent σ0 S frameSize m0 [] a) :
    False :=
  Callees.not_ent (h.elim .inl fun h ↦ .inr (.inl h)) he

omit [Host] in
/-- **A part of the block is apart from a range of the function's bytes.** -/
theorem blk_apart {Sx : Nat} {σ1 : RtState} {d : MachineData} {q : BitVec 64} {n : Nat}
    (hH : Handed Sx σ0 σ1 (fun _ ↦ False) m0 d q n) {o m : Nat} (hom : o + m ≤ n) (hm : 0 < m)
    {y : BitVec 64 × Nat} (hy : NoWrap y.1 y.2) (hy0 : 0 < y.2)
    (hent : ∀ i < y.2, Ent σ0 S frameSize m0 [] (y.1 + BitVec.ofNat 64 i)) :
    Apart (q + BitVec.ofNat 64 o) m y.1 y.2 := by
  refine Callees.apart_of_disj hy hm hy0 fun i hi hin ↦ ?_
  obtain ⟨j, hj, he⟩ := Callees.inRange_exists' hy hin
  have hnw := hH.2.1
  unfold NoWrap at hnw
  have hq : InRange q n (q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    rw [addr_add]
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [he] at hq
  exact not_ent_of (handed_byte hH hq) (hent j hj)

omit [Host] in
/-- **Region `9` is in the block**: `4` bytes at `q + 4 i`, `i < n`. -/
theorem inLim9 {E : Env} {q : BitVec 64} {i n : Nat}
    (hr : E.regions[9]? = some (q + BitVec.ofNat 64 (4 * i), 4)) (hi : i < n)
    (hnw : NoWrap q (4 * n)) {a : BitVec 64} (h : InLim E [(9, 0, 4)] a) : InRange q (4 * n) a := by
  obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hx
  subst hx
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  unfold NoWrap at hnw
  simp only at h1 h2
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  exact (inRange_nat hnw).mpr ⟨by omega, by omega⟩

/-- **The runtime and the hole across a leaf** whose writes lie in the frame, `out` and a live
block. -/
theorem rt9 (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hwl : writesWithin Sy (lim ++ [(9, 0, 4)]) = true)
    (hL : lim.all (okq frameSize objs [1]) = true) {σ1 : RtState} (hrt : RtH rt σ0 m0 σ1 st.data)
    {q : BitVec 64} {n : Nat} (hlive : (q, n) ∈ σ1.live) (hnw : NoWrap q n)
    (h9 : ∀ a, InLim (c.envAt k g st.data) [(9, 0, 4)] a → InRange q n a) :
    RtH rt σ0 m0 σ1 st'.data := by
  have hpf := pre_fpre hpre
  have he' : ({ c.envAt k g st.data with regions := frameRs frameSize objs m0 } : Env).regions =
      frameRs frameSize objs m0 := rfl
  have hso := hm.sameOutside_within hA.wf hwl
  have hW : ∀ a, InLim (c.envAt k g st.data) (lim ++ [(9, 0, 4)]) a → ¬ σ1.own a := by
    intro a h ha
    rcases inLim_append.mp h with h | h
    · exact Callees.not_ent (hrt.1.2.2.2 a ha)
        (inLim_ent hpf (Callees.oldOk_nil S objs m0) hS he' hL (inLim_frame hreg (by decide) hL h))
    · obtain ⟨j, hj, rfl⟩ := Callees.inRange_exists' hnw (h9 a h)
      exact hrt.1.2.1.1 _ hlive j hj ha
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8,
      ¬ InLim (c.envAt k g st.data) (lim ++ [(9, 0, 4)]) (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi h
    rcases inLim_append.mp h with h | h
    · exact inLim_not_got hpf hS he' hL l hl i hi (inLim_frame hreg (by decide) hL h)
    · exact hrt.1.2.2.1.1.2.1 _ hlive l hl i hi (h9 _ h)
  exact ⟨⟨rt.inv_frame σ1 _ _ hrt.1.1 fun a ha ↦ hso a fun hw ↦ hW a hw ha,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.1.2.1 (hm.kept_ro hA.wf),
    ⟨ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.1.2.2.1.1 hso hgot, hrt.1.2.2.1.2⟩, hrt.1.2.2.2⟩,
    Callees.hole_match hrt.2 hA.wf rfl hm⟩

/-! ## `AllocArm`'s hint -/

omit [Host] in
/-- **`AllocArm`'s hint** in the words `f` with the `Vec` `(n, q, n)` of the first `n` sizes: its
`u32`s in the block of `4 n` bytes at `q`, handed out and live. -/
theorem alloc_hint {Sx : Nat} {σ1 : RtState} {d : MachineData} {f : Flds} {n q : Nat}
    (ht : f.tag = 4) (h4 : f.u4 = w m0 2) (h8 : f.u8 = w m0 3) (h16 : f.w16 = n) (h24 : f.w24 = q)
    (h32 : f.w32 = n) (hn : n ≤ arms.length) (hlt : 4 * n + 4 ≤ 2 ^ 63) (hq : q ≠ 0)
    (hq64 : q < 2 ^ 64) (hq4 : q % 4 = 0)
    (hblk : n ≠ 0 → Handed Sx σ0 σ1 (fun _ ↦ False) m0 d (BitVec.ofNat 64 q) (4 * n) ∧
      σ1.live = (BitVec.ofNat 64 q, 4 * n) :: σ0.live)
    (hnil : n = 0 → σ1.live = σ0.live)
    (hel : ∀ j < n, u32At d.dmem (BitVec.ofNat 64 q) (4 * j) = arms.getD j 0) :
    HintAt f d.dmem (.allocArm (w m0 2) (w m0 3) (arms.take n)) ∧ BlkOk Sx σ0 σ1 m0 d f := by
  have hlen : (arms.take n).length = n := by rw [List.length_take]; omega
  have hb : blkOf f = vecBlock 4 n q := by simp only [blkOf, ht, h16, h24]
  refine ⟨⟨ht, h4, h8, by rw [h32, hlen], by rw [h16, hlen],
    by rw [h16]; omega, by rw [h24]; exact hq, by rw [h24]; exact hq4, fun j hj ↦ ?_⟩, ?_⟩
  · rw [hlen] at hj
    obtain ⟨hH, -⟩ := hblk (by omega)
    have he : elemAddr f.w24 4 j = BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * j) := by
      rw [h24]; rfl
    rw [he]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [addr_add]; exact hH.1 _ (by omega)
    · show u32At d.dmem (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * j)) 0 = _
      unfold u32At
      rw [BitVec.add_zero, List.getElem_take]
      have := hel j (by omega)
      unfold u32At at this
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [BlkOk, hb]
    by_cases hn0 : n = 0
    · have : vecBlock 4 n q = [] := by unfold vecBlock; simp [hn0]
      rw [this]
      exact ⟨hnil hn0, fun b hb ↦ absurd hb (List.not_mem_nil)⟩
    · have : vecBlock 4 n q = [(BitVec.ofNat 64 q, 4 * n)] := by
        unfold vecBlock; simp only [hn0, ↓reduceIte]
      rw [this]
      obtain ⟨hH, hlv⟩ := hblk hn0
      refine ⟨hlv, fun b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hH, ofNat_ne0 hq hq64, by omega⟩

end

end

end ProverX64V3Clmul.Shim.DecodeHint
