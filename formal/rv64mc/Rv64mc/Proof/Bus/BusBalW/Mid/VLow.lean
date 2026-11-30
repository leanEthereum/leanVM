/-
  Rv64mc.Proof.Bus.BusBalW.Mid.VLow

  `Side.VLow` at the side loop's head (instruction 477), `W` the `NEXT` of the memory `Mw` at instruction 409
  (`vlow_of`): what `SVals` and the transcript read lies below `NEXT` at `Mw` (the heap, `HeapKept Mw X`), in the frame
  words `Kp` keeps from `Mw` and `BKeep` from the loop's head, at or above `top`, or in the static data (the count
  side's weights `[ONE]`, `WStatic`). The sides' records' words the part stores are given at the loop's head
  (`RecV`).

  ## Main definitions

  * `WStatic`, `RecV`

  ## Main results

  * `rget`, `elist_keepK`, `plW_keepK`, `blv_keepK`, `vlow_of`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Fw2

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM HK FR RW BLA BKeep)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl d_c16_4cbbd8ca_words)

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m Mw M X : MachineState}

/-- **The count side's static weights** (`[ONE]`): in `[heapEnd, staticHi)`, its two words in the static data. -/
def WStatic (env : Env) (L : Link) : Prop :=
  (env.heapEnd.toNat ≤ (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo).toNat ∧
    (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo).toNat + 16 ≤ env.staticHi.toNat) ∧
    DataRef.InData env [(L.d_c16_4cbbd8ca, d_c16_4cbbd8ca_words)]

/-- **The sides' records' words the part stores**, at `M`: sides 0 and 1's weights (`Mw`'s) and `beta`, side 2's
    weights (`d`, one) and `beta` (zero), its fingerprints empty. -/
def RecV (top : Word) (Mw M : MachineState) (v : V1) (d : Word) : Prop :=
  (∀ j, j < 2 → RW top j 48 M = vecPtr Mw (top + 18446744073709550920#64) ∧
    RW top j 56 M = vecLen Mw (top + 18446744073709550920#64) ∧ RW top j 64 M = (Model.limbs v.beta).1 ∧
    RW top j 72 M = (Model.limbs v.beta).2) ∧
  RW top 2 48 M = d ∧ RW top 2 56 M = 1#64 ∧ RW top 2 64 M = 0#64 ∧ RW top 2 72 M = 0#64 ∧
  vecLen M (top + 18446744073709551352#64) = 0#64

/-- A frame word `top + c` in `[top - A, top - B)`, by `decide` on `c`. -/
theorem rget {A B : Nat} {Y : MachineState}
    (hf : ∀ x : Word, top.toNat - A ≤ x.toNat → x.toNat < top.toNat - B → X.getMem x = Y.getMem x)
    (ht : 1152 ≤ top.toNat) {c : Word} (hA : A ≤ 1152) (h1 : 2 ^ 64 - A ≤ c.toNat) (h2 : c.toNat < 2 ^ 64 - B) :
    X.getMem (top + c) = Y.getMem (top + c) := by
  have e := top_sub ht (c := c) (by omega)
  exact hf _ (by rw [e]; omega) (by rw [e]; omega)

/-- `E`s kept with their buffer, none or allocated. -/
theorem elist_keepK {q : Word} {xs : List E} (h : EListAt Mw q (xs.map Model.limbs))
    (hl : LiveE env Mw q (16 * xs.length)) (hK : HeapKept env Mw X) : EListAt X q (xs.map Model.limbs) := by
  rcases hl with h0 | hl
  · have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨h.1, fun k hk => absurd hk (by simp)⟩
  · exact keepEList hK h (by simpa only [List.length_map, Layouts.E.byteSize] using hl)

/-- Placements kept with their buffer, none or allocated. -/
theorem plW_keepK {q : Word} {ps : List Model.PlacementRust} (h : PlW Mw q ps) (hl : LiveE env Mw q (16 * ps.length))
    (hK : HeapKept env Mw X) : PlW X q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have kq : Keeps Mw X q (16 * ps.length) := by
    rcases hl with h0 | hl
    · intro b hb; unfold InRange at hb; omega
    · exact hK.keeps hl
  have h0 := h.1
  obtain ⟨h1, h2⟩ := h.2 j hj
  have e1 : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * j + 8)).toNat = q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  exact ⟨by rw [kq _ ⟨by omega, by omega⟩]; exact h1, by rw [kq _ ⟨by omega, by omega⟩]; exact h2⟩

set_option hygiene false in
/-- A bus layout's header word kept: normalized to `top + c`, then `rget`. -/
local macro "bw" : tactic => `(tactic| (
  (try simp only [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, BLA, Nat.reduceMul, BitVec.add_assoc,
    BitVec.reduceAdd]) <;> exact rget hf ht (by decide) (by decide) (by decide)))

/-- **Side `j`'s bus layout kept**, its header in `[top - 864, top - 512)`, its buffers none or allocated. -/
theorem blv_keepK {j : Nat} (hj : j < 3) {lay : Model.BusLayoutRust} (h : BLV Mw top j lay)
    (h1 : LiveE env Mw (vecPtr Mw (BLA top j)) (16 * lay.framework.length))
    (h2 : LiveE env Mw (vecPtr Mw (BLA top j + 24#64)) (16 * lay.tables.length)) (hK : HeapKept env Mw X)
    (hf : ∀ x : Word, top.toNat - 864 ≤ x.toNat → x.toNat < top.toNat - 512 → X.getMem x = Mw.getMem x)
    (ht : 1152 ≤ top.toNat) : BLV X top j lay := by
  have ep : vecPtr X (BLA top j) = vecPtr Mw (BLA top j) := by
    match j, hj with
    | 0, _ => bw
    | 1, _ => bw
    | 2, _ => bw
  have eq : vecPtr X (BLA top j + 24#64) = vecPtr Mw (BLA top j + 24#64) := by
    match j, hj with
    | 0, _ => bw
    | 1, _ => bw
    | 2, _ => bw
  have el : vecLen X (BLA top j) = vecLen Mw (BLA top j) := by
    match j, hj with
    | 0, _ => bw
    | 1, _ => bw
    | 2, _ => bw
  have e40 : X.getMem (BLA top j + 40#64) = Mw.getMem (BLA top j + 40#64) := by
    match j, hj with
    | 0, _ => bw
    | 1, _ => bw
    | 2, _ => bw
  obtain ⟨p1, p2, l1, l2⟩ := h
  exact ⟨by rw [ep]; exact plW_keepK p1 h1 hK, by rw [eq]; exact plW_keepK p2 h2 hK, by rw [el]; exact l1,
    by rw [e40]; exact l2⟩

/-- A vector of `E`s read as a slice, its header kept. -/
theorem slice_of_evec {A : Word} {xs : List E} (h : Spec.Bus.EVecAt env Mw A xs) (hK : HeapKept env Mw X)
    (h8 : X.getMem (A + 8#64) = Mw.getMem (A + 8#64)) (h16 : X.getMem (A + 16#64) = Mw.getMem (A + 16#64)) :
    SliceArgs EListAt X (vecPtr X A) (vecLen X A) (xs.map Model.limbs) := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  have ep : vecPtr X A = ptr := by rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq, hv.ptr_eq]
  have el : vecLen X A = BitVec.ofNat 64 (xs.map Model.limbs).length := by
    rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq, hv.len_eq]
  rw [ep, el]
  exact ⟨rfl, keepEList hK hv.elems (by simpa only [List.length_map] using hl)⟩

set_option hygiene false in
/-- A frame word of `X` read as `Mw`'s, by `rget` on one of the ranges. -/
local macro "fg" : tactic => `(tactic| (
  (try simp only [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd]) <;>
  first
    | exact rget f1 ht (by decide) (by decide) (by decide)
    | exact rget f2 ht (by decide) (by decide) (by decide)
    | exact rget f3 ht (by decide) (by decide) (by decide)
    | exact rget f4 ht (by decide) (by decide) (by decide)
    | exact rget f5 ht (by decide) (by decide) (by decide)))

set_option hygiene false in
/-- A record word of `X` read as `M`'s. -/
local macro "fm" : tactic => `(tactic| (
  simp only [RW, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] <;>
  exact rget fr ht (by decide) (by decide) (by decide)))

/-- **`VLow` at the side loop's head**, `W` the `NEXT` of `Mw`. -/
theorem vlow_of {L : Link} {v : V1} {bcp pushF pullF : List E} {tc : Model.TState} (hWS : WStatic env L)
    (hA : PreA env a regs m) (h2 : regs .x2 = top) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hW : WV env a ret top regs m v bcp pushF pullF tc Mw)
    (hK : Kp env top Mw M) (hR : RecV top Mw M v (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo)) :
    Side.VLow env a regs top (env.next Mw) M v bcp (sidePs a.l v.weights v.beta pushF pullF) tc := by
  intro X hn hw hk ht' hs
  have ht : 1152 ≤ top.toNat := by omega
  obtain ⟨hB, ⟨hT, hpf⟩, hMV, hbcp, hp0, hp1⟩ := hW
  obtain ⟨kH, kA, kn, k1, k2, k3, k4, k5⟩ := hK
  obtain ⟨b1, b2, b3, b4⟩ := hk
  have hKX : HeapKept env Mw X := ⟨Nat.le_trans kn hn, fun b hb => (hw b hb).trans (kH b hb)⟩
  have f1 : ∀ x : Word, top.toNat - 992 ≤ x.toNat → x.toNat < top.toNat - 984 → X.getMem x = Mw.getMem x :=
    fun x h1 h2 => (b1 x h1 h2).trans (k1 x h1 h2)
  have f2 : ∀ x : Word, top.toNat - 936 ≤ x.toNat → x.toNat < top.toNat - 904 → X.getMem x = Mw.getMem x :=
    fun x h1 h2 => (b2 x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1) h2).trans
      (k2 x h1 (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _)))
  have f3 : ∀ x : Word, top.toNat - 864 ≤ x.toNat → x.toNat < top.toNat - 512 → X.getMem x = Mw.getMem x :=
    fun x h1 h2 => (b3 x h1 h2).trans (k3 x h1 h2)
  have f4 : ∀ x : Word, top.toNat - 424 ≤ x.toNat → x.toNat < top.toNat - 400 → X.getMem x = Mw.getMem x :=
    fun x h1 h2 => (b4 x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
      (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))).trans (k4 x h1 h2)
  have f5 : ∀ x : Word, top.toNat - 344 ≤ x.toNat → x.toNat < top.toNat - 320 → X.getMem x = Mw.getMem x :=
    fun x h1 h2 => (b4 x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
      (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by decide) _))).trans (k5 x h1 h2)
  have fr : ∀ x : Word, top.toNat - 488 ≤ x.toNat → x.toNat < top.toNat - 184 → X.getMem x = M.getMem x := b4
  refine ⟨⟨tr_kv hA h2 hC (by omega) hB hT (Nat.le_trans kn hn) fun b hb =>
    hb.elim (fun h => hKX.2 b h) (fun h => (ht' b h).trans (kA b h)), hpf⟩, ?_⟩
  obtain ⟨⟨hw1, -, -, ⟨⟨pl, pE⟩, pL, ⟨tl, tE⟩⟩, -⟩, hcl, -, -, -, -, hbl, lw, ltv, -, lbl⟩ := hMV
  have xp : X.getMem (top + 18446744073709550704#64) = Mw.getMem (top + 18446744073709550704#64) := by fg
  have xl : X.getMem (top + 18446744073709550696#64) = Mw.getMem (top + 18446744073709550696#64) := by fg
  have xt : X.getMem (top + 18446744073709550688#64) = Mw.getMem (top + 18446744073709550688#64) := by fg
  have xtl : X.getMem (top + 18446744073709550624#64) = Mw.getMem (top + 18446744073709550624#64) := by fg
  obtain ⟨wl, wE⟩ := hw1
  obtain ⟨hR01, d48, d56, d64, d72, d0⟩ := hR
  have hws : ∀ j, j < 2 → SliceArgs EListAt X (RW top j 48 X) (RW top j 56 X) (v.weights.map Model.limbs) ∧
      RW top j 64 X = (Model.limbs v.beta).1 ∧ RW top j 72 X = (Model.limbs v.beta).2 := by
    intro j hj
    obtain ⟨r48, r56, r64, r72⟩ := hR01 j hj
    have e : ∀ c, c ≤ 72 → RW top j c X = RW top j c M := fun c hc => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have e1 : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 0 + c)).toNat = top.toNat - 424 + c := by
          rw [Nat.mul_zero, Nat.zero_add, BitVec.add_assoc]
          have := top_sub ht (c := 18446744073709551192#64 + BitVec.ofNat 64 c) (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        exact fr _ (by rw [e1]; omega) (by rw [e1]; omega)
      · have e1 : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 1 + c)).toNat = top.toNat - 344 + c := by
          rw [BitVec.add_assoc]
          have := top_sub ht (c := 18446744073709551192#64 + BitVec.ofNat 64 (80 * 1 + c)) (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        exact fr _ (by rw [e1]; omega) (by rw [e1]; omega)
    rw [e 48 (by decide), e 56 (by decide), e 64 (by decide), e 72 (by decide), r48, r56, r64, r72]
    exact ⟨⟨wl, elist_keepK wE lw hKX⟩, rfl, rfl⟩
  refine ⟨⟨⟨by rw [xl]; exact pl, by rw [xp]; exact keepEList hKX pE (by simpa only [List.length_map] using pL)⟩,
    by rw [xp]; exact hKX.live pL, ⟨by rw [xtl]; exact tl, by rw [xt]; exact elist_keepK tE ltv hKX⟩⟩,
    fun j hj => ?_, Tail.lvec_mv hKX hcl (by fg) (by fg) (by fg) fun _ hlp hA' k hk' =>
      Tail.claim_keep hKX (hA' k hk') (ArrayAt.live_elem hlp hk'),
    evec_kv hbcp hKX (by fg) (by fg) (by fg)⟩
  have hj3 : j < 3 := by simpa only [sidePs_length] using hj
  have hlay := sidePs_layout a.l v.weights v.beta pushF pullF j hj
  obtain ⟨q1, q2, q3, q4⟩ := blv_keepK hj3 (hbl j hj3) (lbl j hj3).1 (lbl j hj3).2 hKX f3 ht
  rw [hlay]
  refine ⟨?_, ?_, ?_, ?_, q1, q2, q3, q4⟩
  · match j, hj3 with
    | 0, _ =>
      rw [show top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * 0) = top + 18446744073709551192#64 from
        BitVec.add_zero _]
      exact slice_of_evec hp0 hKX (by fg) (by fg)
    | 1, _ =>
      simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]
      exact slice_of_evec hp1 hKX (by fg) (by fg)
    | 2, _ =>
      simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]
      have el : vecLen X (top + 18446744073709551352#64) = 0#64 := by
        rw [Runtime.VecHdrT.vecLen_eq, ← d0, Runtime.VecHdrT.vecLen_eq]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact rget fr ht (by decide) (by decide) (by decide)
      rw [el]
      change SliceArgs EListAt X _ _ (([] : List E).map Model.limbs)
      exact ⟨rfl, ⟨by simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _,
        fun k hk => absurd hk (by simp)⟩⟩
  · match j, hj3 with
    | 0, _ => exact (hws 0 (by decide)).1
    | 1, _ => exact (hws 1 (by decide)).1
    | 2, _ =>
      have r48 : RW top 2 48 X = L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo := by rw [← d48]; fm
      have r56 : RW top 2 56 X = 1#64 := by rw [← d56]; fm
      rw [r48, r56]
      change SliceArgs EListAt X _ _ ([(1 : E)].map Model.limbs)
      have hw := hWS.2.words (List.mem_singleton_self _)
      have w0 := hw.get hs 0 (by decide)
      have w1 := hw.get hs 1 (by decide)
      have hst := hWS.1
      have hl := env.layout
      have := env.nextAddr.isLt
      refine ⟨rfl, ⟨by simp only [List.length_map, List.length_cons, List.length_nil, Layouts.E.byteSize]; omega,
        fun k hk => ?_⟩⟩
      simp only [List.length_map, List.length_cons, List.length_nil] at hk
      rcases (by omega : k = 0) with rfl
      simp only [EAt, List.getElem_map, List.getElem_cons_zero, Model.limbs_one, Model.eOne, Layouts.E.c0,
        Layouts.E.c1, Layouts.E.byteSize, Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc]
      have w0' : X.getMem (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo) = 1#64 := by
        simpa [d_c16_4cbbd8ca_words] using w0
      have w1' : X.getMem (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo + 8#64) = 0#64 := by
        simpa [d_c16_4cbbd8ca_words] using w1
      exact ⟨w0', by rw [← BitVec.add_assoc]; exact w1'⟩
  · match j, hj3 with
    | 0, _ => exact (hws 0 (by decide)).2.1
    | 1, _ => exact (hws 1 (by decide)).2.1
    | 2, _ =>
      change RW top 2 64 X = (Model.limbs (0 : E)).1
      rw [Model.limbs_zero, show Model.eZero.1 = 0#64 from rfl, ← d64]; fm
  · match j, hj3 with
    | 0, _ => exact (hws 0 (by decide)).2.2
    | 1, _ => exact (hws 1 (by decide)).2.2
    | 2, _ =>
      change RW top 2 72 X = (Model.limbs (0 : E)).2
      rw [Model.limbs_zero, show Model.eZero.2 = 0#64 from rfl, ← d72]; fm

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.vlow_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.vlow_of
