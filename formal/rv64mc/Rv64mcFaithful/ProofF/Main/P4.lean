/-
  Rv64mcFaithful.ProofF.Main.P4

  **P4** (labels 400 to 413): from `X400`, the leftover test (`halt` at 400 on words left over: `InputStop`), the
  `Proof` stored at `sp + 0xb8` (401 to 406), and `walk(&mut slot, &bytecode, &public_input, &proof, true)` (413)
  under `WalkPre`; its post to `M4`, its stop to `MainStopC` (`HeapStop` at `decodeP` where `walkP ≤ verifyBound`,
  by `WalkFits`; `WalkStopAt` otherwise).

  ## Main results

  * `k400`: `K400` from `K414`, under `WalkFits`
-/

import Rv64mcFaithful.ProofF.Main.PCommon
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Bus.Obligations.NewLen
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Main.Cut
open Rv64mc.ProofF.Walk (WalkC WalkPre WalkPost walkP walkD walkFail)
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A `Vec` header over a buffer being filled**: `BufPre` at its full length in `M`, with the header's three words
`(len, ptr, len)` stored at `a` in `M'`, is `VecAtH` in `M'` of the elements mapped by `f`, where the blocks agree
and each element is kept where its bytes and its blocks agree (as `VecAtH.agree`). -/
theorem vecAtH_of_bufPre_map {α β : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop}
    {El' : MachineState → Word → β → List Hole → Prop} {f : α → β} {M M' : MachineState} {a ptr : Word}
    {xs : List α} {bs : List Hole} (h : BufPre sz El M ptr xs.length xs bs) (hsz : 0 < sz)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 xs.length)
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr)
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length)
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size))
    (hel : ∀ (p : Word) (x : α) (eb : List Hole), p.toNat + sz < 2 ^ 64 →
      Agree M M' (p.toNat / 8 * 8) (p.toNat + sz) → (∀ b ∈ eb, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) →
      El M p x eb → El' M' p (f x) eb) :
    VecAtH sz El' M' a (xs.map f) bs := by
  obtain ⟨buf, ebs, -, hlt, hw, hbuf, -, hebl, he, rfl⟩ := h
  refine ⟨xs.length, ptr, buf, ebs, hc, hp, by simpa using hl, by simp, hlt, hw, hbuf, by simpa using hebl,
    fun k hk hk' => ?_, rfl⟩
  simp only [List.length_map] at hk
  simp only [List.getElem_map]
  have hkc : sz * k + sz ≤ sz * xs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hpk : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_ofNat (by omega)
  refine hel _ _ _ (by omega) ?_ (fun b hb' => hb b (List.mem_append_right _
    (List.mem_flatten.2 ⟨_, List.getElem_mem hk', hb'⟩))) (he k hk hk')
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bl, rfl, ha, hs⟩
  · exact absurd h0 (by have := Nat.mul_le_mul_left sz (show 1 ≤ xs.length by omega); omega)
  · have := le_alignSize (sz * xs.length)
    refine (hb bl (by simp)).mono ?_ ?_ <;> rw [hpk] <;> omega

set_option rv_sym.heap true in
/-- **`X400` (label 400) is total** given `M4` (label 414) is: the leftover test, the `Proof` stored, `walk`. -/
theorem k400 (hO : Ok V L need) (hWF : WalkFits) (k : K414 V) : K400 V := by
  intro h b bbs bst bop nph acc lv r M hX
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nW, hwc, hnW⟩ := hO.callees.walk
  have hhalt := hO.callees.halt
  obtain ⟨pos, hleft, hpos, htr⟩ := hX.reader
  have h2 : r .x2 = V.sp := hX.hd.fr.sp
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hX.hd.fr.code
  have hst := hX.hd.fr.static
  have hR := And.intro h2 hleft
  have hw := hO.win
  unfold WinFacts at hw
  have hal := hO.sp_al
  have hlen := hX.hd.fr.len
  unfold maxDecodeWords at hlen
  have hdecOf : BitVec.ofNat 64 (V.words.length - pos) = 0#64 → decodeInput V.words = some (h.value acc) := by
    intro hc
    have e : V.words.length - pos = 0 := by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at e
      exact (Nat.mod_eq_of_lt (a := V.words.length - pos) (b := 2 ^ 64) (by omega)).symm.trans e
    rw [List.drop_eq_nil_of_le (by omega)] at htr
    exact Tracks.done_nil (Tracks.next htr rfl)
  have hspo : ∀ o, o < 416 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  let M1 : MachineState := ((((((M.setMem (V.sp + 184#64) (r .x25)).setMem (V.sp + 192#64) (r .x22)).setMem
      (V.sp + 200#64) (r .x24)).setMem (V.sp + 208#64) (r .x27)).setMem (V.sp + 216#64) (r .x8)).setMem
      (V.sp + 224#64) (r .x21))
  let W1 : Word → Prop := fun a => V.sp.toNat + 184 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 232
  have hf1 : FrameW W1 M M1 := by
    refine ((((((FrameW.refl W1 M).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_ <;>
      show _ ∧ _ <;> rw [hspo _ (by decide)] <;> omega
  have hbbH : ∀ x ∈ bbs, InHeapB V.env x := fun x hx => hX.heap.heap x (by simp [hx])
  have hslo : V.env.stackLimit.toNat ≤ V.sp.toNat := by omega
  have hH1 := HeapM.keep hX.heap hf1 fun a ha =>
    ⟨.inr (by have := ha.1; omega), .inl (.inr (by have := ha.1; omega))⟩
  obtain ⟨τ, hHP, hτ⟩ := hH1.budget
  have hagB : ∀ x ∈ bbs ++ bst ++ bop, Agree M M1 (x.addr / 8 * 8) (x.addr + x.size) :=
    fun x hx => Agree.of_frame hf1 fun y _ h2 hy => by
      have := hX.heap.heap x hx
      unfold InHeapB at this
      have := hy.1
      omega
  have gM : M1.getMem (V.sp + 184#64) = r .x25 ∧
      M1.getMem (V.sp + 192#64) = r .x22 ∧
      M1.getMem (V.sp + 200#64) = r .x24 ∧
      M1.getMem (V.sp + 208#64) = r .x27 ∧
      M1.getMem (V.sp + 216#64) = r .x8 ∧
      M1.getMem (V.sp + 224#64) = r .x21 := by
    simp [M1, MachineState.getMem, MachineState.setMem]
  have hd1 := hO.hd_keep hX.hd hbbH hf1 (fun a ha => ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx hm => by
    have := hbbH x hx
    unfold InHeapB at this
    unfold Hole.Mem Hole.stop at hm
    omega⟩) rfl rfl rfl
  have hPf : ProofAtH V.env M1 (V.sp + 184#64)
      (h.value acc).2.2 (bst ++ bop) := by
    have hs := hX.stream
    have hob := hX.outer
    rw [← hX.idx.1] at hob
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gM
    have hsub : ∀ x ∈ bst ++ bop, x ∈ bbs ++ bst ++ bop := fun x hx => by
      rw [List.append_assoc]; exact List.mem_append_right _ hx
    refine ⟨by rw [hspo _ (by decide)]; simp only [GenF.Layouts.Proof.byteSize]; omega,
      by rw [hspo _ (by decide)]; omega, ⟨bst, bop, ?_, ?_, rfl⟩,
      fun x hx => hX.heap.heap x (hsub x hx),
      hX.heap.nodup.sublist (by rw [List.append_assoc]; exact List.sublist_append_right _ _)⟩
    · show VecAtH _ (fun M a x eb => EAtH M a x ∧ eb = []) _ _ _ _
      refine vecAtH_of_bufPre_map (f := Model.limbs) hs.2.2 (by decide) ?_ ?_ ?_
        (fun x hx => hagB x (hsub x (List.mem_append_left _ hx))) ?_
      · rw [show V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.stream + BitVec.ofNat 64 GenF.Layouts.Vec.cap =
          V.sp + 184#64 by simp [GenF.Layouts.Proof.stream, GenF.Layouts.Vec.cap], g1, hs.2.1, hs.1]; rfl
      · rw [show V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.stream + BitVec.ofNat 64 GenF.Layouts.Vec.ptr =
          V.sp + 192#64 by simp only [GenF.Layouts.Proof.stream, GenF.Layouts.Vec.ptr]; bv_omega, g2]
      · rw [show V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.stream + BitVec.ofNat 64 GenF.Layouts.Vec.len =
          V.sp + 200#64 by simp only [GenF.Layouts.Proof.stream, GenF.Layouts.Vec.len]; bv_omega, g3, hs.1]; rfl
      · intro p _ _ h1 h2 _ he
        refine ⟨?_, he.2⟩
        have he1 := he.1
        simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he1 h1 h2 ⊢
        exact ⟨(h2 _ (by rw [toNat_add_ofNat (by omega)]; omega)
            (by rw [toNat_add_ofNat (by omega)]; omega)).trans he1.1,
          (h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).trans he1.2⟩
    · have := vecAtH_of_bufPre_map (f := id) (a := V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings)
        (El' := PhaseAtH) (M' := M1) hob (by decide) ?_ ?_ ?_
        (fun x hx => hagB x (hsub x (List.mem_append_right _ hx))) ?_
      · rwa [List.map_id] at this
      · rw [show V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings +
          BitVec.ofNat 64 GenF.Layouts.Vec.cap = V.sp + 208#64 by
            simp only [GenF.Layouts.Proof.merkle_openings, GenF.Layouts.Vec.cap]; bv_omega, g4, hX.idx.2.2, hX.idx.1]
      · rw [show V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings +
          BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sp + 216#64 by
            simp only [GenF.Layouts.Proof.merkle_openings, GenF.Layouts.Vec.ptr]; bv_omega, g5]
      · rw [show V.sp + 184#64 + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings +
          BitVec.ofNat 64 GenF.Layouts.Vec.len = V.sp + 224#64 by
            simp only [GenF.Layouts.Proof.merkle_openings, GenF.Layouts.Vec.len]; bv_omega, g6, hX.idx.2.1, hX.idx.1]
      · intro p _ _ h1 h2 h3 he
        simp only [GenF.Layouts.Vec.byteSize] at h1 h2
        refine PhaseAtH.agree he ?_ ?_ ?_ h3 <;>
          simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] <;>
          exact h2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [828] with [hL, hnW] using [hwc b (Model.digestBits h.publicInput) (h.value acc).2.2 bbs
    (bst ++ bop) lv [] τ, hhalt]
  · intro fr st r' m' h10 hacc
    have hlt : pos < V.words.length := by
      by_contra hn
      exact hc (by rw [show V.words.length - pos = 0 by omega])
    refine hO.stop_input ?_ h10 hacc
    have ht := Tracks.next htr (s' := .done (h.value acc)) rfl
    rw [drop_cons hlt] at ht
    exact Tracks.done_cons ht
  · exact hd1.bytecode.2
  · exact Bus.Obligations.newRust_len_lt hX.hd.bytecode.1
  · exact hd1.pub
  · have := hX.heap.nodup
    rwa [List.append_assoc] at this
  · intro x hx
    rw [← List.append_assoc] at hx
    exact ⟨hX.heap.perm.mem_iff.2 hx, hX.heap.heap x hx⟩
  · exact hHP
  · rintro fr st r' m' ⟨h10, hwk⟩ hacc
    have hdec := hdecOf hc
    have hnew := hX.hd.bytecode.1
    by_cases hv : verifyBound < walkP b (Model.digestBits h.publicInput) (h.value acc).2.2
    · exact hO.hstop fr st r' m' (.inr ⟨h10, h.bytecode, h.publicInput, _, b, hdec, hnew, .inr hv⟩) hacc
    rcases hwk with hwk | hwk
    · refine hO.stop_heap ?_ h10 hacc
      have := hWF V.words h acc b hdec hnew
      rw [← hX.idx.1] at hτ
      unfold Room at hwk ⊢
      omega
    · exact hO.hstop fr st r' m' (.inr ⟨h10, h.bytecode, h.publicInput, _, b, hdec, hnew, .inl hwk⟩) hacc
  · rw [Tactic.rf_set_x1] at hret2_14 hret2_16
    obtain ⟨h', live', hA', -, hnf, hres⟩ := hret2_16
    have hdec := hdecOf hc
    let W2 : Word → Prop := fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + 232 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 312) ∨
      (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
      (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top ∧ ¬ Prot lv [] a.toNat)
    have hF2 : FrameW W2 M1 m2 := by
      intro a ha
      refine hret2_14 a fun hw' => ha ?_
      unfold HeapW MayWriteH Walk.WalkOut at hw'
      simp only [Tactic.rf_get_x2, Tactic.rf_get_x10, GenF.Layouts.ResultSummary.byteSize] at hw'
      rw [hspo 232 (by decide)] at hw'
      rcases hw' with hw' | hw' | hw' | hw'
      · exact .inl hw'
      · exact .inr (.inl hw')
      · exact .inr (.inr (.inl hw'))
      · exact .inr (.inr (.inr hw'))
    have hnotW : ∀ a : Word, V.sp.toNat ≤ a.toNat → a.toNat < V.sp.toNat + 232 → ¬ W2 a := by
      intro a h1 h2 hw'
      rcases hw' with hw' | hw' | hw' | hw' <;> omega
    have hlvP : ∀ x ∈ bbs ++ bst ++ bop, ∀ a : Nat, x.Mem a → Prot lv [] a := fun x hx a hm =>
      ⟨x, hX.heap.perm.mem_iff.2 hx, List.not_mem_nil, hm⟩
    have hWk : ∀ a : Word, W2 a → MW V a ∧
        ¬ (V.sp.toNat + 0x58 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xb8) ∧ ∀ x ∈ bbs, ¬ x.Mem a.toNat := by
      intro a ha
      rcases ha with ha | ha | ha | ⟨h1, h2, hpr⟩
      · exact ⟨.inl ⟨ha.1, by omega⟩, by omega, fun x hx hm => by
          have := hbbH x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩
      · exact ⟨.inl ⟨by omega, by omega⟩, by omega, fun x hx hm => by
          have := hbbH x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩
      · exact ⟨.inr (.inl ha), by omega, fun x hx hm => by
          have := hbbH x hx; unfold InHeapB at this; unfold Hole.Mem Hole.stop at hm; omega⟩
      · exact ⟨.inr (.inr ⟨h1, h2⟩), by omega, fun x hx hm =>
          hpr (hlvP x (List.mem_append_left _ (List.mem_append_left _ hx)) _ hm)⟩
    have hPf2 : ProofAtH V.env m2 (V.sp + 184#64) (h.value acc).2.2 (bst ++ bop) := by
      refine hPf.keep hF2 (fun x h1 h2 => hnotW x ?_ ?_) fun x hx y h1 h2 hw' => ?_
      · rw [hspo _ (by decide)] at h1; omega
      · rw [hspo _ (by decide)] at h2; simpa only [GenF.Layouts.Proof.byteSize] using h2
      · have hx' : x ∈ bbs ++ bst ++ bop := by rw [List.append_assoc]; exact List.mem_append_right _ hx
        have := hX.heap.heap x hx'
        unfold InHeapB at this
        rcases hw' with hw' | hw' | hw' | ⟨-, -, hpr⟩
        · omega
        · omega
        · omega
        · exact hpr (hlvP x hx' _ ⟨by omega, by unfold Hole.stop; omega⟩)
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := gM
    have hk2 : ∀ o, o < 232 → 184 ≤ o →
        m2.getMem (V.sp + BitVec.ofNat 64 o) = M1.getMem (V.sp + BitVec.ofNat 64 o) :=
      fun o h1 h2 => hF2 _ (hnotW _ (by rw [hspo _ (by omega)]; omega) (by rw [hspo _ (by omega)]; omega))
    have hd2 := hO.hd_keep (regs' := r) hd1 hbbH hF2 hWk hret2_17 rfl rfl
    have hlvN : lv.Nodup := hX.heap.perm.nodup_iff.2 hX.heap.nodup
    refine k h.bytecode h.publicInput (h.value acc).2.2 b bbs (bst ++ bop) live' _ m2
      ⟨⟨?_, hdec, ?_, ?_⟩, ⟨hPf2, ?_, ?_, ?_, ?_, ?_, ?_⟩, hnf, ?_⟩
    · refine (hO.hd_keep hd1 hbbH hF2 hWk hret2_17 ?_ ?_).fr
      · exact h2.symm
      · rfl
    · exact hd2.bytecode
    · exact hd2.pub
    · exact g1.symm.trans (hk2 184 (by decide) (by decide)).symm
    · exact g2.symm.trans (hk2 192 (by decide) (by decide)).symm
    · exact g3.symm.trans (hk2 200 (by decide) (by decide)).symm
    · exact g4.symm.trans (hk2 208 (by decide) (by decide)).symm
    · exact g5.symm.trans (hk2 216 (by decide) (by decide)).symm
    · exact g6.symm.trans (hk2 224 (by decide) (by decide)).symm
    · revert hres
      cases Model.verifyExecutionRust b (Model.digestBits h.publicInput) (h.value acc).2.2 with
      | some sm =>
        rintro ⟨bufs, hperm, hbn, hbnd, hsum⟩
        have hP : (bufs ++ lv).Perm (bufs ++ bbs ++ (bst ++ bop)) := by
          have := hX.heap.perm.append_left bufs
          simpa only [List.append_assoc] using this
        refine ⟨bufs, hsum, hsum.1, h'.list.hi, ⟨h', hA', fun _ h => absurd h List.not_mem_nil, le_refl _⟩,
          hperm.trans hP, hP.nodup_iff.1 (List.nodup_append.2 ⟨hbnd, hlvN, fun x hx y hy e => ?_⟩)⟩
        exact (hbn x hx).1 (e ▸ hy)
      | none =>
        rintro ⟨hperm, herr⟩
        refine ⟨herr, h'.list.hi, ⟨h', hA', fun _ h => absurd h List.not_mem_nil, le_refl _⟩, ?_, ?_⟩
        · rw [← List.append_assoc]; exact hperm.trans hX.heap.perm
        · have := hX.heap.nodup
          rwa [List.append_assoc] at this

/-- info: 'Rv64mc.ProofF.Main.k400' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms k400

/-- info: 'Rv64mc.ProofF.Main.vecAtH_of_bufPre_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vecAtH_of_bufPre_map

end Rv64mc.ProofF.Main
