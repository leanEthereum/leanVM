module

public import ProverAsm.Commit.X64.Keep.JInst
public import ProverAsm.Runtime.MerkleInst.WitnessLayout

/-!
# The Merkle sink's layout at the windows' loop

At the loop's entry (`PinStart`) `new`'s builder at `1344(%rsp)` meets the steps' layout (`layout_of_pin`): its
nodes in the nodes' buffer `pin.np` (`node_toNat`) and its counters in the boxes `pin.ups` (`unit_toNat`), the
buffers pairwise apart and handed out along the fragment; the header a frame slot; the flags' bytes `keepArena`
the window's buffer, apart from the builder's buffers; the scratch cells `keepFree`, none of the frame.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## Where the nodes and counters are -/

/-- **Node `i` of level `j`'s slot**, from the cut up: at `32 · idx` bytes into the nodes' buffer, `idx` below the
buffer's length. -/
theorem node_toNat {np : BitVec 64} {N cut j i : Nat} (hnw : NoWrap np (32 * ((2 * N) >>> cut - 1)))
    (hin : InTree N cut j i) :
    (nodeAddr np N cut j i).toNat = np.toNat + 32 * ((2 * N) >>> cut - (2 * N) >>> j + i) ∧
      (2 * N) >>> cut - (2 * N) >>> j + i + 1 ≤ (2 * N) >>> cut - 1 := by
  have h2 : 2 * (N >>> j) ≤ (2 * N) >>> j := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.le_div_iff_mul_le (Nat.two_pow_pos j), Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N _)
  have h3 := shr_anti N hin.1
  have h5 : i < N >>> j := hin.2.2
  have hlt : (2 * N) >>> cut - (2 * N) >>> j + i + 1 ≤ (2 * N) >>> cut - 1 := by omega
  unfold NoWrap at hnw
  exact ⟨MerkleInst.toNat_add_ofNat (by omega), hlt⟩

/-- **Unit `u`'s counter of level `j`**: in level `j`'s box of the builder `st` (`2^h` leaves `N`), at `8 · u`
bytes into it. -/
theorem unit_toNat {ups : List (BitVec 64)} {st : Builder} {N j u : Nat} (hn : st.numLeaves = N)
    (hups : ups.length = Nat.log2 N + 1)
    (hnw : ∀ j < ups.length, 0 < unitCount st j → NoWrap (ups.getD j 0) (8 * unitCount st j))
    (hin : InUnits N j u) :
    j < ups.length ∧ u < unitCount st j ∧ NoWrap (ups.getD j 0) (8 * unitCount st j) ∧
      (unitAddr (fun j => ups.getD j 0) j u).toNat = (ups.getD j 0).toNat + 8 * u := by
  have hj : j < ups.length := by have := hin.1; omega
  have hu : u < unitCount st j := by
    have := hin.2
    simp only [unitCount, Builder.width, hn, unitNodes]
    exact this
  have hb := hnw j hj (by omega)
  refine ⟨hj, hu, hb, ?_⟩
  unfold NoWrap at hb
  show (ups.getD j 0 + BitVec.ofNat 64 (8 * u)).toNat = _
  exact MerkleInst.toNat_add_ofNat (by omega)

/-! ## The loop's entry -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat}

/-- The flags' bytes the Merkle sink may use: the window's buffer. -/
def keepArena (m0 : MachineData) (pin : JPins) (q : BitVec 64) : Prop := InRange pin.buf (8 * winWords m0 pin.b) q

/-- The thread-local memory the claims borrow: the workers' scratch cells. -/
def keepFree (T : Nat) (sc : Scratches) (q : BitVec 64) : Prop :=
  ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q

omit [Host] in
/-- The counters' boxes: the builder's blocks after the nodes' buffer and the outer box. -/
theorem mem_builderBlocks_ups {np up : BitVec 64} {ups : List (BitVec 64)} {j : Nat} (hj : j < ups.length) :
    (ups.getD j 0, 8 * unitCount (builder0 lanes m0) j) ∈ builderBlocks lanes m0 np up ups :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))

omit [Host] in
/-- Distinct levels' boxes are apart, when both hold a counter. -/
theorem ups_apart {np up : BitVec 64} {ups : List (BitVec 64)}
    (hpw : (builderBlocks lanes m0 np up ups).Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2)) {j j' : Nat}
    (hj : j < ups.length) (hj' : j' < ups.length) (hne : j ≠ j') :
    Apart (ups.getD j 0) (8 * unitCount (builder0 lanes m0) j) (ups.getD j' 0)
      (8 * unitCount (builder0 lanes m0) j') := by
  have hp := (List.pairwise_append.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2).1
  rw [List.pairwise_map, List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hp j j' (by simpa using hj) (by simpa using hj') h
    simpa using this
  · have := hp j' j (by simpa using hj') (by simpa using hj) h
    simp only [List.getElem_range] at this
    unfold Apart at this ⊢
    omega

omit [Host] in
/-- **A node or counter of `new`'s builder lies in one of its blocks** of a byte or more. -/
theorem inBuilder_blocks {np up : BitVec 64} {ups : List (BitVec 64)} {q : BitVec 64}
    (hnw : NoWrap np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)))
    (hups : ups.length = Nat.log2 (2 ^ codeLogOf m0) + 1)
    (hnwu : ∀ j < ups.length, 0 < unitCount (builder0 lanes m0) j →
      NoWrap (ups.getD j 0) (8 * unitCount (builder0 lanes m0) j))
    (hq : InBuilder np (fun j => ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q) :
    ∃ r ∈ builderBlocks lanes m0 np up ups, 0 < r.2 ∧ InRange r.1 r.2 q := by
  rcases hq with ⟨j, i, hin, hr⟩ | ⟨j, u, hin, hr⟩
  · obtain ⟨e, hlt⟩ := node_toNat hnw hin
    have hb := hnw
    unfold NoWrap at hb
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hr
    refine ⟨_, List.mem_cons_self, ?_, ?_⟩
    · show 0 < 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)
      omega
    · show InRange np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1)) q
      exact (Sym.inRange_iff hb).mpr (by omega)
  · obtain ⟨hj, hu, hb, e⟩ := unit_toNat rfl hups hnwu hin
    have hb' := hb
    unfold NoWrap at hb'
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hr
    exact ⟨_, mem_builderBlocks_ups hj, by show 0 < 8 * _; omega, (Sym.inRange_iff hb).mpr (by omega)⟩

/-- **The Merkle sink's layout at the loop's entry**: `new`'s builder at `1344(%rsp)`, its nodes at `pin.np` and
counters in `pin.ups` (`2^N` leaves, `new`'s cut), the flags' bytes the window's buffer, the scratch cells. -/
theorem layout_of_pin (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {pin : JPins}
    {σ : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) :
    Layout (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena m0 pin) (keepFree T sc) := by
  obtain ⟨-, -, ⟨hB, hfr, hpw⟩, -, hos, hnwo, hbuf, -⟩ := hps
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnw, -, -, -, -, hups, -⟩ := hB
  have hnl : (builder0 lanes m0).numLeaves = 2 ^ codeLogOf m0 := rfl
  rw [hnl] at hnw hups
  have hnwu : ∀ j < pin.ups.length, 0 < unitCount (builder0 lanes m0) j →
      NoWrap (pin.ups.getD j 0) (8 * unitCount (builder0 lanes m0) j) := fun j hj h0 =>
    (hfr _ (mem_builderBlocks_ups hj) (by show 0 < 8 * _; omega)).2.2.2.1
  have hnwb : NoWrap pin.buf (8 * winWords m0 pin.b) := hbuf.2.2.2.1
  -- a byte of the builder's blocks was the runtime's or not data memory at the start
  have hnew : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      σ0.own q ∨ Unm m0 q := fun q hq => by
    obtain ⟨r, hr, h0, hq'⟩ := inBuilder_blocks hnw hups hnwu hq
    exact (hfr r hr h0).byte hq'
  -- the builder's blocks are apart from the window's buffer
  have harena : ∀ q, keepArena m0 pin q → ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut q := fun q ha hq => by
    obtain ⟨r, hr, h0, hq'⟩ := inBuilder_blocks hnw hups hnwu hq
    have hw0 : 0 < 8 * winWords m0 pin.b := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    exact not_inRange_both (hos r hr h0 _ List.mem_cons_self hw0) (hfr r hr h0).2.2.2.1 hnwb hq' ha
  refine ⟨fun j i j' i' hin hin' hne k hk hr => ?_, fun j u j' u' hin hin' hne k hk hr => ?_,
    fun j i j' u hin hin' k hk hr => ?_, fun j i j' u hin hin' k hk hr => ?_, fun i hi => ?_, harena⟩
  · obtain ⟨e, hlt⟩ := node_toNat hnw hin
    obtain ⟨e', hlt'⟩ := node_toNat hnw hin'
    have hs := slot_ne hin hin' hne
    unfold NoWrap at hnw
    rw [Sym.inRange_iff (by rw [e']; omega), MerkleInst.toNat_add_ofNat (by rw [e]; omega), e, e'] at hr
    omega
  · obtain ⟨hj, hu, hb, e⟩ := unit_toNat rfl hups hnwu hin
    obtain ⟨hj', hu', hb', e'⟩ := unit_toNat rfl hups hnwu hin'
    unfold NoWrap at hb hb'
    rw [Sym.inRange_iff (by rw [e']; omega), MerkleInst.toNat_add_ofNat (by rw [e]; omega), e, e'] at hr
    by_cases hjj : j = j'
    · subst hjj
      have : u ≠ u' := fun h => hne (by rw [h])
      omega
    · have := ups_apart hpw hj hj' hjj
      unfold Apart at this
      omega
  · -- a node's byte is in the nodes' buffer, a counter in its box
    obtain ⟨e, hlt⟩ := node_toNat hnw hin
    obtain ⟨hj, hu, hb, e'⟩ := unit_toNat rfl hups hnwu hin'
    have hap := (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j', List.mem_range.mpr hj, rfl⟩)))
    dsimp only at hap
    rw [hnl] at hap
    unfold NoWrap at hnw hb
    unfold Apart at hap
    rw [Sym.inRange_iff (by rw [e']; omega), MerkleInst.toNat_add_ofNat (by rw [e]; omega), e, e'] at hr
    omega
  · obtain ⟨e, hlt⟩ := node_toNat hnw hin
    obtain ⟨hj, hu, hb, e'⟩ := unit_toNat rfl hups hnwu hin'
    have hap := (List.pairwise_cons.mp hpw).1 _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j', List.mem_range.mpr hj, rfl⟩)))
    dsimp only at hap
    rw [hnl] at hap
    unfold NoWrap at hnw hb
    unfold Apart at hap
    rw [Sym.inRange_iff (by rw [e]; omega), MerkleInst.toNat_add_ofNat (by rw [e']; omega), e, e'] at hr
    omega
  · -- the header is a frame slot: protected, so none of the builder's blocks, the buffer or a scratch cell
    have hi' : i < 328 := hi
    have hin : InRange (frameAt m0 1344) 328 (frameAt m0 1344 + BitVec.ofNat 64 i) := by
      show ((frameAt m0 1344 + BitVec.ofNat 64 i) - frameAt m0 1344).toNat < 328
      rw [off_sub _ (by omega)]
      exact hi'
    have hp := prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) hin)
    refine ⟨fun hq => not_new_of hp.1 hp.2.1 (hnew _ hq), fun ha => not_new_of hp.1 hp.2.1 (hbuf.byte ha),
      fun ⟨k, hk, hc⟩ => hp.2.2 ⟨_, List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩, hc⟩⟩

end

#guard_axioms node_toNat
#guard_axioms unit_toNat
#guard_axioms inBuilder_blocks
#guard_axioms layout_of_pin

end

end ProverAsm.Commit.X64.Keep
