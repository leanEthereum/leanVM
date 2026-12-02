module

public import X86Bridge.PinChildHintsGv
public import X86Bridge.PinChildReplayChild

/-!
# The child slot on a machine holding its values: `gen_verify` after the replay

`chRes m i` is the replay (`rpl`, C1 to C8) then `gen_verify` (`gv`, C9 to C13). On a machine holding a child's values
(`Node.Holds`), given the replay's agreements (C4 to C7: `BusAgr`, `TailAgr`) and the group orders' and Merkle
hints' statements (C11 to C13: `ColPin`, `BlockPin`, `MhPin`):

- `hints_ret` (toward `Pin.ChildRet`): on a child `childOf` accepts, `chRes` returns the fresh point and streams that
  read as `pushStrm (childHints ..)`;
- `hints_acc` (`Pin.ChildAcc`'s statement, given C4 to C7 and the digests' words): where `chRes` returns, `childOf`
  accepts.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry
open LeanVM.FvEntry.Replay LeanVM.Node LeanVM.Guest.Prover
open X86Bridge.BatchAD (vE)
open X86Bridge.Wit (strmE pushStrm SibsW)
open X86.Pilot.FvPModel (proofV ProofW)
open X86.Model.LeanVmCore.Prover (ivWords piWords)
open X86.Model.Aggregation.Node (Holds)
open X86.Pilot.NewCall0CModel (Sm cIn s0 chRes kbcOf)
open X86.Pilot.NewCall0XModel (cnt)

/-! ## The statements of C11 to C13, over every input they are used on -/

section
variable (hV : X86.XHostV)

/-- **C11**: at every layout `build_layout` returns at the model's sizes, over an image whose `g_pow` is `count`. -/
def ColPin : Prop :=
  ∀ (d : DataMem) (kb : ℕ) (sm : Sm) (bytecode : List K) (L : LeanVM.Protocol.Verifier.Layout),
    (∀ n, n < 2 ^ 32 → vE (cnt d n) = count n) → log2Strict bytecode.length = some (kb + 4) →
    buildLayout bytecode sm.lm sm.rows = some L → ColAgr hV d (BitVec.ofNat 64 kb) sm L

/-- **C12**, as C11. -/
def BlockPin : Prop :=
  ∀ (d : DataMem) (kb : ℕ) (sm : Sm) (bytecode : List K) (L : LeanVM.Protocol.Verifier.Layout),
    (∀ n, n < 2 ^ 32 → vE (cnt d n) = count n) → log2Strict bytecode.length = some (kb + 4) →
    buildLayout bytecode sm.lm sm.rows = some L → BlockAgr hV d (BitVec.ofNat 64 kb) sm L

end

/-- **C13**: on a machine holding a proof whose siblings are 32 bytes each, `merkle_hints` is `formal/`'s. -/
def MhPin (hHost : X86.XHost) : Prop :=
  ∀ (m : MachineData) (i nT : ℕ) (iv : List UInt8) (kb : ℕ) (pi : List X86.Model.V) (q : ProofW),
    Holds m i nT iv kb pi (proofV q) → SibsW (proofV q) → MhAgr (cIn m i) (EndDecode.proofOf q).toProof.proof.openings

/-! ## `childOf`'s child -/

/-- **`childOf` returning a child** keeps the proof, which fits the guest's caps. -/
theorem childOf_proof {bytecode : List K} {table : Array K} {seed : Digest} {cl : AggregateClaims}
    {proof : AggregateProof} {x : Child × Array E × Array E} (h : childOf bytecode table seed (cl, proof) = .ok x) :
    x.1.proof = proof.proof ∧ fitsGuestCaps bytecode proof.proof = true := by
  unfold childOf at h
  dsimp only [] at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | (exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])) | (split at h))
  rename_i hc
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨rfl, by simpa using hc⟩

/-! ## On a holding machine -/

section
variable {hHost : X86.XHost} {m : MachineData} {i nT : ℕ} {iv : List UInt8} {kb : ℕ} {pi : List X86.Model.V}
  {q : ProofW} {bytecode : List K} {table : Array K} {seed : Digest} {cl : AggregateClaims}

theorem kbc_holds (h : Holds m i nT iv kb pi (proofV q)) : kbcOf m = BitVec.ofNat 64 kb := by
  have e : (kbcOf m).toNat = kb := h.kb
  rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Toward `ChildRet`**: on a child `childOf` accepts, the slot returns the fresh point and `formal/`'s hints. -/
theorem hints_ret (h : Holds m i nT iv kb pi (proofV q)) (hsib : SibsW (proofV q)) (hnT : nT = bytecode.length)
    (hkb : log2Strict bytecode.length = some (kb + 4))
    (hiv : ∀ j < 4, seed[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0))
    (hpu : ∀ j < 4, (statementDigest seed (Wit.childStmt table (cl, (EndDecode.proofOf q).toProof)))[j]! =
      UInt64.ofBitVec ((piWords pi).getD j 0))
    (hbus : BusAgr (cIn m i).z (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (htail : TailAgr inferInstance (cIn m i) (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (hcol : ColPin inferInstance) (hblk : BlockPin inferInstance) (hmh : MhPin hHost)
    {x : Child × Array E × Array E} (hx : childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x) :
    ∃ pt hs, chRes m i = some (pt, hs) ∧ (pt.map fun e => e.2 ++ e.1).map vE = x.1.freshClaim.bytecodePoint ∧
      strmE hs = pushStrm (childHints bytecode x.1) := by
  obtain ⟨sm, hsm, hpt⟩ := rpl_ret h hnT hiv hpu hbus htail hx
  obtain ⟨hpf, hfit⟩ := childOf_proof hx
  have hz := zrel_holds h
  obtain ⟨-, -, -, L, hL, hann⟩ := ann_of_rpl hz (s0 := s0 m i) rfl (h.bl.trans hnT) hsm
  have hc : ∀ n, n < 2 ^ 32 → vE (cnt m.dmem n) = count n := fun n hn => Wit.vE_cnt h.img hn
  rw [← hpf] at hz hann hfit
  obtain ⟨hs, hg, he⟩ := gv_ret hc hz hkb hL rfl hann hfit (hcol _ _ _ _ _ hc hkb hL) (hblk _ _ _ _ _ hc hkb hL)
    (by rw [hpf]; exact hmh m i nT iv kb pi q h hsib)
  refine ⟨sm.pt, hs, ?_, hpt, he⟩
  unfold chRes
  rw [hsm, Option.bind_some, kbc_holds h, hg]
  rfl

/-- **`ChildAcc`'s statement on a holding machine**, given C4 to C7 and the digests' words: where the slot returns,
`childOf` accepts the child. -/
theorem hints_acc (h : Holds m i nT iv kb pi (proofV q)) (hnT : nT = bytecode.length)
    (hkb : log2Strict bytecode.length = some (kb + 4))
    (hiv : ∀ j < 4, seed[j]! = UInt64.ofBitVec ((ivWords iv).getD j 0))
    (hpu : ∀ j < 4, (statementDigest seed (Wit.childStmt table (cl, (EndDecode.proofOf q).toProof)))[j]! =
      UInt64.ofBitVec ((piWords pi).getD j 0))
    (hbus : BusAgr (cIn m i).z (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (htail : TailAgr inferInstance (cIn m i) (EndDecode.proofOf q).toProof.proof.stream
      (EndDecode.proofOf q).toProof.proof.openings)
    (hlen : (EndDecode.proofOf q).toProof.bytecodePoint.length = Nat.log2 table.size)
    (hs : (chRes m i).isSome) : ∃ x, childOf bytecode table seed (cl, (EndDecode.proofOf q).toProof) = .ok x := by
  obtain ⟨su, hr⟩ := rpl_acc h hnT hiv hpu hbus htail hs
  unfold chRes at hs
  obtain ⟨sm, hsm⟩ : ∃ sm, X86.Pilot.NewCall0CModel.rpl (cIn m i) (s0 m i) = some sm := by
    revert hs
    cases X86.Pilot.NewCall0CModel.rpl (cIn m i) (s0 m i) with
    | none => exact fun hs => absurd hs (by simp)
    | some sm => exact fun _ => ⟨sm, rfl⟩
  rw [hsm, Option.bind_some, Option.isSome_map] at hs
  have hg := hs
  obtain ⟨-, -, -, L, hL, hann⟩ := ann_of_rpl (zrel_holds h) (s0 := s0 m i) rfl (h.bl.trans hnT) hsm
  rw [kbc_holds h] at hg
  exact childOf_of_replay hlen hr (gv_acc (zrel_holds h) hkb hL rfl hann hg)

end

end X86Bridge.Pin

end
