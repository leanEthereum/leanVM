module

public import X86Bridge.EndModel
public import X86Bridge.EndGate
public import X86Bridge.WitDa
public import X86.Pilot.SweepFVProgram
public import X86.Pilot.EndAssume
public import X86.Pilot.EndGateMem

/-!
# The end statement from `leanvm_fv_prove`'s contract

`X86.Pilot.leanvmFvProveOfParts` (`formal/x86`) is `leanvm_fv_prove`'s contract over its model `fvModel M`
(`FvPDefs.Pre`, `FvPDefs.Post`), given the x86 side's open parts (`X86Open`: the node's unproved callees and steps,
the function's unproved steps). `fvEnd` turns it into `X86.End.EndStatement` for `formal/`'s target on the canonical
guest's bytes, and `fvEndStatement` into `FvEndStatement`:

* the precondition (`fvPre_of`): `End.Pre` and the assumptions give `FvPDefs.Pre` at the frame
  `kEnd = stackBytes - allocStackBytes` (the stack window above address 16 and the registry off address 8 from the
  null page, `EndAssume.wLo_of_args`, `EndAssume.e8_of`), the image apart from the writable ranges (`imgSep_of`, from
  the closed fact `ImageEnds`), the node's stack `Kn`
  within the frame, the model's `count` the image's `g_pow` (`CountOk`), and the model's answer not `Error::Prove`
  (from `End.Pre` by `EndModel.fvModel_ne_prove`);
* the postcondition (`endPost_of`): the model's answer is `fvProve`'s (`EndModel.fvModel_eq`), its codes kept
  (`EndOut.code_errOf`), and the frame's writable ranges inside `End.Changes`.

`EndModel.fvModel_eq` takes the guest's decoding, the node's obligation (`NodeRel`) and `DecodeOk` on every input,
which fails today where a child's point has another length (`EndModel`'s docstring).
-/

@[expose] public section

namespace X86Bridge.EndSpec

open X86 X86.Alloc X86.AllocModel X86.End X86.Pilot X86.Pilot.FvPModel
open LeanVM LeanVM.Parameters LeanVM.Guest LeanVM.Prover.Exec
open X86Bridge.EndOut (errOf code_errOf)
open X86Bridge.EndModel (NodeRel DecodeOk fvModel_eq fvModel_ne_prove)
open X86Bridge.Digest (DaPin)

/-- The frame `leanvm_fv_prove`'s contract is taken at: the entry's stack but an allocator call's. -/
def kEnd : Nat := stackBytes - allocStackBytes

/-- **The model's `count` is the image's `g_pow`** on every `u32`. -/
def CountOk (F : NodeAggModel.Fns) : Prop :=
  ∀ n < 2 ^ 32, F.count n = ADModel.ofW (addressOfIndex n).toBitVec

theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

theorem alloc_le : allocStackBytes ≤ stackBytes := Nat.pow_le_pow_right (by decide) (by decide)

/-- A byte of a range ending at `a` is a byte of a longer one ending there. -/
theorem inRange_win {a p : BitVec 64} {S n : Nat} (hS : S ≤ a.toNat) (hn : n ≤ S)
    (h : InRange (a - BitVec.ofNat 64 n) n p) : InRange (a - BitVec.ofNat 64 S) S p := by
  unfold InRange at *
  rw [BitVec.toNat_sub, toNat_below (by omega)] at h
  rw [BitVec.toNat_sub, toNat_below hS]
  have := p.isLt
  omega

section

variable {hX : XHost} {hAl : AllocModel}

/-- **Every image item ends below `2 ^ 64`**: a closed fact about the ingested image. -/
def ImageEnds : Prop := X86.Code.image.All fun _ ds a => a + usizes ds < 2 ^ 64

theorem apart_contra {a b q : BitVec 64} {n k : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64)
    (hap : Apart a n b k) (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  unfold InRange Apart at *
  bv_omega

/-- **The image is apart from the writable ranges** (`FvPDefs.Pre.imgSep`), from `End.Args`, `End.Assumptions` and
`ImageEnds`. -/
theorem imgSep_of {T : Target} {S K : Nat} {m : MachineData} (ha : Assumptions) (h : Args T S m)
    (hT : T.image = X86.Code.image) (hK : K + allocStackBytes ≤ S) (hsmall : ImageEnds) :
    ADCallees.ImgApart (FvPDefs.wrL K m) := by
  rintro q ⟨l, ds, a, hf, hin⟩ ⟨r, hr, hrin⟩
  have hb := h.atBinary
  rw [hT] at hb
  have hlab := DataTree.All.find hb hf
  have hs := DataTree.All.find hsmall hf
  have hlnat : (Labels.label l).toBitVec.toNat = a := by
    rw [hlab, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  have hnw : (Labels.label l).toBitVec.toNat + usizes ds ≤ 2 ^ 64 := by omega
  have hst := h.stack
  have hal := ha.allocStack
  simp only [FvPDefs.wrL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · have hap := DataTree.All.find (hT ▸ h.outImage) hf
    exact apart_contra hnw h.outNw hap hin hrin
  · have hap := DataTree.All.find (EndAssume.imgW_of_args ha h hT hK) hf
    have hw : (MallocKit.W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 := by
      unfold MallocKit.W
      rw [toNat_below (by have := hst.1; omega)]
      have := hst.2.1
      have := hst.1
      omega
    exact apart_contra hnw hw hap hin (by unfold InRange at hrin ⊢; simp only at hrin; omega)
  · have hap := DataTree.All.find (hT ▸ h.gImage) hf
    exact apart_contra hnw AllocModel.base_nw hap hin hrin

/-- **The x86 side's open parts** at a host: the node's unproved callees (`NodeHyps`) and steps (`NodeSteps`),
`leanvm_fv_prove`'s unproved steps (`FvLeft`), their stack sizes. -/
structure X86Open {hX : XHost} {hAl : AllocModel} (M : Ms) (K Kn Kc D : Nat) : Prop where
  node : NodeHyps M.F Kc
  kc : 328 ≤ Kc
  steps : NodeSteps M.F X86.Code.F.Node_aggregate_with.offset Kn Kc D
  kn : 1424 + Kc ≤ Kn
  left : FvLeft M X86.Code.F.Leanvm_fv_prove.offset K Kn Kc
  d : poolStackBytes ≤ D

theorem fnsOk_of {F : NodeAggModel.Fns} {m : MachineData} (hC : CountOk F) (hi : X86.Code.ImageLoaded m) :
    NodeAggDefs.FnsOk m F where
  count n hn := by
    have he : GPow.eOf { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) } = n := by
      unfold GPow.eOf
      rw [Sym.get64_set64_self, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    rw [hC n hn, NodeAggDefs.gpowAt,
      Decode.gpowM_toBitVec (m := { m with regs := m.regs.set64 .rdi (BitVec.ofNat 64 n) }) hi, he]

/-- **`FvPDefs.Pre` from `End.Pre`** at the frame `kEnd`. -/
theorem fvPre_of {M : Ms} {Kn : Nat} {m : MachineData} (ha : Assumptions)
    (hp : End.Pre (fvTarget Decode.guestBytes) stackBytes m) (hKn : 1800 ≤ Kn)
    (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd) (hI : ImageEnds) (hC : CountOk M.F)
    (hok : FvPDefs.ans M m ≠ .error .prove) : FvPDefs.Pre kEnd Kn M m := by
  have hA := hp.1
  have hal := alloc_le
  have hs := ha.allocStack
  have hK : kEnd + allocStackBytes ≤ stackBytes := by
    unfold kEnd
    omega
  have hle : stack + kEnd ≤ stackBytes := by
    unfold kEnd
    omega
  have hS := hA.stack.1
  have hgl : FvPDefs.gN m = Decode.guestBytes.length := hA.guestLen
  exact {
    stk := EndAssume.stk_of_args ha hA hK
    al := hA.align
    kLo := hKf
    kN := hKn
    gMap := by
      rw [hgl]
      exact mapped_of_bytesAt hA.guest
    gNw := by
      rw [hgl]
      exact hA.guestNw
    iMap := hA.input
    iNw := hA.inputNw
    oMap := hA.out
    oNw := hA.outNw
    gLt := by
      rw [hgl]
      exact hA.guestLt
    iLt := hA.inputLt
    oLt := hA.outLt
    oG := by
      rw [hgl]
      exact hA.outGuest
    oI := hA.outInput
    gW := by
      rw [hgl]
      exact EndAssume.apart_win hS hle hA.guestStack
    iW := EndAssume.apart_win hS hle hA.inputStack
    oW := EndAssume.apart_win hS hle hA.outStack
    gR := by
      rw [hgl]
      exact hA.guestG
    iR := hA.inputG
    oR := hA.outG
    image := hA.image
    atBinary := hA.atBinary
    imgW := EndAssume.imgW_of_args ha hA rfl hK
    imgR := hA.gImage
    imgO := hA.outImage
    imgSep := imgSep_of ha hA rfl hK hI
    fok := fnsOk_of hC hA.image
    ok := hok
    wLo := EndAssume.wLo_of_args ha hA hK
    e8 := EndAssume.e8_of ha }

/-- **`End.Post` from `FvPDefs.Post`**, the model's answer being `fvProve`'s. -/
theorem endPost_of {M : Ms} {m m' : MachineData} (hp : End.Pre (fvTarget Decode.guestBytes) stackBytes m)
    (hq : FvPDefs.Post kEnd M m m') (hs : stack ≤ allocStackBytes)
    (heq : (FvPDefs.ans M m).mapError errOf = (fvTarget Decode.guestBytes).fvProve (End.inputOf m) (End.capOf m)) :
    End.Post (fvTarget Decode.guestBytes) stackBytes m m' := by
  have hal := alloc_le
  have hle : stack + kEnd ≤ stackBytes := by
    unfold kEnd
    omega
  have hS := hp.1.stack.1
  refine ⟨?_, hq.2.2, ?_⟩
  · unfold End.Result
    rw [← heq]
    obtain ⟨hr, hb⟩ := hq.1
    revert hr hb
    cases FvPDefs.ans M m with
    | ok out => exact fun hr hb => ⟨hr, hb out rfl⟩
    | error e =>
      intro hr _
      rw [hr]
      show BitVec.ofInt 64 e.code = BitVec.ofInt 64 (errOf e).code
      rw [code_errOf]
  · intro p hsome hnot
    apply hq.2.1 p
    rintro (⟨r, hr, hin⟩ | hnone)
    · simp only [FvPDefs.wrL, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hnot (Or.inl hin)
      · exact hnot (Or.inr (Or.inl (inRange_win hS hle hin)))
      · exact hnot (Or.inr (Or.inr hin))
    · rw [hnone] at hsome
      exact absurd hsome (by simp)

/-- **The end statement** at a host of the program, given the x86 side's open parts and the bridge's obligations: the
guest's decoding (`hG`), the node (`NodeRel`), `formal/`'s decoder the binary's (`DecodeOk`), `count` the image's
`g_pow`, `da::digest` `formal/`'s (`DaPin`, for the node's callee contracts), the node's stack within the frame. -/
theorem fvEnd (h : Host.prog = X86.Code.prog) {M : Ms} {c : CompiledV} {Kn Kc D : Nat} (hKn : 1800 ≤ Kn)
    (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd) (hx : Assumptions → @X86Open hX hAl M kEnd Kn Kc D) (hC : CountOk M.F)
    (hI : ImageEnds) (_hDa : DaPin M.F)
    (hG : compiledOf Decode.guestBytes = some c) (hN : NodeRel M.F c) (hD : ∀ input, DecodeOk input) :
    EndStatement (fvTarget Decode.guestBytes) (Host.addrOf X86.Code.F.Leanvm_fv_prove.offset) := fun ha => by
  have ho := hx ha
  have hF := leanvmFvProveOfParts h ha.libc (EndAssume.topOk ha) (EndAssume.dispatchSpec_of ha ho.d) ho.node
    ha.regSize ho.kc ho.steps ho.kn ho.left
  have hans : ∀ m, End.Pre (fvTarget Decode.guestBytes) stackBytes m →
      (FvPDefs.ans M m).mapError errOf = (fvTarget Decode.guestBytes).fvProve (End.inputOf m) (End.capOf m) := by
    intro m hp
    have hg : FvPDefs.guestOf m = Decode.guestBytes := by
      unfold FvPDefs.guestOf
      rw [show FvPDefs.gN m = Decode.guestBytes.length from hp.1.guestLen]
      exact EndGate.bytesOf_of_bytesAt hp.1.guest
    have e0 : (fvTarget Decode.guestBytes).fvProve = LeanVM.FvEntry.fvProve := rfl
    have e1 : End.inputOf m = FvPDefs.inputOf m := rfl
    have e2 : End.capOf m = FvPDefs.oN m := rfl
    rw [e0, e1, e2, FvPDefs.ans, hg]
    exact fvModel_eq hG hN (hD (FvPDefs.inputOf m)) (FvPDefs.oN m)
  have hok : ∀ m, End.Pre (fvTarget Decode.guestBytes) stackBytes m → FvPDefs.ans M m ≠ .error .prove := by
    intro m hp hpr
    apply hp.2
    rw [← hans m hp, hpr]
    rfl
  have h1 : Spec (Host.addrOf X86.Code.F.Leanvm_fv_prove.offset) (End.Pre (fvTarget Decode.guestBytes) stackBytes)
      (FvPDefs.Post kEnd M) := hF.pre fun m hp => fvPre_of ha hp hKn hKf hI hC (hok m hp)
  exact h1.post fun m m' hp hq => endPost_of hp hq ha.allocStack (hans m hp)

end

/-- **`FvEndStatement`** for the canonical guest's bytes, given the x86 side's open parts at every host of the program
and the bridge's obligations. -/
theorem fvEndStatement {M : Ms} {c : CompiledV} {Kn Kc D : Nat} (hKn : 1800 ≤ Kn)
    (hKf : FvPDefs.frame + 8 + Kn ≤ kEnd)
    (hx : ∀ (hX : XHost) (hAl : AllocModel), Host.prog = X86.Code.prog → Assumptions →
      @X86Open hX hAl M kEnd Kn Kc D)
    (hI : ImageEnds) (hC : CountOk M.F) (hDa : DaPin M.F) (hG : compiledOf Decode.guestBytes = some c)
    (hN : NodeRel M.F c) (hD : ∀ input, DecodeOk input) : FvEndStatement Decode.guestBytes :=
  by
    intro hX hAl h
    exact fvEnd h hKn hKf (hx hX hAl h) hC hI hDa hG hN hD

end X86Bridge.EndSpec

end
