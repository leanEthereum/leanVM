/-
  LeanVM.Guest.CoreMode.Fam.RefStep

  Each step of the reference run kinded (`TwoImg.step`, `twoImg_step`): its instruction `OpKinded` by its
  function's frame kinds (`RefCode`), the reference and a second image agreeing at its frame's other cells when they
  differ only at kinded cells (`DiffCells`), its copies' multipliers holding `1`.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCode
public import LeanVM.Guest.CoreMode.Fam.RefAlign
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.CoreMode.Fam.RefValid
import LeanVM.Guest.CoreMode.Fam.RefRetok
import LeanVM.Guest.Mode.InvCert
import LeanVM.Guest.ExecDecodable
import LeanVM.Guest.JumpTable
import LeanVM.Guest.Bytecode
import LeanVM.Guest.SoundBase
import LeanVM.Guest.B2C.B2Final
import LeanVM.Guest.B2C.FrameAll
import LeanVM.Guest.B2C.RunsFit
import LeanVM.Guest.B2C.CellsHold

/-!
# The reference run's steps, kinded

A value of `f` is kinded (`Kinded`) when its cell may hold a token word on one of two re-tokened images: a token
value or a temporary. `DiffCells r img2`: where `img2` and the reference's image differ, the cell is a kinded value's
cell of the instance whose frame holds it, or in no frame. Then a node instance's frame cells off its function's frame
kinds (`kindsJ`) agree (`agree_cell`): the cell is in the instance's frame, or, for a loop helper, in its next
frame (`Ref.loop_next`), an instance of the same function, and no other frame (frames are apart). `twoImg_step`: each
step of the reference run is a prologue `SET` of the jump table at `main`'s frame or an instruction of a node instance
(`Ref.trace`), `OpKinded` by its function's kinds, its frame's cells off them agreeing on both images, its fixed
cells holding `1` holding `1`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Prover.Exec

@[expose] public section

/-- **A value whose cell may hold a token word**: a token value or a temporary. -/
def Kinded (f : FnId) (v : V) : Prop := guestTk f v = true ∨ v ∈ coreProgram.temps f

private theorem head_drop : ∀ (l : List ℕ) (n : ℕ),
    List.rec (motive := fun _ => ℕ) 0 (fun a _ _ => a) (l.drop n) = l.getD n 0
  | [], n => by simp
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simpa using head_drop l n

/-- The guest's token values are the table's. -/
theorem guestTk_eq (f : FnId) (v : V) : guestTk f v = Nat.testBit (tokJ f) v.idx := by
  show Nat.testBit (tokBits f) v.idx = _
  unfold tokBits tokJ
  rw [B2C.dropR_eq, head_drop, elem_getD]

/-- **Two images differ at kinded cells only**: at a cell where `img2` and the reference's image differ, a kinded
value's cell of the instance whose frame holds it, or a cell of no frame. -/
def DiffCells {κ2 : ℕ} (r : Ref) (img2 : MemoryImage κ2) : Prop :=
  ∀ c, img2.read (g ^ c) ≠ r.img.read (g ^ c) →
    (∃ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, J.Frame B2C.fs c ∧
      ∃ v, Kinded J.t.name v ∧ c = J.fp + B2C.cert J.t.name v) ∨
    ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ¬ J.Frame B2C.fs c

section

variable {r : Ref} {κ2 : ℕ} {img2 : MemoryImage κ2}

/-- Two instances whose frames share a cell are one. -/
theorem inst_eq_of_frame {I J : Inst} (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)
    (hJ : J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {c : ℕ} (hFI : I.Frame B2C.fs c)
    (hFJ : J.Frame B2C.fs c) : I = J := by
  by_contra hne
  exact (insts_pairwise r.T _ r.hdr (Nat.zero_add _).le).forall hI hJ hne c (Or.inl hFI) (Or.inl hFJ)

/-- A kinded value of the function `j` names has its cell's bit in the frame kinds. -/
private theorem kinded_bit {f : FnId} {j : ℕ} (hj : B2C.idxOf f = some j) {v : V} (hv : Kinded f v) :
    Nat.testBit (ckTj j) (B2C.cert f v) = true ∧
      (ckXj j ≠ 0 → Nat.testBit (ckTj j) (ckFj j + B2C.cert f v) = true) := by
  obtain ⟨i, rfl, hi, -, hf, hc, -, hcert, h1, h2⟩ := B2C.fn_of_idx hj
  obtain ⟨rfl, -, -⟩ := B2C.idxOf_eq_some hj
  rw [hcert]
  refine ckT_val h1 h2 ?_
  rcases hv with hv | hv
  · exact Or.inl (by rw [← guestTk_eq]; exact hv)
  · right
    unfold Program.temps at hv
    rw [hf] at hv
    rw [hc]; exact hv

/-- **A node instance's frame cells off its function's kinds agree on both images.** -/
theorem agree_cell (hr : r.OkPre) (hD : DiffCells r img2) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {j : ℕ} (hj : B2C.idxOf f = some j) {x : ℕ}
    (hx : kindsJ j x = false) : img2.read (g ^ (I.fp + x)) = r.img.read (g ^ (I.fp + x)) := by
  obtain ⟨i, rfl, hi, -, hf, hc, hfs, -, h1, h2⟩ := B2C.fn_of_idx hj
  simp only [kindsJ, kindsOf, bitK_eq, Bool.or_eq_false_iff] at hx
  obtain ⟨hxB, hxT⟩ := hx
  replace hxB : x < ckFj (i + 1) + ckXj (i + 1) :=
    Nat.gt_of_not_le fun hc => by rw [Nat.ble_eq_true_of_le hc] at hxB; cases hxB
  have hF := ckF_eq h1 h2
  have hsz : I.t.fsz B2C.fs = B2C.fs f := by rw [fsz_of_node (fs := B2C.fs) ht, ht]; rfl
  by_contra hne
  by_cases hin : x < B2C.fs f
  · -- the instance's own frame
    have hFI : I.Frame B2C.fs (I.fp + x) := ⟨by omega, by omega⟩
    rcases hD _ hne with ⟨J, hJ, hFJ, v, hv, hcv⟩ | hno
    · obtain rfl := inst_eq_of_frame hJ hI hFJ hFI
      rw [ht] at hv hcv
      simp only [Tree.name] at hv hcv
      have := (kinded_bit hj hv).1
      rw [show B2C.cert f v = x by omega, hxT] at this
      cases this
    · exact hno I hI hFI
  · -- a loop helper's next frame
    have hX : ckXj (i + 1) ≠ 0 := by omega
    have hle := ckX_le h1 h2
    have hloop : (coreOf (i + 1)).loop = true := by
      by_contra hl
      simp only [hl, ↓reduceIte] at hle
      omega
    have hlf : coreProgram.loop f = true := by rw [Program.loop, hf, ← hc]; exact hloop
    simp only [hloop, ↓reduceIte] at hle
    obtain ⟨J, hJ, hJfp, hJn⟩ := Ref.loop_next hr hI ht hlf
    have htail : B2C.tailN (i + 1) ≤ B2C.fsN (i + 1) := min_le_left _ _
    have hJsz : B2C.tailN (i + 1) ≤ J.t.fsz B2C.fs := by
      cases hJt : J.t with
      | node f' σ' b' k' =>
        rw [hJt] at hJn; simp only [Tree.name] at hJn; subst hJn
        simp only [Tree.fsz]; omega
      | phantom f' σ' =>
        rw [hJt] at hJn; simp only [Tree.name] at hJn; subst hJn
        simp only [Tree.fsz]; rw [B2C.fs_tailKey hj]
    have hFJ : J.Frame B2C.fs (I.fp + x) := ⟨by omega, by omega⟩
    rcases hD _ hne with ⟨K, hK, hFK, v, hv, hcv⟩ | hno
    · obtain rfl := inst_eq_of_frame hK hJ hFK hFJ
      rw [hJn] at hv hcv
      have := (kinded_bit hj hv).2 hX
      rw [show ckFj (i + 1) + B2C.cert f v = x by omega, hxT] at this
      cases this
    · exact hno J hJ hFJ

/-- The node instance at the root of the reference's tree, `main`'s, at frame `0`. -/
private theorem main_inst (hr : r.OkPre) : ∃ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, I.fp = 0 ∧
    ∃ σ bufs kids, I.t = .node (fn_idx% «main») σ bufs kids := by
  obtain ⟨I, hI, hIt, hI0, -⟩ := root_inst (P := coreProgram) (fs := B2C.fs) (H := B2C.H) (hdr := r.hdr) (T := r.T)
  obtain ⟨rd, hH, -⟩ := hr.honest
  have hv := hH.valid
  have hn := hr.name
  refine ⟨I, hI, hI0, ?_⟩
  rw [hIt]
  cases hT : r.T with
  | node f σ bufs kids => rw [hT] at hn; exact ⟨σ, bufs, kids, by rw [← hn]; rfl⟩
  | phantom f σ => rw [hT] at hv; exact hv.elim

/-- **Each step of the reference run kinded** (`TwoImg.step`): where the reference and `img2` differ at kinded cells
only, the instruction at each step is `OpKinded` by its function's frame kinds, the frame's other cells agree, its
fixed cells holding `1` hold `1`. -/
theorem twoImg_step (hr : r.OkPre) (hκ : r.κ ≤ 28)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) {adv : Advice}
    {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) (hD : DiffCells r img2) :
    ∀ k < r.n, ∀ pc fp op, fp < maxCells → run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some op → ∃ T O, OpKinded T O op = true ∧ FrameKinds r.img img2 fp T O := by
  intro k hk pc fp op hfp hR hop
  obtain ⟨ins, hfetch, hOp, hsm⟩ := op_fetch hC hop
  have hpc := pc_lt hC hop
  obtain ⟨rd, hH, hX⟩ := hr.honest
  have hsize := hH.size
  have htot : r.T.total B2C.fs ≤ 2 ^ r.κ := le_two_pow_logMem _
  have hmc : 2 ^ r.κ ≤ maxCells := by unfold maxCells; exact Nat.pow_le_pow_right (by norm_num) hκ
  rcases (Ref.trace hr hrun).1 k hk _ hR with ⟨i, hi, hRi⟩ | ⟨I, hI, f, σ, bufs, kids, ht, j, hj, p, hp, hRp⟩
  · -- a prologue `SET` of the jump table, at `main`'s frame
    have hfp0 : fp = 0 := by
      have e : g ^ fp = g ^ 0 := by rw [pow_zero]; exact congrArg Registers.fp hRi
      exact gpow_inj (by unfold maxCells at hfp; omega) (by norm_num) e
    have hpci : pc = i := by
      have e : g ^ pc = g ^ i := congrArg Registers.pc hRi
      have := guest_pc_lt End.f0_mem hi
      rw [End.f0_entry, Nat.zero_add] at this
      have : 2 ^ guestProgram.logSize ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num)
        (le_trans guestProgram.logSize_le (by unfold maxLogBytecode; norm_num))
      exact gpow_inj hpc (by omega) e
    subst hfp0 hpci
    have hf0 := End.f0_fetch hi
    rw [show (g ^ pc : K) = addressOfIndex pc from rfl, hf0, Option.some.injEq] at hfetch
    subst hfetch
    have hs : Mode.offSmall (Data.f0.instructionAt pc) = true :=
      Mode.offSmall_instructionAt (List.all_eq_true.mp Mode.functions_offSmall _ End.f0_mem) pc
    obtain rfl := Mode.opOf_eq hs hOp hsm
    obtain ⟨o, k0, k1, hins, hq⟩ := End.f0_instr hi
    have hko : kindsJ 1 o = false := by
      have := List.all_eq_true.mp (by simpa only [ListK.allK_eq] using tableCells_kinds) _ hq
      simpa using this
    obtain ⟨I, hI, hI0, σ, bufs, kids, ht⟩ := main_inst hr
    refine ⟨kindsJ 1, fun _ => false, ?_, ⟨fun x hx => ?_, fun _ h => absurd h Bool.false_ne_true⟩⟩
    · rw [opKinded_opOfOff, hins]
      simp [OpKindedI, hko]
    · have := agree_cell hr hD hI ht B2C.idxOf_main hx
      rwa [hI0] at this
  · -- an instruction of a node instance, at its frame
    obtain ⟨n0, rfl, hn0, -, hf, hc, hfs, -, h1, h2⟩ := B2C.fn_of_idx hj
    have hmem := End.fnOf_mem h2
    have hwc := CompiledFunction.wellChunked_of_mem hmem
    rw [CompiledFunction.length_code hwc] at hp
    have hwithin : I.fp + B2C.fs f ≤ r.T.total B2C.fs := by
      have := honest_within_node hI ht (by
        rw [fsz_of_node (fs := B2C.fs) ht, ht]; show 0 < B2C.fs f; have := B2C.two_le_fs f; omega)
      rw [ht] at this; exact this
    have hfpI : fp = I.fp := by
      have e : g ^ fp = g ^ I.fp := congrArg Registers.fp hRp
      exact gpow_inj (by unfold maxCells at hfp; omega) (by omega) e
    have hpcI : pc = (fnOf (n0 + 1)).entryPc + p := by
      have e : g ^ pc = g ^ ((fnOf (n0 + 1)).entryPc + p) := congrArg Registers.pc hRp
      have := guest_pc_lt hmem hp
      have : 2 ^ guestProgram.logSize ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num)
        (le_trans guestProgram.logSize_le (by unfold maxLogBytecode; norm_num))
      exact gpow_inj hpc (by omega) e
    subst hfpI hpcI
    rw [show (g ^ ((fnOf (n0 + 1)).entryPc + p) : K) = addressOfIndex ((fnOf (n0 + 1)).entryPc + p) from rfl,
      guest_fetch hmem hp, Option.some.injEq] at hfetch
    subst hfetch
    have hs : Mode.offSmall ((fnOf (n0 + 1)).instructionAt p) = true :=
      Mode.offSmall_instructionAt (List.all_eq_true.mp Mode.functions_offSmall _ hmem) p
    obtain rfl := Mode.opOf_eq hs hOp hsm
    have hcode : (fnOf (n0 + 1)).instructionAt p ∈ (fnOf (n0 + 1)).code :=
      List.mem_of_getElem? (CompiledFunction.getElem?_code hwc hp)
    have hok := insOk_code h2 hcode
    simp only [insOk, Bool.and_eq_true] at hok
    refine ⟨kindsJ (n0 + 1), bitK (ckOj (n0 + 1)), ?_, ⟨fun x hx => agree_cell hr hD hI ht hj hx,
      fun x hx => ?_⟩⟩
    · rw [opKinded_opOfOff]; exact hok.1
    · -- a fixed cell holding `1`
      have hst := ckO_stat h1 h2 (by rw [← bitK_eq]; exact hx)
      have hS := B2C.shareOk_of h1 h2
      obtain ⟨h2x, hxn⟩ := B2C.stat_in hS hst
      obtain ⟨es, vs, hw, -, -⟩ := B2C.node_valid ht hj (insts_good r.T _ r.hdr hH.valid I hI)
      have hFH := B2C.b2Hyps.frame r.hdr rd r.T hr.name hH r.img hX.covers I hI f σ bufs kids ht (n0 + 1) hj es vs hw
      have hrd := hFH.stat _ hst h2x hxn
      simp only [B2C.PC.word, B2C.imm_one] at hrd
      refine refMem_of_read hκ (by rw [hfs] at hwithin; omega) ?_
      rw [← addressOfIndex]; exact hrd

end

end

end LeanVM.Guest.EndExec
