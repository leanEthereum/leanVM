/-
  LeanVM.Guest.B1.Digest.ClaimOwnK

  `claim_list_digest`'s completeness by a tree owning its records on the guest's token values.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwn
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

/-!
# The claim list, complete and owning its records

`clKinds_guest`: the guest's token values (`guestTk`) are the claim list's (`ClKinds`), from the generated table, by
the kernel. `ClOwn t`: `t`'s token accesses agree, each cell stored and read at most once, and it has spec states on
the cells it accesses.
`claim_list_digest_completeAtTBKO`: `claim_list_digest_completeAtTBK` by a tree with `ClOwn`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1 (CompleteAtDTB Returns LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

theorem cl_bits : tokBits fn_idx% «claim_list_digest» = 0 ∧ tokBits fn_idx% «list_split» = 0 ∧
    tokBits fn_idx% «claim_list_tail__L0» = 0 ∧ tokBits fn_idx% «claim_list_tail__L1» = 0 ∧
    tokBits fn_idx% «claim_list_chain» = clChainBits ∧ tokBits fn_idx% «claim_list_chain_loop0» = clLoopBits ∧
    tokBits fn_idx% «claim_list_chain_loop1» = clLoop1Bits ∧ tokBits fn_idx% «claim_list_chain_loop2» = clLoopBits ∧
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => tokBits (clLastIdx k f + 1) == clLastBits k f) =
      true := by
  decide +kernel

/-- **The claim list's token values in the guest.** -/
theorem clKinds_guest : ClKinds guestTk := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := cl_bits
  refine ⟨fun v => by simp [tkOf, tb, h0], fun v => by simp [tkOf, tb, h1], fun v => by simp [tkOf, tb, h2],
    fun v => by simp [tkOf, tb, h3], fun v => by simp [tkOf, h4], fun v => by simp [tkOf, h5],
    fun v => by simp [tkOf, h6], fun v => by simp [tkOf, h7], fun k hk f hf v => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h8 k (List.mem_range.mpr hk)) f (List.mem_range.mpr hf)
  simp only [beq_iff_eq] at this
  simp [tkOf, this]

/-- **The claim list owns its records**: its token accesses agree, each cell stored then read once at most, and it has
spec states on the cells it accesses; its chain owns its records (`TokCover`). -/
def ClOwn (t : Tree) : Prop :=
  AccsOk [] (t.accs coreProgram guestTk) ∧
    (∀ A, accsAt A (t.accs coreProgram guestTk) = [] ∨
      accsAt A (t.accs coreProgram guestTk) = [(true, A), (false, A)]) ∧
    t.KSpecOn coreProgram guestTk (fun A => ∃ b, (b, A) ∈ t.accs coreProgram guestTk) ∧
    t.TokCover coreProgram guestTk

/-- **Strengthening by a property of every valid placed tree satisfying the predicate**, on the memories it runs
on, at its returns. -/
theorem completeAtDTB_and_placed {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {T Q : Tree → Prop} {B : ℕ}
    (h : CompleteAtDTB fs cert k f Lin args Out T B)
    (hQ : ∀ (rd : Reader), LowDef k rd → MemL rd Lin → ∀ (t : Tree) (rets : List E) (Lout : Layout) (p : ℕ × ℕ),
      Out rets Lout → t.Valid coreProgram rd args rets → t.Placed coreProgram fs cert p → T t → Q t) :
    CompleteAtDTB fs cert k f Lin args Out (fun t => T t ∧ Q t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hb, hpl, hrest⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hb, hpl, hrest⟩, hT, hQ rd hl (Main.memL_append.mp hm).2 t rets Lout _ ho hv hpl hT⟩⟩

/-- **`claim_list_digest_completeAtTBK`, its tree owning its records** (`ClOwn`). -/
theorem claim_list_digest_completeAtTBKO (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP n : ℕ}
    {cells : List E} (hn : n < 2 ^ 23) (hl : cells.length = claimCells * n)
    (hLe : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ eP) cells) (hRe : ∀ i < cells.length, RegionL Lin (eP + i))
    {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL0 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre (fun a => logG (a.getD 1 0) *
      Main.iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»))
    (hL1 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre (fun a => logG (a.getD 1 0) *
      Main.iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»))
    (hL2 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop2» LoopPre (fun a => logG (a.getD 1 0) *
      Main.iterK fs SK fn_idx% «claim_list_chain_loop2» + fs fn_idx% «claim_list_chain_loop2»))
    (hT0 : TotalLe coreProgram fs fn_idx% «claim_list_tail__L0» (fun _ => SB fn_idx% «claim_list_tail__L0»))
    (hT1 : TotalLe coreProgram fs fn_idx% «claim_list_tail__L1» (fun _ => SB fn_idx% «claim_list_tail__L1»))
    {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» Lin [gen ^ eP, gen ^ n] (Returns [d0, d1])
      (fun t => (NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t ∧
        LastTokAll (clPre n cells) t) ∧ ClOwn t)
      (clB fs SB SK n) :=
  completeAtDTB_and_placed
    (claim_list_digest_completeAtTBK fs cert hn hl hLe hRe hLS hL0 hL1 hL2 hT0 hT1 hd)
    fun rd _ hLin t rets Lout _ ho hv hpl hT => by
      obtain ⟨rfl, -⟩ := ho
      rw [hd] at hv
      exact cl_own clKinds_guest hn hl (hLe rd hLin) hv hT.1 hpl

end

end LeanVM.Guest.B1.Digest
