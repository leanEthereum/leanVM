/-
  LeanVM.Guest.B1.Digest.MonoOwnK

  The gap walk's token values in the guest, and its owner on them.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwn
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
public import LeanVM.Guest.B1.Digest.CcOwn

/-!
# The gap walk on the guest's token values

`monoKinds_guest`: the guest's token values (`guestTk`) are the gap walk's (`MonoKinds`), from the generated table,
by the kernel. `mono_ownerG`: `mono_owner` on them. `childDigestMono_okKO`: `child_claim_list_digest` complete
on the gap walk by a tree owning its records (`CcOwn`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

theorem mono_bits : tokBits fn_idx% «child_claim_list_mono» = mcBits ∧
    tokBits fn_idx% «child_claim_list_mono_loop0» = mlGroupBits ∧
    tokBits fn_idx% «child_claim_list_mono_loop1» = mlBigBits ∧
    tokBits fn_idx% «child_claim_list_mono_loop2» = mlGroupBits ∧
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => tokBits (ccmLastIdx k f + 1) == mlastBits k f) =
      true := by
  decide +kernel

/-- **The gap walk's token values in the guest.** -/
theorem monoKinds_guest : MonoKinds guestTk := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := mono_bits
  refine ⟨fun v => by simp [tkOf, h0], fun v => by simp [tkOf, h1], fun v => by simp [tkOf, h2],
    fun v => by simp [tkOf, h3], fun k hk f hf v => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h4 k (List.mem_range.mpr hk)) f (List.mem_range.mpr hf)
  simp only [beq_iff_eq] at this
  simp [tkOf, this]

/-- **`mono_owner` on the guest's token values.** -/
theorem mono_ownerG {n eP rg L : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23)
    {rd : Reader} (hl : cells.length = claimCells * n) (hmem : ChildMem rd rg eP L n o cells (fun _ => base))
    (hinc : ∀ j < n, mStart o j ≤ o j) {rets : List E} (hd : rets = digestCells (keccak256 (cellsBytes cells)))
    {ws : List Pop} (hws : ws = gapPops o 0 n) {fs : FnId → ℕ} {cert : FnId → V → ℕ} (k : Tree) (q : ℕ × ℕ)
    (hv : k.Valid coreProgram rd [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] rets)
    (hH : monoHonest n k) (hp : k.pops coreProgram rd = ws) (hpl : k.Placed coreProgram fs cert q) :
    k.TokOwn coreProgram guestTk ∧
      (∀ A, accsAt A (k.accs coreProgram guestTk) = [] ∨
        accsAt A (k.accs coreProgram guestTk) = [(true, A), (false, A)]) ∧
      k.KSpecOn coreProgram guestTk (fun A => ∃ b, (b, A) ∈ k.accs coreProgram guestTk) ∧
      k.TokCover coreProgram guestTk :=
  mono_owner monoKinds_guest hn0 hn hl hmem hinc hd hws k q hv hH hp hpl

open LeanVM.Guest.B1 (CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL ccHonest ccHint)

/-- **`child_claim_list_digest` complete on the gap walk, owning its records** (`CcOwn`), its last claims'
`KECCAK`s exact given their tokens. -/
theorem childDigestMono_okKO (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} {Lin : Layout} {eP rg L n : ℕ}
    {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ} (hκ : 23 ≤ κ) (hn : n < 2 ^ 23)
    (hl : cells.length = claimCells * n) (hL : L < 2 ^ 23) (hinc : ∀ j < n, mStart o j ≤ o j)
    (hend : mStart o n ≤ L) (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)) (d0 d1 : E)
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => ((ccHonest n true t ∧ t.pops coreProgram rd = ccPopsW n (ccHint true) (gapPops o 0 n)) ∧
        MonoLastAll (clPre n cells) t) ∧ CcOwn guestTk t)
      (ccBM fs SB true n) :=
  completeAtDTBR_and_placed (childDigestMono_okK fs cert hκ hn hl hL hinc hend hmem hR2 hR3 hLS d0 d1 hd)
    fun rd _ hLin t rets Lout _ ho hv hpl hT => by
      obtain ⟨rfl, -⟩ := ho
      exact cc_own anyKinds_guest.1 anyKinds_guest.2.1 hn hv hT.1.1 hT.1.2 hpl fun k q hn0 hkv hkH hkp hkq =>
        let h := mono_ownerG hn0 hn hl (hmem rd hLin) hinc hd rfl k q hkv hkH hkp hkq
        ⟨h.1.2.1, h.2.1, h.2.2.1, h.2.2.2⟩

end

end LeanVM.Guest.B1.Digest
