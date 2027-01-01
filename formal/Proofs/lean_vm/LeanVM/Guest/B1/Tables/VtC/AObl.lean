/-
  LeanVM.Guest.B1.Tables.VtC.AObl

  `verify_tables`' honest choices for its lift obligations (`VtObl`): its callees' data, its own
  buffers' words, its returns and its node's valuation's property, and the obligations' statements
  on them.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.APrefix
public import LeanVM.Guest.B1.Tables.VtC.Pops
public import LeanVM.Guest.B1.Tables.VtWords
public import LeanVM.Guest.Budget.Weighs
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
import LeanVM.Guest.LitRef
import LeanVM.Guest.B1.Tables.Vt.EvalsT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»

/-!
# The honest choices

`VtHonest.vtD`: the callees' data (`VtHonest.kidsIn`) on the prefix's valuation `σS` and what it reads
`linP`. `VtHonest.ownF`: the own buffers' words, the round records naming the rounds loop's frames at
`fps[125]`. `VtHonest.retsF`: the returns, the final state's run at the frame's cell of `vtLastOut`.
`VtHonest.vtQ`: the node's valuation is the oracle's at its frame pointer and callees' frame pointers,
on a memory defined below `2^14` holding the caller's buffers, the frame runs and the own buffers, its
dispatches resolved.

The obligations on them, each proved in its module: `VtPureOk` (the prefix's callees, `APure`),
`VtEpcOk` (`eq_prefix_chain_rev`), `VtTreeOk` (the node's tree within its weights, popping its honest entries and exact, `ATree`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- **The callees' data**: the prefix's valuation and words at each frame pointer. -/
noncomputable def vtD (cert : FnId → V → ℕ) (fs : FnId → ℕ) (κ : ℕ) (S₀ : KeccakState) : VtKidsIn :=
  H.kidsIn B fs (H.σS B cert fs κ S₀) (H.linP B fs S₀)

/-- **The own buffers' words**, the rounds loop framed at `fps[125]`. -/
noncomputable def ownF (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ) (fps : List ℕ) : List (List E) :=
  H.ownW B (vtTr fs cert fp (fps.getD lit% vtNPre 0))

/-- **The returns**: the final state's run, the cursor past the words, `g^n`, the bytecode's value, the
challenge, where the column evaluations start. -/
noncomputable def retsF (cert : FnId → V → ℕ) (fp : ℕ) : List E :=
  [ptr (vtRunAt cert vtLastOut fp), ptr B.cur * gen ^ H.words.length, gen ^ H.n, H.bv, H.rWord, ptr B.cur * gen ^ H.cewAt]

/-- **The node's valuation**: the oracle's at the frame pointer `fp` and the callees' `fps`, on a
memory defined below `2^14` holding the caller's buffers (the state run `fs0` points at holding
`S₀`), the frame runs and the own buffers, its dispatches resolved. -/
def vtQ (cert : FnId → V → ℕ) (fs : FnId → ℕ) (S₀ : KeccakState) (fp : ℕ) (fps : List ℕ) (rd : Reader)
    (σ : Val) : Prop :=
  σ = vtσ rd (vtWb H cert fs fp) (H.args B) ∧ LowDef 14 rd ∧ MemL rd (H.linLAt B S₀) ∧
    MemL rd (vtLret cert H.S' fp ++ vtLfr cert H.Sz fp) ∧
    MemL rd (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) ∧
    ∀ s ∈ vtPre, DispOk σ s

theorem shW_length : H.shW.length = 12 := by simp [VtHonest.shW]

/-- **The own buffers' words fill their allocations.** -/
theorem ownW_lengths (tr : ℕ → E) : (H.ownW B tr).map List.length = H.sizes := by
  have r : ∀ (m : ℕ) (f : ℕ → List E) (k : ℕ), (∀ i, (f i).length = k) →
      ((List.range m).map f).map List.length = List.replicate m k := fun m f k hf ↦ by
    apply List.ext_getElem (by simp)
    intro j _ _
    simp [hf]
  have hsh : H.shW.map List.length = H.shSizes := by
    simp only [VtHonest.shW, VtHonest.shSizes, List.map_flatMap, List.map_cons, List.map_nil,
      vtShEqW_length, vtShGW_length, VtHonest.μ]
  simp only [VtHonest.ownW, VtHonest.sizes, List.map_append, hsh,
    r 4 _ 34 (fun _ ↦ offBits_length _), r lit% nTableBlocks _ 9 (fun _ ↦ offDigits_length _ _),
    r lit% nCountBlocks _ 9 (fun _ ↦ offDigits_length _ _)]
  rw [show List.replicate lit% (nTableBlocks + nCountBlocks) 9 =
      List.replicate lit% nTableBlocks 9 ++ List.replicate lit% nCountBlocks 9 from
    (List.replicate_add lit% nTableBlocks lit% nCountBlocks 9).symm]
  simp [VtHonest.μ, vtGKeyW, vtGSizeW, vtGBaseW, vtGOrdW, vtIdxBufW, zcRoundsW_len, zcCprodW, zcRkW]
  omega

theorem forall₂_length_le : ∀ l : List (List E), List.Forall₂ (fun c s => c.length ≤ s) l (l.map List.length)
  | [] => .nil
  | _ :: l => .cons le_rfl (forall₂_length_le l)

/-- The own buffers' words fit their allocations. -/
theorem ownF_fit (cert : FnId → V → ℕ) (fs : FnId → ℕ) (fp : ℕ) (fps : List ℕ) :
    List.Forall₂ (fun c s => c.length ≤ s) (H.ownF B cert fs fp fps) H.sizes := by
  have := forall₂_length_le (H.ownF B cert fs fp fps)
  rwa [VtHonest.ownF, ownW_lengths] at this

end VtHonest

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The callees' bounds in call order, the rounds loop at `n` rounds. -/
noncomputable def vtBsW (W : VtWords fs) (n : ℕ) : List ℕ := vtBs W.Kf W.Ksh (vtRunB fs W.K10 n)

/-- **The prefix's callees complete within their bounds**, by exact trees. -/
def VtPureOk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (H : VtHonest) (B : VtBases) (S₀ : KeccakState)
    (W : VtWords fs) : Prop :=
  ∀ fp, KidsDem fs cert κ exT
    ((flatCalls vtPreA ((H.vtD B cert fs κ S₀).σS fp)).map
      (pureKidD ((H.vtD B cert fs κ S₀).σS fp) ((H.vtD B cert fs κ S₀).LinP fp)))
    (vtBsW W H.n)

/-- **`eq_prefix_chain_rev` complete within its bound**, by an exact tree. -/
def VtEpcOk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (H : VtHonest) (B : VtBases) (S₀ : KeccakState)
    (W : VtWords fs) : Prop :=
  ∀ fp, CompleteAtDem fs cert κ fn_idx% «eq_prefix_chain_rev» (fun _ ↦ (H.vtD B cert fs κ S₀).LE fp)
    [ptr ((H.vtD B cert fs κ S₀).peq fp), (H.vtD B cert fs κ S₀).chi, ptr ((H.vtD B cert fs κ S₀).bk fp),
      ptr ((H.vtD B cert fs κ S₀).z1 fp), gen ^ (H.vtD B cert fs κ S₀).n]
    (fun _ rets L Ld ↦ (rets = [] ∧ L = []) ∧ Ld = []) exT ((vtBsW W H.n).getD lit% (vtNPre + 1) 0)

/-- **The node's tree within its weights and exact**, from its valuation's property and its callees'
trees exact. -/
def VtTreeOk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (H : VtHonest) (B : VtBases) (S₀ : KeccakState)
    {ω : Opcode → FnId → ℕ} (Ww : VtWeights ω) : Prop :=
  ∀ rd t rets, LowDef κ rd → MemL rd (H.linLAt B S₀) → t.Valid coreProgram rd (H.args B) rets →
    (∃ fp fps σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ H.vtQ B cert fs S₀ fp fps rd σ ∧
      KidsT (flatCalls vtPre σ) (((H.vtD B cert fs κ S₀).kids fs cert fp).map fun _ => exT rd) ks) →
    ((∀ op, Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) t) ∧ VtPops H rd t) ∧
      t.Every (ExactAt coreProgram rd)

end
end LeanVM.Guest.B1.Tables
