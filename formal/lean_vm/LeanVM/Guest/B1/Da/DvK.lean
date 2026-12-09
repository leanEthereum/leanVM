/-
  LeanVM.Guest.B1.Da.DvK

  `da_verify`'s completeness by a tree decorated over every heap: LeanDA's spec states.
-/

module

public import LeanVM.Guest.B1.Da.DvAt
public import LeanVM.Guest.B1.Da.CellTree
public import LeanVM.Guest.B1.Da.LevelsTree
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.Guest.Data.ValNames.«da_verify_cell»
import LeanVM.Guest.B1.Da.PadAt

/-!
# LeanDA's spec states

LeanDA's tokens never cross a node or the heap: `da_verify_cell`'s sponge links its own `KECCAK`s, every other hash is
a fresh pair. So a valid tree of `da_verify` of honest shape is decorated over every heap (`Tree.KSpecAll`) once each
node is `NodeK` (`nodeK_of_daD`): a function without `KECCAK`s, `da_verify` and `da_levels`' loops writing their pairs'
digests, `da_verify_cell` returning its symbols' digest (`DaD`). Those data come from the memory each callee reads:
a blob's region for its cell checks (`cellL_every`) and its tree, the roots' tree for the tree over the roots
(`dl_every`), so the callees' completeness carries them (`cellL_completeAtTBK`, `blobTree_completeAtBK`,
`dlRoots_completeAtBK`) up to `dv_completeAtB_zK`.

`DaKinds tk`: the token values the proof reads, none outside `da_verify_cell`'s sponge.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDTB LowDef Returns namedP flatCalls)
open LeanVM.Guest.Budget (NodeHonest NamedWithin)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## The functions and their token values -/

/-- LeanDA's functions without `KECCAK`s. -/
def daPlainL : List FnId :=
  [fn_idx% «da_padding», fn_idx% «da_vector», fn_idx% «da_factors__L13_L7_L0», fn_idx% «da_factors__L6_L7_L128»,
    fn_idx% «da_expand__L13_L7», fn_idx% «da_expand__L6_L7», fn_idx% «da_column_offsets»,
    fn_idx% «da_column_offsets_loop0», fn_idx% «da_column_offsets_loop1», fn_idx% «da_column_offsets_loop2»,
    fn_idx% «da_column_offsets_loop3», fn_idx% «da_column_offsets_loop4», fn_idx% «da_column_offsets_loop5»,
    fn_idx% «da_column_offsets_loop6», fn_idx% «da_weights», fn_idx% «da_pad», fn_idx% «da_pad_loop0»,
    fn_idx% «da_verify_loop0», fn_idx% «da_verify_blob», fn_idx% «da_verify_blob_loop0», fn_idx% «da_levels__L32_L5»,
    fn_idx% «da_levels__L128_L7»]

/-- The callees of `da_verify` that reach no `KECCAK`: call-closed. -/
def daFreeL : List FnId := daPlainL.take 17

/-- LeanDA's functions without token values. -/
def daNoTok : List FnId := fn_idx% «da_verify» :: daPlainL ++ dlPairs.map (·.1)

/-- **LeanDA's token values**: none in a function but `da_verify_cell`, whose token values are its sponge's links,
the values `514` to `528`. -/
def DaKinds (tk : FnId → V → Bool) : Prop :=
  (∀ f ∈ daNoTok, ∀ v, tk f v = false) ∧
    ∀ v, tk fn_idx% «da_verify_cell» v = decide (514 ≤ v.idx ∧ v.idx < 529)

theorem daPlain_free : ∀ f ∈ daPlainL, f ∉ keccakFns := by decide

/-- The free callees call only free callees. -/
noncomputable def daFreeOk : Bool :=
  daFreeL.all fun f => match coreProgram.find? f with
    | some fn => (Stmt.blockCallees fn.body).all daFreeL.contains
    | none => true

theorem daFree_ok : daFreeOk = true := by decide +kernel

/-! ## The nodes' data -/

/-- **A node of `da_verify`'s tree, its data**: a function without `KECCAK`s, `da_verify` or a loop of `da_levels`
whose pair hash writes its digest, `da_verify_cell` returning its symbols' digest. -/
def DaD (f : FnId) (σ : Val) : Prop :=
  f ∈ daPlainL ∨ (f = fn_idx% «da_verify» ∧ PairD (dvKeep.map σ)) ∨
    (∃ b, (f, b) ∈ dlPairs ∧ PairD ((dlKeep b).map σ)) ∨ (f = fn_idx% «da_verify_cell» ∧ DcD σ)

theorem dlMem_pairs : ∀ e ∈ dlMem, (e.1, e.2.2.2) ∈ dlPairs := by decide

theorem dlTops_plain : ∀ f ∈ dlTab.map (·.2.1), f ∈ daPlainL := by decide

theorem daD_of_dlD {f : FnId} {σ : Val} (h : DlD f σ) : DaD f σ := by
  obtain ⟨hf | ⟨e, he, rfl⟩, hp⟩ := h
  · exact Or.inl (dlTops_plain f hf)
  · obtain ⟨f, k, lvl, b⟩ := e
    refine Or.inr (Or.inr (Or.inl ⟨b, dlMem_pairs _ he, ?_⟩))
    have := hp k lvl b he
    simpa [PairD, dlKeep] using this

theorem daD_of_cellD {f : FnId} {σ : Val} (h : CellD f σ) : DaD f σ := by
  rcases h with rfl | ⟨rfl, hd⟩
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, hd⟩))

/-- **The free callees' trees**: a valid tree of one is `DaD` at every node. -/
theorem daFree_every {rd : Reader} {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hn : t.name ∈ daFreeL) : t.Every DaD := by
  refine every_of_everyIn (S := (· ∈ daFreeL)) (fun f hf fn hfn => ⟨fun g hg => ?_, fun _ _ _ _ _ =>
    Or.inl (List.mem_of_mem_take hf)⟩) t hv hn
  have h := List.all_eq_true.mp daFree_ok f hf
  rw [hfn] at h
  exact List.elem_iff.mp (List.all_eq_true.mp h g hg)

/-! ## Each node decorated -/

theorem dv_temps : ∀ v ∈ dvKeep, v ∉ coreProgram.temps fn_idx% «da_verify» := by decide +kernel

theorem dl_temps : ∀ p ∈ dlPairs, ∀ v ∈ dlKeep p.2, v ∉ coreProgram.temps p.1 := by decide +kernel

theorem dc_temps : ∀ v ∈ dcKeep, v ∉ coreProgram.temps fn_idx% «da_verify_cell» := by decide +kernel

theorem dcKeep_idx : ∀ v ∈ dcKeep, ¬ (514 ≤ v.idx ∧ v.idx < 529) := by decide +kernel

/-- `da_verify_cell`'s atoms neither copy nor load a link of its sponge. -/
theorem dc_atoms_ok : ∀ a ∈ dcAtoms, (∀ x y, a = .copy x y → ¬ (514 ≤ x.idx ∧ x.idx < 529)) ∧
    ∀ x p off, a = .load x p off → ¬ (514 ≤ x.idx ∧ x.idx < 529) := by
  intro a ha
  have h : dcAtoms.all (fun a => match a with
      | .copy x _ => !(decide (514 ≤ x.idx ∧ x.idx < 529))
      | .load x _ _ => !(decide (514 ≤ x.idx ∧ x.idx < 529))
      | _ => true) = true := by decide +kernel
  have := List.all_eq_true.mp h a ha
  cases a <;> simp_all <;> omega

/-- `da_verify_cell`'s sponge's states: link `514 + k` the state after `k + 1` blocks. -/
noncomputable def dcSp (σ : Val) (v : V) : KeccakState :=
  if 514 ≤ v.idx ∧ v.idx < 529 then dcState σ (v.idx - 514 + 1) else zeroState

variable {tk : FnId → V → Bool}

/-- **Each node of `DaD` is decorated on its own.** -/
theorem nodeK_of_daD (hK : DaKinds tk) {f : FnId} {σ : Val} (h : DaD f σ) : NodeK coreProgram tk f σ := by
  have hno : ∀ g ∈ daNoTok, ∀ v, tk g v = false := hK.1
  rcases h with hp | ⟨rfl, hd⟩ | ⟨b, hb, hd⟩ | ⟨rfl, hd⟩
  · exact NodeK.of_none (hno f (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))
      (KNode.of_free (daPlain_free f hp))
  · exact NodeK.of_none (hno _ List.mem_cons_self)
      (da_verify_knode (fun v hv => ⟨hno _ List.mem_cons_self v, dv_temps v hv⟩) hd)
  · have hn : f ∈ daNoTok := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hb, rfl⟩))
    exact NodeK.of_none (hno f hn)
      (da_levels_loop_knode hb (fun v hv => ⟨hno f hn v, dl_temps _ hb v hv⟩) hd)
  · have htk := hK.2
    refine ⟨dcSp σ, da_verify_cell_knode (fun v hv => ⟨by rw [htk]; simpa using dcKeep_idx v hv, dc_temps v hv⟩)
      (fun k hk => by rw [htk]; simp; omega) (fun k hk => ?_) hd, fun fn es vs hf hw => ?_⟩
    · show (if 514 ≤ 514 + k ∧ 514 + k < 529 then dcState σ (514 + k - 514 + 1) else zeroState) = _
      split_ifs with h
      · rw [Nat.add_sub_cancel_left]
      · omega
    · rw [find_da_verify_cell] at hf
      cases hf
      rw [walk_straight dc_straight, Out.ret.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun x y hx hxt => ?_, fun x p off hx => ?_⟩
      · rw [da_verify_cell_params] at hp
        simp at hp
        subst hp
        rw [htk]; decide
      · rw [htk]; simp at hp; rcases hp with rfl | rfl | rfl <;> decide
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
        cases he
        rw [htk] at hxt
        exact absurd (of_decide_eq_true hxt) ((dc_atoms_ok _ ha).1 x y rfl)
      · obtain ⟨a, ha, he⟩ := List.mem_map.mp hx
        cases he
        rw [htk]
        exact decide_eq_false ((dc_atoms_ok _ ha).2 x p off rfl)

/-! ## The callees' completeness, with their data -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Strengthening by a property of every valid tree of the predicate** on the memories it runs on. -/
theorem completeAtDTB_and_validT {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T Q : Tree → Prop} {B : ℕ} (h : CompleteAtDTB fs cert k f Lin args Out T B)
    (hQ : ∀ rd, LowDef k rd → MemL rd Lin → ∀ (t : Tree) rets, t.name = f → t.Valid coreProgram rd args rets →
      T t → Q t) :
    CompleteAtDTB fs cert k f Lin args Out (fun t => T t ∧ Q t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hrest⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hrest⟩, hT, hQ rd hl (Main.memL_append.mp hm).2 t rets hn' hv hT⟩⟩

/-- **The cell loop, its cell checks returning their symbols' digests.** -/
theorem cellL_completeAtTBK {B : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «da_verify_blob_loop0» (fun a => a.getD 0 0 = 1) (fun _ => B))
    {i bb bw : ℕ} {q : ℕ → ℕ} {syms : ℕ → ℕ → List E} {z : E} {Lin : Layout}
    (hsl : ∀ k, (syms i k).length = 128) (hWm : (bw, wtsCells q) ∈ Lin) (hCm : ∀ k < 128, (q k, colRun z k) ∈ Lin) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob_loop0» ((bb, regionCells syms z i) :: Lin)
      [1, gen ^ bw, gen ^ bb] (Returns [])
      (fun t => cellLFrom (fun k => cellNH (syms i k)) 128 0 t ∧ t.Every CellD) B :=
  completeAtDTB_and_validT (cellL_completeAtTB hT hsl List.mem_cons_self (List.mem_cons_of_mem _ hWm)
    fun k hk => List.mem_cons_of_mem _ (hCm k hk)) fun _ _ hm t _ _ hv hc =>
      cellL_every hsl (reads_of_memL hm List.mem_cons_self) 128 0 t rfl hc hv rfl

/-- **A blob's tree, its loops writing their pairs' digests.** -/
theorem blobTree_completeAtBK {SB : FnId → ℕ}
    (hdl : TotalLe coreProgram fs fn_idx% «da_levels__L128_L7» (fun _ => SB fn_idx% «da_levels__L128_L7»))
    {r i : ℕ} (hi : i < r) {syms : ℕ → ℕ → List E} {z : E} (bb : ℕ) :
    CompleteAtDTB fs cert 16 fn_idx% «da_levels__L128_L7» [(bb, regionCells syms z i)] [gen ^ bb]
      (Returns (digestCells (blobLeaf r syms i))) (fun t => True ∧ t.Every DlD) (SB fn_idx% «da_levels__L128_L7») :=
  completeAtDTB_and_validT (blobTree_completeAtB fs cert hdl hi bb) fun _ _ hm t _ hn hv _ => by
    have hlen := length_blobLeaves syms i
    have hregR := reads_of_memL hm List.mem_cons_self
    rw [regionCells, List.append_assoc, readsAt_append] at hregR
    exact dl_every (Or.inr rfl) (by rw [hlen]; norm_num) (treeMem_of_reads (by rw [hlen]; norm_num) hregR.1) hv hn


/-- **The tree over the roots, its loops writing their pairs' digests.** -/
theorem dlRoots_completeAtBK {SB SK : FnId → ℕ} (hS : DvStaticB fs SB SK) {r L : ℕ}
    (hL : 2 ^ L = LeanDa.maxRows) {syms : ℕ → ℕ → List E} (bb : ℕ) :
    CompleteAtDTB fs cert 16 (daLevelsName L) [(bb, rootsCells r L syms)] [gen ^ bb]
      (Returns (digestCells (daTree r L syms))) (fun t => True ∧ t.Every DlD) (SB (daLevelsName L)) :=
  completeAtDTB_and_validT (dlRoots_completeAtB fs cert hS hL bb) fun _ _ hm t _ hn hv _ => by
    have hLm : L = 5 := Nat.pow_right_injective le_rfl (show 2 ^ L = 2 ^ 5 by rw [hL]; decide)
    have hT := reads_of_memL hm List.mem_cons_self
    rw [rootsCells, readsAt_append] at hT
    exact dl_every (Or.inl hLm) (length_rootLeaves r L syms)
      (treeMem_of_reads (length_rootLeaves r L syms) hT.1) hv hn

/-- **`da_verify_blob`'s honest shape with its callees' data**: its cell checks returning their symbols' digests, its
tree's loops writing their pairs' digests. -/
def blobNHK (fs : FnId → ℕ) (SB SK : FnId → ℕ) (syms : ℕ → ℕ → List E) (i : ℕ) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «da_verify_blob» (fun _ => True) (flatCalls blobPre) (fun _ => [641])
    (namedP fs [fn_idx% «da_verify_blob_loop0», fn_idx% «da_levels__L128_L7»]
      [cellB fs SK, SB fn_idx% «da_levels__L128_L7»]
      [fun t => cellLFrom (fun k => cellNH (syms i k)) 128 0 t ∧ t.Every CellD, fun t => True ∧ t.Every DlD])

/-- **`da_verify_blob` complete by a tree of `blobNHK`** (`blob_completeAtB`). -/
theorem blob_completeAtBK {SB SK : FnId → ℕ}
    (hcl : TotalLeOn coreProgram fs fn_idx% «da_verify_blob_loop0» (fun a => a.getD 0 0 = 1)
      (fun _ => cellB fs SK))
    (hdl : TotalLe coreProgram fs fn_idx% «da_levels__L128_L7» (fun _ => SB fn_idx% «da_levels__L128_L7»))
    {r i : ℕ} (hi : i < r) {syms : ℕ → ℕ → List E} (hsl : ∀ k, (syms i k).length = 128) {z : E}
    (hdot : ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0) {bw : ℕ} {q : ℕ → ℕ} {Lin : Layout}
    (hWm : (bw, wtsCells q) ∈ Lin) (hCm : ∀ k < 128, (q k, colRun z k) ∈ Lin) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify_blob» Lin [gen ^ bw]
      (Returns (digestCells (blobLeaf r syms i))) (blobNHK fs SB SK syms i)
      (fs fn_idx% «da_verify_blob» + 641 + (cellB fs SK + SB fn_idx% «da_levels__L128_L7»)) :=
  blob_completeAtBT fs cert hdot (fun _ => cellL_completeAtTBK hcl hsl hWm hCm) (blobTree_completeAtBK hdl hi)

variable {rd : Reader}

theorem blob_every {SB SK : FnId → ℕ} {syms : ℕ → ℕ → List E} {i : ℕ} {t : Tree} {args rets : List E}
    (h : blobNHK fs SB SK syms i t) (hv : t.Valid coreProgram rd args rets) : t.Every DaD :=
  every_of_nodeHonest h hv (fun _ _ => Or.inl (by decide)) fun T hT k _ _ hk _ => by
    simp only [namedP, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with h | h <;> rw [h] at hk
    · exact Tree.Every.mono (fun _ _ => daD_of_cellD) hk.2.2
    · exact Tree.Every.mono (fun _ _ => daD_of_dlD) hk.2.2

theorem blobL_every {SB SK : FnId → ℕ} {syms : ℕ → ℕ → List E} {r : ℕ} :
    ∀ n i (t : Tree) {args rets : List E}, blobLFrom r (blobNHK fs SB SK syms) n i t →
      t.Valid coreProgram rd args rets → t.Every DaD
  | 0, _, _, _, _, h, _ => h.elim
  | n + 1, i, _, _, _, h, hv =>
    every_of_nodeHonest h hv (fun _ _ => Or.inl (by decide)) fun T hT k _ _ hk hkv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with h | h <;> rw [h] at hk
      · exact blob_every hk hkv
      · exact blobL_every n (i + 1) k hk hkv

theorem blobLFrom_mono {r : ℕ} {Tb Tb' : ℕ → Tree → Prop} (h : ∀ i t, Tb i t → Tb' i t) :
    ∀ n i t, blobLFrom r Tb n i t → blobLFrom r Tb' n i t
  | 0, _, _, ht => ht
  | n + 1, i, _, ht => nodeHonest_mono ht (.cons (h i) (.cons (blobLFrom_mono h n (i + 1)) .nil))

/-- **`da_verify`'s tree with its callees' data is `DaD` at every node.** -/
theorem dv_every {SB SK : FnId → ℕ} {r L : ℕ} {syms : ℕ → ℕ → List E} {z : E} {t : Tree} {args rets : List E}
    (h : NodeHonest coreProgram fn_idx% «da_verify» (dvQz r L z) (flatCalls dvP) (fun _ => dvSizes r L)
      (namedP fs [fn_idx% «da_padding», fn_idx% «da_vector», fn_idx% «da_weights», fn_idx% «da_verify_loop0»,
        fn_idx% «da_pad», daLevelsName L] (dvKBs fs SB SK r L)
        (dvTsCT r L (blobLFrom r (blobNHK fs SB SK syms) r 0) fun t => True ∧ t.Every DlD)) t)
    (hv : t.Valid coreProgram rd args rets) : t.Every DaD :=
  every_of_nodeHonest h hv (fun σ hq => Or.inr (Or.inl ⟨rfl, by simpa [PairD, dvKeep] using hq.2⟩))
    fun T hT k _ _ hk hkv => by
      simp only [namedP, dvKBs, dvTsCT, List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with h | h | h | h | h | h <;> rw [h] at hk
      · exact daFree_every hkv (by rw [hk.1.1]; decide)
      · exact daFree_every hkv (by rw [hk.1.1]; decide)
      · exact daFree_every hkv (by rw [hk.1.1]; decide)
      · exact blobL_every r 0 k hk.2 hkv
      · exact daFree_every hkv (by rw [hk.1.1]; decide)
      · exact Tree.Every.mono (fun _ _ => daD_of_dlD) hk.2.2

/-- **`da_verify` is complete by a tree decorated over every heap** (`dv_completeAtB_z`): a tree of its honest shape
exposing the hinted words, each of its nodes' `KECCAK`s exact on the states the decoration names, LeanDA's token
values as `DaKinds` gives them. -/
theorem dv_completeAtB_zK (hK : DaKinds tk) (hrf : Lift.RunsFit fs cert) {SB SK : FnId → ℕ}
    (hS : DvStaticB fs SB SK) {r L : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ LeanDa.maxRows) (hL : 2 ^ L = LeanDa.maxRows)
    {syms : ℕ → ℕ → List E} (hsl : ∀ i j, (syms i j).length = 128)
    {z : E} (hdot : ∀ i < r, ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0)
    {Lin : Layout} {tb : ℕ} (hbt : ∀ rd, MemL rd Lin → CountWords rd (gen ^ tb))
    (hbr : ∀ v ≤ LeanDa.maxRows, RegionL Lin (tb + v)) :
    CompleteAtDTB fs cert 16 fn_idx% «da_verify» Lin [gen ^ tb]
      (Returns (digestCells (daRoot r L syms) ++ [z]))
      (fun t => dvNHzC r L z (blobLFrom r (fun i => blobNH fs SB SK syms i) r 0) t ∧ t.KSpecAll coreProgram tk)
      (dvB fs SB SK r L) := by
  have h := dv_completeAtB_zT fs cert hrf hS hr1 hr hL hbt hbr (Tb := blobNHK fs SB SK syms)
    (Tl := fun t => True ∧ t.Every DlD)
    (fun i hi _ _ _ hW hC => blob_completeAtBK hS.cell hS.dl7 hi (hsl i) (hdot i hi) hW hC)
    (dlRoots_completeAtBK hS hL)
  refine (completeAtDTB_and_validT h fun _ _ _ t _ _ hv hT =>
    Tree.KSpec.of_local t hv ((dv_every hT hv).mono fun _ _ => nodeK_of_daD hK)).mono le_rfl fun t ht => ⟨?_, ht.2⟩
  refine nodeHonest_mono ht.1 ?_
  simp only [namedP, dvKBs, dvTsCT, dvTsC]
  refine .cons (fun _ h => h.2) (.cons (fun _ h => h.2) (.cons (fun _ h => h.2) (.cons (fun _ h => ?_)
    (.cons (fun _ h => h.2) (.cons (fun _ _ => trivial) .nil)))))
  refine blobLFrom_mono (fun i t hb => nodeHonest_mono hb ?_) r 0 _ h.2
  simp only [namedP, blobTs]
  exact .cons (fun _ h => ⟨h.1, h.2.1⟩) (.cons (fun _ h => ⟨h.1, trivial⟩) .nil)

end

end LeanVM.Guest.B1.Da
