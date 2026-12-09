/-
  LeanVM.Guest.B1.Digest.AnyOwn

  `child_claim_list_any`'s tree owns its chain buffer's token cells: its token accesses agree, each cell stored once
  then read once, and its spec decoration holds on every heap extending the sponge states its records hold.
-/

module

public import LeanVM.Guest.B1.Digest.AnyOwnNode
public import LeanVM.Guest.B1.Digest.ClaimOwn
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Guest.Value.Bits

/-!
# The walk by hinted indices owns its records

* `ListOwn tk t`: `t` owns the cells it accesses (`Tree.TokOwn`), stores then reads each once, and has spec states
  on them; `CcOwn tk t`: the same at a family root, owners covering it (`Tree.TokCover`).
* `any_listOwn`: a valid placed `child_claim_list_any` tree of honest shape, popping its claims' indices in order,
  has `ListOwn`.
* `anyKinds_guest`: the guest's token values are the walk's (`AnyKinds`), by the kernel.
* `child_claim_list_any_completeAtTBKO`: `child_claim_list_any_completeAtTBK` by a tree with `ListOwn guestTk`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (Kid KidsDTBR CompleteAtDTBR Returns LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- An access of a chain's records is at a record `1 ≤ r ≤ F`. -/
theorem mem_recAccs_addr {c0 F : ℕ} {a : TokAcc} (ha : a ∈ recAccs c0 F) :
    ∃ r, 1 ≤ r ∧ r ≤ F ∧ a.2 = recTok c0 r := by
  rcases Nat.eq_zero_or_pos F with rfl | hF0
  · simp [recAccs] at ha
  rw [recAccs_eq hF0] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨1, le_rfl, by omega, rfl⟩
  rcases List.mem_append.mp ha with ha | ha
  · simp only [recRun] at ha
    obtain ⟨c, hc, ha⟩ := List.mem_flatMap.mp ha
    have hc' := List.mem_range'_1.mp hc
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨c, by omega, by omega, rfl⟩
    · rw [List.mem_singleton] at ha; subst ha; exact ⟨c + 1, by omega, by omega, rfl⟩
  · rw [List.mem_singleton] at ha; subst ha; exact ⟨F, by omega, le_rfl, rfl⟩

/-! ## The owner -/

/-- **A tree owning its token cells** (`Tree.TokOwn`), each cell it accesses stored once then read once, with spec
states on the cells it accesses. -/
def ListOwn (tk : FnId → V → Bool) (t : Tree) : Prop :=
  t.TokOwn coreProgram tk ∧
    (∀ A, accsAt A (t.accs coreProgram tk) = [] ∨ accsAt A (t.accs coreProgram tk) = [(true, A), (false, A)]) ∧
    t.KSpecOn coreProgram tk (fun A => ∃ b, (b, A) ∈ t.accs coreProgram tk)

/-- An owner covers its tree. -/
theorem cover_of_tokOwn {tk : FnId → V → Bool} {t : Tree} (h : t.TokOwn coreProgram tk) :
    t.TokCover coreProgram tk := by
  cases t with
  | node f σ bufs kids => exact tokCover_node.mpr (Or.inl h)
  | phantom => rw [Tree.TokCover]; trivial

/-- **A tree owning the token cells it accesses** (as `ClOwn`, for the token values `tk`): its accesses agree, each
cell stored then read once at most, it has spec states on the cells it accesses, and owners cover it. -/
def CcOwn (tk : FnId → V → Bool) (t : Tree) : Prop :=
  AccsOk [] (t.accs coreProgram tk) ∧
    (∀ A, accsAt A (t.accs coreProgram tk) = [] ∨ accsAt A (t.accs coreProgram tk) = [(true, A), (false, A)]) ∧
    t.KSpecOn coreProgram tk (fun A => ∃ b, (b, A) ∈ t.accs coreProgram tk) ∧
    t.TokCover coreProgram tk

theorem ListOwn.cc {tk : FnId → V → Bool} {t : Tree} (h : ListOwn tk t) : CcOwn tk t :=
  ⟨h.1.2.1, h.2.1, h.2.2, cover_of_tokOwn h.1⟩

theorem any_sel (σ : Val) :
    sAllocs (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2) = [anChain] ∧
      (if σ anC = 0 then (if σ anC2 = 0 then anSel0 else anSel1) else anSel2).all sFlat = true := by
  obtain ⟨-, -, -, -, -, -, f0, f1, f2, -⟩ := any_ownOk
  obtain ⟨a0, a1, a2⟩ := any_allocs
  by_cases h1 : σ anC = 0
  · by_cases h2 : σ anC2 = 0
    · rw [ite_eq_left h1, ite_eq_left h2]; exact ⟨a0, f0⟩
    · rw [ite_eq_left h1, ite_eq_right h2]; exact ⟨a1, f1⟩
  · rw [ite_eq_right h1]; exact ⟨a2, f2⟩

/-- **Record `r ≤ a + b`'s token is a cell of the chain buffer.** -/
theorem any_bufAddrs {n c0 : ℕ} {σ : Val} {ks : List Tree} (hQ : anyQ n σ) (hσ : σ anChain = gen ^ c0) {r : ℕ}
    (hr : r ≤ bigsOf n + groupsOf n) :
    (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).BufAddrs coreProgram (recTok c0 r) := by
  rw [bufAddrs_node]
  left
  have he : (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).events coreProgram = _ :=
    events_node an_find (an_walk σ hQ.2.2.1 (Nat.mod_lt _ (by decide)))
  rw [he]
  unfold ownBufAddrs
  rw [allocDsts_flat (any_sel σ).2,
    (any_sel σ).1]
  refine ⟨(anChain, keccakState * frames n), by simp [anyBufs], keccakState * r + fsToken, ?_, ?_⟩
  · simp only [frames, keccakState, fsToken]; omega
  · rw [hσ, gen_pow_eq_ofK, addr_gpow, recTok, Nat.add_assoc]

/-- **A placed `child_claim_list_any` node's buffer** is at its cursor. -/
theorem any_placed {n : ℕ} {σ : Val} {ks : List Tree} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ}
    (hQ : anyQ n σ)
    (hpl : (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).Placed coreProgram fs cert p) :
    σ anChain = gen ^ p.2 := by
  obtain ⟨⟨hal, -⟩, -⟩ := placed_node.mp hpl
  have he : (Memory.Tree.node fn_idx% «child_claim_list_any» σ (anyBufs n σ) ks).events coreProgram = _ :=
    events_node an_find (an_walk σ hQ.2.2.1 (Nat.mod_lt _ (by decide)))
  rw [he] at hal
  obtain ⟨hs, hf⟩ := any_sel σ
  rw [allocDsts_flat hf, hs] at hal
  simp only [anyBufs, bases, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hal
  rw [hal, gen_pow_eq_ofK]

/-- **A valid placed `child_claim_list_any` tree of honest shape owns its records**: on a child's `n` claims
(`ChildMem`), returning their digest, popping their indices in order. -/
theorem any_listOwn {tk : FnId → V → Bool} (hK : AnyKinds tk) {n eP rg Lr : ℕ} {o : ℕ → ℕ} (hn0 : 0 < n)
    (hn : n < 2 ^ 23) {rdm : Reader} {t : Tree} {cells : List E} {mks : ℕ → E} {base lim d0 d1 : E}
    (hl : cells.length = claimCells * n) (hmem : ChildMem rdm rg eP Lr n o cells mks)
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells)))
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ rg, base, lim, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] [d0, d1])
    (hH : anyHonest n t) (hpo : t.pops coreProgram rdm = idxPops o 0 n)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ} (hpl : t.Placed coreProgram fs cert p) :
    ListOwn tk t := by
  obtain ⟨σ', ks', rfl, hQ, -⟩ := id hH
  have hσ := any_placed hQ hpl
  obtain ⟨hacc, hk⟩ := any_own hK hn0 hn hl hmem hd hv hH hpo fun σ bufs ks he => by cases he; exact hσ
  have hF : keccakState * (bigsOf n + groupsOf n) + fsToken < 2 ^ 64 - 1 := by
    simp only [keccakState, fsToken, bigsOf, groupsOf]; omega
  refine ⟨⟨fun a ha => ?_, by rw [hacc]; exact recAccs_ok hF, by rw [hacc]; exact recAccs_readsNodup hF⟩,
    by rw [hacc]; exact recAccs_once hF, ?_⟩
  · rw [hacc] at ha
    obtain ⟨r, -, h2, he⟩ := mem_recAccs_addr ha
    rw [he]; exact any_bufAddrs hQ hσ h2
  · rw [hacc]
    exact ⟨clHp cells p.2 (bigsOf n) (bigsOf n + groupsOf n), fun A hA => clHp_support hA,
      fun H hH => hk H (hExt_clHp hF hH)⟩

/-! ## The guest's kinds -/

theorem any_bits : tokBits fn_idx% «child_claim_list_digest» = 0 ∧ tokBits fn_idx% «list_split» = 0 ∧
    tokBits fn_idx% «child_claim_list_any» = anyBits ∧ tokBits fn_idx% «child_claim_list_any_loop0» = anyLoopBits ∧
    tokBits fn_idx% «child_claim_list_any_loop1» = anyLoop1Bits ∧
    tokBits fn_idx% «child_claim_list_any_loop2» = anyLoopBits ∧
    (List.range claimGroup).all (fun k => (List.range 2).all fun f =>
      tokBits (ccaLastIdx k f + 1) == anyLastBits k f) = true := by
  decide +kernel

/-- **The walk by hinted indices' token values in the guest.** -/
theorem anyKinds_guest : AnyKinds guestTk := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := any_bits
  refine ⟨fun v => by simp [tkOf, tb, h0], fun v => by simp [tkOf, tb, h1], fun v => by simp [tkOf, h2],
    fun v => by simp [tkOf, h3], fun v => by simp [tkOf, h4], fun v => by simp [tkOf, h5], fun k hk f hf v => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h6 k (List.mem_range.mpr hk)) f (List.mem_range.mpr hf)
  simp only [beq_iff_eq] at this
  simp [tkOf, this]

/-! ## Completeness -/

/-- **Strengthening by a property of every valid placed tree satisfying the predicate**, on the memories holding the
caller's words, at its returns. -/
theorem completeAtDTBR_and_placed {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {T Q : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hQ : ∀ (rd : Reader), LowDef k rd → MemL rd Lin → ∀ (t : Tree) (rets : List E) (Lout : Layout) (p : ℕ × ℕ),
      Out rets Lout → t.Valid coreProgram rd args rets → t.Placed coreProgram fs cert p → T rd t → Q rd t) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ Q rd t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hb, hpl, hrest⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hb, hpl, hrest⟩, hT, hQ rd hl (Main.memL_append.mp hm).2 t rets Lout _ ho hv hpl hT⟩⟩

/-- **`child_claim_list_any_completeAtTBK`, its tree owning its records** (`ListOwn`). -/
theorem child_claim_list_any_completeAtTBKO (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout}
    {eP rg L n : ℕ} {o : ℕ → ℕ} {cells : List E} {base : E} (hn0 : 0 < n) (hn : n < 2 ^ 23) (hL : L < 2 ^ 23)
    (hmem : ∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j))
    (hR2 : ∀ j < n, RegionL Lin (rg + o j))
    (hR3 : ∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c))
    (hl : cells.length = claimCells * n) {d0 d1 : E}
    (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTBR fs cert 23 fn_idx% «child_claim_list_any» Lin
      [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]
      (Returns [d0, d1])
      (fun rd t => ((anyHonest n t ∧ t.pops coreProgram rd = idxPops o 0 n) ∧ AnyLastAll (clPre n cells) t) ∧
        ListOwn guestTk t)
      (anyB fs n) :=
  completeAtDTBR_and_placed (child_claim_list_any_completeAtTBK fs cert hn0 hn hL hmem hR2 hR3 hl hd)
    fun rd _ hLin t rets Lout _ ho hv hpl hT => by
      obtain ⟨rfl, -⟩ := ho
      exact any_listOwn anyKinds_guest hn0 hn hl (hmem rd hLin) hd hv hT.1.1 hT.1.2 hpl

end

end LeanVM.Guest.B1.Digest
