/-
  LeanVM.Guest.B1.Main.MainKO

  `main`'s tree decorated on its token-access cells and covered by owners, from its callees'.
-/

module

public import LeanVM.Guest.B1.Main.MainKS
public import LeanVM.Guest.B1.Main.MainHonestE
public import LeanVM.Guest.Memory.RetokScope
public import LeanVM.Guest.B1.Common.KSpecPlain
public import LeanVM.Guest.B1.Common.TokCoverPlain
import LeanVM.Guest.CoreIds

/-!
# `main`'s decoration and cover

`KO t`: a tree decorated on its token-access cells (`Tree.KSpecOn`) and covered by owners (`Tree.TokCover`).
`MainPredsR.withKO`: each callee's predicate with `KO`. `kids_tokOwn`: on a placed node within the first `2^64 - 1`
words, covered callees are owners. `main_ko`: `main`'s tree, placed at `(0, block)`, is `KO` when its callees are.
`ko_plain`: a valid tree of a set of functions without `KECCAK` atoms, token values or token loads is `KO`; at
`main`'s static callees `ko_static`. `CompleteAtDTBR.andValid`: a callee's predicate with a fact of each of its valid
trees.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader}

/-- **A placed node's covered callees are owners**, the node within the first `2^64 - 1` words. -/
theorem kids_tokOwn {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ} {args rets : List E}
    (hv : (Tree.node f σ bufs kids).Valid P rd args rets) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (hbd : p.2 + (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop)
    (hc : ∀ k ∈ kids, k.TokCover P tk) : ∀ k ∈ kids, k.TokOwn P tk := by
  intro k hk
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
  have hp' := hp
  rw [placed_node] at hp'
  have hb' := hb
  rw [Tree.BufsOk] at hb'
  rw [block_node] at hpb
  set ps := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)) with hps
  have hl : ps.length = kids.length := by rw [hps, length_kidPos, List.length_map]
  have hreg := kidPos_regions (bufs := bufs) (p := p) (sz_le (fs := fs) (lp := P.loop) kids) hpb
  obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := ps) (by omega) hk
  rcases kidsValid_mem hkv hk with ⟨a, r, hkv'⟩ | ⟨g, σ', he⟩
  · have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip ps := by
      rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
    have h1 : q.1 + k.block fs P.loop ≤ q.2 := (hreg _ hxz).1
    obtain ⟨-, c2⟩ := kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz
    have c2' : q.2 + k.total fs + (if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) ≤
        p.2 + bufs.sum + Tree.totalKids fs kids + k.block fs P.loop := by
      have := c2; rw [sum_map_sz] at this; exact this
    refine tokOwn_of_cover k q hkv' (bufsOkKids_mem hb'.2 _ hk) (placedKids_zip hp'.2 _ hx) h1 ?_ (hc k hk)
    have hbd' : p.2 + (fs f + Tree.totalKids fs kids + bufs.sum) ≤ 2 ^ 64 - 1 +
        (fs f + if P.loop f = true then lastBlock (kids.map (Tree.sz fs P.loop)) else 0) := by
      rw [total_node, block_node, nodeBlock] at hbd; exact hbd
    clear hbd
    generalize (2 : ℕ) ^ 64 - 1 = B at hbd' ⊢
    omega
  · rw [he]; exact tokOwn_phantom

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTB CompleteAtDTBR Returns)

@[expose] public section

/-- **A tree decorated on its token-access cells, its token loads covered by owners.** -/
def KO (t : Tree) : Prop := t.KSpecOn coreProgram guestTk (accOwn guestTk t) ∧ t.TokCover coreProgram guestTk

theorem ko_phantom (f : FnId) (σ : Val) : KO (.phantom f σ) :=
  ⟨Tree.KSpecOn.phantom, by rw [Tree.TokCover]; trivial⟩

/-- **`p`'s predicates, each tree also `KO`.** -/
def MainPredsR.withKO (p : MainPredsR) : MainPredsR :=
  ⟨fun rd t => p.Px rd t ∧ KO t, fun rd t => p.Ps rd t ∧ KO t, fun rd t => p.P0 rd t ∧ KO t,
    fun rd t => p.P1 rd t ∧ KO t, fun rd t => p.P2 rd t ∧ KO t, fun rd t => p.P3 rd t ∧ KO t,
    fun rd t => p.Pd rd t ∧ KO t, fun rd t => p.P5 rd t ∧ KO t, fun rd t => p.Pa rd t ∧ KO t,
    fun rd t => p.Pst rd t ∧ KO t⟩

/-- **`main`'s tree is decorated on its token-access cells and covered**, placed at `(0, block)` within the first
`2^64 - 1` words, its callees so. -/
theorem main_ko {fs : FnId → ℕ} {cert : FnId → V → ℕ} {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader}
    {m : MainIn} (hv : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] [])
    (hb : (Memory.Tree.node fn_idx% «main» σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node fn_idx% «main» σ bufs ks).Placed coreProgram fs cert
      (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop))
    (hbd : (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤ 2 ^ 64 - 1)
    (hM : MVals rd σ m) (hk : ∀ k ∈ ks, KO k) : KO (Memory.Tree.node fn_idx% «main» σ bufs ks) := by
  have hbd' : (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop).2 +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).total fs ≤
        2 ^ 64 - 1 + (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop := by
    simp only; generalize (2 : ℕ) ^ 64 - 1 = B at hbd ⊢; omega
  have hpb : (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop).1 +
      (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop ≤
        (0, (Memory.Tree.node fn_idx% «main» σ bufs ks).block fs coreProgram.loop).2 := by simp
  have hn : ∀ e ∈ (Memory.Tree.node fn_idx% «main» σ bufs ks).events coreProgram,
      NoTokLoad (guestTk fn_idx% «main») e := fun e _ => by
    cases e with
    | atom a => cases a <;> simp [NoTokLoad, main_noTok]
    | _ => simp [NoTokLoad]
  have hown := kids_tokOwn hv hb hp hpb hbd' fun k hk' => (hk k hk').2
  have hdis := accs_kids_pairwise hp hb hpb hbd' fun k hk' => (hown k hk').1
  have hacc := accs_noLoad hv hn
  refine ⟨main_kspecOnG hv hM (fun k hk' => (hk k hk').1) hdis fun k hk' A ⟨b, hA⟩ => ⟨b, ?_⟩,
    tokCover_node.mpr (Or.inr ⟨hn, tokCoverKids_iff.mpr fun k hk' => (hk k hk').2⟩)⟩
  rw [hacc]
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨k, hk', rfl⟩, hA⟩

/-- **A valid tree of a set of functions without `KECCAK` atoms, token values or token loads is `KO`.** -/
theorem ko_plain {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true) (hL : plainIn L = true)
    (hL' : noLoadIn L = true) {t : Tree} {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name) : KO t :=
  ⟨(Tree.KSpecAll.of_plain hM hLM hL hv hn).toOn, Tree.TokCover.of_noLoad hM hLM hL' hv hn⟩

/-! ## `main`'s static callees -/

/-- `exponent_tables`, the two duplicate-claim loops and the functions they reach. -/
noncomputable def staticReach : List ℕ :=
  [idx% «exponent_tables», idx% «main_loop0», idx% «main_loop1»] ++
    reachIdx 12 [idx% «exponent_tables», idx% «main_loop0», idx% «main_loop1»] 0 []

theorem static_cover : coverIn staticReach = true := by decide +kernel

theorem static_sub : subIn staticReach staticReach = true := by decide +kernel

theorem static_plain : plainIn staticReach = true := by decide +kernel

theorem static_noLoad : noLoadIn staticReach = true := by decide +kernel

/-- **A valid tree of `exponent_tables` or of a duplicate-claim loop is `KO`.** -/
theorem ko_static {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hn : t.name = fn_idx% «exponent_tables» ∨ t.name = fn_idx% «main_loop0» ∨ t.name = fn_idx% «main_loop1») :
    KO t := by
  refine ko_plain static_cover static_sub static_plain static_noLoad hv ?_
  rcases hn with h | h | h <;> rw [h]
  · exact ⟨idx% «exponent_tables», by simp [staticReach], by rw [coreProgram_length]; decide, rfl⟩
  · exact ⟨idx% «main_loop0», by simp [staticReach], by rw [coreProgram_length]; decide, rfl⟩
  · exact ⟨idx% «main_loop1», by simp [staticReach], by rw [coreProgram_length]; decide, rfl⟩

/-- **A callee's predicate with a fact of each of its valid trees.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.andValid {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {X : Tree → Prop}
    {B : ℕ} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hX : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → X t) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ X t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, hX rd t rets ht.1 ht.2.1⟩⟩

end
end LeanVM.Guest.B1.Main
