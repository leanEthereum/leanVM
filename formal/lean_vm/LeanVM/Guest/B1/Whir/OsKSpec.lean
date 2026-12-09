/-
  LeanVM.Guest.B1.Whir.OsKSpec

  `open_stacked`'s spec decoration at its incoming state and its heap ownership (`OsKSpecT`), from its node's
  decoration and its callees'.
-/

module

public import LeanVM.Guest.B1.Whir.OsKNodeG
public import LeanVM.Guest.B1.Common.KSpecAcc
public import LeanVM.Guest.B1.Common.KSpecPlain
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.B1.Common.PathKeccak
import LeanVM.Guest.CoreIds

/-!
# `open_stacked`, decorated

`OsKSpecT S t`: heap states on `t`'s token accesses such that every total heap extending them decorates `t` with its
token parameter (`1`) of state `S`; and `t` covered by owners (`Tree.TokCover`). What `open_stacked`'s completeness
carries for the reference.

`osKSpecT_of_node`: a valid node of `open_stacked__L{m}`, its sites' words their sponges' (`PermD`), on a decoration
naming them (`OsSp` from `A0`), is `OsKSpecT A0` when each entered callee has spec states on its accesses at the
decoration's states of its call's values and is covered, and the callees' access sets are pairwise apart: the node
loads no token (`osKinds_guest`), so its accesses are its callees' (`Tree.KSpecAcc.nodeIO`). `osKSpecT_of_placed`:
the same placed, the callees' accesses apart by the placement.

The callees without `KECCAK` atoms or token values below them (`osPlainRoots`: `assert_small_g_power`, `is_zero`,
`fold_final_msg`, `level_residual`, `level_residual_slow`; their closure `osPlainL`) and those whose every node is
decorated on its own (`level_queries`, `NodeK`) have spec states at every heap and are covered: `os_plain_kid`,
`kid_of_nodeK`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec

@[expose] public section

/-- **`open_stacked`'s decoration at the incoming state `S`** (its token parameter `1`) on heap states at its token
accesses, and its heap ownership. -/
def OsKSpecT (S : KeccakState) (t : Memory.Tree) : Prop :=
  (∃ Hp : K → Option KeccakState, (∀ A, (Hp A).isSome = true → ∃ b, (b, A) ∈ t.accs coreProgram guestTk) ∧
    ∀ Hx : K → KeccakState, HExt Hp Hx → ∃ d, ∀ ins outs, ins 1 = S →
      t.KSpec coreProgram guestTk Hx d ins outs) ∧
  t.TokCover coreProgram guestTk

/-- **`open_stacked__L{m}`'s body loads no token.** -/
theorem os_noTokLoad {m : ℕ} (hm : m < ligNSizes) {σ : Val} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? (openStackedName m) = some fn) (hw : walk σ fn.body = .ret es vs) :
    ∀ x p off, Ev.atom (.load x p off) ∈ es → guestTk (openStackedName m) x = false := by
  intro x p off hx
  have hall := walk_atomsAll (σ := σ) ((osKinds_guest hm).2.2 fn hf)
  rw [hw] at hall
  simpa [osAtomOk] using hall _ hx

/-- **A node of `open_stacked__L{m}` decorated from `A0`**: on a decoration naming its sites' sponges, its sites'
words theirs, each entered callee with spec states on its accesses at the decoration's states of its call's values
and covered, the callees' accesses pairwise apart. -/
theorem osKSpecT_of_node {m ri : ℕ} (hm : m < ligNSizes) {A0 : KeccakState} {D : ℕ → OsLvSp} {σ : Val}
    {bufs : List ℕ} {ks : List Memory.Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node (openStackedName m) σ bufs ks).Valid coreProgram rd args rets)
    (hd : ∀ x ∈ osSites (osCfgR m ri) A0 D, PermD σ x) {sp : V → KeccakState}
    (hsp : OsSp sp (osCfgR m ri) A0 D)
    (hk : ∀ fn es vs, coreProgram.find? (openStackedName m) = some fn → walk σ fn.body = .ret es vs →
      ∀ c k, (c, k) ∈ (calls es).zip ks → c.taken = true →
        k.KSpecAcc coreProgram guestTk (spAt sp c.args) (spAt sp c.rets) ∧ k.TokCover coreProgram guestTk)
    (hdis : (ks.map fun k (A : K) => ∃ b, (b, A) ∈ k.accs coreProgram guestTk).Pairwise
      fun o o' => ∀ A, o A → o' A → False) :
    OsKSpecT A0 (Memory.Tree.node (openStackedName m) σ bufs ks) := by
  refine ⟨?_, Tree.TokCover.nodeNoLoad hv fun fn es vs hf hw =>
    ⟨os_noTokLoad hm hf hw, fun c k hc ht => (hk fn es vs hf hw c k hc ht).2⟩⟩
  obtain ⟨Hp, hsup, hH⟩ := Tree.KSpecAcc.nodeIO hv (open_stacked_knodeG hm hd hsp) (fun ins _ => ins 1 = A0)
    (fun fn es vs hf hw => by
      have hloc := fun ins outs (h : ins 1 = A0) =>
        open_stacked_kspec_localG hm hsp (H := fun _ => zeroState) (ins := ins) (outs := outs) h hf hw
      refine ⟨fun ins outs h => ⟨(hloc ins outs h).1, (hloc ins outs h).2.1⟩,
        (hloc (fun _ => A0) (fun _ => A0) rfl).2.2.1, os_noTokLoad hm hf hw,
        fun c k hc ht => (hk fn es vs hf hw c k hc ht).1⟩)
    hdis
  exact ⟨Hp, hsup, fun Hx hx => let ⟨d, hd'⟩ := hH Hx hx; ⟨d, fun ins outs h => hd' ins outs h⟩⟩

/-! ## Callees without tokens crossing them -/

/-- `open_stacked`'s callees without `KECCAK` atoms or token values, `level_queries` aside, by index. -/
noncomputable def osPlainRoots : List ℕ :=
  ((List.range 11).flatMap fun m => Data.calleesJ (openStackedName m - 1)).filter fun j =>
    !keccakFns.contains (j + 1) && Nat.beq (tokBits (j + 1)) 0 && !lqTable.any (·.1 == j + 1)

/-- The plain callees and the functions below them, by index. -/
noncomputable def osPlainL : List ℕ := osPlainRoots ++ reachIdx 12 osPlainRoots 0 []

theorem osPlain_ok : (coverIn osPlainL && subIn osPlainL osPlainL && plainIn osPlainL &&
    osPlainRoots.all fun i => Nat.blt i coreProgram.length) = true := by
  decide +kernel

/-- **A tree of a plain callee** has spec states at every heap, from any states, and is covered. -/
theorem os_plain_kid {i : ℕ} (hi : i ∈ osPlainRoots) {rd : Reader} {t : Memory.Tree} {args rets : List E}
    (hn : t.name = i + 1) (hv : t.Valid coreProgram rd args rets) (ins outs : ℕ → KeccakState) :
    t.KSpecAcc coreProgram guestTk ins outs ∧ t.TokCover coreProgram guestTk := by
  have h := osPlain_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hM, hLM⟩, hL⟩, hR⟩ := h
  have hlt := hR i hi
  simp only [Nat.blt_eq] at hlt
  have hin : InL osPlainL t.name := ⟨i, List.mem_append_left _ hi, hlt, hn⟩
  refine ⟨(Tree.KSpecAll.of_plain hM hLM hL hv hin).acc ins outs, Tree.TokCover.of_noLoad t hv ?_⟩
  exact (every_of_everyIn (coreProgram_plainIn hM hLM hL rd) t hv hin).mono
    fun _ _ hf _ _ _ _ _ x _ _ _ => hf.1 x

/-- **A valid tree every node of which is decorated on its own** has spec states at every heap, from any states,
and is covered. -/
theorem kid_of_nodeK {rd : Reader} {t : Memory.Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hE : t.Every (NodeK coreProgram guestTk)) (ins outs : ℕ → KeccakState) :
    t.KSpecAcc coreProgram guestTk ins outs ∧ t.TokCover coreProgram guestTk :=
  ⟨(Tree.KSpec.of_local t hv hE).acc ins outs,
    Tree.TokCover.of_noLoad t hv (hE.mono fun _ _ h => NodeK.noTokLoad h)⟩

/-- **A placed node of `open_stacked__L{m}` decorated from `A0`**: `osKSpecT_of_node`, its callees' accesses apart
by its placement (`accs_kids_pairwise_win`, each covered callee an owner: `kids_tokOwn_win`), its words past its block
at most the order of `g`. -/
theorem osKSpecT_of_placed {m ri : ℕ} (hm : m < ligNSizes) {A0 : KeccakState} {D : ℕ → OsLvSp} {σ : Val}
    {bufs : List ℕ} {ks : List Memory.Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node (openStackedName m) σ bufs ks).Valid coreProgram rd args rets)
    {fs : FnId → ℕ} {cert : FnId → V → ℕ} {p : ℕ × ℕ}
    (hb : (Memory.Tree.node (openStackedName m) σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node (openStackedName m) σ bufs ks).Placed coreProgram fs cert p)
    (hpb : p.1 + (Memory.Tree.node (openStackedName m) σ bufs ks).block fs coreProgram.loop ≤ p.2)
    (htot : (Memory.Tree.node (openStackedName m) σ bufs ks).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node (openStackedName m) σ bufs ks).block fs coreProgram.loop)
    (hd : ∀ x ∈ osSites (osCfgR m ri) A0 D, PermD σ x) {sp : V → KeccakState}
    (hsp : OsSp sp (osCfgR m ri) A0 D)
    (hk : ∀ fn es vs, coreProgram.find? (openStackedName m) = some fn → walk σ fn.body = .ret es vs →
      ∀ c k, (c, k) ∈ (calls es).zip ks → c.taken = true →
        k.KSpecAcc coreProgram guestTk (spAt sp c.args) (spAt sp c.rets) ∧ k.TokCover coreProgram guestTk) :
    OsKSpecT A0 (Memory.Tree.node (openStackedName m) σ bufs ks) := by
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := id hv
  have hcov : ∀ k ∈ ks, k.TokCover coreProgram guestTk := fun k hk' => by
    obtain ⟨c, hc⟩ := kidsValid_zip_mem hkv hk'
    by_cases ht : c.taken = true
    · exact (hk fn es vs hf hw c k hc ht).2
    · obtain ⟨g, σ', rfl⟩ := kidsValid_zip_phantom hkv hc ht
      rw [Memory.Tree.TokCover]; trivial
  exact osKSpecT_of_node hm hv hd hsp hk (accs_kids_pairwise_win hp hb hpb htot fun k hk' =>
    (kids_tokOwn_win hv hb hp hpb htot hcov k hk').1)

end
end LeanVM.Guest.B1.Whir
