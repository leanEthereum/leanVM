/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoReplay

  `child_claim_list_mono`'s walk at a valid node's own valuation: its counts, its bound, every record of
  its chain at an offset below the bound's exponent, and its calls' arguments.
-/

module

public import LeanVM.Guest.CoreMode.Fam.MonoChain
public import LeanVM.Guest.CoreMode.Fam.Path
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoDefs
public import LeanVM.Guest.B1.Digest.MonoWalk
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.LoopDefs
import LeanVM.Guest.B1.Digest.MonoBody
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop0
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop1
import LeanVM.Guest.Data.ValNames.child_claim_list_mono_loop2

/-!
# `child_claim_list_mono` at its own valuation

`monoBody_walk` holds at a fresh valuation of `mbRef`'s names. `mono_replay` reads it at a valid node's own
valuation `σ`: through the link (`mb_linked`, `Map.body_fwd`) with the calls read as the node's own
(`KidEv`: a tree within its words and a call event of its path with those words), the chain is the one its
calls name; the loops' trees bound the counts (`loopCount`), so the walk's end `O` stays below the order of
`g`, equals the bound's exponent and lies below `L`, `limit = g^L`; and every call event of the path has the
arguments its branch gives (the branches it forces, `onlyPath_taken`, `callIf_taken`, and the conditions'
atoms on the path, `pathAtoms_evs`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Guest.Value (gen_pow_eq_ofK gen_pow_inj e_add_eq_zero_iff)
open LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Calls as trees and as events -/

/-- **Calls of a node's path**: a valid tree within `T` words, and a taken call event of the path on those
words. -/
def KidEv (rd : Reader) (T : ℕ) (σ : Val) (es : List Ev) : CallRel :=
  fun g args rets => KidRel coreProgram rd B2C.fs T g args rets ∧
    ∃ c ∈ calls es, c.taken = true ∧ c.f = g ∧ c.args.map σ = args

/-- **A valid node's body holds at its own valuation**, its calls as `KidEv`. -/
theorem holdsEv_of_valid {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E} {fn : Fn} (hv : (Memory.Tree.node f σ bufs kids).Valid coreProgram rd args rets)
    (hf : coreProgram.find? f = some fn) :
    ∃ es vs, walk σ fn.body = .ret es vs ∧ (∀ e ∈ es, e.Holds rd σ) ∧ fn.params.map σ = args ∧
      Stmt.HoldsList (KidEv rd ((Memory.Tree.node f σ bufs kids).total B2C.fs) σ es) rd σ fn.body False
        (· = rets) := by
  obtain ⟨fn', hf', hp, es, vs, hw, hr, hes, hk⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hT : ∀ k ∈ kids, k.total B2C.fs < (Memory.Tree.node f σ bufs kids).total B2C.fs := fun k hk' ↦ by
    have := kid_total_lt (σ := σ) (bufs := bufs) (f := f) fs_pos hk'
    omega
  refine ⟨es, vs, hw, hes, hp, holdsList_of_walk fn.body ?_⟩
  rw [hw]
  refine ⟨fun e he => ⟨hes e he, fun g a r hg => ?_⟩, hr⟩
  subst hg
  exact ⟨kidsValid_kidRel σ kids (calls es) hk hT _ (mem_calls_of_call he) rfl,
    _, mem_calls_of_call he, rfl, rfl, rfl⟩

/-- **A frame loop's count from its tree**: called at `g^k :: N :: _`, its tree within `T` words makes
`m ≥ 1` iterations, `N = g^(k + m)`, `m` frames within `T`. -/
theorem loopCount {rd : Reader} {T : ℕ} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : fn.loop = true) (hend : endOfFn fn = some none) {p0 p1 : V} {prest : List V}
    (hpar : fn.params = p0 :: p1 :: prest) {k : ℕ} {N : E} {rest : List E}
    (hcall : KidRel coreProgram rd B2C.fs T f (gen ^ k :: N :: rest) []) :
    ∃ m, 1 ≤ m ∧ N = gen ^ (k + m) ∧ m * B2C.fs f ≤ T := by
  obtain ⟨t, hv, hn, htot⟩ := hcall
  rcases t with ⟨f', σt, bufs, kids⟩ | ⟨f', σt⟩
  · simp only [Tree.name] at hn
    subst hn
    obtain ⟨-, e, he, hs, -⟩ := EndExec.progOk_guest.loop f' _ hf hl
    obtain rfl : e = none := Option.some.inj (he.symm.trans hend)
    obtain ⟨m, p0', prest', hps, hm1, hmf, hm⟩ := chainF fs_pos _ le_rfl hv hf hs
    obtain ⟨fn', hf', hp, -⟩ := hv
    obtain rfl := Option.some.inj (hf.symm.trans hf')
    rw [hpar] at hps hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps
    simp only [List.map_cons, List.cons.injEq] at hp
    obtain ⟨h0, hN, -⟩ := hp
    simp only [endVal, hpar, hN, h0] at hm
    rw [← gen_pow_eq_ofK, ← pow_add] at hm
    exact ⟨m, hm1, hm.symm, by omega⟩
  · exact hv.elim

/-! ## The function's facts -/

/-- The loops' facts: loop helpers ending at their second parameter, of four parameters. -/
theorem monoLoop_facts : ∀ f ∈ [fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»,
    fn_idx% «child_claim_list_mono_loop2»], ∃ fn, coreProgram.find? f = some fn ∧ fn.loop = true ∧
      endOfFn fn = some none ∧ 2 ≤ fn.params.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl | rfl)
  · exact ⟨_, coreProgram_find?_at (j := idx% «child_claim_list_mono_loop0») rfl, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨_, coreProgram_find?_at (j := idx% «child_claim_list_mono_loop1») rfl, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨_, coreProgram_find?_at (j := idx% «child_claim_list_mono_loop2») rfl, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

theorem monoLoop_fs : 512 ≤ B2C.fs fn_idx% «child_claim_list_mono_loop1» ∧
    64 ≤ B2C.fs fn_idx% «child_claim_list_mono_loop0» ∧ 64 ≤ B2C.fs fn_idx% «child_claim_list_mono_loop2» := by
  rw [B2C.fs, B2C.fs, B2C.fs]
  decide +kernel

/-- The arguments of the last claims' three sites. -/
noncomputable abbrev mlFresh : List V := monoMlArgs.getD 0 []
/-- See `mlFresh`. -/
noncomputable abbrev mlGrp : List V := monoMlArgs.getD 1 []
/-- See `mlFresh`. -/
noncomputable abbrev mlBig : List V := monoMlArgs.getD 2 []

/-- A call site of the walk's callees: the loops' arguments, the last claims' among three. -/
theorem monoSite_of {o : ℕ} {f : FnId} {args rets : List V} (h : monoSiteB o f args rets = true) :
    (f = fn_idx% «child_claim_list_mono_loop1» → args = [.n (val% «child_claim_list_mono» "s4.t.s2#2"),
      .n (val% «child_claim_list_mono» "bigs"), .n (val% «child_claim_list_mono» "chain"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f = fn_idx% «child_claim_list_mono_loop2» → args = [.n (val% «child_claim_list_mono» "s4.t.s3#2"),
      .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "mid"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f = fn_idx% «child_claim_list_mono_loop0» → args = [.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#2"),
      .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "chain"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f ∈ mlNames → args = mlFresh ∨ args = mlGrp ∨ args = mlBig) ∧
    (f ∈ [fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»,
      fn_idx% «child_claim_list_mono_loop2»] ++ mlNames → siteB o args rets = true) := by
  simp only [monoSiteB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h0⟩, hm⟩ := h
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  rotate_left 4
  · rcases List.mem_append.mp hf with hf | hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf | hf
      · rcases h0 with h0 | h0
        · exact absurd hf h0
        · exact h0.2
      · rcases h1 with h1 | h1
        · exact absurd hf h1
        · exact h1.2
      · rcases h2 with h2 | h2
        · exact absurd hf h2
        · exact h2.2
    · rcases hm with hm | hm
      · rw [List.contains_iff_mem.mpr hf] at hm; cases hm
      · exact hm.2
  · rcases h1 with h1 | h1
    · exact absurd hf h1
    · exact h1.1
  · rcases h2 with h2 | h2
    · exact absurd hf h2
    · exact h2.1
  · rcases h0 with h0 | h0
    · exact absurd hf h0
    · exact h0.1
  · rcases hm with hm | hm
    · rw [List.contains_iff_mem.mpr hf] at hm; cases hm
    · have := List.contains_iff_mem.mp hm.1
      simp only [monoMlArgs, List.mem_cons, List.not_mem_nil, or_false] at this
      exact this

/-! ## Paths of the body -/

/-- The big frames' branch, the first group's, the fresh one. -/
abbrev pBig : List (V × Bool) := [(.n (val% «child_claim_list_mono» "s4#1"), true)]
/-- See `pBig`. -/
abbrev pGrp : List (V × Bool) :=
  [(.n (val% «child_claim_list_mono» "s4#1"), false), (.n (val% «child_claim_list_mono» "s4.e.s0#1"), true)]
/-- See `pBig`. -/
abbrev pFresh : List (V × Bool) :=
  [(.n (val% «child_claim_list_mono» "s4#1"), false), (.n (val% «child_claim_list_mono» "s4.e.s0#1"), false)]

/-- **The body's paths**: each callee called down one path, the loops by a `callIf` there, and the
conditions' atoms. -/
structure MonoPaths : Prop where
  loop1 : onlyPath (fun g _ => g == fn_idx% «child_claim_list_mono_loop1») (fn% «child_claim_list_mono»).body pBig
  loop1c : (pathEnd (fn% «child_claim_list_mono»).body pBig).all (fun s =>
    !(Stmt.callees s).contains fn_idx% «child_claim_list_mono_loop1» ||
      isCallIf (.n (val% «child_claim_list_mono» "s4.t.s2#1")) fn_idx% «child_claim_list_mono_loop1» s)
  loop2 : onlyPath (fun g _ => g == fn_idx% «child_claim_list_mono_loop2») (fn% «child_claim_list_mono»).body pBig
  loop2c : (pathEnd (fn% «child_claim_list_mono»).body pBig).all (fun s =>
    !(Stmt.callees s).contains fn_idx% «child_claim_list_mono_loop2» ||
      isCallIf (.n (val% «child_claim_list_mono» "s4.t.s3#1")) fn_idx% «child_claim_list_mono_loop2» s)
  loop0 : onlyPath (fun g _ => g == fn_idx% «child_claim_list_mono_loop0») (fn% «child_claim_list_mono»).body pGrp
  loop0c : (pathEnd (fn% «child_claim_list_mono»).body pGrp).all (fun s =>
    !(Stmt.callees s).contains fn_idx% «child_claim_list_mono_loop0» ||
      isCallIf (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#1")) fn_idx% «child_claim_list_mono_loop0» s)
  mlF : onlyPath (fun g a => mlNames.contains g && a == mlFresh) (fn% «child_claim_list_mono»).body pFresh
  mlG : onlyPath (fun g a => mlNames.contains g && a == mlGrp) (fn% «child_claim_list_mono»).body pGrp
  mlB : onlyPath (fun g a => mlNames.contains g && a == mlBig) (fn% «child_claim_list_mono»).body pBig
  top : (pathAtoms (fn% «child_claim_list_mono»).body []).any
      (isConstAt (.n (val% «child_claim_list_mono» "s4#0")) 1 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body []).any (isAddAt (.n (val% «child_claim_list_mono» "s4#1"))
      (.n (val% «child_claim_list_mono» "bigs")) (.n (val% «child_claim_list_mono» "s4#0")))
  big : (pathAtoms (fn% «child_claim_list_mono»).body pBig).any
      (isConstAt (.n (val% «child_claim_list_mono» "s4.t.s2#0")) 2 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body pBig).any (isAddAt (.n (val% «child_claim_list_mono» "s4.t.s2#1"))
      (.n (val% «child_claim_list_mono» "s4.t.s2#0")) (.n (val% «child_claim_list_mono» "bigs"))) &&
    (pathAtoms (fn% «child_claim_list_mono»).body pBig).any
      (isConstAt (.n (val% «child_claim_list_mono» "s4.t.s3#0")) 1 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body pBig).any (isAddAt (.n (val% «child_claim_list_mono» "s4.t.s3#1"))
      (.n (val% «child_claim_list_mono» "s4.t.s3#0")) (.n (val% «child_claim_list_mono» "groups")))
  grp0 : (pathAtoms (fn% «child_claim_list_mono»).body [pGrp.getD 0 default]).any
      (isConstAt (.n (val% «child_claim_list_mono» "s4.e.s0#0")) 1 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body [pGrp.getD 0 default]).any
      (isAddAt (.n (val% «child_claim_list_mono» "s4.e.s0#1")) (.n (val% «child_claim_list_mono» "groups"))
        (.n (val% «child_claim_list_mono» "s4.e.s0#0")))
  grp : (pathAtoms (fn% «child_claim_list_mono»).body pGrp).any
      (isConstAt (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#0")) 2 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body pGrp).any
      (isAddAt (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#1"))
        (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#0")) (.n (val% «child_claim_list_mono» "groups")))
  params : (fn% «child_claim_list_mono»).params = [.n (val% «child_claim_list_mono» "entries_ptr"),
    .n (val% «child_claim_list_mono» "region"), .n (val% «child_claim_list_mono» "base"),
    .n (val% «child_claim_list_mono» "limit_g"), .n (val% «child_claim_list_mono» "bigs"),
    .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "rest")]

set_option maxRecDepth 100000 in
theorem monoPaths : MonoPaths where
  loop1 := by decide +kernel
  loop1c := by decide +kernel
  loop2 := by decide +kernel
  loop2c := by decide +kernel
  loop0 := by decide +kernel
  loop0c := by decide +kernel
  mlF := by decide +kernel
  mlG := by decide +kernel
  mlB := by decide +kernel
  top := by decide +kernel
  big := by decide +kernel
  grp0 := by decide +kernel
  grp := by decide +kernel
  params := by decide +kernel

/-! ## The replay -/

section

variable {σ : Val}

theorem taken_ne {p : List (V × Bool)} {x : V} (h : Taken σ p) (hx : (x, true) ∈ p) : σ x ≠ 0 :=
  (h _ hx).mpr rfl

theorem taken_eq {p : List (V × Bool)} {x : V} (h : Taken σ p) (hx : (x, false) ∈ p) : σ x = 0 := by
  by_contra h0
  exact absurd ((h _ hx).mp h0) (by simp)

theorem pow_add_one_ne {a : ℕ} (ha : a < 2 ^ 32) : gen ^ a + 1 = 0 ↔ a = 0 := by
  rw [e_add_eq_zero_iff, LeanVM.Guest.Value.gen_pow_eq_one_iff (by omega)]

theorem gen_add_pow {a : ℕ} (ha : a < 2 ^ 32) : gen + gen ^ a = 0 ↔ a = 1 := by
  rw [e_add_eq_zero_iff]
  constructor
  · intro h
    exact gen_pow_inj (a := a) (b := 1) (by omega) (by omega) (by rw [pow_one]; exact h.symm)
  · intro h
    rw [h, pow_one]

theorem one_add_pow {a : ℕ} (ha : a < 2 ^ 32) : 1 + gen ^ a = 0 ↔ a = 0 := by
  rw [add_comm]; exact pow_add_one_ne ha

/-- A loop's count from its tree: `n = k + m`, `m` frames within `2^28` words. -/
theorem count_of_loop {rd : Reader} {T : ℕ} (hT : T ≤ 2 ^ 28) {f : FnId}
    (hfl : f ∈ [fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»,
      fn_idx% «child_claim_list_mono_loop2»]) {k n : ℕ} (hk : k ≤ 1) (hn : n < 2 ^ 32) {rest : List E}
    (hcall : KidRel coreProgram rd B2C.fs T f (gen ^ k :: gen ^ n :: rest) []) :
    k < n ∧ (n - k) * B2C.fs f ≤ 2 ^ 28 := by
  obtain ⟨fn, hf, hl, hend, hlen⟩ := monoLoop_facts f hfl
  obtain ⟨p0, p1, prest, hpar⟩ : ∃ p0 p1 prest, fn.params = p0 :: p1 :: prest := by
    match h : fn.params, hlen with
    | p0 :: p1 :: prest, _ => exact ⟨p0, p1, prest, rfl⟩
  obtain ⟨m, hm1, hN, hmf⟩ := loopCount hf hl hend hpar hcall
  have hfs := fs_pos f
  have : m ≤ 2 ^ 28 := le_trans (Nat.le_mul_of_pos_right m hfs) (le_trans hmf hT)
  obtain rfl : n = k + m := gen_pow_inj (by omega) (by omega) hN
  exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; omega⟩

end

/-- **`child_claim_list_mono` at a valid node's own valuation**, its tree within `2^28` words: `bigs = g^a`,
`groups = g^b`, `limit = g^L`, the chain `ch` its value `chain`; every record `1 ≤ q ≤ a + b` of the chain `ch` at an offset at most `L`; the
region nonzero on a nonempty list; and each taken call of the path on the arguments of its branch: the big
frames' loop from `g` to `g^a`, the groups' loop from `1` on `mid = ch·g^(MONO_REC a)` or from `g` on `ch`,
the last claims from record `a + b`, at an offset at most `L`. -/
theorem mono_replay {rd : Reader} (hm : MemOk rd) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).Valid coreProgram rd args rets)
    (hT : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).total B2C.fs ≤ 2 ^ 28)
    (hs : sitesB (monoSiteB fn_idx% «child_claim_list_mono») (fn% «child_claim_list_mono»).body = true) :
    ∃ (es : List Ev) (vs : List V) (ch : E) (a bb L : ℕ),
      walk σ (fn% «child_claim_list_mono»).body = .ret es vs ∧ σ (.n (val% «child_claim_list_mono» "chain")) = ch ∧
      σ (.n (val% «child_claim_list_mono» "bigs")) = gen ^ a ∧
      σ (.n (val% «child_claim_list_mono» "groups")) = gen ^ bb ∧ a + bb < 2 ^ 26 ∧ L < 2 ^ 33 ∧
      σ (.n (val% «child_claim_list_mono» "limit_g")) = gen ^ L ∧
      (∀ q, 1 ≤ q → q ≤ a + bb → ∃ O ≤ L, RecOk rd (monoRecAt ch q)
        (σ (.n (val% «child_claim_list_mono» "region"))) (σ (.n (val% «child_claim_list_mono» "entries_ptr"))) O) ∧
      (σ (.n (val% «child_claim_list_mono» "bigs")) ≠ 1 ∨ σ (.n (val% «child_claim_list_mono» "groups")) ≠ 1 ∨
        σ (.n (val% «child_claim_list_mono» "rest")) ≠ 1 → σ (.n (val% «child_claim_list_mono» "region")) ≠ 0) ∧
      ∀ c ∈ calls es, c.taken = true →
        (c.f = fn_idx% «child_claim_list_mono_loop1» →
          c.args.map σ = [gen, gen ^ a, ch, σ (.n (val% «child_claim_list_mono» "base"))] ∧ 1 < a) ∧
        (c.f = fn_idx% «child_claim_list_mono_loop2» →
          c.args.map σ = [1, gen ^ bb, monoRecAt ch a, σ (.n (val% «child_claim_list_mono» "base"))] ∧ 0 < bb ∧
            1 ≤ a) ∧
        (c.f = fn_idx% «child_claim_list_mono_loop0» →
          c.args.map σ = [gen, gen ^ bb, ch, σ (.n (val% «child_claim_list_mono» "base"))] ∧ 1 < bb) ∧
        (c.f ∈ mlNames → ∃ O ≤ L, c.args.map σ = [monoRecAt ch (a + bb),
          σ (.n (val% «child_claim_list_mono» "region")) * gen ^ O,
          σ (.n (val% «child_claim_list_mono» "entries_ptr")) * gen ^ (claimCells * O),
          σ (.n (val% «child_claim_list_mono» "region")), σ (.n (val% «child_claim_list_mono» "base")),
          σ (.n (val% «child_claim_list_mono» "limit_g"))]) := by
  have hf : coreProgram.find? fn_idx% «child_claim_list_mono» = some fn% «child_claim_list_mono» :=
    coreProgram_find?_at (j := idx% «child_claim_list_mono») rfl
  obtain ⟨es, vs, hw, hh, -, hb⟩ := holdsEv_of_valid hv hf
  set C := KidEv rd ((Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).total B2C.fs) σ es
  have hP := monoPaths
  -- the link at `σ`
  obtain ⟨hd, K, hu, hpm, hbd⟩ := Map.checkC_parts mb_linked
  obtain ⟨hK, ep⟩ := Map.uses_fwd (σ := σ) hu ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
  obtain ⟨hsat, -⟩ := Map.body_fwd _ _ _ _ hbd hK hb
  have hbody := mbRef_fwdAt hsat
  set ρ := mbMap.rho σ
  have e2 : (fn% «child_claim_list_mono»).params.map σ = mbRef.params.map ρ := by
    rw [ep, hpm, List.map_map]; exact List.map_congr_left fun _ _ => by simp only [Function.comp_apply, Tm.eval]
  rw [hP.params] at e2
  simp only [mbRef, List.map_cons, List.map_nil, List.cons.injEq] at e2
  obtain ⟨hE, hReg, hBase, hLim, hB, hG, hR, -⟩ := e2
  set ch := ρ .chain
  have hbody' : MonoBodyAt C rd ch [σ (.n (val% «child_claim_list_mono» "entries_ptr")),
      σ (.n (val% «child_claim_list_mono» "region")), σ (.n (val% «child_claim_list_mono» "base")),
      σ (.n (val% «child_claim_list_mono» "limit_g")), σ (.n (val% «child_claim_list_mono» "bigs")),
      σ (.n (val% «child_claim_list_mono» "groups")), σ (.n (val% «child_claim_list_mono» "rest"))]
      [ρ .d0, ρ .d1] := by
    rw [hE, hReg, hBase, hLim, hB, hG, hR]; exact hbody
  have hC : ∀ g a r, C g a r → coreProgram.Rel rd g a r := fun _ _ _ h => KidRel.rel h.1
  obtain ⟨a, bb, c, ha, hbv, hbb, hgv, hc, hrv, os, cells, O, hlen, hwk, hat, -, hrec, q, hq, hrc⟩ :=
    monoBody_walk hm hC hbody'
  obtain ⟨-, hb1, hbn, -, -⟩ := hbody'
  rw [hbv, hgv] at hb1 hbn
  -- the path's atoms
  have hns : walk σ (fn% «child_claim_list_mono»).body ≠ .stuck := by rw [hw]; simp
  have hatoms : ∀ {p : List (V × Bool)}, Taken σ p → ∀ x ∈ pathAtoms (fn% «child_claim_list_mono»).body p,
      x.Holds rd σ := fun ht x hx => by
    have := pathAtoms_evs _ _ hns ht x hx
    rw [hw] at this
    exact hh _ this
  have htop := hP.top
  simp only [Bool.and_eq_true] at htop
  have h41 : σ (.n (val% «child_claim_list_mono» "s4#1")) = gen ^ a + 1 := by
    have hat0 := hatoms (p := []) (fun _ h => by simp at h)
    rw [add_sound htop.2 hat0, const_sound htop.1 hat0, B1.word_one, hbv]
  -- the counts
  have hT' := hT
  have ha2 : a ≤ 2 ^ 20 := by
    rcases Nat.lt_or_ge a 2 with h | h
    · omega
    obtain ⟨-, -, hl1, -⟩ := hbn (by rw [Ne, pow_add_one_ne ha]; omega)
    obtain ⟨-, hct⟩ := count_of_loop hT (f := fn_idx% «child_claim_list_mono_loop1») (by simp) (k := 1) le_rfl ha
      (by rw [pow_one]; exact (hl1 (by rw [Ne, gen_add_pow ha]; omega)).1)
    have h512 := Nat.mul_le_mul_left (a - 1) monoLoop_fs.1
    omega
  have hbb2 : bb ≤ 2 ^ 23 := by
    rcases Nat.lt_or_ge bb 2 with h | h
    · omega
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨-, -, hgn⟩ := hb1 (by rw [pow_add_one_ne ha])
      obtain ⟨-, -, hl0, -⟩ := hgn (by rw [Ne, pow_add_one_ne hbb]; omega)
      obtain ⟨-, hct⟩ := count_of_loop hT (f := fn_idx% «child_claim_list_mono_loop0») (by simp) (k := 1) le_rfl hbb
        (by rw [pow_one]; exact (hl0 (by rw [Ne, gen_add_pow hbb]; omega)).1)
      have h64 := Nat.mul_le_mul_left (bb - 1) monoLoop_fs.2.1
      omega
    · obtain ⟨-, -, -, -, hl2, -⟩ := hbn (by rw [Ne, pow_add_one_ne ha]; exact ha0)
      obtain ⟨-, hct⟩ := count_of_loop hT (f := fn_idx% «child_claim_list_mono_loop2») (by simp) (k := 0) (by omega) hbb
        (by rw [pow_zero]; exact (hl2 (by rw [Ne, one_add_pow hbb]; omega)).1)
      have h64 := Nat.mul_le_mul_left (bb - 0) monoLoop_fs.2.2
      omega
  -- the walk's end and the bound
  have hlen' : os.length < 2 ^ 32 := by
    rw [hlen]; simp only [claimBig, claimGroup] at hc ⊢; omega
  have hO := hwk.lt_order hlen'
  obtain ⟨y, t1, t2, hy1, hy2, hy3⟩ := hrc
  obtain ⟨e, e', he, he', -, hk⟩ := rc_sound hm ⟨hy1, hy2, hy3⟩
  have hreg : 0 < os.length → σ (.n (val% «child_claim_list_mono» "region")) ≠ 0 :=
    fun hpos => ne_zero_of_load hm (hat.2 0 hpos).1
  have hOL : 0 < os.length → O ≤ e + e' := fun hpos => by
    obtain ⟨L', hL', hl', hOL'⟩ := monoEnd hm hat hpos hO hq ⟨y, t1, t2, hy1, hy2, hy3⟩
    have := gen_pow_inj (by omega) (by omega) (hl'.symm.trans hk)
    omega
  have hrec' : ∀ q', 1 ≤ q' → q' ≤ a + bb → ∃ O' ≤ e + e', RecOk rd (monoRecAt ch q')
      (σ (.n (val% «child_claim_list_mono» "region"))) (σ (.n (val% «child_claim_list_mono» "entries_ptr"))) O' :=
    fun q' h1 h2 => by
      obtain ⟨O', hO', hr⟩ := hrec q' h1 h2
      have hpos : 0 < os.length := by rw [hlen]; simp only [claimBig, claimGroup]; omega
      exact ⟨O', le_trans hO' (hOL hpos), hr⟩
  have hch : σ (.n (val% «child_claim_list_mono» "chain")) = ch :=
    (Map.rho_owner hd σ (k := val% «child_claim_list_mono» "chain")
      (ownsName_iff.mp (by decide +kernel))).symm
  refine ⟨es, vs, ch, a, bb, e + e', hw, hch, hbv, hgv, by omega, by omega, hk, hrec', fun hne => hreg ?_,
    fun c' hc' ht => ?_⟩
  · rw [hlen]
    rcases hne with h | h | h
    · have : a ≠ 0 := by rintro rfl; exact h (by rw [hbv, pow_zero])
      simp only [claimBig]; omega
    · have : bb ≠ 0 := by rintro rfl; exact h (by rw [hgv, pow_zero])
      simp only [claimGroup]; omega
    · have : c ≠ 0 := by rintro rfl; exact h (by rw [hrv, pow_zero])
      omega
  -- the taken calls
  have hcw : ∀ d ∈ calls es, d ∈ calls (walk σ (fn% «child_claim_list_mono»).body).evs := fun d hd => by
    rw [hw]; exact hd
  have hsite := monoSite_of (calls_sites hs hw c' hc')
  have hbig := hP.big
  simp only [Bool.and_eq_true] at hbig
  have hgrp0 := hP.grp0
  simp only [Bool.and_eq_true] at hgrp0
  have hgrp := hP.grp
  simp only [Bool.and_eq_true] at hgrp
  -- the conditions on each path
  have hBig : Taken σ pBig → gen ^ a + 1 ≠ 0 ∧
      σ (.n (val% «child_claim_list_mono» "s4.t.s2#1")) = gen + gen ^ a ∧
      σ (.n (val% «child_claim_list_mono» "s4.t.s3#1")) = 1 + gen ^ bb := fun ht => by
    have h0 := taken_ne ht (List.mem_singleton_self _)
    have hA := hatoms ht
    refine ⟨by rw [← h41]; exact h0, ?_, ?_⟩
    · rw [add_sound hbig.1.1.2 hA, const_sound hbig.1.1.1 hA, B1.word_gen, hbv]
    · rw [add_sound hbig.2 hA, const_sound hbig.1.2 hA, B1.word_one, hgv]
  have hGrp0 : ∀ {p}, Taken σ p → (.n (val% «child_claim_list_mono» "s4#1"), false) ∈ p →
      gen ^ a + 1 = 0 ∧ σ (.n (val% «child_claim_list_mono» "s4.e.s0#1")) = gen ^ bb + 1 := fun ht hx => by
    have h0 := taken_eq ht hx
    have ht0 : Taken σ [pGrp.getD 0 default] := fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs; exact ht _ hx
    have hA := hatoms ht0
    refine ⟨by rw [← h41]; exact h0, ?_⟩
    rw [add_sound hgrp0.2 hA, const_sound hgrp0.1 hA, B1.word_one, hgv]
  have hGrp : Taken σ pGrp → σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s2#1")) = gen + gen ^ bb :=
    fun ht => by
      have hA := hatoms ht
      rw [add_sound hgrp.2 hA, const_sound hgrp.1 hA, B1.word_gen, hgv]
  -- a last claims' call: its path
  have hml : ∀ d ∈ calls es, d.taken = true → d.f ∈ mlNames →
      (d.args = mlFresh ∧ Taken σ pFresh) ∨ (d.args = mlGrp ∧ Taken σ pGrp) ∨ (d.args = mlBig ∧ Taken σ pBig) :=
    fun d hd _ hdf => by
      rcases (monoSite_of (calls_sites hs hw d hd)).2.2.2.1 hdf with h | h | h
      · exact .inl ⟨h, (onlyPath_taken _ _ hP.mlF (hcw d hd) (by simp [hdf, h])).1⟩
      · exact .inr (.inl ⟨h, (onlyPath_taken _ _ hP.mlG (hcw d hd) (by simp [hdf, h])).1⟩)
      · exact .inr (.inr ⟨h, (onlyPath_taken _ _ hP.mlB (hcw d hd) (by simp [hdf, h])).1⟩)
  have hmlNames : ∀ k, k < 34 → mlNames.getD k 0 ∈ mlNames := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [mlNames] using hk)]
    exact List.getElem_mem _
  -- two calls of the last claims share their path
  have hsame : ∀ d ∈ calls es, d.taken = true → d.f ∈ mlNames → d.args = c'.args ∨ c'.f ∉ mlNames := by
    intro d hd hdt hdf
    by_cases hcf : c'.f ∈ mlNames
    · left
      rcases hml d hd hdt hdf with ⟨h1, t1⟩ | ⟨h1, t1⟩ | ⟨h1, t1⟩ <;>
      rcases hml c' hc' ht hcf with ⟨h2, t2⟩ | ⟨h2, t2⟩ | ⟨h2, t2⟩ <;>
      first
      | exact h1.trans h2.symm
      | exact absurd (taken_eq t1 List.mem_cons_self) (taken_ne t2 List.mem_cons_self)
      | exact absurd (taken_eq t2 List.mem_cons_self) (taken_ne t1 List.mem_cons_self)
      | exact absurd (taken_eq t1 (List.mem_cons_of_mem _ List.mem_cons_self))
          (taken_ne t2 (List.mem_cons_of_mem _ List.mem_cons_self))
      | exact absurd (taken_eq t2 (List.mem_cons_of_mem _ List.mem_cons_self))
          (taken_ne t1 (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact .inr hcf
  refine ⟨fun hf1 => ?_, fun hf2 => ?_, fun hf0 => ?_, fun hfm => ?_⟩
  · -- the big frames' loop
    obtain ⟨htk, hcE⟩ := onlyPath_taken _ _ hP.loop1 (hcw c' hc') (by simp [hf1])
    have hcond := callIf_taken hP.loop1c hcE hf1 ht
    obtain ⟨hne, h1, -⟩ := hBig htk
    rw [h1] at hcond
    obtain ⟨-, -, hl1, -⟩ := hbn hne
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl1 hcond
    rw [(hsite.1 hf1), ← (monoSite_of (calls_sites hs hw d hd)).1 hdf, hda]
    refine ⟨rfl, ?_⟩
    have := (pow_add_one_ne ha).not.mp hne
    have := (gen_add_pow ha).not.mp hcond
    omega
  · -- the groups' loop after the big frames
    obtain ⟨htk, hcE⟩ := onlyPath_taken _ _ hP.loop2 (hcw c' hc') (by simp [hf2])
    have hcond := callIf_taken hP.loop2c hcE hf2 ht
    obtain ⟨hne, -, h2⟩ := hBig htk
    rw [h2] at hcond
    obtain ⟨-, -, -, -, hl2, -⟩ := hbn hne
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl2 hcond
    rw [(hsite.2.1 hf2), ← (monoSite_of (calls_sites hs hw d hd)).2.1 hdf, hda]
    refine ⟨rfl, ?_, ?_⟩
    · have := (one_add_pow hbb).not.mp hcond
      omega
    · have := (pow_add_one_ne ha).not.mp hne
      omega
  · -- the groups' loop after the first group
    obtain ⟨htk, hcE⟩ := onlyPath_taken _ _ hP.loop0 (hcw c' hc') (by simp [hf0])
    have hcond := callIf_taken hP.loop0c hcE hf0 ht
    obtain ⟨hz, h0⟩ := hGrp0 htk (by simp)
    have hne : gen ^ bb + 1 ≠ 0 := by rw [← h0]; exact taken_ne htk (by simp)
    rw [hGrp htk] at hcond
    obtain ⟨-, -, hgn⟩ := hb1 hz
    obtain ⟨-, -, hl0, -⟩ := hgn hne
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl0 hcond
    rw [(hsite.2.2.1 hf0), ← (monoSite_of (calls_sites hs hw d hd)).2.2.1 hdf, hda]
    refine ⟨rfl, ?_⟩
    have := (gen_add_pow hbb).not.mp hcond
    have := (pow_add_one_ne hbb).not.mp hne
    omega
  · -- the last claims
    have hlast : ∀ lc le, LoadHolds rd (monoRecAt ch (a + bb)) keccakState lc →
        LoadHolds rd (monoRecAt ch (a + bb)) (keccakState + 1) le → 1 ≤ a + bb →
        ∃ O ≤ e + e', lc = σ (.n (val% «child_claim_list_mono» "region")) * gen ^ O ∧
          le = σ (.n (val% «child_claim_list_mono» "entries_ptr")) * gen ^ (claimCells * O) := by
      intro lc le hlc hle h1
      obtain ⟨O', hO', h3, h4⟩ := hrec' _ h1 le_rfl
      exact ⟨O', hO', B1.loadHolds_unique hlc h3, B1.loadHolds_unique hle h4⟩
    have hrecA : ch * (gen ^ a) ^ monoRec * (gen ^ bb) ^ monoRec = monoRecAt ch (a + bb) := by
      rw [← monoRecAt_add]; rfl
    rcases hml c' hc' ht hfm with ⟨hargs, htk⟩ | ⟨hargs, htk⟩ | ⟨hargs, htk⟩
    · -- fresh
      obtain ⟨hz, h0⟩ := hGrp0 htk (by simp)
      have hz' : gen ^ bb + 1 = 0 := by rw [← h0]; exact taken_eq htk (by simp)
      obtain ⟨-, hg1, -⟩ := hb1 hz
      obtain ⟨k, hk, -, hcall⟩ := hg1 hz'
      obtain ⟨-, d, hd, hdt, hdf, hda⟩ := hcall
      have hdm : d.f ∈ mlNames := by rw [hdf]; exact hmlNames _ (by simp only [claimGroup] at hk; omega)
      obtain ha0 := (pow_add_one_ne ha).mp hz
      obtain hb0 := (pow_add_one_ne hbb).mp hz'
      refine ⟨0, Nat.zero_le _, ?_⟩
      rcases hsame d hd hdt hdm with h | h
      · rw [← h, hda, hrecA, ha0, hb0, pow_zero, mul_one, mul_zero, pow_zero, mul_one]
      · exact absurd hfm h
    · -- after the first group
      obtain ⟨hz, h0⟩ := hGrp0 htk (by simp)
      have hne : gen ^ bb + 1 ≠ 0 := by rw [← h0]; exact taken_ne htk (by simp)
      obtain ⟨-, -, hgn⟩ := hb1 hz
      obtain ⟨-, -, -, lc, le, hlc, hle, k, hk, -, hcall⟩ := hgn hne
      obtain ⟨-, d, hd, hdt, hdf, hda⟩ := hcall
      have hdm : d.f ∈ mlNames := by rw [hdf]; exact hmlNames _ (by simp only [claimGroup] at hk; omega)
      rw [hrecA] at hlc hle hda
      have := (pow_add_one_ne hbb).not.mp hne
      obtain ⟨O', hO', rfl, rfl⟩ := hlast lc le hlc hle (by omega)
      refine ⟨O', hO', ?_⟩
      rcases hsame d hd hdt hdm with h | h
      · rw [← h, hda]
      · exact absurd hfm h
    · -- after the big frames
      obtain ⟨hne, -, -⟩ := hBig htk
      obtain ⟨-, -, -, -, -, lc, le, hlc, hle, k, hk, -, hcall⟩ := hbn hne
      obtain ⟨-, d, hd, hdt, hdf, hda⟩ := hcall
      have hdm : d.f ∈ mlNames := by rw [hdf]; exact hmlNames _ (by simp only [claimGroup] at hk; omega)
      rw [hrecA] at hlc hle hda
      have := (pow_add_one_ne ha).not.mp hne
      obtain ⟨O', hO', rfl, rfl⟩ := hlast lc le hlc hle (by omega)
      refine ⟨O', hO', ?_⟩
      rcases hsame d hd hdt hdm with h | h
      · rw [← h, hda]
      · exact absurd hfm h

end

end LeanVM.Guest.Res
