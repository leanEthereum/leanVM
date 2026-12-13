/-
  Guest.CoreMode.Fn.child_claim_list_mono.MonoReplay

  `child_claim_list_mono`'s walk at a valid node's own valuation: its counts, its bound, every record of
  its chain at an offset below the bound's exponent, and its calls' arguments.
-/

module

public import Guest.CoreMode.Fam.MonoChain
public import Guest.CoreMode.Fam.Path
public import Guest.CoreMode.Fn.child_claim_list_mono.MonoDefs
public import Guest.Functions.Digest.MonoWalk
public import Guest.Data.NameStrings
public import Guest.CoreMode.Fam.LoopDefs
import Guest.Functions.Digest.MonoBody
import Guest.Functions.Digest.Range
import Guest.Functions.Common.Find
import Guest.CoreMode.Fam.LoopTree
import Guest.CoreMode.Fam.ResT
import Guest.CoreMode.Fam.RefAll
import Guest.Value.FieldBits
import Guest.ValRef
import Guest.Data.ValNames.child_claim_list_mono

/-!
# `child_claim_list_mono` at its own valuation

`monoBody_walk` holds at a fresh valuation of `mbRef`'s names. `mono_replay` reads it at a valid node's own
valuation `σ`: through the link (`mb_linked`, `Map.body_fwd`) with the calls read as the node's own
(`KidEv`: a tree within its words and a call event of its body with those words), the chain is the one its
calls name; the loops' trees bound the counts (`loopCount`), so the walk's end `O` stays below the order of
`g`, equals the bound's exponent and lies below `L`, `limit = g^L`; and every call event of the body has the
arguments `MonoBodyAt` gives its call site (`monoSite_of`), a loop's taken only past its condition (`callIf_taken`,
the conditions' atoms, `pathAtoms_evs`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Digest
open Common.KeccakHash Common.Parameters
open LeanVM.Guest.Ref
open LeanVM.Guest.Value (gen_pow_eq_ofK gen_pow_inj e_add_eq_zero_iff)
open Common.Parameters (gen)

@[expose] public section

/-! ## Calls as trees and as events -/

/-- **Calls of a node's path**: a valid tree within `T` words, and a taken call event of the path on those
words. -/
def KidEv (rd : Reader) (T : ℕ) (σ : Val) (es : List Ev) : CallRel :=
  fun g args rets => KidRel coreProgram rd BytecodeLevel.fs T g args rets ∧
    ∃ c ∈ calls es, c.taken = true ∧ c.f = g ∧ c.args.map σ = args

/-- **A valid node's body holds at its own valuation**, its calls as `KidEv`. -/
theorem holdsEv_of_valid {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E} {fn : Fn} (hv : (Memory.Tree.node f σ bufs kids).Valid coreProgram rd args rets)
    (hf : coreProgram.find? f = some fn) :
    ∃ es vs, walk σ fn.body = .ret es vs ∧ (∀ e ∈ es, e.Holds rd σ) ∧ fn.params.map σ = args ∧
      Stmt.HoldsList (KidEv rd ((Memory.Tree.node f σ bufs kids).total BytecodeLevel.fs) σ es) rd σ fn.body False
        (· = rets) := by
  obtain ⟨fn', hf', hp, es, vs, hw, hr, hes, hk⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hT : ∀ k ∈ kids, k.total BytecodeLevel.fs < (Memory.Tree.node f σ bufs kids).total BytecodeLevel.fs := fun k hk' ↦ by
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
    (hcall : KidRel coreProgram rd BytecodeLevel.fs T f (gen ^ k :: N :: rest) []) :
    ∃ m, 1 ≤ m ∧ N = gen ^ (k + m) ∧ m * BytecodeLevel.fs f ≤ T := by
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
theorem monoLoop_facts : ∀ f ∈ [fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»],
    ∃ fn, coreProgram.find? f = some fn ∧ fn.loop = true ∧ endOfFn fn = some none ∧ 2 ≤ fn.params.length := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro f (rfl | rfl)
  · exact ⟨_, coreProgram_find?_at (j := idx% «child_claim_list_mono_loop0») rfl, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨_, coreProgram_find?_at (j := idx% «child_claim_list_mono_loop1») rfl, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

theorem monoLoop_fs : 64 ≤ BytecodeLevel.fs fn_idx% «child_claim_list_mono_loop0» ∧
    64 ≤ BytecodeLevel.fs fn_idx% «child_claim_list_mono_loop1» := by
  rw [BytecodeLevel.fs, BytecodeLevel.fs]
  decide +kernel

/-- A call site of the walk's callees: the loops' arguments, the last claims'. -/
theorem monoSite_of {o : ℕ} {f : FnId} {args rets : List V} (h : monoSiteB o f args rets = true) :
    (f = fn_idx% «child_claim_list_mono_loop0» → args = [.n (val% «child_claim_list_mono» "s4#2"),
      .n (val% «child_claim_list_mono» "bigs"), .n (val% «child_claim_list_mono» "chain"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f = fn_idx% «child_claim_list_mono_loop1» → args = [.n (val% «child_claim_list_mono» "s6#2"),
      .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "mid"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f ∈ mlNames → args = monoMlArgs) ∧
    (f ∈ [fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»] ++ mlNames →
      siteB o args rets = true) := by
  simp only [monoSiteB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h0, h1⟩, hm⟩ := h
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · rcases h0 with h0 | h0
    · exact absurd hf h0
    · exact h0.1
  · rcases h1 with h1 | h1
    · exact absurd hf h1
    · exact h1.1
  · rcases hm with hm | hm
    · rw [List.contains_iff_mem.mpr hf] at hm; cases hm
    · exact hm.1
  · rcases List.mem_append.mp hf with hf | hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with hf | hf
      · rcases h0 with h0 | h0
        · exact absurd hf h0
        · exact h0.2
      · rcases h1 with h1 | h1
        · exact absurd hf h1
        · exact h1.2
    · rcases hm with hm | hm
      · rw [List.contains_iff_mem.mpr hf] at hm; cases hm
      · exact hm.2

/-! ## The body's conditions -/

/-- **The body's loop conditions**: each loop called by a `callIf`, on `1 + bigs` and `1 + groups`, and the
conditions' atoms. -/
structure MonoPaths : Prop where
  loop0c : (fn% «child_claim_list_mono»).body.all (fun s =>
    !(Stmt.callees s).contains fn_idx% «child_claim_list_mono_loop0» ||
      isCallIf (.n (val% «child_claim_list_mono» "s4#1")) fn_idx% «child_claim_list_mono_loop0» s)
  loop1c : (fn% «child_claim_list_mono»).body.all (fun s =>
    !(Stmt.callees s).contains fn_idx% «child_claim_list_mono_loop1» ||
      isCallIf (.n (val% «child_claim_list_mono» "s6#1")) fn_idx% «child_claim_list_mono_loop1» s)
  top : (pathAtoms (fn% «child_claim_list_mono»).body []).any
      (isConstAt (.n (val% «child_claim_list_mono» "s4#0")) 1 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body []).any (isAddAt (.n (val% «child_claim_list_mono» "s4#1"))
      (.n (val% «child_claim_list_mono» "s4#0")) (.n (val% «child_claim_list_mono» "bigs"))) &&
    (pathAtoms (fn% «child_claim_list_mono»).body []).any
      (isConstAt (.n (val% «child_claim_list_mono» "s6#0")) 1 0) &&
    (pathAtoms (fn% «child_claim_list_mono»).body []).any (isAddAt (.n (val% «child_claim_list_mono» "s6#1"))
      (.n (val% «child_claim_list_mono» "s6#0")) (.n (val% «child_claim_list_mono» "groups")))
  params : (fn% «child_claim_list_mono»).params = [.n (val% «child_claim_list_mono» "entries_ptr"),
    .n (val% «child_claim_list_mono» "region"), .n (val% «child_claim_list_mono» "base"),
    .n (val% «child_claim_list_mono» "limit_g"), .n (val% «child_claim_list_mono» "bigs"),
    .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "rest")]

set_option maxRecDepth 100000 in
theorem monoPaths : MonoPaths where
  loop0c := by decide +kernel
  loop1c := by decide +kernel
  top := by decide +kernel
  params := by decide +kernel

/-! ## The replay -/

theorem taken_ne {σ : Val} {p : List (V × Bool)} {x : V} (h : Taken σ p) (hx : (x, true) ∈ p) : σ x ≠ 0 :=
  (h _ hx).mpr rfl

theorem pow_add_one_ne {a : ℕ} (ha : a < 2 ^ 32) : gen ^ a + 1 = 0 ↔ a = 0 := by
  rw [e_add_eq_zero_iff, LeanVM.Guest.Value.gen_pow_eq_one_iff (by omega)]

theorem one_add_pow {a : ℕ} (ha : a < 2 ^ 32) : 1 + gen ^ a = 0 ↔ a = 0 := by
  rw [add_comm]; exact pow_add_one_ne ha

/-- A loop's count from its tree: `n = k + m`, `m` frames within `2^28` words. -/
theorem count_of_loop {rd : Reader} {T : ℕ} (hT : T ≤ 2 ^ 28) {f : FnId}
    (hfl : f ∈ [fn_idx% «child_claim_list_mono_loop0», fn_idx% «child_claim_list_mono_loop1»]) {k n : ℕ}
    (hk : k ≤ 1) (hn : n < 2 ^ 32) {rest : List E}
    (hcall : KidRel coreProgram rd BytecodeLevel.fs T f (gen ^ k :: gen ^ n :: rest) []) :
    k < n ∧ (n - k) * BytecodeLevel.fs f ≤ 2 ^ 28 := by
  obtain ⟨fn, hf, hl, hend, hlen⟩ := monoLoop_facts f hfl
  obtain ⟨p0, p1, prest, hpar⟩ : ∃ p0 p1 prest, fn.params = p0 :: p1 :: prest := by
    match h : fn.params, hlen with
    | p0 :: p1 :: prest, _ => exact ⟨p0, p1, prest, rfl⟩
  obtain ⟨m, hm1, hN, hmf⟩ := loopCount hf hl hend hpar hcall
  have hfs := fs_pos f
  have : m ≤ 2 ^ 28 := le_trans (Nat.le_mul_of_pos_right m hfs) (le_trans hmf hT)
  obtain rfl : n = k + m := gen_pow_inj (by omega) (by omega) hN
  exact ⟨by omega, by rw [Nat.add_sub_cancel_left]; omega⟩

/-- **`child_claim_list_mono` at a valid node's own valuation**, its tree within `2^28` words: `bigs = g^a`,
`groups = g^b`, `limit = g^L`, the chain `ch` its value `chain`; every record `q ≤ a + b` of the chain `ch` at an
offset at most `L`; the region nonzero on a nonempty list; and each taken call of the body on the arguments of its
site: the big frames' loop from `1` to `g^a` on `ch`, the groups' loop from `1` to `g^b` on
`mid = ch·g^(MONO_REC a)`, the last claims on record `a + b`. -/
theorem mono_replay {rd : Reader} (hm : MemOk rd) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).Valid coreProgram rd args rets)
    (hT : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).total BytecodeLevel.fs ≤ 2 ^ 28)
    (hs : sitesB (monoSiteB fn_idx% «child_claim_list_mono») (fn% «child_claim_list_mono»).body = true) :
    ∃ (es : List Ev) (vs : List V) (ch : E) (a bb L : ℕ),
      walk σ (fn% «child_claim_list_mono»).body = .ret es vs ∧ σ (.n (val% «child_claim_list_mono» "chain")) = ch ∧
      σ (.n (val% «child_claim_list_mono» "bigs")) = gen ^ a ∧
      σ (.n (val% «child_claim_list_mono» "groups")) = gen ^ bb ∧ a < 2 ^ 32 ∧ bb < 2 ^ 32 ∧ L < 2 ^ 33 ∧
      σ (.n (val% «child_claim_list_mono» "limit_g")) = gen ^ L ∧
      (∀ q, q ≤ a + bb → ∃ O ≤ L, RecOk rd (monoRecAt ch q)
        (σ (.n (val% «child_claim_list_mono» "region"))) (σ (.n (val% «child_claim_list_mono» "entries_ptr"))) O) ∧
      (σ (.n (val% «child_claim_list_mono» "bigs")) ≠ 1 ∨ σ (.n (val% «child_claim_list_mono» "groups")) ≠ 1 ∨
        σ (.n (val% «child_claim_list_mono» "rest")) ≠ 1 → σ (.n (val% «child_claim_list_mono» "region")) ≠ 0) ∧
      ∀ c ∈ calls es, c.taken = true →
        (c.f = fn_idx% «child_claim_list_mono_loop0» →
          c.args.map σ = [1, gen ^ a, ch, σ (.n (val% «child_claim_list_mono» "base"))] ∧ 0 < a) ∧
        (c.f = fn_idx% «child_claim_list_mono_loop1» →
          c.args.map σ = [1, gen ^ bb, monoRecAt ch a, σ (.n (val% «child_claim_list_mono» "base"))] ∧ 0 < bb) ∧
        (c.f ∈ mlNames → c.args.map σ = [monoRecAt ch (a + bb), σ (.n (val% «child_claim_list_mono» "region")),
          σ (.n (val% «child_claim_list_mono» "base")), σ (.n (val% «child_claim_list_mono» "limit_g"))]) := by
  have hf : coreProgram.find? fn_idx% «child_claim_list_mono» = some fn% «child_claim_list_mono» :=
    coreProgram_find?_at (j := idx% «child_claim_list_mono») rfl
  obtain ⟨es, vs, hw, hh, -, hb⟩ := holdsEv_of_valid hv hf
  set C := KidEv rd ((Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).total BytecodeLevel.fs) σ es
  have hP := monoPaths
  -- the link at `σ`
  obtain ⟨hd, K, hu, hpm, hbd⟩ := Map.checkC_parts mb_linked
  obtain ⟨hK, ep⟩ := Map.uses_fwd (σ := σ) hu ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
  obtain ⟨hsat, -⟩ := Map.body_fwd _ _ _ _ hbd hK hb
  have hbody := ((mbRef_body_iff _).mp hsat).1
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
  obtain ⟨a, bb, c, ha, hbv, hbb, hgv, hc, hrv, os, cells, O, hlen, hwk, hat, -, -, hrec, q, hq, hrc⟩ :=
    monoBody_walk hm hC hbody'
  obtain ⟨-, hreg0, he0, -, hl0, -, hl1, ⟨k, hk, -, hcall⟩, -, -⟩ := hbody'
  rw [hbv] at hl0
  rw [hbv, hgv] at hl1 hcall
  -- the counts
  have ha2 : a ≤ 2 ^ 22 := by
    rcases Nat.eq_zero_or_pos a with h | h
    · omega
    obtain ⟨hk0, -⟩ := hl0 (by rw [Ne, one_add_pow ha]; omega)
    obtain ⟨-, hct⟩ := count_of_loop hT (f := fn_idx% «child_claim_list_mono_loop0») (by simp) (k := 0) (by omega)
      ha (by rw [pow_zero]; exact hk0)
    have h64 := Nat.mul_le_mul_left (a - 0) monoLoop_fs.1
    omega
  have hbb2 : bb ≤ 2 ^ 22 := by
    rcases Nat.eq_zero_or_pos bb with h | h
    · omega
    obtain ⟨hk1, -⟩ := hl1 (by rw [Ne, one_add_pow hbb]; omega)
    obtain ⟨-, hct⟩ := count_of_loop hT (f := fn_idx% «child_claim_list_mono_loop1») (by simp) (k := 0) (by omega)
      hbb (by rw [pow_zero]; exact hk1)
    have h64 := Nat.mul_le_mul_left (bb - 0) monoLoop_fs.2
    omega
  -- the walk's end and the bound
  have hlen' : os.length < 2 ^ 32 := by
    rw [hlen]; simp only [claimBig, claimGroup] at hc ⊢; omega
  have hO := hwk.lt_order hlen'
  obtain ⟨y, t1, t2, hy1, hy2, hy3⟩ := hrc
  obtain ⟨e, e', he, he', -, hk'⟩ := rc_sound hm ⟨hy1, hy2, hy3⟩
  have hreg : 0 < os.length → σ (.n (val% «child_claim_list_mono» "region")) ≠ 0 :=
    fun hpos => ne_zero_of_load hm (hat.2 0 hpos).1
  have hOL : 0 < os.length → O ≤ e + e' := fun hpos => by
    obtain ⟨L', hL', hl', hOL'⟩ := monoEnd hm hat hpos hO hq ⟨y, t1, t2, hy1, hy2, hy3⟩
    have := gen_pow_inj (by omega) (by omega) (hl'.symm.trans hk')
    omega
  have hrec' : ∀ q', q' ≤ a + bb → ∃ O' ≤ e + e', RecOk rd (monoRecAt ch q')
      (σ (.n (val% «child_claim_list_mono» "region"))) (σ (.n (val% «child_claim_list_mono» "entries_ptr"))) O' :=
    fun q' h2 => by
      rcases Nat.eq_zero_or_pos q' with rfl | h1
      · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
        · rw [monoRecAt_zero, pow_zero, mul_one]; exact hreg0
        · rw [monoRecAt_zero, Nat.mul_zero, pow_zero, mul_one]; exact he0
      · obtain ⟨O', hO', hr⟩ := hrec q' h1 h2
        have hpos : 0 < os.length := by rw [hlen]; simp only [claimBig, claimGroup]; omega
        exact ⟨O', le_trans hO' (hOL hpos), hr⟩
  have hch : σ (.n (val% «child_claim_list_mono» "chain")) = ch :=
    (Map.rho_owner hd σ (k := val% «child_claim_list_mono» "chain")
      (ownsName_iff.mp (by decide +kernel))).symm
  refine ⟨es, vs, ch, a, bb, e + e', hw, hch, hbv, hgv, ha, hbb, by omega, hk', hrec', fun hne => hreg ?_,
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
  have hns : walk σ (fn% «child_claim_list_mono»).body ≠ .stuck := by rw [hw]; simp
  have hat0 : ∀ x ∈ pathAtoms (fn% «child_claim_list_mono»).body [], x.Holds rd σ := fun x hx => by
    have := pathAtoms_evs _ _ hns (fun _ h => by simp at h) x hx
    rw [hw] at this
    exact hh _ this
  have htop := hP.top
  simp only [Bool.and_eq_true] at htop
  obtain ⟨⟨⟨hc40, ha41⟩, hc60⟩, ha61⟩ := htop
  refine ⟨fun hf0 => ?_, fun hf1 => ?_, fun hfm => ?_⟩
  · -- the big frames' loop
    have hcond := callIf_taken hP.loop0c (hcw c' hc') hf0 ht
    rw [add_sound ha41 hat0, const_sound hc40 hat0, Functions.word_one, hbv] at hcond
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl0 hcond
    rw [hsite.1 hf0, ← (monoSite_of (calls_sites hs hw d hd)).1 hdf, hda]
    exact ⟨rfl, by have := (one_add_pow ha).not.mp hcond; omega⟩
  · -- the groups' loop
    have hcond := callIf_taken hP.loop1c (hcw c' hc') hf1 ht
    rw [add_sound ha61 hat0, const_sound hc60 hat0, Functions.word_one, hgv] at hcond
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl1 hcond
    rw [hsite.2.1 hf1, ← (monoSite_of (calls_sites hs hw d hd)).2.1 hdf, hda]
    exact ⟨rfl, by have := (one_add_pow hbb).not.mp hcond; omega⟩
  · -- the last claims
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hcall
    have hdm : d.f ∈ mlNames := by
      rw [hdf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [mlNames, claimGroup] using hk)]
      exact List.getElem_mem _
    rw [hsite.2.2.1 hfm, ← (monoSite_of (calls_sites hs hw d hd)).2.2.1 hdm, hda, ← monoRecAt_add]
    rfl

end

end LeanVM.Guest.Res
