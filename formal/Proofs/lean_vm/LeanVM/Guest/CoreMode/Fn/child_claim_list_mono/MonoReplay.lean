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
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono

/-!
# `child_claim_list_mono` at its own valuation

`monoBody_walk` holds at a fresh valuation of `mbRef`'s names. `mono_replay` reads it at a valid node's own
valuation `σ`: through the link (`mb_linked`, `Map.body_fwd`) with the calls read as the node's own
(`KidEv`: a tree within its words and a call event of its body with those words), the chain is the one its
calls name; the chain's first and last records are words of a memory of at most `2^28` words, which bounds the
counts (`rec_span`), so the walk's end `O` stays below the order of
`g`, equals the bound's exponent and lies below `L`, `limit = g^L`; and every call event of the body has the
arguments `MonoBodyAt` gives its call site (`monoSite_of`), a loop's taken only past its condition (`callIf_taken`,
the conditions' atoms, `pathAtoms_evs`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Core.Value (gen_pow_eq_ofK gen_pow_inj e_add_eq_zero_iff)
open LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Calls as trees and as events -/

/-- **Calls of a node's path**: a valid tree within `T` words, and a taken call event of the path on those
words. -/
def KidEv (fs : FnId → ℕ) (rd : Reader) (T : ℕ) (σ : Val) (es : List Ev) : CallRel :=
  fun g args rets => KidRel coreProgram rd fs T g args rets ∧
    ∃ c ∈ calls es, c.taken = true ∧ c.f = g ∧ c.args.map σ = args

/-- **A valid node's body holds at its own valuation**, its calls as `KidEv`. -/
theorem holdsEv_of_valid {fs : FnId → ℕ} (hfs : ∀ f fn, coreProgram.find? f = some fn → 1 ≤ fs f) {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E} {fn : Fn} (hv : (Memory.Tree.node f σ bufs kids).Valid coreProgram rd args rets)
    (hf : coreProgram.find? f = some fn) :
    ∃ es vs, walk σ fn.body = .ret es vs ∧ (∀ e ∈ es, e.Holds rd σ) ∧ fn.params.map σ = args ∧
      Stmt.HoldsList (KidEv fs rd ((Memory.Tree.node f σ bufs kids).total fs) σ es) rd σ fn.body False
        (· = rets) := by
  obtain ⟨fn', hf', hp, es, vs, hw, hr, hes, hk⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  have hT : ∀ k ∈ kids, k.total fs < (Memory.Tree.node f σ bufs kids).total fs := fun k hk' ↦ by
    have := kid_total_lt (σ := σ) (bufs := bufs) hfs hf hk'
    omega
  refine ⟨es, vs, hw, hes, hp, holdsList_of_walk fn.body ?_⟩
  rw [hw]
  refine ⟨fun e he => ⟨hes e he, fun g a r hg => ?_⟩, hr⟩
  subst hg
  exact ⟨kidsValid_kidRel σ kids (calls es) hk hT _ (mem_calls_of_call he) rfl,
    _, mem_calls_of_call he, rfl, rfl, rfl⟩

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

/-- A call site of the walk's callees: the loops' arguments, the last claims'. -/
theorem monoSite_of {f : FnId} {args rets : List V} (h : monoSiteB f args rets = true) :
    (f = fn_idx% «child_claim_list_mono_loop0» → args = [.n (val% «child_claim_list_mono» "s4#2"),
      .n (val% «child_claim_list_mono» "bigs"), .n (val% «child_claim_list_mono» "chain"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f = fn_idx% «child_claim_list_mono_loop1» → args = [.n (val% «child_claim_list_mono» "s6#2"),
      .n (val% «child_claim_list_mono» "groups"), .n (val% «child_claim_list_mono» "mid"),
      .n (val% «child_claim_list_mono» "base")]) ∧
    (f ∈ mlNames → args = monoMlArgs) := by
  simp only [monoSiteB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h0, h1⟩, hm⟩ := h
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf => ?_⟩
  · rcases h0 with h0 | h0
    · exact absurd hf h0
    · exact h0
  · rcases h1 with h1 | h1
    · exact absurd hf h1
    · exact h1
  · rcases hm with hm | hm
    · rw [List.contains_iff_mem.mpr hf] at hm; cases hm
    · exact hm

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
  rw [e_add_eq_zero_iff, LeanVM.Core.Value.gen_pow_eq_one_iff (by omega)]

theorem one_add_pow {a : ℕ} (ha : a < 2 ^ 32) : 1 + gen ^ a = 0 ↔ a = 0 := by
  rw [add_comm]; exact pow_add_one_ne ha

/-- **A chain's records span less than the memory**: its record `0` and its record `q` are words of a memory whose
words are at powers below `2^28`, so `monoRec · q < 2^28`. -/
theorem rec_span {rd : Reader} (hlo : ∀ {x t : E}, LoadHolds rd x 0 t → ∃ e < 2 ^ 28, x = gen ^ e)
    {ch region entries : E} {q O0 O1 : ℕ} (hq : q < 2 ^ 33)
    (h0 : RecOk rd (monoRecAt ch 0) region entries O0) (h1 : RecOk rd (monoRecAt ch q) region entries O1) :
    monoRec * q < 2 ^ 28 := by
  obtain ⟨l0, -⟩ := h0
  obtain ⟨l1, -⟩ := h1
  rw [← Nat.add_zero keccakState, ← B1.loadHolds_mul_gen_pow] at l0 l1
  obtain ⟨e0, he0, hx0⟩ := hlo l0
  obtain ⟨e1, he1, hx1⟩ := hlo l1
  rw [monoRecAt_zero] at hx0
  have hrec : monoRecAt ch q * gen ^ keccakState = ch * gen ^ keccakState * gen ^ (monoRec * q) := by
    unfold monoRecAt; rw [← pow_mul, mul_comm q monoRec]; ring
  have he : gen ^ e1 = gen ^ (e0 + monoRec * q) := by rw [← hx1, hrec, hx0, pow_add]
  have hmq : monoRec * q ≤ 2 ^ 8 * 2 ^ 33 := Nat.mul_le_mul (by decide) hq.le
  have := gen_pow_inj (by omega) (by omega) he
  omega

/-- **`child_claim_list_mono` at a valid node's own valuation**, its tree within `2^28` words: `bigs = g^a`,
`groups = g^b`, `limit = g^L`, the chain `ch` its value `chain`; every record `q ≤ a + b` of the chain `ch` at an
offset at most `L`; the region nonzero on a nonempty list; and each taken call of the body on the arguments of its
site: the big frames' loop from `1` to `g^a` on `ch`, the groups' loop from `1` to `g^b` on
`mid = ch·g^(MONO_REC a)`, the last claims on record `a + b`. -/
theorem mono_replay {fs : FnId → ℕ} (hfs : ∀ f fn, coreProgram.find? f = some fn → 1 ≤ fs f) {rd : Reader} (hm : MemOk rd)
    (hlo : ∀ {x t : E}, LoadHolds rd x 0 t → ∃ e < 2 ^ 28, x = gen ^ e) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).Valid coreProgram rd args rets)
    (hs : sitesB monoSiteB (fn% «child_claim_list_mono»).body = true) :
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
  obtain ⟨es, vs, hw, hh, -, hb⟩ := holdsEv_of_valid hfs hv hf
  set C := KidEv fs rd ((Memory.Tree.node fn_idx% «child_claim_list_mono» σ bufs kids).total fs) σ es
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
  -- the counts: the chain's records `0` and `a + bb` are words of the memory
  have hab : 15 * (a + bb) < 2 ^ 28 := by
    have h15 : monoRec = 15 := by decide
    rcases Nat.eq_zero_or_pos (a + bb) with h | h
    · omega
    obtain ⟨O', -, hr'⟩ := hrec (a + bb) h le_rfl
    have hr0 : RecOk rd (monoRecAt ch 0) (σ (.n (val% «child_claim_list_mono» "region")))
        (σ (.n (val% «child_claim_list_mono» "entries_ptr"))) 0 := by
      refine ⟨?_, ?_⟩
      · rw [monoRecAt_zero, pow_zero, mul_one]; exact hreg0
      · rw [monoRecAt_zero, Nat.mul_zero, pow_zero, mul_one]; exact he0
    have := rec_span hlo (by omega) hr0 hr'
    rwa [h15] at this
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
    rw [add_sound ha41 hat0, const_sound hc40 hat0, B1.word_one, hbv] at hcond
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl0 hcond
    rw [hsite.1 hf0, ← (monoSite_of (calls_sites hs hw d hd)).1 hdf, hda]
    exact ⟨rfl, by have := (one_add_pow ha).not.mp hcond; omega⟩
  · -- the groups' loop
    have hcond := callIf_taken hP.loop1c (hcw c' hc') hf1 ht
    rw [add_sound ha61 hat0, const_sound hc60 hat0, B1.word_one, hgv] at hcond
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hl1 hcond
    rw [hsite.2.1 hf1, ← (monoSite_of (calls_sites hs hw d hd)).2.1 hdf, hda]
    exact ⟨rfl, by have := (one_add_pow hbb).not.mp hcond; omega⟩
  · -- the last claims
    obtain ⟨-, d, hd, -, hdf, hda⟩ := hcall
    have hdm : d.f ∈ mlNames := by
      rw [hdf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [mlNames, claimGroup] using hk)]
      exact List.getElem_mem _
    rw [hsite.2.2 hfm, ← (monoSite_of (calls_sites hs hw d hd)).2.2 hdm, hda, ← monoRecAt_add]
    rfl

end

end LeanVM.Guest.Res
