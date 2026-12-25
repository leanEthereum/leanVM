/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.MonoReplay

  `child_claim_list_mono`'s walk at a valid node's own valuation: its counts, its bound, every
  record of its chain at an offset below the bound's exponent, and its calls' arguments.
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
import LeanVM.Guest.CoreIds
import LeanVM.Guest.Check
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono__L»

/-!
# `child_claim_list_mono` at its own valuation

The walk is compiled at each entry size (`W ∈ listFnsAll`), and every statement here is of one
size's functions. `monoBody_walk` holds at a fresh valuation of `mbRef W`'s names. `mono_replay`
reads it at a valid node's own valuation `σ`: through the link (`mb_link`, `Map.body_fwd`) with the
calls read as the node's own (`KidEv`: a tree within its words and a call event of its body with
those words), the chain is the one its calls name; the chain's first and last records are words of a
memory of at most `2^28` words, which bounds the counts (`rec_span`), so the walk's end `O` stays
below the order of `g`, equals the bound's exponent and lies below `L`, `limit = g^L`; and every
call event of the body has the arguments `MonoBodyAt` gives its call site (`monoSite_of`), a loop's
taken only past its condition (`callIf_taken`, the conditions' atoms, `pathAtoms_evs`).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory
    LeanVM.Guest.Ref
open LeanVM.Core.Value (gen_pow_eq_ofK gen_pow_inj e_add_eq_zero_iff)
open LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Calls as trees and as events -/

/-- **Calls of a node's path**: a valid tree within `T` words, and a taken call event of the path on
those words. -/
def KidEv (fs : FnId → ℕ) (rd : Reader) (T : ℕ) (σ : Val) (es : List Ev) : CallRel :=
  fun g args rets => KidRel coreProgram rd fs T g args rets ∧
    ∃ c ∈ calls es, c.taken = true ∧ c.f = g ∧ c.args.map σ = args

/-- **A valid node's body holds at its own valuation**, its calls as `KidEv`. -/
theorem holdsEv_of_valid {fs : FnId → ℕ} (hfs : ∀ f fn, coreProgram.find? f = some fn → 1 ≤ fs f)
    {rd : Reader} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree}
    {args rets : List E} {fn : Fn}
    (hv : (Memory.Tree.node f σ bufs kids).Valid coreProgram rd args rets)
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

/-! ## The functions' facts -/

/-- A function the program finds is the one at its index. -/
theorem coreOf_of_find {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) :
    coreOf f = fn := by
  have hid := Program.id_of_find? hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
  rw [coreProgram_getElem_id hi] at hid
  subst hid
  unfold coreOf
  rw [Nat.add_sub_cancel]
  exact Check.nth_eq hi

/-- A function the program finds, as the one at its index. -/
theorem find_coreOf {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) :
    coreProgram.find? f = some (coreOf f) := by
  rw [coreOf_of_find hf]; exact hf

/-- **The walk's functions' own facts**, what the kernel reads of one size's: `W.mono` and its frame
loops are in the program, the loops loop helpers ending at their second parameter, of two parameters
at least; and the body's loop conditions: each loop called by a `callIf`, on `1 + bigs` and
`1 + groups`, with the conditions' atoms, and its parameters. -/
structure MonoFacts (W : ListFns) : Prop where
  find : coreProgram.find? W.mono = some (coreOf W.mono)
  loops : ∀ f ∈ monoLoops W, ∃ fn, coreProgram.find? f = some fn ∧ fn.loop = true ∧
      endOfFn fn = some none ∧ 2 ≤ fn.params.length
  loop0c : (coreOf W.mono).body.all (fun s =>
    !(Stmt.callees s).contains W.monoLoop0 ||
      isCallIf (.n (valf% «child_claim_list_mono» "s4#1")) W.monoLoop0 s)
  loop1c : (coreOf W.mono).body.all (fun s =>
    !(Stmt.callees s).contains W.monoLoop1 ||
      isCallIf (.n (valf% «child_claim_list_mono» "s6#1")) W.monoLoop1 s)
  top : (pathAtoms (coreOf W.mono).body []).any
      (isConstAt (.n (valf% «child_claim_list_mono» "s4#0")) 1 0) &&
    (pathAtoms (coreOf W.mono).body []).any (isAddAt (.n (valf% «child_claim_list_mono» "s4#1"))
      (.n (valf% «child_claim_list_mono» "s4#0")) (.n (valf% «child_claim_list_mono» "bigs"))) &&
    (pathAtoms (coreOf W.mono).body []).any
      (isConstAt (.n (valf% «child_claim_list_mono» "s6#0")) 1 0) &&
    (pathAtoms (coreOf W.mono).body []).any (isAddAt (.n (valf% «child_claim_list_mono» "s6#1"))
      (.n (valf% «child_claim_list_mono» "s6#0")) (.n (valf% «child_claim_list_mono» "groups")))
  params : (coreOf W.mono).params = [.n (valf% «child_claim_list_mono» "entries_ptr"),
    .n (valf% «child_claim_list_mono» "region"), .n (valf% «child_claim_list_mono» "base"),
    .n (valf% «child_claim_list_mono» "limit_g"), .n (valf% «child_claim_list_mono» "bigs"),
    .n (valf% «child_claim_list_mono» "groups"), .n (valf% «child_claim_list_mono» "rest")]

/-- A frame loop's facts, from its lookup. -/
private theorem loop_facts {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : fn.loop = true) (he : endOfFn fn = some none) (hp : 2 ≤ fn.params.length) :
    ∃ fn, coreProgram.find? f = some fn ∧ fn.loop = true ∧ endOfFn fn = some none ∧
      2 ≤ fn.params.length :=
  ⟨fn, hf, hl, he, hp⟩

private theorem monoFacts5 : MonoFacts listFns5 where
  find := find_coreOf find% «child_claim_list_mono__L5»
  loops := by
    simp only [monoLoops, List.mem_cons, List.not_mem_nil, or_false]
    rintro f (rfl | rfl)
    · exact loop_facts find% «child_claim_list_mono__L5_loop0» (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact loop_facts find% «child_claim_list_mono__L5_loop1» (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
  loop0c := by decide +kernel
  loop1c := by decide +kernel
  top := by decide +kernel
  params := by decide +kernel

private theorem monoFacts3 : MonoFacts listFns3 where
  find := find_coreOf find% «child_claim_list_mono__L3»
  loops := by
    simp only [monoLoops, List.mem_cons, List.not_mem_nil, or_false]
    rintro f (rfl | rfl)
    · exact loop_facts find% «child_claim_list_mono__L3_loop0» (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
    · exact loop_facts find% «child_claim_list_mono__L3_loop1» (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
  loop0c := by decide +kernel
  loop1c := by decide +kernel
  top := by decide +kernel
  params := by decide +kernel

/-- **The walk's functions' own facts**, at every entry size. -/
theorem monoFacts : ∀ W ∈ listFnsAll, MonoFacts W := forall_listFnsAll monoFacts5 monoFacts3

/-- **`W.mono`'s body is linked to `mbRef W`**, calls included, at every entry size. -/
theorem mb_link :
    ∀ W ∈ listFnsAll, ∃ (m : Map MbName) (fn : Fn), coreProgram.find? W.mono = some fn ∧
    m.checkC fn (mbRef W) = true :=
  forall_listFnsAll ⟨mbMap5, _, find% «child_claim_list_mono__L5», mb_linked5⟩
    ⟨mbMap3, _, find% «child_claim_list_mono__L3», mb_linked3⟩

variable {W : ListFns}

/-- A call site of the walk's callees: the loops' arguments, the last claims'. -/
theorem monoSite_of {f : FnId} {args rets : List V} (h : monoSiteB W f args rets = true) :
    (f = W.monoLoop0 → args = [.n (valf% «child_claim_list_mono» "s4#2"),
      .n (valf% «child_claim_list_mono» "bigs"), .n (valf% «child_claim_list_mono» "chain"),
      .n (valf% «child_claim_list_mono» "base")]) ∧
    (f = W.monoLoop1 → args = [.n (valf% «child_claim_list_mono» "s6#2"),
      .n (valf% «child_claim_list_mono» "groups"), .n (valf% «child_claim_list_mono» "mid"),
      .n (valf% «child_claim_list_mono» "base")]) ∧
    (f ∈ W.monoLast → args = monoMlArgs) := by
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

/-! ## The replay -/

theorem taken_ne {σ : Val} {p : List (V × Bool)} {x : V} (h : Taken σ p) (hx : (x, true) ∈ p) :
    σ x ≠ 0 :=
  (h _ hx).mpr rfl

theorem pow_add_one_ne {a : ℕ} (ha : a < 2 ^ 32) : gen ^ a + 1 = 0 ↔ a = 0 := by
  rw [e_add_eq_zero_iff, LeanVM.Core.Value.gen_pow_eq_one_iff (by omega)]

theorem one_add_pow {a : ℕ} (ha : a < 2 ^ 32) : 1 + gen ^ a = 0 ↔ a = 0 := by
  rw [add_comm]; exact pow_add_one_ne ha

/-- **A chain's records span less than the memory**: its record `0` and its record `q` are words of a
memory whose words are at powers below `2^28`, so `monoRec · q < 2^28`. -/
theorem rec_span {nc : ℕ} {rd : Reader}
    (hlo : ∀ {x t : E}, LoadHolds rd x 0 t → ∃ e < 2 ^ 28, x = gen ^ e)
    {ch region entries : E} {q O0 O1 : ℕ} (hq : q < 2 ^ 33)
    (h0 : RecOk nc rd (monoRecAt ch 0) region entries O0)
    (h1 : RecOk nc rd (monoRecAt ch q) region entries O1) :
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

/-- **`W.mono` at a valid node's own valuation**, on a memory whose words are at powers below
`2^28`: `bigs = g^a`, `groups = g^b`, `limit = g^L`; every record `q ≤ a + b` of a chain `ch` at an
offset at most `L`; the region nonzero on a nonempty list; and each taken call of the body on the
arguments of its site: the big frames' loop from `1` to `g^a` on `ch`, the groups' loop from `1` to `g^b` on
`mid = ch·g^(MONO_REC a)`, the last claims on record `a + b`. -/
theorem mono_replay (hW : W ∈ listFnsAll) {fs : FnId → ℕ}
    (hfs : ∀ f fn, coreProgram.find? f = some fn → 1 ≤ fs f) {rd : Reader} (hm : MemOk rd)
    (hlo : ∀ {x t : E}, LoadHolds rd x 0 t → ∃ e < 2 ^ 28, x = gen ^ e) {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node W.mono σ bufs kids).Valid coreProgram rd args rets)
    (hs : sitesB (monoSiteB W) (coreOf W.mono).body = true) :
    ∃ (es : List Ev) (vs : List V) (ch : E) (a bb L : ℕ),
      walk σ (coreOf W.mono).body = .ret es vs ∧
      σ (.n (valf% «child_claim_list_mono» "bigs")) = gen ^ a ∧
      σ (.n (valf% «child_claim_list_mono» "groups")) = gen ^ bb ∧ a < 2 ^ 32 ∧ bb < 2 ^
          32 ∧ L < 2 ^ 33 ∧
      σ (.n (valf% «child_claim_list_mono» "limit_g")) = gen ^ L ∧
      (∀ q, q ≤ a + bb → ∃ O ≤ L, RecOk W.cells rd (monoRecAt ch q)
        (σ (.n (valf% «child_claim_list_mono» "region")))
            (σ (.n (valf% «child_claim_list_mono» "entries_ptr"))) O) ∧
      (σ (.n (valf% «child_claim_list_mono» "bigs")) ≠ 1 ∨
          σ (.n (valf% «child_claim_list_mono» "groups")) ≠ 1 ∨
        σ (.n (valf% «child_claim_list_mono» "rest")) ≠ 1 →
            σ (.n (valf% «child_claim_list_mono» "region")) ≠ 0) ∧
      ∀ c ∈ calls es, c.taken = true →
        (c.f = W.monoLoop0 →
          c.args.map σ = [1, gen ^ a, ch, σ (.n (valf% «child_claim_list_mono» "base"))] ∧ 0 < a) ∧
        (c.f = W.monoLoop1 →
          c.args.map σ =
              [1, gen ^ bb, monoRecAt ch a,
                σ (.n (valf% «child_claim_list_mono» "base"))] ∧ 0 < bb) ∧
        (c.f ∈ W.monoLast → c.args.map σ =
            [monoRecAt ch (a + bb), σ (.n (valf% «child_claim_list_mono» "region")),
          σ (.n (valf% «child_claim_list_mono» "base")),
              σ (.n (valf% «child_claim_list_mono» "limit_g"))]) := by
  have hP := monoFacts W hW
  have hf := hP.find
  obtain ⟨es, vs, hw, hh, -, hb⟩ := holdsEv_of_valid hfs hv hf
  set C := KidEv fs rd ((Memory.Tree.node W.mono σ bufs kids).total fs) σ es
  -- the link at `σ`
  obtain ⟨m, fn, hfn, hlink⟩ := mb_link W hW
  obtain rfl : fn = coreOf W.mono := Option.some.inj (hfn.symm.trans hf)
  obtain ⟨hd, K, hu, hpm, hbd⟩ := Map.checkC_parts hlink
  obtain ⟨hK, ep⟩ :=
      Map.uses_fwd (σ := σ) hu ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
  obtain ⟨hsat, -⟩ := Map.body_fwd _ _ _ _ hbd hK hb
  have hbody := ((mbRef_body_iff _).mp hsat).1
  set ρ := m.rho σ
  have e2 : (coreOf W.mono).params.map σ = (mbRef W).params.map ρ := by
    rw [ep, hpm, List.map_map]; exact List.map_congr_left fun _ _ => by
      simp only [Function.comp_apply, Tm.eval]
  rw [hP.params] at e2
  simp only [mbRef, List.map_cons, List.map_nil, List.cons.injEq] at e2
  obtain ⟨hE, hReg, hBase, hLim, hB, hG, hR, -⟩ := e2
  set ch := ρ .chain
  have hbody' : MonoBodyAt W C rd ch [σ (.n (valf% «child_claim_list_mono» "entries_ptr")),
      σ (.n (valf% «child_claim_list_mono» "region")),
          σ (.n (valf% «child_claim_list_mono» "base")),
      σ (.n (valf% «child_claim_list_mono» "limit_g")),
          σ (.n (valf% «child_claim_list_mono» "bigs")),
      σ (.n (valf% «child_claim_list_mono» "groups")),
          σ (.n (valf% «child_claim_list_mono» "rest"))]
      [ρ .d0, ρ .d1] := by
    rw [hE, hReg, hBase, hLim, hB, hG, hR]; exact hbody
  have hC : ∀ g a r, C g a r → coreProgram.Rel rd g a r := fun _ _ _ h => KidRel.rel h.1
  obtain ⟨a, bb, c, ha, hbv, hbb, hgv, hc, hrv, os, cells, O, hlen, hwk, hat, -, -, hrec,
      q, hq, hrc⟩ :=
    monoBody_walk hW hm hC hbody'
  obtain ⟨-, hreg0, he0, -, hl0, -, hl1, ⟨k, hk, -, hcall⟩, -, -⟩ := hbody'
  rw [hbv] at hl0
  rw [hbv, hgv] at hl1 hcall
  -- the counts: the chain's records `0` and `a + bb` are words of the memory
  have hab : 15 * (a + bb) < 2 ^ 28 := by
    have h15 : monoRec = 15 := by decide
    rcases Nat.eq_zero_or_pos (a + bb) with h | h
    · omega
    obtain ⟨O', -, hr'⟩ := hrec (a + bb) h le_rfl
    have hr0 : RecOk W.cells rd (monoRecAt ch 0)
        (σ (.n (valf% «child_claim_list_mono» "region")))
        (σ (.n (valf% «child_claim_list_mono» "entries_ptr"))) 0 := by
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
  have hreg : 0 < os.length → σ (.n (valf% «child_claim_list_mono» "region")) ≠ 0 :=
    fun hpos => ne_zero_of_load hm (hat.2 0 hpos).1
  have hOL : 0 < os.length → O ≤ e + e' := fun hpos => by
    obtain ⟨L', hL', hl', hOL'⟩ := monoEnd hm hat hpos hO hq ⟨y, t1, t2, hy1, hy2, hy3⟩
    have := gen_pow_inj (by omega) (by omega) (hl'.symm.trans hk')
    omega
  have hrec' : ∀ q', q' ≤ a + bb → ∃ O' ≤ e + e', RecOk W.cells rd (monoRecAt ch q')
      (σ (.n (valf% «child_claim_list_mono» "region")))
          (σ (.n (valf% «child_claim_list_mono» "entries_ptr"))) O' :=
    fun q' h2 => by
      rcases Nat.eq_zero_or_pos q' with rfl | h1
      · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
        · rw [monoRecAt_zero, pow_zero, mul_one]; exact hreg0
        · rw [monoRecAt_zero, Nat.mul_zero, pow_zero, mul_one]; exact he0
      · obtain ⟨O', hO', hr⟩ := hrec q' h1 h2
        have hpos : 0 < os.length := by rw [hlen]; simp only [claimBig, claimGroup]; omega
        exact ⟨O', le_trans hO' (hOL hpos), hr⟩
  refine ⟨es, vs, ch, a, bb, e + e', hw, hbv, hgv, ha, hbb, by omega, hk', hrec',
      fun hne => hreg ?_,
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
  have hcw : ∀ d ∈ calls es, d ∈ calls (walk σ (coreOf W.mono).body).evs := fun d hd => by
    rw [hw]; exact hd
  have hsite := monoSite_of (calls_sites hs hw c' hc')
  have hns : walk σ (coreOf W.mono).body ≠ .stuck := by rw [hw]; simp
  have hat0 : ∀ x ∈ pathAtoms (coreOf W.mono).body [], x.Holds rd σ := fun x hx => by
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
    have hdm : d.f ∈ W.monoLast := by
      rw [hdf, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem
            (by rw [ListFns.length_monoLast W hW]; simpa [claimGroup] using hk)]
      exact List.getElem_mem _
    rw [hsite.2.2 hfm, ← (monoSite_of (calls_sites hs hw d hd)).2.2 hdm, hda, ← monoRecAt_add]
    rfl

end

end LeanVM.Guest.Res
