/-
  LeanVM.Guest.CoreMode.Fn.verify_shift.ResSt

  `verify_shift`'s round records at its honest instances, and its family (`vshQC`), sound.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.verify_shift.Fam
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Pack.P11.Core
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_shift
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.CoreMode.Fam.RefDefs
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fn.verify_shift.Sem
import LeanVM.Guest.B1.Shift.Complete
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `verify_shift` at its honest instances

`VshQ J`: at an instance of `verify_shift`, `tau_g = g^τ`, `0 < τ ≤ vshTauMax` (from its caller `verify_sub`,
`VshQAll`). `vsh_inst_cursors`: then, on the table's memory, its round record `j ≤ τ` holds the cursor `2j` words on
(`B1.shift_loop_cursors`), the word `I` at the last's (`s25#0 = cursor·tau_g^2`). `vshQC_inst`: its family holds.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`verify_shift`'s table height**: `tau_g = g^τ`, `0 < τ ≤ vshTauMax`. -/
def VshQ (J : Inst) : Prop :=
  ∀ σ bufs kids, J.t = .node fn_idx% «verify_shift» σ bufs kids →
    ∃ τ, σ (.n (val% «verify_shift» "tau_g")) = gen ^ τ ∧ 0 < τ ∧ τ ≤ CoreMode.vshTauMax

/-- `VshQ` at every honest instance. -/
def VshQAll : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, VshQ J

/-- Its body before its `ret`. -/
noncomputable def vsA : List Stmt := (Fn.«verify_shift».core).body.dropLast

theorem vsA_body : (Fn.«verify_shift».core).body = vsA ++ [.ret [.n (val% «verify_shift» "s33#0"),
    .n (val% «verify_shift» "s33#0[1]"), .n (val% «verify_shift» "s33#0[2]"), .n (val% «verify_shift» "s33#0[3]")]] := by
  kernel_rfl

theorem vsA_straight : vsA.all Stmt.straight = true := by decide +kernel

/-- Its atoms. -/
noncomputable def vsAtoms : List Atom := vsA.filterMap fun s ↦ match s with
  | .atom a => some a
  | _ => none

theorem mem_vsA {a : Atom} (h : a ∈ vsAtoms) : Stmt.atom a ∈ vsA := by
  obtain ⟨s, hs, e⟩ := List.mem_filterMap.mp h
  cases s with
  | atom b => simp only [Option.some.injEq] at e; rw [← e]; exact hs
  | _ => simp at e

/-- The atoms of its last record and its loop's guard. -/
def vsKey : List Atom :=
  [.mul (.n (val% «verify_shift» "last~0")) (.n (val% «verify_shift» "tau_g")) (.n (val% «verify_shift» "tau_g")),
    .mul (.n (val% «verify_shift» "last~1")) (.n (val% «verify_shift» "last~0")) (.n (val% «verify_shift» "tau_g")),
    .mul (.n (val% «verify_shift» "last~2")) (.n (val% «verify_shift» "last~1")) (.n (val% «verify_shift» "last~1")),
    .mul (.n (val% «verify_shift» "last")) (.n (val% «verify_shift» "rounds")) (.n (val% «verify_shift» "last~2")),
    .load (.n (val% «verify_shift» "s25#0")) (.n (val% «verify_shift» "last")) 1,
    .load (.n (val% «verify_shift» "cursor")) (.n (val% «verify_shift» "rounds")) 1,
    .const (.n (val% «verify_shift» "s22#0")) (word 1 0),
    .add (.n (val% «verify_shift» "s22#1")) (.n (val% «verify_shift» "s22#0")) (.n (val% «verify_shift» "tau_g")),
    .const (.n (val% «verify_shift» "s22#2")) (word 1 0)]

theorem vsKey_mem : ∀ a ∈ vsKey, a ∈ vsAtoms := by decide +kernel

/-- Its loop's call: the guard, the loop and its arguments. -/
theorem vsA_calls : vsA.all (fun s ↦ match s with
    | .atom _ => true
    | .callIf c f args => c == .n (val% «verify_shift» "s22#1") && f == fn_idx% «verify_shift_loop0» &&
        args == [.n (val% «verify_shift» "s22#2"), .n (val% «verify_shift» "tau_g"), .n (val% «verify_shift» "rounds"),
          .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "rho"), .n (val% «verify_shift» "tabs")]
    | _ => false) = true := by decide +kernel

/-- It calls its loop. -/
theorem vsA_hasCall : vsA.any (fun s ↦ match s with
    | .callIf c f args => c == .n (val% «verify_shift» "s22#1") && f == fn_idx% «verify_shift_loop0» &&
        args == [.n (val% «verify_shift» "s22#2"), .n (val% «verify_shift» "tau_g"), .n (val% «verify_shift» "rounds"),
          .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "rho"), .n (val% «verify_shift» "tabs")]
    | _ => false) = true := by decide +kernel

instance finds_vshLoop : Finds coreProgram fn_idx% «verify_shift_loop0» Fn.«verify_shift_loop0».core :=
  ⟨coreProgram_find?_at (j := idx% «verify_shift_loop0») rfl⟩

theorem vsh_find' : coreProgram.find? fn_idx% «verify_shift» = some Fn.«verify_shift».core :=
  coreProgram_find?_at (j := idx% «verify_shift») rfl

/-- A found function's body holding: its walk's events hold. -/
theorem sat_of_find {n : FnId} {fn : Fn} (hf : coreProgram.find? n = some fn) {C : CallRel} {rd : Reader} {σ : Val}
    {rets : List E} (hh : Stmt.HoldsList C rd σ fn.body False (· = rets)) :
    (walk σ fn.body).Sat C rd σ False (· = rets) :=
  walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh

/-- **A body's valuation's walk**: straight, its events those of its statements. -/
theorem vsh_walk (σ : Val) : walk σ (Fn.«verify_shift».core).body = .ret (vsA.flatMap (slEvs σ))
    [.n (val% «verify_shift» "s33#0"), .n (val% «verify_shift» "s33#0[1]"), .n (val% «verify_shift» "s33#0[2]"),
      .n (val% «verify_shift» "s33#0[3]")] := by
  rw [vsA_body]; exact walk_straight σ _ vsA vsA_straight

/-- **The key atoms' values**, at a valuation whose events hold. -/
theorem vsh_key {rd : Reader} {σ : Val} (h : ∀ a ∈ vsAtoms, a.Holds rd σ) :
    σ (.n (val% «verify_shift» "last")) =
        σ (.n (val% «verify_shift» "rounds")) * σ (.n (val% «verify_shift» "tau_g")) ^ 6 ∧
      LoadHolds rd.read (σ (.n (val% «verify_shift» "last"))) 1 (σ (.n (val% «verify_shift» "s25#0"))) ∧
      LoadHolds rd.read (σ (.n (val% «verify_shift» "rounds"))) 1 (σ (.n (val% «verify_shift» "cursor"))) ∧
      σ (.n (val% «verify_shift» "s22#1")) = 1 + σ (.n (val% «verify_shift» "tau_g")) ∧
      σ (.n (val% «verify_shift» "s22#2")) = 1 := by
  have hk : ∀ a ∈ vsKey, a.Holds rd σ := fun a ha ↦ h a (vsKey_mem a ha)
  simp only [vsKey, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Atom.Holds] at hk
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  refine ⟨by rw [h3, h2, h1, h0]; ring, h4, h5, by rw [h7, h6, word_one], by rw [h8, word_one]⟩

/-- **At an honest instance, its round records' cursors**: on the table's memory, record `j ≤ τ` holds the cursor
`2j` words on, and `s25#0` is the last one's. -/
theorem vsh_inst_cursors (hQ : VshQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {σ : Val} {bufs : List ℕ} {kids : List Tree}
    (ht : I.t = .node fn_idx% «verify_shift» σ bufs kids) :
    ∃ τ, σ (.n (val% «verify_shift» "tau_g")) = gen ^ τ ∧ 0 < τ ∧ τ ≤ CoreMode.vshTauMax ∧
      (∀ j ≤ τ, LoadHolds r.rdT.read (σ (.n (val% «verify_shift» "rounds")) * gen ^ (6 * j)) 1
        (σ (.n (val% «verify_shift» "cursor")) * gen ^ (2 * j))) ∧
      σ (.n (val% «verify_shift» "s25#0")) = σ (.n (val% «verify_shift» "cursor")) * gen ^ (2 * τ) := by
  obtain ⟨τ, hτ, h0, h28⟩ := hQ hr I hI σ bufs kids ht
  have h28' : τ ≤ 28 := h28
  obtain ⟨args, rets, hv⟩ := hr.instValidT hI ht
  obtain ⟨fn, hfn, -⟩ := id hv
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hfn
  have hsat := sat_of_find hfn hb
  obtain rfl : Fn.«verify_shift».core = fn := Option.some.inj (vsh_find'.symm.trans hfn)
  rw [vsh_walk] at hsat
  have hev : ∀ e ∈ vsA.flatMap (slEvs σ), e.Ok _ r.rdT σ := hsat.1
  obtain ⟨hlast, hI', hc0, hg1, hg2⟩ := vsh_key (rd := r.rdT) (σ := σ) fun a ha ↦
    (hev _ (atom_mem_slEvs (mem_vsA ha))).1
  -- the loop's call, taken
  have hne : σ (.n (val% «verify_shift» "s22#1")) ≠ 0 := by
    rw [hg1, hτ]
    intro h
    have h' : gen ^ τ = 1 := (e_add_eq_zero_iff.mp h).symm
    exact absurd ((gen_pow_eq_one_iff (by omega)).mp h') (by omega)
  have hcall : Ev.call fn_idx% «verify_shift_loop0» [.n (val% «verify_shift» "s22#2"), .n (val% «verify_shift» "tau_g"),
      .n (val% «verify_shift» "rounds"), .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "rho"),
      .n (val% «verify_shift» "tabs")] [] ∈ vsA.flatMap (slEvs σ) := by
    have hs : Stmt.callIf (.n (val% «verify_shift» "s22#1")) fn_idx% «verify_shift_loop0»
        [.n (val% «verify_shift» "s22#2"), .n (val% «verify_shift» "tau_g"), .n (val% «verify_shift» "rounds"),
          .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "rho"), .n (val% «verify_shift» "tabs")] ∈ vsA := by
      obtain ⟨s, hs, hsb⟩ := List.any_eq_true.mp vsA_hasCall
      cases s with
      | callIf c f args =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hsb
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsb
        exact hs
      | _ => simp at hsb
    refine List.mem_flatMap.mpr ⟨_, hs, ?_⟩
    simp [slEvs, hne]
  have hl := Res.KidRel.rel ((hev _ hcall).2 _ _ _ rfl)
  simp only [List.map_cons, List.map_nil, hg2] at hl
  obtain ⟨m, hm0, hN, hne', hcur⟩ := shift_loop_cursors coreProgram shift_round_holds hc0 hl
  have hmle : m ≤ τ := by
    by_contra hc
    exact hne' τ h0 (by omega) hτ.symm
  have hmτ : m = τ := gen_pow_inj (by omega) (by omega) (hN.symm.trans hτ)
  subst hmτ
  refine ⟨m, hτ, h0, h28, hcur, ?_⟩
  have hl6 : σ (.n (val% «verify_shift» "last")) = σ (.n (val% «verify_shift» "rounds")) * gen ^ (6 * m) := by
    rw [hlast, hτ, ← pow_mul, Nat.mul_comm]
  rw [hl6] at hI'
  exact loadHolds_unique hI' (hcur m le_rfl)

/-- **Its family holds** at its honest instances (`VshQ`): its read of `I` lies at `cursor·tau_g^2`, and `τ` is below
any bound past `vshTauMax`. -/
theorem vshQC_inst (hQ : VshQAll) {r : Ref} (hr : r.Ok) {I : Inst}
    (hI : I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) {f : FnId} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn} (hf : coreProgram.find? f = some fn) :
    ∀ x : CoreMode.CRes, CoreMode.vshQC fn x = true → x.Holds σ
  | .under gs r', h => fun _ ↦ vshQC_inst hQ hr hI ht hf r' h
  | .sub c q, h => by
    simp only [CoreMode.vshQC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hid, hcb⟩, hco⟩, rfl⟩ := h
    have hf' : f = fn_idx% «verify_shift» := by rw [← Program.id_of_find? hf, hid]
    subst hf'
    obtain ⟨τ, hτ, -, h28, -, hs25⟩ := vsh_inst_cursors hQ hr hI ht
    have hcap1 : (1 : ℕ) < CoreMode.capE := by rw [CoreMode.capE_eq]; norm_num
    refine ⟨0, 1, 0, CoreMode.rep_const (by rw [CoreMode.capE_eq]; norm_num), CoreMode.rep_const hcap1, le_rfl,
      Nat.one_pos, ?_⟩
    obtain ⟨cb, co⟩ := c
    simp only at hcb hco
    subst hcb
    obtain rfl : co = 0 := by omega
    simp only [CoreMode.CCell.addrW, CoreMode.CCell.valW, CoreMode.prodW, CoreMode.vw, hs25, hτ]
    refine congrArg (fun e : E ↦ e.limb 0) ?_
    have h0 : ofK (addressOfIndex 0) = 1 := by rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one]
    simp only [Nat.mul_zero, h0]
    ring
  | .lt (.val x) (.num n), h => by
    simp only [CoreMode.vshQC, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hid, rfl⟩, hn⟩, hnc⟩ := h
    have hf' : f = fn_idx% «verify_shift» := by rw [← Program.id_of_find? hf, hid]
    subst hf'
    obtain ⟨τ, hτ, -, h28, -⟩ := vsh_inst_cursors hQ hr hI ht
    have h28' : τ ≤ 28 := h28
    have hcapτ : τ < CoreMode.capE := by rw [CoreMode.capE_eq]; omega
    refine ⟨τ, n, ?_, CoreMode.rep_const hnc, by unfold CoreMode.vshTauMax at hn; omega⟩
    show CoreMode.rep ((CoreMode.baseC _).valW (CoreMode.vw σ)) = some τ
    simp only [CoreMode.baseC, CoreMode.CCell.valW, CoreMode.prodW, CoreMode.vw, pow_one, mul_one, hτ,
      show addressOfIndex 0 = 1 from pow_zero _, ofK_one, gen_pow_eq_ofK]
    exact CoreMode.rep_of hcapτ
  | .lt (.val _) (.val _), h | .lt (.val _) (.mono _), h | .lt (.num _) _, h | .lt (.mono _) _, h | .nz _, h
  | .subR _ _, h | .subP _ _, h => by simp [CoreMode.vshQC] at h

/-! ## Its semantic obligations -/

/-- Its path's calls: its loop's, at the loop's arguments. -/
theorem vs_call {σ : Val} {g : FnId} {args rets : List V} (he : Ev.call g args rets ∈ vsA.flatMap (slEvs σ)) :
    g = fn_idx% «verify_shift_loop0» ∧ args = [.n (val% «verify_shift» "s22#2"), .n (val% «verify_shift» "tau_g"),
      .n (val% «verify_shift» "rounds"), .n (val% «verify_shift» "chi"), .n (val% «verify_shift» "rho"),
      .n (val% «verify_shift» "tabs")] ∧ rets = [] := by
  obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
  have hc := List.all_eq_true.mp vsA_calls s hs
  cases s with
  | atom a => simp [slEvs] at hes
  | callIf c f a =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hc
    rw [slEvs] at hes
    by_cases h0 : σ c = 0
    · simp [h0] at hes
    · simp only [h0, ↓reduceIte, List.mem_cons, reduceCtorEq, false_or, Ev.call.injEq,
        List.not_mem_nil, or_false] at hes
      obtain ⟨rfl, rfl, rfl⟩ := hes
      exact ⟨rfl, rfl, rfl⟩
  | _ => simp at hc

theorem semReqOf_vsh : CoreMode.FnReg.semReqOf fn_idx% «verify_shift» =
    [CoreMode.Own.verify_shift.vshReq 0, CoreMode.Own.verify_shift.vshReq 1] := by decide +kernel

theorem semOf_vsh : CoreMode.FnReg.semOf fn_idx% «verify_shift» = none := by decide +kernel

/-- **Its obligations** (`VshQ`): its loop's entry set, the stream words at the cursor of each record the loop runs,
`cursor·g^(2j+o)`, `j < τ`, are its own runs `vshReq o` (`FnReg.semReqOf`), written at entry. -/
theorem vsh_semFnOk_of (hQ : VshQAll) :
    SemFnOk (fn_idx% «verify_shift», (fun _ ↦ false), fun _ ↦ false) := by
  intro r hr I hI σ bufs kids hIt Cf hfind hsm hxpre hxpost _ hreq _ σ' hag _ hB
  have e : Cf.fn = Fn.«verify_shift».core := (Option.some.inj (vsh_find'.symm.trans hfind)).symm
  have hid : Cf.fn.id = fn_idx% «verify_shift» := Program.id_of_find? hfind
  have hw : walk σ' Cf.fn.body = .ret (vsA.flatMap (slEvs σ')) [.n (val% «verify_shift» "s33#0"),
      .n (val% «verify_shift» "s33#0[1]"), .n (val% «verify_shift» "s33#0[2]"), .n (val% «verify_shift» "s33#0[3]")] := by
    rw [e]; exact vsh_walk σ'
  have hnone : Cf.sm Cf.fn.id = none := by rw [hsm, hid]; exact semOf_vsh
  have hSl : Cf.sm fn_idx% «verify_shift_loop0» = some CoreMode.Own.verify_shift.vshLoopSem := by
    rw [hsm]; exact CoreMode.Own.verify_shift.semOf_vl
  obtain ⟨τ, hτ, h0, h28, hcur, -⟩ := vsh_inst_cursors hQ hr hI hIt
  have h28' : τ ≤ 28 := h28
  obtain ⟨-, -, -, -, hg2⟩ := vsh_key (rd := CoreMode.rdOf r.img) (σ := σ') fun a ha ↦
    hB.holds _ _ hw (.atom a) (atom_mem_slEvs (mem_vsA ha))
  have hps : ∀ k < 8, (Cf.fn.params.map σ').getD k 0 = σ (.n k) := fun k hk ↦ by
    rw [e, ← hag (.n k) (show k < CoreMode.GB by unfold CoreMode.GB; omega)]
    interval_cases k <;> rfl
  refine
    { own := fun S h ↦ by rw [hnone] at h; cases h
      call := fun t g _ _ pre args rets es vs S hwk h ↦ ?_
      tail := fun pre args es vs S hwk _ ↦ ?_
      ret := fun es vs S _ h ↦ by rw [hnone] at h; cases h
      xpre := fun q hq ↦ absurd (hxpre q hq) Bool.false_ne_true
      xpost := fun es vs _ q hq ↦ absurd (hxpost q hq) Bool.false_ne_true }
  · rw [hw, Out.ret.injEq] at hwk
    have hm : Ev.call g args rets ∈ vsA.flatMap (slEvs σ') := by
      rw [hwk.1]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨rfl, rfl, rfl⟩ := vs_call hm
    rw [hSl, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun y hy ↦ .inl (.inl (.inr ?_))⟩
    obtain ⟨j, hj, c, hc, o, ho, rfl⟩ := hy
    change ∀ i < j, σ' (.n (val% «verify_shift» "s22#2")) * gen ^ (i + 1) ≠ σ' (.n (val% «verify_shift» "tau_g"))
      at hj
    change LoadHolds r.rd0 (σ' (.n (val% «verify_shift» "rounds")) *
      (σ' (.n (val% «verify_shift» "s22#2")) * gen ^ j) ^ 6) 1 c at hc
    have h2 : σ' (.n (val% «verify_shift» "tau_g")) = gen ^ τ := by
      rw [hag _ (show 2 < CoreMode.GB by unfold CoreMode.GB; omega)]; exact hτ
    have h440 : σ' (.n (val% «verify_shift» "rounds")) = σ (.n (val% «verify_shift» "rounds")) :=
      hag _ (show 440 < CoreMode.GB by unfold CoreMode.GB; omega)
    rw [hg2] at hj hc
    have hjτ : j < τ := by
      by_contra hn
      exact hj (τ - 1) (by omega) (by rw [h2, one_mul, show τ - 1 + 1 = τ by omega])
    have hc' : c = σ (.n (val% «verify_shift» "cursor")) * gen ^ (2 * j) := by
      rw [h440, one_mul, ← pow_mul, Nat.mul_comm j 6] at hc
      exact loadHolds_unique (rd := r.rdT.read) hc (hcur j hjτ.le)
    subst hc'
    have hpl : (Cf.fn.params.map σ').length = 8 := by rw [e]; rfl
    have hsl : ∀ k < 8, CoreMode.slotW (Cf.fn.params.map σ' ++ CoreMode.ownG Cf.H.sig σ') k = σ (.n k) :=
      fun k hk ↦ by rw [CoreMode.slotW, List.getD_append _ _ _ _ (by omega), hps k hk]
    have hcap : τ < CoreMode.capE := by rw [CoreMode.capE_eq]; omega
    refine ⟨CoreMode.Own.verify_shift.vshReq o, hreq _ (by
      rw [semReqOf_vsh]; interval_cases o <;> simp), 0, τ, j, CoreMode.rep_const (by rw [CoreMode.capE_eq]; omega), ?_,
      Nat.zero_le _, hjτ, ?_⟩
    · show CoreMode.rep ((CoreMode.baseC 2).valW _) = some τ
      simp only [CoreMode.baseC, CoreMode.CCell.valW, CoreMode.prodW, pow_one, mul_one, hsl 2 (by omega), hτ]
      rw [show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, gen_pow_eq_ofK]
      exact CoreMode.rep_of hcap
    · show (σ (.n 1) * gen ^ (2 * j)).limb 0 * addressOfIndex o =
        ((⟨[(1, 1)], o⟩ : CoreMode.CCell).valW _ * ofK (addressOfIndex (2 * j))).limb 0
      simp only [CoreMode.CCell.valW, CoreMode.prodW, pow_one, mul_one, hsl 1 (by omega)]
      rw [← limb0_mul_ofK, gen_pow_eq_ofK]
      ring_nf
  · rw [hw, Out.ret.injEq] at hwk
    have hm : Ev.call Cf.fn.id args [] ∈ vsA.flatMap (slEvs σ') := by
      rw [hwk.1]; exact List.mem_append_right _ List.mem_cons_self
    have := (vs_call hm).1
    rw [hid] at this
    exact absurd this (by decide)

end

end LeanVM.Guest.EndExec
