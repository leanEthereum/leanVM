/-
  Guest.Functions.Tables.VerifyTablesComplete.APEpc

  `eq_prefix_chain_rev` at `verify_tables`' honest words, complete within its bound by an exact tree.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.APBounds
public import Guest.Functions.Tables.VerifyTablesComplete.APSec
public import Guest.Functions.Eq.EqPrefixRev
public import Guest.Functions.Tables.Kids.Direct
public import Guest.Functions.Tables.Kids.Walk
import Guest.Functions.Tables.VerifyTablesComplete.ZSetup
import Guest.ValRef
import Guest.Data.ValNames.eq_prefix_chain_rev
import Mathlib.Data.List.GetD
import Guest.Value.Bits

/-!
# `eq_prefix_chain_rev`, placed

`eq_prefix_run_rev_relIn`, `eq_prefix_chain_rev_relIn`: they load from a region holding the chain's `n + 1`
words and `out`'s, `src`'s and `b1`'s `n` (`dloadCheck`, the kernel). `vt_epcOk'`: at `verify_tables`' honest
words (`VtHonest.epcL`: `zc_peq`'s prefix products, `chi`'s reversed challenges, `zc_rk`'s challenges, `zeta1`),
`eq_prefix_chain_rev` is complete within `vtBsW`'s bound by an exact tree.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr)
open Common Common.Parameters

@[expose] public section

theorem eprr_dload : ∀ n < 33, dloadCheck (eqPrefixRunRevNames.getD n 0) [n + 1, n, n, n] = true := by
  decide +kernel

section
variable {rd : Reader} {R : ℕ → Prop}

theorem eq_prefix_run_rev_relIn {n : ℕ} (hn : n ≤ 32) {chain out src b1 : E} {rets : List E}
    (hc : PtrIn R chain (n + 1)) (ho : PtrIn R out n) (hs : PtrIn R src n) (hb : PtrIn R b1 n)
    (h : coreProgram.Rel rd (eqPrefixRunRevNames.getD n 0) [chain, out, src, b1] rets) :
    coreProgram.RelIn rd R (eqPrefixRunRevNames.getD n 0) [chain, out, src, b1] rets :=
  relIn_of_dload (eprr_dload n (by omega)) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun _ ↦ hc
    · exact fun _ ↦ ho
    · exact fun _ ↦ hs
    · exact fun _ ↦ hb) h

end

/-- `eq_prefix_chain_rev`'s statements before its `ret`. -/
def epcrPre : List Stmt :=
  [.atom (.const (.n (val% «eq_prefix_chain_rev» "s0#0")) (word (2 ^ 32) 0)),
    .atom (.rangeCheck (.n (val% «eq_prefix_chain_rev» "count_g")) (.n (val% «eq_prefix_chain_rev» "s0#1"))
      (.n (val% «eq_prefix_chain_rev» "s0#2")) (.n (val% «eq_prefix_chain_rev» "s0#3")) (.n (val% «eq_prefix_chain_rev» "s0#0"))),
    .dispatch (.n (val% «eq_prefix_chain_rev» "count_g")) eqPrefixRunRevNames
      [.n (val% «eq_prefix_chain_rev» "chain"), .n (val% «eq_prefix_chain_rev» "out"), .n (val% «eq_prefix_chain_rev» "src"),
        .n (val% «eq_prefix_chain_rev» "b1")] [.n (val% «eq_prefix_chain_rev» "done")]]

theorem epcr_body : Fn.body fn% «eq_prefix_chain_rev» = epcrPre ⧺ [.ret []] := by
  rw [Functions.eq_prefix_chain_rev_body]; rfl

theorem epcr_flat : epcrPre.all Stmt.flat = true := by decide +kernel

/-- **`eq_prefix_chain_rev` loads from `R`.** -/
theorem eq_prefix_chain_rev_relIn {rd : Reader} {R : ℕ → Prop} {chain out src b1 : E} {n : ℕ}
    (hn : n ≤ 32) {rets : List E} (hc : PtrIn R chain (n + 1)) (ho : PtrIn R out n)
    (hs : PtrIn R src n) (hb : PtrIn R b1 n)
    (h : coreProgram.Rel rd fn_idx% «eq_prefix_chain_rev» [chain, out, src, b1, gen ^ n] rets) :
    coreProgram.RelIn rd R fn_idx% «eq_prefix_chain_rev» [chain, out, src, b1, gen ^ n] rets := by
  refine relIn_of_flatRel Functions.find_eq_prefix_chain_rev epcr_body epcr_flat h fun σ hpar hh ↦ ?_
  rw [show Fn.params fn% «eq_prefix_chain_rev» = [.n (val% «eq_prefix_chain_rev» "chain"),
    .n (val% «eq_prefix_chain_rev» "out"), .n (val% «eq_prefix_chain_rev» "src"), .n (val% «eq_prefix_chain_rev» "b1"),
    .n (val% «eq_prefix_chain_rev» "count_g")] from rfl] at hpar
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4⟩ := hpar
  rw [epcr_body] at hh
  simp only [epcrPre, List.cons_append, List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    List.map_cons, List.map_nil] at hh
  obtain ⟨-, -, ⟨j, hj, hx, hcall⟩, -⟩ := hh
  have hj33 : eqPrefixRunRevNames.length = 33 := rfl
  have hjn : j = n := by
    have e : gen ^ n = gen ^ j := by rw [← p4, hx, gen_pow_eq_ofK]
    exact (gen_pow_inj (by omega) (by omega) e).symm
  subst hjn
  refine ⟨fun s hs ↦ ?_, by simp [epcrPre, Stmt.loadS], fun c hc' ht ↦ ?_⟩
  · simp only [epcrPre, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · trivial
    · trivial
    · exact ⟨j, hj, by omega, hx⟩
  · simp only [epcrPre, Stmt.callSF, List.filterMap_cons, List.filterMap_nil, Main.Stmt.callS,
      List.map_cons, List.map_nil, List.mem_singleton] at hc'
    subst hc'
    have hlog : logG (σ (.n (val% «eq_prefix_chain_rev» "count_g"))) = j := by
      rw [hx]; exact logG_spec (by omega)
    simp only [Main.mkCall, hlog, List.map_cons, List.map_nil, p0, p1, p2, p3]
    have hname : eqPrefixRunRevNames[j] = eqPrefixRunRevNames.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hname] at hcall
    simp only [p0, p1, p2, p3] at hcall
    exact eq_prefix_run_rev_relIn (by omega) hc ho hs hb hcall

/-! ## At `verify_tables`' honest words -/

theorem ptrIn_lay {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) {m : ℕ} (h : m ≤ q.2.length) :
    PtrIn (RegionL L) (ptr q.1) m :=
  ptrIn_ofK fun i hi ↦ ⟨q, hq, by omega, by omega⟩

theorem readsAt_take_pad {rd : Reader} {p : E} {l pad : List E} {m : ℕ} (h : ReadsAt rd p (l.take m ++ pad))
    (hl : l.length ≤ m) : ReadsAt rd p l := by
  rw [List.take_of_length_le hl] at h; exact (tbReadsAt_append.mp h).1

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem vt_n_le_μ {H : VtHonest} (hs : VtShape H) : H.n ≤ H.point.length := by
  unfold VtHonest.n
  have hh : (tableHeightsOf H.rows).length = 6 := by
    unfold tableHeightsOf; simp [hs.hr, tableLogFloors]
  have : ∀ x ∈ tableHeightsOf H.rows, x ≤ H.point.length := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have := hs.hτμ t (by omega)
    simpa [vtHt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this
  generalize tableHeightsOf H.rows = l at this
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact max_le (ih fun x hx ↦ this x (List.mem_append_left _ hx)) (this a (by simp))

set_option maxRecDepth 20000 in
/-- **`eq_prefix_chain_rev` complete within its bound**, by an exact tree. -/
theorem vt_epcOk' {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (_h : H.Ok) (hs : VtShape H) (hn : H.n < 31) (B : VtBases)
    (W : VtWords fs) (S₀ : KeccakState) : VtEpcOk fs cert κ H B S₀ W := by
  intro fp
  have hnμ := vt_n_le_μ hs
  set L := H.epcL B fs fp with hL
  have hpe : fn_idx% «eq_prefix_chain_rev» ∈ vtPureKidS := by decide
  have hex : ExactOk fn_idx% «eq_prefix_chain_rev» :=
    .free (exactFreeG_of_callee (j := idx% «verify_tables») (by decide +kernel))
  have m0 : (H.ownJ fs fp 128, H.ownW0 B 128) ∈ L := List.mem_cons_self
  have m1 : (B.chi, H.chiW) ∈ L := List.mem_cons_of_mem _ List.mem_cons_self
  have m2 : (H.ownJ fs fp 127, H.ownW0 B 127) ∈ L := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have m3 : (H.ownJ fs fp 16, H.point.map (1 + ·)) ∈ L :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have w128 : H.ownW0 B 128 = ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
      List.replicate (35 - (H.n + 1)) 0 := by
    simp [VtHonest.ownW0, VtHonest.ownW, List.getD_eq_getElem?_getD, VtHonest.shW_length]
  have w127 : H.ownW0 B 127 = (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0 := by
    simp [VtHonest.ownW0, VtHonest.ownW, List.getD_eq_getElem?_getD, VtHonest.shW_length]
  have hchiL : H.chiW.length = H.n := by simp [VtHonest.chiW, zcChis, zcRkW]
  have hrel : ∀ rd, LowDef κ rd → MemL rd L → coreProgram.RelIn rd (RegionL L) fn_idx% «eq_prefix_chain_rev»
      [ptr (H.ownJ fs fp 128), ptr B.chi, ptr (H.ownJ fs fp 127), ptr (H.ownJ fs fp 16), gen ^ H.n] [] := by
    intro rd hlow hm
    have hP := hm _ m0
    have hchi := hm _ m1
    have hrk := hm _ m2
    have hz1 := hm _ m3
    simp only at hP hchi hrk hz1
    rw [w128] at hP
    rw [w127] at hrk
    have hP' := readsAt_take_pad hP (by simp; omega)
    have hrk' := readsAt_take_pad hrk (by simp [zcRkW]; omega)
    have hlow' : ∀ i < 64, (rd (Common.Parameters.addressOfIndex i)).isSome := fun i hi ↦ hlow i (by
      have : 2 ^ 14 ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
      omega)
    have hrel0 : coreProgram.Rel rd fn_idx% «eq_prefix_chain_rev»
        [ptr (H.ownJ fs fp 128), ptr B.chi, ptr (H.ownJ fs fp 127), ptr (H.ownJ fs fp 16), gen ^ H.n] [] := by
      refine (eq_prefix_chain_rev_holds rd _ _).mpr ⟨rfl, z_rcd (by omega) (hlow' _ (by omega))
        (hlow' _ (by omega)), H.n, by omega, rfl, zc_chiRev hrk' hchi, zcChis H.Sz H.target H.xsR H.n,
        (H.point.map (1 + ·)).take H.n, by simp [zcChis, zcRkW], by simp; omega, hchi,
        fun k hk => by rw [List.getElem_take]; exact hz1 _ _, fun j hj => ?_⟩
      have := hP' j (by simp; omega)
      simpa [VtHonest.chiW] using this
    exact eq_prefix_chain_rev_relIn (by omega) (ptrIn_lay m0 (by rw [w128]; simp; omega))
      (ptrIn_lay m1 (by simp only; omega)) (ptrIn_lay m2 (by rw [w127]; simp [zcRkW]; omega))
      (ptrIn_lay m3 (by simp; omega)) hrel0
  have hD := completeAtDTB_of_relIn_onR (fs := fs) (cert := cert) vt_kids_pure hpe (κ := κ) (Lin := L)
    (B := W.Kf fn_idx% «eq_prefix_chain_rev») (R := RegionL L) (fun _ h ↦ h)
    (fun rd _ _ t r hn hv hb ↦ W.hKf _ (List.mem_append_right _ hpe) (by decide) (by decide) (by decide) rd t _ r hn hv hb)
    hrel
  show CompleteAtDem fs cert κ fn_idx% «eq_prefix_chain_rev» (fun _ ↦ L)
    [ptr (H.ownJ fs fp 128), ptr B.chi, ptr (H.ownJ fs fp 127), ptr (H.ownJ fs fp 16), gen ^ H.n]
    (fun _ rets L Ld ↦ (rets = [] ∧ L = []) ∧ Ld = []) exT ((vtBsW W H.n).getD 126 0)
  rw [(vtBsW_tail W H.n).2.2]
  exact CompleteAtDem.ofFBT (VerifySub.CompleteAtFBT.toE (T := fun _ ↦ Tree.PlacedIn coreProgram fs cert (RegionL L))
    (Out := fun _ ↦ Returns []) (fun fp ↦ hD fp) hex)

end
end LeanVM.Guest.Functions.Tables
