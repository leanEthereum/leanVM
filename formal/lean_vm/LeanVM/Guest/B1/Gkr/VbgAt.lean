/-
  LeanVM.Guest.B1.Gkr.VbgAt

  `verify_bus_gkr` is complete in the uniform placed form (`CompleteAtD`).
-/

module

import LeanVM.Guest.B1.Gkr.GlCInVbg
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_bus_gkr
public import LeanVM.Guest.B1.Gkr.VbgMem
public import LeanVM.Guest.B1.Gkr.VbgBound
public import LeanVM.Guest.B1.Tables.Kids.Loop9
public import LeanVM.Guest.B1.Gkr.Loop8
import LeanVM.Guest.Data.ValNames.verify_bus_gkr_loop0
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Gkr.VbgC
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `verify_bus_gkr`, placed

`vbg_run`: at `2 ≤ depth`, on a memory defined below `2^κ` (`κ ≥ 6`, the range check of
`g^depth`) holding the cursor's words, the point at `zeta` and the eight buffers whole
(`vbgOwnW`), the honest valuation (`vbgFlat.σ`, the allocations answered by the buffers'
pointers) satisfies every statement with its calls by relations loading from a region `R`
holding the cursor's words, the point and the buffers, its loads land inside the buffers
(`vbg_loadOk`, `vbg_ptrs`; the radix-four arm's fourteen words past the cursor are the run's at
`depth ≥ 2`, `gk_xs_len`), its allocations are the buffers and it returns the accepting run's
capacity, cursor and the values' buffer. The radix-four layers' dispatch loads from `R`
(`vbg_layers_relIn`), and the point's copy `verify_bus_gkr_loop0` (`vbz_relIn`).

`verify_bus_gkr_completeAtTB` (`VerifySub/H/KidsB`): `flat_completeAtOutTB` for `vbgFlat`, the buffers at the
bump allocator's positions from `fp + fs fn_idx% «verify_bus_gkr»`, returned (`VbgOut`: the values' buffer
is among them).
-/

/-!
# Pointers and loads

On the honest valuation (`Fwd.ev` of `vbgEvL` with the allocations answered by `vbgW`):
`vbg_ptrs` gives the allocations' pointers, `layers`' size `g^(10·(depth + 2))`, the three
tables and `gkr_sizes` shifted by `depth`. `vbg_loadOk`: every load of `vbgEvL` (a kernel check lists them by
pointer and offset) lands inside the cursor's words, the root-most slot, the point rows, a table,
the last slot, the values' buffer or `gkr_sizes`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The pointer and offset classes of `vbgEvL`'s loads. -/
def vbgLoadOk : Stmt → Bool
  | .atom (.load _ (.n p) off) =>
      (p == (val% «verify_bus_gkr» "cursor@1") && decide (off < 14)) || ((p == (val% «verify_bus_gkr» "nxt") && decide (off < 10)) ||
        ((p == (val% «verify_bus_gkr» "gkr_pts") && decide (off < 42)) ||
        (((p == (val% «verify_bus_gkr» "depth_odd") || p == (val% «verify_bus_gkr» "four_bounds") || p == (val% «verify_bus_gkr» "four_rem")) && decide (off < 33)) ||
        (((p == (val% «verify_bus_gkr» "odd_g~0") || p == (val% «verify_bus_gkr» "n_four~0") || p == (val% «verify_bus_gkr» "rem_g~0")) && off == 0) ||
        ((p == (val% «verify_bus_gkr» "last") && decide (off < 10)) || ((p == (val% «verify_bus_gkr» "leaves") && decide (off < 3)) ||
        ((p == (val% «verify_bus_gkr» "gkr_sizes") && decide (off < 66)) || ((p == (val% «verify_bus_gkr» "rounds~0") && off == 0) ||
        (p == (val% «verify_bus_gkr» "gkr_pts~0") && off == 33)))))))))
  | .atom (.load ..) => false
  | _ => true

theorem vbg_loadOk : vbgEvL.all vbgLoadOk = true := by decide +kernel

section
variable {rd : Reader} {W : ℕ → E} {args : List E} {σ : Val}

/-- **The pointers** of the honest valuation. -/
theorem vbg_ptrs (hσ : σ = B1.Val.ofArgs (ev rd W args vbgEvL))
    (hG : ∀ s ∈ vbgEvL, GoodS rd vbgS W σ s) {depth : ℕ} {cap0 : List E} {cur zeta tabs stream : E}
    (hcl : cap0.length = 5) (hargs : args = cap0 ++ [cur, gen ^ depth, zeta, tabs, stream])
    {layers sizes rounds rows odd bnd rem vals : E}
    (hW : W = vbgW layers sizes rounds rows odd bnd rem vals) :
    σ (.n (val% «verify_bus_gkr» "cursor@1")) = cur ∧ σ (.n (val% «verify_bus_gkr» "g_bus_mu")) = gen ^ depth ∧ σ (.n (val% «verify_bus_gkr» "layers~5")) = gen ^ (10 * (depth + 2)) ∧
      σ (.n (val% «verify_bus_gkr» "layers")) = layers ∧ σ (.n (val% «verify_bus_gkr» "rounds")) = rounds ∧ σ (.n (val% «verify_bus_gkr» "gkr_pts")) = rows ∧ σ (.n (val% «verify_bus_gkr» "depth_odd")) = odd ∧
      σ (.n (val% «verify_bus_gkr» "four_bounds")) = bnd ∧ σ (.n (val% «verify_bus_gkr» "four_rem")) = rem ∧ σ (.n (val% «verify_bus_gkr» "odd_g~0")) = odd * gen ^ depth ∧
      σ (.n (val% «verify_bus_gkr» "n_four~0")) = bnd * gen ^ depth ∧ σ (.n (val% «verify_bus_gkr» "rem_g~0")) = rem * gen ^ depth ∧ σ (.n (val% «verify_bus_gkr» "leaves")) = vals ∧
      σ (.n (val% «verify_bus_gkr» "gkr_sizes")) = sizes ∧ σ (.n (val% «verify_bus_gkr» "rounds~0")) = sizes * gen ^ depth ∧
      σ (.n (val% «verify_bus_gkr» "gkr_pts~0")) = sizes * gen ^ depth := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp vb_chk
  have hl : args.length = 10 := by rw [hargs]; simp [hcl]
  have par : ∀ i < (val% «verify_bus_gkr» "layers~0"), σ (.n i) = args.getD i 0 := fun i hi ↦ by
    rw [hσ]; exact ev_params rd W (by rw [hl]; exact hc') (by rw [hl]; exact hi)
  have e5 : σ (.n (val% «verify_bus_gkr» "cursor@1")) = cur := by rw [par 5 (by decide), hargs]; simp [hcl]
  have e6 : σ (.n (val% «verify_bus_gkr» "g_bus_mu")) = gen ^ depth := by rw [par 6 (by decide), hargs]; simp [hcl]
  have g : ∀ n (a : Atom), atOf vbgAts n = some a → Good rd vbgS W σ a :=
    fun n _ h ↦ vb_goodAt hG n h
  have mul : ∀ n d x y : ℕ, atOf vbgAts n = some (.mul (.n d) (.n x) (.n y)) → x < d → y < d →
      σ (.n d) = σ (.n x) * σ (.n y) :=
    fun n d x y h hx hy ↦ good_mul (g n _ h) hx hy
  have c10 : σ (.n (val% «verify_bus_gkr» "layers~0")) = gen ^ 2 := by
    rw [← tb_word_four]; exact g 0 (.const (.n (val% «verify_bus_gkr» "layers~0")) (word 4 0)) rfl
  have m11 := mul 1 11 6 10 rfl (by decide) (by decide)
  have m12 := mul 2 12 11 11 rfl (by decide) (by decide)
  have m13 := mul 3 13 12 12 rfl (by decide) (by decide)
  have m14 := mul 4 14 13 11 rfl (by decide) (by decide)
  have m15 := mul 5 15 14 14 rfl (by decide) (by decide)
  have al : ∀ n (a : Atom) (d : ℕ), atOf vbgAts n = some a →
      Good rd vbgS W σ a = (σ (.n d) = W d) → σ (.n d) = W d :=
    fun n a d h e ↦ e ▸ g n a h
  have e16 : σ (.n (val% «verify_bus_gkr» "layers")) = layers := by
    rw [al 6 (.hint (.allocDyn (.n (val% «verify_bus_gkr» "layers")) (.n (val% «verify_bus_gkr» "layers~5")))) (val% «verify_bus_gkr» "layers") rfl rfl, hW]; simp [vbgW]
  have e17 : σ (.n (val% «verify_bus_gkr» "gkr_sizes")) = sizes := by
    rw [al 7 (.hint (.alloc (.n (val% «verify_bus_gkr» "gkr_sizes")) 66)) (val% «verify_bus_gkr» "gkr_sizes") rfl rfl, hW]; simp [vbgW]
  have e90 : σ (.n (val% «verify_bus_gkr» "rounds")) = rounds := by
    rw [al 144 (.hint (.allocDyn (.n (val% «verify_bus_gkr» "rounds")) (.n (val% «verify_bus_gkr» "rounds~1")))) (val% «verify_bus_gkr» "rounds") rfl rfl, hW]; simp [vbgW]
  have e93 : σ (.n (val% «verify_bus_gkr» "gkr_pts")) = rows := by
    rw [al 147 (.hint (.allocDyn (.n (val% «verify_bus_gkr» "gkr_pts")) (.n (val% «verify_bus_gkr» "gkr_pts~1")))) (val% «verify_bus_gkr» "gkr_pts") rfl rfl, hW]; simp [vbgW]
  have e134 : σ (.n (val% «verify_bus_gkr» "depth_odd")) = odd := by
    rw [al 176 (.hint (.alloc (.n (val% «verify_bus_gkr» "depth_odd")) 33)) (val% «verify_bus_gkr» "depth_odd") rfl rfl, hW]; simp [vbgW]
  have e136 : σ (.n (val% «verify_bus_gkr» "four_bounds")) = bnd := by
    rw [al 179 (.hint (.alloc (.n (val% «verify_bus_gkr» "four_bounds")) 33)) (val% «verify_bus_gkr» "four_bounds") rfl rfl, hW]; simp [vbgW]
  have e137 : σ (.n (val% «verify_bus_gkr» "four_rem")) = rem := by
    rw [al 180 (.hint (.alloc (.n (val% «verify_bus_gkr» "four_rem")) 33)) (val% «verify_bus_gkr» "four_rem") rfl rfl, hW]; simp [vbgW]
  have e494 : σ (.n (val% «verify_bus_gkr» "leaves")) = vals := by
    rw [al 418 (.hint (.alloc (.n (val% «verify_bus_gkr» "leaves")) 3)) (val% «verify_bus_gkr» "leaves") rfl rfl, hW]; simp [vbgW]
  have m236 := mul 377 (val% «verify_bus_gkr» "odd_g~0") (val% «verify_bus_gkr» "depth_odd") 6 rfl (by decide) (by decide)
  have m466 := mul 389 (val% «verify_bus_gkr» "n_four~0") (val% «verify_bus_gkr» "four_bounds") 6 rfl (by decide) (by decide)
  have m468 := mul 391 (val% «verify_bus_gkr» "rem_g~0") (val% «verify_bus_gkr» "four_rem") 6 rfl (by decide) (by decide)
  have m88 := mul 142 (val% «verify_bus_gkr» "rounds~0") (val% «verify_bus_gkr» "gkr_sizes") 6 rfl (by decide) (by decide)
  have m91 := mul 145 (val% «verify_bus_gkr» "gkr_pts~0") (val% «verify_bus_gkr» "gkr_sizes") 6 rfl (by decide) (by decide)
  refine ⟨e5, e6, ?_, e16, e90, e93, e134, e136, e137, by rw [m236, e134, e6], by rw [m466, e136, e6],
    by rw [m468, e137, e6], e494, e17, by rw [m88, e17, e6], by rw [m91, e17, e6]⟩
  rw [m15, m14, m13, m12, m11, e6, c10, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  ring_nf

end

end
end LeanVM.Guest.B1.Tables

/-!
# `verify_bus_gkr_loop0`, loading from a region

Iteration `k < K` of `verify_bus_gkr_loop0` (`x = g^k`, the end `g^K`) reads `row·x` and writes
`zeta·x`. `vbz_relIn`: by induction on the derivation's depth, every iteration loads from `R` when
the runs `zeta` and `row` (`K` words each) lie in `R`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `verify_bus_gkr_loop0`'s statements before its `ret`. -/
def vbzPre : List Stmt := l8Body.dropLast

theorem vbzBody_pre_eq : l8Body = vbzPre ⧺ [.ret []] := by simp [vbzPre, l8Body]

theorem vbz_flat : vbzPre.all Stmt.flat = true := by decide +kernel

theorem vbz_noDisp : vbzPre.all noDispB = true := by decide +kernel

theorem vbz_loads : vbzPre.all (loadsViaB [(4, 1), (6, 1)]) = true := by decide +kernel

theorem vbz_calls : vbzPre.filterMap Main.Stmt.callS =
    [(some (.n (val% «verify_bus_gkr_loop0» "s2#2")), fn_idx% «verify_bus_gkr_loop0», [.n (val% «verify_bus_gkr_loop0» "s2#4"), .n (val% «verify_bus_gkr_loop0» "bound"), .n (val% «verify_bus_gkr_loop0» "zeta"), .n (val% «verify_bus_gkr_loop0» "final_point_row")],
        [])] := by decide +kernel

/-- **`verify_bus_gkr_loop0` loads from `R`**, every iteration `k < K`. -/
theorem vbz_relIn {rd : Reader} {R : ℕ → Prop} {K : ℕ} {zeta row : E}
    (hz : PtrIn R zeta K) (hr : PtrIn R row K) :
    ∀ d k, k < K → coreProgram.relN rd d fn_idx% «verify_bus_gkr_loop0» [gen ^ k, gen ^ K, zeta,
        row] [] →
      coreProgram.RelIn rd R fn_idx% «verify_bus_gkr_loop0» [gen ^ k, gen ^ K, zeta, row] [] := by
  intro d
  induction d with
  | zero => intro k _ h; exact h.elim
  | succ d ih =>
    intro k hk h
    obtain ⟨fn, hf, hsem⟩ := h
    obtain ⟨fn', hf', hp, hb⟩ := l8Found
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    refine relIn_of_flat hf (by rw [hb, vbzBody_pre_eq]) vbz_flat hsem fun σ hpar hh ↦ ?_
    rw [hp] at hpar
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
    obtain ⟨p0, p1, p2, p3⟩ := hpar
    rw [hb] at hh
    simp only [l8Body, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hh
    obtain ⟨m4, -, m6, -, c7, m8, a9, c10, m11, ⟨-, hc, -⟩⟩ := hh
    rw [word_gen] at c7 c10
    refine ⟨fun s hs ↦ dispOk_of_noDisp (List.all_eq_true.mp vbz_noDisp s hs),
      loads_via vbz_loads fun pb hpb ↦ ?_, fun c hcm ht ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpb
      rcases hpb with rfl | rfl
      · rw [m4, p3, p0]; exact ptrIn_mul (ptrIn_mono hr (by omega))
      · rw [m6, p2, p0]; exact ptrIn_mul (ptrIn_mono hz (by omega))
    · rw [filterMap_callSF vbz_noDisp, vbz_calls] at hcm
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hcm
      subst hcm
      simp only [Main.mkCall, decide_eq_true_eq] at ht ⊢
      have e11 : σ (.n (val% «verify_bus_gkr_loop0» "s2#4")) = gen ^ (k + 1) := by rw [m11, c10, p0, pow_succ]
      have e9 : σ (.n (val% «verify_bus_gkr_loop0» "s2#2")) = gen ^ (k + 1) + gen ^ K := by rw [a9, m8, c7, p0, p1, pow_succ]
      have hk1 : k + 1 < K := by
        rcases Nat.lt_or_ge (k + 1) K with h' | h'
        · exact h'
        · exfalso
          apply ht
          rw [e9, show k + 1 = K by omega, e_add_eq_zero_iff]
      have hrel := hc ht
      simp only [List.map_cons, List.map_nil, e11, p1, p2, p3] at hrel ⊢
      exact ih (k + 1) hk1 hrel

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Kernel facts -/

/-- An atom, or an `ite` of atoms. -/
def atomsDeep : Stmt → Bool
  | .atom _ => true
  | .ite _ z n => (z ++ n).all fun t ↦ match t with
    | .atom _ => true
    | _ => false
  | _ => false

/-- The radix-four layers' dispatch. -/
def vbgCallL : Stmt :=
  .dispatch (.n (val% «verify_bus_gkr» "odd_g")) [glcLsN 0, glcLsN 1] [.n (val% «verify_bus_gkr» "layers"), .n (val% «verify_bus_gkr» "rounds"), .n (val% «verify_bus_gkr» "gkr_pts"), .n (val% «verify_bus_gkr» "n_four"), .n (val% «verify_bus_gkr» "rem_g"), .n (val% «verify_bus_gkr» "start_g"), .n (val% «verify_bus_gkr» "g_bus_mu"), .n (val% «verify_bus_gkr» "tabs"),
    .n (val% «verify_bus_gkr» "stream")] [.n (val% «verify_bus_gkr» "done")]

/-- `verify_bus_gkr_loop0`'s call. -/
def vbgCallZ : Stmt := .callIf (.n (val% «verify_bus_gkr» "s36#1")) fn_idx% «verify_bus_gkr_loop0» [.n (val% «verify_bus_gkr» "s36#2"), .n (val% «verify_bus_gkr» "g_bus_mu"), .n (val% «verify_bus_gkr» "zeta"), .n (val% «verify_bus_gkr» "final_point_row")]

/-- Every statement is an atom, an `ite` of atoms, the dispatch or the call. -/
def vbgKindB (s : Stmt) : Bool :=
  atomsDeep s || stmtsEqb [s] [vbgCallL] || stmtsEqb [s] [vbgCallZ]

theorem vbg_kinds : vbgPre.all vbgKindB = true := by decide +kernel

theorem vbg_allocs : vbgPre.filterMap Main.Stmt.allocSz = [(.n (val% «verify_bus_gkr» "layers"), .inr (.n (val% «verify_bus_gkr» "layers~5"))),
    (.n (val% «verify_bus_gkr» "gkr_sizes"), .inl 66), (.n (val% «verify_bus_gkr» "rounds"), .inr (.n (val% «verify_bus_gkr» "rounds~1"))),
    (.n (val% «verify_bus_gkr» "gkr_pts"), .inr (.n (val% «verify_bus_gkr» "gkr_pts~1"))), (.n (val% «verify_bus_gkr» "depth_odd"), .inl 33), (.n (val% «verify_bus_gkr» "four_bounds"), .inl 33), (.n (val% «verify_bus_gkr» "four_rem"), .inl 33),
    (.n (val% «verify_bus_gkr» "leaves"), .inl 3)] := by
  decide +kernel

theorem vsh_atomsDeep {C C' : CallRel} {rd : Reader} {σ : Val} :
    ∀ {s : Stmt}, atomsDeep s = true → VSH C rd σ s → VSH C' rd σ s
  | .atom _, _, h => h
  | .ite c z n, hs, h => by
    simp only [atomsDeep, List.all_eq_true] at hs
    have ha : ∀ t ∈ z ++ n, SHolds C rd σ t → SHolds C' rd σ t := by
      intro t ht h'
      have := hs t ht
      cases t with
      | atom a => exact h'
      | _ => simp at this
    exact ⟨h.1, fun hc t ht ↦ ha t (List.mem_append_left _ ht) (h.2.1 hc t ht),
      fun hc t ht ↦ ha t (List.mem_append_right _ ht) (h.2.2 hc t ht)⟩

/-- The cursor's words reach `14` past depth one: two roots and the first steps. -/
theorem gk_xs_len {depth : ℕ} (hd2 : 2 ≤ depth) {cap0 xs : List E} {r : E × List E × List E}
    {cap' : List E} (hrun : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r ⟨cap', []⟩)
    (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) : 14 ≤ xs.length := by
  obtain ⟨-, hx2, hodd, hsteps, -, -, -, -⟩ := gk_walk hrun hc
  obtain ⟨hok, hdr⟩ := hsteps 0 (by omega)
  have hpl0 := gkSl0_point_len cap0 xs (depth % 2) (by omega)
  have hl := gkStepD_xs_length hok
  have h0' : 2 ≤ (gkSl cap0 xs (depth % 2) 0).2.2 := by rw [gkSl0_off]; split <;> omega
  have h1' : (gkSl cap0 xs (depth % 2) 1).2.2 =
      (gkSl cap0 xs (depth % 2) 0).2.2 + 4 * (2 * 0 + depth % 2) + 12 := rfl
  have hle := tb_drop_le hdr (by rw [hl, hpl0, h1']; norm_num; omega) (by rw [h1']; omega)
  rw [h1'] at hle
  omega

theorem vbg_load_cls {d p : V} {off : ℕ} (hm : Stmt.atom (.load d p off) ∈ vbgEvL) :
    p = .n p.idx ∧ ((p.idx = (val% «verify_bus_gkr» "cursor@1") ∧ off < 14) ∨ (p.idx = (val% «verify_bus_gkr» "nxt") ∧ off < 10) ∨
      (p.idx = (val% «verify_bus_gkr» "gkr_pts") ∧ off < 42) ∨
      (((p.idx = (val% «verify_bus_gkr» "depth_odd") ∨ p.idx = (val% «verify_bus_gkr» "four_bounds")) ∨ p.idx = (val% «verify_bus_gkr» "four_rem")) ∧ off < 33) ∨
      (((p.idx = (val% «verify_bus_gkr» "odd_g~0") ∨ p.idx = (val% «verify_bus_gkr» "n_four~0")) ∨ p.idx = (val% «verify_bus_gkr» "rem_g~0")) ∧ off = 0) ∨
      (p.idx = (val% «verify_bus_gkr» "last") ∧ off < 10) ∨ (p.idx = (val% «verify_bus_gkr» "leaves") ∧ off < 3) ∨
      (p.idx = (val% «verify_bus_gkr» "gkr_sizes") ∧ off < 66) ∨ (p.idx = (val% «verify_bus_gkr» "rounds~0") ∧ off = 0) ∨
      (p.idx = (val% «verify_bus_gkr» "gkr_pts~0") ∧ off = 33)) := by
  have hok := List.all_eq_true.mp vbg_loadOk _ hm
  obtain ⟨path, tag, k⟩ := p
  cases path with
  | nil =>
    cases tag with
    | zero =>
      refine ⟨rfl, ?_⟩
      simp only [vbgLoadOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        at hok
      exact hok
    | succ t => simp [vbgLoadOk] at hok
  | cons a l => simp [vbgLoadOk] at hok

/-- The honest valuation of `verify_bus_gkr` on its buffers at `g^eL .. g^eS`, the cursor at
`g^ec`, `zeta` at `g^ez`. -/
noncomputable def vbgσ (rd : Reader) (depth : ℕ) (cap0 : List E) (tabs stream : E)
    (ec ez eL eR eP eO eB eM eV eS : ℕ) : Val :=
  vbgFlat.σ rd (vbgW (ofK (addressOfIndex eL)) (ofK (addressOfIndex eS)) (ofK (addressOfIndex eR))
      (ofK (addressOfIndex eP)) (ofK (addressOfIndex eO)) (ofK (addressOfIndex eB))
      (ofK (addressOfIndex eM)) (ofK (addressOfIndex eV)))
    (cap0 ++ [ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream])

/-- The values of the dispatch to `gkr_layers__L{o}` and of `verify_bus_gkr_loop0`'s call. -/
def VbgVals (σ : Val) (depth eL eR eP : ℕ) (tabs stream : E) : Prop :=
  σ (.n (val% «verify_bus_gkr» "odd_g")) = gen ^ (depth % 2) ∧ σ (.n (val% «verify_bus_gkr» "n_four")) = gen ^ ((depth - 1) / 8) ∧
    σ (.n (val% «verify_bus_gkr» "rem_g")) = gen ^ ((depth - 1) / 2 % 4) ∧ σ (.n (val% «verify_bus_gkr» "start_g")) = gen ^ (2 - depth % 2) ∧
    σ (.n (val% «verify_bus_gkr» "s36#2")) = 1 ∧ σ (.n (val% «verify_bus_gkr» "g_bus_mu")) = gen ^ depth ∧ σ (.n (val% «verify_bus_gkr» "layers")) = ofK (addressOfIndex eL) ∧
    σ (.n (val% «verify_bus_gkr» "rounds")) = ofK (addressOfIndex eR) ∧ σ (.n (val% «verify_bus_gkr» "gkr_pts")) = ofK (addressOfIndex eP) ∧
    σ (.n (val% «verify_bus_gkr» "tabs")) = tabs ∧ σ (.n (val% «verify_bus_gkr» "stream")) = stream ∧ σ (.n (val% «verify_bus_gkr» "s36#1")) = 1 + gen ^ depth

/-- The buffers of `verify_bus_gkr` in a region, and the cursor's words and the point. -/
structure VbgR (R : ℕ → Prop) (depth : ℕ) (xs : List E) (ec ez eL eR eP : ℕ) : Prop where
  z : ∀ i < depth, R (ez + i)
  r : ∀ i < (depth / 2 + 2) * 40, R (eP + i)
  x : ∀ i < xs.length, R (ec + i)
  l : ∀ i < 10 * (depth + 2), R (eL + i)
  rr : ∀ i < 7 * gkRecCount depth, R (eR + i)

/-- **`verify_bus_gkr`'s honest valuation on a memory holding its words**: every statement holds,
its calls loading from `R`; its loads land inside its buffers; its allocations are the buffers; it
returns the accepting run's capacity, cursor and the values' buffer. -/
theorem vbg_run {depth κ : ℕ} (hd2 : 2 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ)
    {cap0 xs : List E} {r : E × List E × List E} {cap' : List E}
    (hrun : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r ⟨cap', []⟩)
    (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) {tabs stream : E}
    {ec ez eL eR eP eO eB eM eV eS : ℕ} {rd : Reader} {R : ℕ → Prop} (hlow : LowDef κ rd)
    (hx : ReadsAt rd (ofK (addressOfIndex ec)) xs)
    (hz : ReadsAt rd (ofK (addressOfIndex ez)) r.2.1)
    (hL : ReadsAt rd (ofK (addressOfIndex eL)) (vbgLayersW depth cap0 xs (ofK (addressOfIndex
        ec))))
    (hR : ReadsAt rd (ofK (addressOfIndex eR)) (vbgRoundsW depth cap0 xs (ofK
        (addressOfIndex ec))))
    (hP : ReadsAt rd (ofK (addressOfIndex eP)) (vbgRowsW depth cap0 xs))
    (hO : ReadsAt rd (ofK (addressOfIndex eO)) vbgOddW)
    (hB : ReadsAt rd (ofK (addressOfIndex eB)) vbgBndW)
    (hM : ReadsAt rd (ofK (addressOfIndex eM)) vbgRemW)
    (hV : ReadsAt rd (ofK (addressOfIndex eV)) (vbgValsW depth cap0 xs))
    (hS : ReadsAt rd (ofK (addressOfIndex eS)) vbgSizesW)
    (hReg : VbgR R depth xs ec ez eL eR eP) :
    (∀ s ∈ vbgPre, VSH (coreProgram.RelIn rd R) rd
      (vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM eV eS) s) ∧
    LoadsInBuf (vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM eV eS)
      [(ofK (addressOfIndex ec), xs.length), (ofK (addressOfIndex eL), 10 * (depth + 2)),
        (ofK (addressOfIndex eS), 66), (ofK (addressOfIndex eR), 7 * gkRecCount depth),
        (ofK (addressOfIndex eP), (depth / 2 + 2) * 40),
        (ofK (addressOfIndex eO), 33), (ofK (addressOfIndex eB), 33),
        (ofK (addressOfIndex eM), 33), (ofK (addressOfIndex eV), 3)] vbgEvL ∧
    (vbgPre.filterMap Main.Stmt.allocSz).map
      (fun x => x.2.elim id fun s => logG (vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM
        eV eS s)) = vbgSizes depth ∧
    ((vbgPre.filterMap Main.Stmt.allocSz).map Prod.fst).map
        (vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM eV eS) =
      [ofK (addressOfIndex eL), ofK (addressOfIndex eS), ofK (addressOfIndex eR),
        ofK (addressOfIndex eP), ofK (addressOfIndex eO), ofK (addressOfIndex eB),
        ofK (addressOfIndex eM), ofK (addressOfIndex eV)] ∧
    vbgRets.map (vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM eV eS) =
      cap' ++ [ofK (addressOfIndex ec) * gen ^ xs.length, ofK (addressOfIndex eV)] ∧
    VbgVals (vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM eV eS) depth eL eR eP tabs
      stream := by
  obtain ⟨sp, hsp⟩ := hc
  obtain ⟨-, -, -, hsteps, -, -, -, -⟩ := gk_walk hrun ⟨sp, hsp⟩
  have hsc : capOf sp.state = cap0 := hsp.1
  have hcl : cap0.length = 5 := by rw [← hsc]; simp [capOf]
  have hpl : ∀ j ≤ depth / 2, (gkSl cap0 xs (depth % 2) j).2.1.point.length = 2 * j + depth % 2 :=
    gkSl_point_len (gkSl0_point_len cap0 xs (depth % 2) (by omega)) fun j hj ↦ (hsteps j hj).1
  have hm := vbg_memLay (eL := eL) (eR := eR) (eP := eP) (eO := eO) (eB := eB) (eM := eM)
    (eV := eV) (eS := eS) hd hcl hpl hL hR hP hO hB hM hV hS
  have h64 : (64 : ℕ) ≤ 2 ^ κ := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
  have hrc : (rd (addressOfIndex depth)).isSome = true ∧ (rd (addressOfIndex (32 - depth))).isSome =
      true :=
    ⟨hlow depth (by omega), hlow (32 - depth) (by omega)⟩
  obtain ⟨hh, hrt⟩ := verify_bus_gkr_body (tabs := tabs) (stream := stream) (by omega) hd hrun
    ⟨sp, hsp⟩ hx hz hm hrc
  have hx14 := gk_xs_len hd2 hrun ⟨sp, hsp⟩
  set args : List E := cap0 ++ [ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez),
    tabs, stream] with hargs
  set W := vbgW (ofK (addressOfIndex eL)) (ofK (addressOfIndex eS)) (ofK (addressOfIndex eR))
      (ofK (addressOfIndex eP)) (ofK (addressOfIndex eO)) (ofK (addressOfIndex eB))
      (ofK (addressOfIndex eM)) (ofK (addressOfIndex eV)) with hW
  have hσe : vbgσ rd depth cap0 tabs stream ec ez eL eR eP eO eB eM eV eS =
      B1.Val.ofArgs (ev rd W args vbgEvL) := rfl
  rw [hσe]
  set σ := B1.Val.ofArgs (ev rd W args vbgEvL) with hσ
  have hl : args.length = 10 := by rw [hargs]; simp [hcl]
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp vb_chk
  have hG : ∀ s ∈ vbgEvL, GoodS rd vbgS W σ s := by
    have h := (ev_spec rd W vbgEvL args (by rw [hl]; exact hc')).2.2
    rw [hl] at h
    exact h
  obtain ⟨e5, e6, e15, e16, e17, e18, e64, e66, e67, e166, e399, e401, e427, eS17, e88, e91⟩ :=
    vbg_ptrs hσ hG hcl hargs hW
  have g : ∀ n (a : Atom), atOf vbgAts n = some a → Good rd vbgS W σ a :=
    fun n _ h ↦ vb_goodAt hG n h
  have mul : ∀ n d x y : ℕ, atOf vbgAts n = some (.mul (.n d) (.n x) (.n y)) → x < d → y < d →
      σ (.n d) = σ (.n x) * σ (.n y) :=
    fun n d x y h hx hy ↦ good_mul (g n _ h) hx hy
  have e7 : σ (.n (val% «verify_bus_gkr» "zeta")) = ofK (addressOfIndex ez) := by
    rw [hσ, ev_params rd W (by rw [hl]; exact hc') (by rw [hl]; omega), hargs]; simp [hcl]
  have e8 : σ (.n (val% «verify_bus_gkr» "tabs")) = tabs := by
    rw [hσ, ev_params rd W (by rw [hl]; exact hc') (by rw [hl]; omega), hargs]; simp [hcl]
  have e9 : σ (.n (val% «verify_bus_gkr» "stream")) = stream := by
    rw [hσ, ev_params rd W (by rw [hl]; exact hc') (by rw [hl]; omega), hargs]; simp [hcl]
  have one : ∀ n d : ℕ, atOf vbgAts n = some (.const (.n d) (word 1 0)) → σ (.n d) = 1 :=
    fun n d h ↦ by rw [← word_one]; exact g n _ h
  have c424 := one 414 (val% «verify_bus_gkr» "s36#0") rfl
  have c426 := one 416 (val% «verify_bus_gkr» "s36#2") rfl
  -- the tables at `depth`: `depth_odd`, `four_bounds`, `four_rem`
  have tab : ∀ {e : ℕ} {f : ℕ → ℕ}, ReadsAt rd (ofK (addressOfIndex e))
      ((List.range 33).map fun k ↦ gen ^ f k) →
      LoadHolds rd (ofK (addressOfIndex e) * gen ^ depth) 0 (gen ^ f depth) := by
    intro e f h
    rw [loadHolds_mul_gen_pow, Nat.add_zero]
    have := h depth (by simp; omega)
    simpa using this
  have r167 := good_read (g 378 (.load (.n (val% «verify_bus_gkr» "odd_g")) (.n (val% «verify_bus_gkr» "odd_g~0")) 0) rfl) (vbg_free (by decide))
    (by rw [e166]; exact tab hO)
  have r400 := good_read (g 390 (.load (.n (val% «verify_bus_gkr» "n_four")) (.n (val% «verify_bus_gkr» "n_four~0")) 0) rfl) (vbg_free (by decide))
    (by rw [e399]; exact tab hB)
  have r402 := good_read (g 392 (.load (.n (val% «verify_bus_gkr» "rem_g")) (.n (val% «verify_bus_gkr» "rem_g~0")) 0) rfl) (vbg_free (by decide))
    (by rw [e401]; exact tab hM)
  have c168 : σ (.n (val% «verify_bus_gkr» "start_g~0")) = gen ^ 2 := by
    rw [← tb_word_four]; exact g 379 (.const (.n (val% «verify_bus_gkr» "start_g~0")) (word 4 0)) rfl
  have e169 : σ (.n (val% «verify_bus_gkr» "start_g")) = gen ^ (2 - depth % 2) := by
    have h := g 380 (.mul (.n (val% «verify_bus_gkr» "start_g~0")) (.n (val% «verify_bus_gkr» "start_g")) (.n (val% «verify_bus_gkr» "odd_g"))) rfl
    have hn : ¬ ((V.n (val% «verify_bus_gkr» "start_g")).idx < (V.n (val% «verify_bus_gkr» "start_g~0")).idx ∧ (V.n (val% «verify_bus_gkr» "odd_g")).idx < (V.n (val% «verify_bus_gkr» "start_g~0")).idx) := by
      show ¬ ((val% «verify_bus_gkr» "start_g") < (val% «verify_bus_gkr» "start_g~0") ∧ (val% «verify_bus_gkr» "odd_g") < (val% «verify_bus_gkr» "start_g~0")); omega
    simp only [Good, hn, ↓reduceIte] at h
    rw [h, c168, r167.1]
    have hs : depth % 2 ≤ 2 := by omega
    rw [show (gen : E) ^ 2 = gen ^ (2 - depth % 2) * gen ^ (depth % 2) by
        rw [← pow_add, Nat.sub_add_cancel hs],
      mul_assoc, mul_inv_cancel₀ (gen_pow_ne_zero _), mul_one]
  -- the root-most slot, the last slot and the last row
  have m170 := mul 381 (val% «verify_bus_gkr» "nxt~0") (val% «verify_bus_gkr» "start_g") (val% «verify_bus_gkr» "start_g") rfl (by decide) (by decide)
  have m171 := mul 382 (val% «verify_bus_gkr» "nxt~1") (val% «verify_bus_gkr» "nxt~0") (val% «verify_bus_gkr» "nxt~0") rfl (by decide) (by decide)
  have m172 := mul 383 (val% «verify_bus_gkr» "nxt~2") (val% «verify_bus_gkr» "nxt~1") (val% «verify_bus_gkr» "start_g") rfl (by decide) (by decide)
  have m173 := mul 384 (val% «verify_bus_gkr» "nxt~3") (val% «verify_bus_gkr» "nxt~2") (val% «verify_bus_gkr» "nxt~2") rfl (by decide) (by decide)
  have m174 := mul 385 (val% «verify_bus_gkr» "nxt") (val% «verify_bus_gkr» "layers") (val% «verify_bus_gkr» "nxt~3") rfl (by decide) (by decide)
  have e174 : σ (.n (val% «verify_bus_gkr» "nxt")) = ofK (addressOfIndex eL) * gen ^ (10 * (2 - depth % 2)) := by
    rw [m174, m173, m172, m171, m170, e169, e16, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    ring_nf
  have m403 := mul 393 (val% «verify_bus_gkr» "n_pairs~0") (val% «verify_bus_gkr» "n_four") (val% «verify_bus_gkr» "n_four") rfl (by decide) (by decide)
  have m404 := mul 394 (val% «verify_bus_gkr» "n_pairs~1") (val% «verify_bus_gkr» "n_pairs~0") (val% «verify_bus_gkr» "n_pairs~0") rfl (by decide) (by decide)
  have m405 := mul 395 (val% «verify_bus_gkr» "n_pairs") (val% «verify_bus_gkr» "n_pairs~1") (val% «verify_bus_gkr» "rem_g") rfl (by decide) (by decide)
  have e405 : σ (.n (val% «verify_bus_gkr» "n_pairs")) = gen ^ ((depth - 1) / 2) := by
    rw [m405, m404, m403, r400.1, r402.1, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (gen ^ ·) (by omega)
  have m407 := mul 397 (val% «verify_bus_gkr» "last~0") (val% «verify_bus_gkr» "n_pairs") (val% «verify_bus_gkr» "n_pairs") rfl (by decide) (by decide)
  have m408 := mul 398 (val% «verify_bus_gkr» "last~1") (val% «verify_bus_gkr» "last~0") (val% «verify_bus_gkr» "start_g") rfl (by decide) (by decide)
  have m409 := mul 399 (val% «verify_bus_gkr» "last~2") (val% «verify_bus_gkr» "last~1") (val% «verify_bus_gkr» "last~1") rfl (by decide) (by decide)
  have m410 := mul 400 (val% «verify_bus_gkr» "last~3") (val% «verify_bus_gkr» "last~2") (val% «verify_bus_gkr» "last~2") rfl (by decide) (by decide)
  have m411 := mul 401 (val% «verify_bus_gkr» "last~4") (val% «verify_bus_gkr» "last~3") (val% «verify_bus_gkr» "last~1") rfl (by decide) (by decide)
  have m412 := mul 402 (val% «verify_bus_gkr» "last~5") (val% «verify_bus_gkr» "last~4") (val% «verify_bus_gkr» "last~4") rfl (by decide) (by decide)
  have m413 := mul 403 (val% «verify_bus_gkr» "last") (val% «verify_bus_gkr» "layers") (val% «verify_bus_gkr» "last~5") rfl (by decide) (by decide)
  have e408 : σ (.n (val% «verify_bus_gkr» "last~1")) = gen ^ depth := by
    rw [m408, m407, e405, e169, ← pow_add, ← pow_add]
    exact congrArg (gen ^ ·) (by omega)
  have e413 : σ (.n (val% «verify_bus_gkr» "last")) = ofK (addressOfIndex eL) * gen ^ (10 * depth) := by
    rw [m413, m412, m411, m410, m409, e408, e16, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    ring_nf
  have c415 : σ (.n (val% «verify_bus_gkr» "final_point_row~0")) = gen := by
    rw [← word_gen]; exact g 405 (.const (.n (val% «verify_bus_gkr» "final_point_row~0")) (word 2 0)) rfl
  have m416 := mul 406 (val% «verify_bus_gkr» "final_point_row~1") (val% «verify_bus_gkr» "n_pairs") (val% «verify_bus_gkr» "final_point_row~0") rfl (by decide) (by decide)
  have m417 := mul 407 (val% «verify_bus_gkr» "final_point_row~2") (val% «verify_bus_gkr» "final_point_row~1") (val% «verify_bus_gkr» "final_point_row~1") rfl (by decide) (by decide)
  have m418 := mul 408 (val% «verify_bus_gkr» "final_point_row~3") (val% «verify_bus_gkr» "final_point_row~2") (val% «verify_bus_gkr» "final_point_row~2") rfl (by decide) (by decide)
  have m419 := mul 409 (val% «verify_bus_gkr» "final_point_row~4") (val% «verify_bus_gkr» "final_point_row~3") (val% «verify_bus_gkr» "final_point_row~1") rfl (by decide) (by decide)
  have m420 := mul 410 (val% «verify_bus_gkr» "final_point_row~5") (val% «verify_bus_gkr» "final_point_row~4") (val% «verify_bus_gkr» "final_point_row~4") rfl (by decide) (by decide)
  have m421 := mul 411 (val% «verify_bus_gkr» "final_point_row~6") (val% «verify_bus_gkr» "final_point_row~5") (val% «verify_bus_gkr» "final_point_row~5") rfl (by decide) (by decide)
  have m422 := mul 412 (val% «verify_bus_gkr» "final_point_row~7") (val% «verify_bus_gkr» "final_point_row~6") (val% «verify_bus_gkr» "final_point_row~6") rfl (by decide) (by decide)
  have m423 := mul 413 (val% «verify_bus_gkr» "final_point_row") (val% «verify_bus_gkr» "gkr_pts") (val% «verify_bus_gkr» "final_point_row~7") rfl (by decide) (by decide)
  have e423 : σ (.n (val% «verify_bus_gkr» "final_point_row")) = ofK (addressOfIndex eP) * gen ^ (40 * ((depth - 1) / 2 + 1)) := by
    rw [m423, m422, m421, m420, m419, m418, m417, m416, c415, e405, e18, ← pow_succ]
    ring
  have a425 : σ (.n (val% «verify_bus_gkr» "s36#1")) = σ (.n (val% «verify_bus_gkr» "s36#0")) + σ (.n (val% «verify_bus_gkr» "g_bus_mu")) :=
    g 415 (.add (.n (val% «verify_bus_gkr» "s36#1")) (.n (val% «verify_bus_gkr» "s36#0")) (.n (val% «verify_bus_gkr» "g_bus_mu"))) rfl
  -- `gkr_sizes` at `depth`: the round records' and the point rows' sizes
  have hs0 : LoadHolds rd (ofK (addressOfIndex eS) * gen ^ depth) 0 (gen ^ (7 * gkRecCount depth)) := by
    rw [loadHolds_mul_gen_pow, Nat.add_zero, ← vbgSizesW_lo (by omega),
      List.getD_eq_getElem _ _ (by simp [vbgSizesW]; omega)]
    exact hS depth (by simp [vbgSizesW]; omega)
  have hs33 : LoadHolds rd (ofK (addressOfIndex eS) * gen ^ depth) 33
      (gen ^ ((depth / 2 + 2) * 40)) := by
    rw [loadHolds_mul_gen_pow, ← vbgSizesW_hi (by omega), Nat.add_comm depth 33,
      List.getD_eq_getElem _ _ (by simp [vbgSizesW]; omega)]
    exact hS (33 + depth) (by simp [vbgSizesW]; omega)
  have r89 := good_read (g 143 (.load (.n (val% «verify_bus_gkr» "rounds~1")) (.n (val% «verify_bus_gkr» "rounds~0")) 0) rfl)
    (vbg_free (by decide)) (by rw [e88]; exact hs0)
  have r92 := good_read (g 146 (.load (.n (val% «verify_bus_gkr» "gkr_pts~1")) (.n (val% «verify_bus_gkr» "gkr_pts~0")) 33) rfl)
    (vbg_free (by decide)) (by rw [e91]; exact hs33)
  refine ⟨fun s hs ↦ ?_, fun d p off hm ↦ ?_, ?_, ?_, hrt, r167.1, r400.1, r402.1, e169, c426,
    e6, e16, e17, e18, e8, e9, by rw [a425, c424, e6]⟩
  · -- the statements
    have hv := vsh_of_holdsList vbgPre vbg_iteOk hh s hs
    have hk := List.all_eq_true.mp vbg_kinds s hs
    simp only [vbgKindB, Bool.or_eq_true] at hk
    rcases hk with (ha | hL') | hZ
    · exact vsh_atomsDeep ha hv
    · have e := stmtsEqb_sound hL'
      simp only [List.cons.injEq, and_true] at e
      subst e
      obtain ⟨j, hj, hx, h⟩ := hv
      refine ⟨j, hj, hx, ?_⟩
      have hjo : j = depth % 2 := by
        rw [r167.1, ← gen_pow_eq_ofK] at hx
        simp only [List.length_cons, List.length_nil] at hj
        exact (gen_pow_inj (by omega) (by omega) hx).symm
      subst hjo
      have e : [glcLsN 0, glcLsN 1][depth % 2] = glcLsN (depth % 2) := by
        rcases Nat.mod_two_eq_zero_or_one depth with h0 | h0 <;> simp [h0]
      rw [e] at h ⊢
      simp only [List.map_cons, List.map_nil, e16, e17, e18, r400.1, r402.1, e169, e6, e8, e9]
        at h ⊢
      exact vbg_layers_relIn hd hrun ⟨sp, hsp⟩ hm hReg.x hReg.l hReg.rr hReg.r h
    · have e := stmtsEqb_sound hZ
      simp only [List.cons.injEq, and_true] at e
      subst e
      refine ⟨hv.1, fun hne ↦ ?_⟩
      obtain ⟨n, h⟩ := hv.2 hne
      simp only [List.map_cons, List.map_nil, c426, e6, e7, e423] at h ⊢
      rw [show (1 : E) = gen ^ 0 from (pow_zero _).symm] at h ⊢
      rw [ofK_addr_mul_gen_pow] at h ⊢
      exact vbz_relIn (ptrIn_ofK hReg.z) (ptrIn_ofK fun i hi ↦ by
        rw [Nat.add_assoc]; exact hReg.r _ (by omega)) n 0 (by omega) h
  · -- the loads
    obtain ⟨hp, hcls⟩ := vbg_load_cls hm
    rw [hp]
    rcases hcls with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨(h1 | h1) | h1, h2⟩ |
      ⟨(h1 | h1) | h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    · exact ⟨(ofK (addressOfIndex ec), xs.length), List.mem_cons_self, 0,
        by rw [e5]; simp, by omega⟩
    · exact ⟨(ofK (addressOfIndex eL), 10 * (depth + 2)), by simp, 10 * (2 - depth % 2), e174,
        by omega⟩
    · exact ⟨(ofK (addressOfIndex eP), (depth / 2 + 2) * 40), by simp, 0, by rw [e18]; simp,
        by omega⟩
    · exact ⟨(ofK (addressOfIndex eO), 33), by simp, 0, by rw [e64]; simp, by omega⟩
    · exact ⟨(ofK (addressOfIndex eB), 33), by simp, 0, by rw [e66]; simp, by omega⟩
    · exact ⟨(ofK (addressOfIndex eM), 33), by simp, 0, by rw [e67]; simp, by omega⟩
    · exact ⟨(ofK (addressOfIndex eO), 33), by simp, depth, e166, by omega⟩
    · exact ⟨(ofK (addressOfIndex eB), 33), by simp, depth, e399, by omega⟩
    · exact ⟨(ofK (addressOfIndex eM), 33), by simp, depth, e401, by omega⟩
    · exact ⟨(ofK (addressOfIndex eL), 10 * (depth + 2)), by simp, 10 * depth, e413, by omega⟩
    · exact ⟨(ofK (addressOfIndex eV), 3), by simp, 0, by rw [e427]; simp, by omega⟩
    · exact ⟨(ofK (addressOfIndex eS), 66), by simp, 0, by rw [eS17]; simp, by omega⟩
    · exact ⟨(ofK (addressOfIndex eS), 66), by simp, depth, e88, by omega⟩
    · exact ⟨(ofK (addressOfIndex eS), 66), by simp, depth, e91, by omega⟩
  · -- the sizes
    have hgk : gkRecCount depth ≤ 1000 := by
      have : ∀ d ≤ 32, gkRecCount d ≤ 1000 := by decide
      exact this _ hd
    rw [vbg_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, Sum.elim_inl, id, e15, r89.1, r92.1,
      vbgSizes]
    rw [gen_pow_eq_ofK, logG_spec (by omega), gen_pow_eq_ofK, logG_spec (by omega),
      gen_pow_eq_ofK, logG_spec (by omega)]
  · -- the bases
    rw [vbg_allocs]
    simp only [List.map_cons, List.map_nil, e16, eS17, e17, e18, e64, e66, e67, e427]

theorem vbgLayersW_length {depth : ℕ} {cap0 xs : List E} {cur : E}
    (hcl : cap0.length = 5) :
    (vbgLayersW depth cap0 xs cur).length = 10 * (depth + 2) := by
  rw [vbgLayersW, List.length_flatMap]
  have : (List.range (depth + 2)).map (fun l ↦ (vbgLayBlock depth cap0 xs cur l).length) =
      List.replicate (depth + 2) 10 := by
    apply List.ext_getElem (by simp)
    intro i _ _
    simp [vbgLayBlock_length hcl]
  rw [this, List.sum_replicate, smul_eq_mul, mul_comm]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `verify_bus_gkr`'s buffers' first words at `fp`: layers, `gkr_sizes`, rounds, rows,
`depth_odd`, `four_bounds`, `four_rem`, the values. -/
def vbgEL (fs : FnId → ℕ) (fp : ℕ) : ℕ := fp + fs fn_idx% «verify_bus_gkr»
def vbgES (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgEL fs fp + 10 * (depth + 2)
def vbgER (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgES fs depth fp + 66
def vbgEP (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgER fs depth fp + 7 * gkRecCount depth
def vbgEO (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgEP fs depth fp + (depth / 2 + 2) * 40
def vbgEB (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgEO fs depth fp + 33
def vbgEM (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgEB fs depth fp + 33
def vbgEV (fs : FnId → ℕ) (depth fp : ℕ) : ℕ := vbgEM fs depth fp + 33

/-- `verify_bus_gkr`'s layout at `fp`: the cursor's words, the point, the buffers. -/
noncomputable def vbgL (fs : FnId → ℕ) (depth : ℕ) (cap0 xs point : List E) (ec ez fp : ℕ) :
    List (ℕ × List E) :=
  flatL fn_idx% «verify_bus_gkr» [(ec, xs), (ez, point)] (vbgSizes depth)
    (fun _ ↦ vbgOwnW depth cap0 xs (ofK (addressOfIndex ec))) fs fp

/-- The buffers `verify_bus_gkr` loads from, at `fp`. -/
noncomputable def vbgBufs (fs : FnId → ℕ) (depth : ℕ) (xs : List E) (ec fp : ℕ) : List (E × ℕ) :=
  [(ofK (addressOfIndex ec), xs.length), (ofK (addressOfIndex (vbgEL fs fp)), 10 * (depth + 2)),
    (ofK (addressOfIndex (vbgES fs depth fp)), 66),
    (ofK (addressOfIndex (vbgER fs depth fp)), 7 * gkRecCount depth),
    (ofK (addressOfIndex (vbgEP fs depth fp)), (depth / 2 + 2) * 40),
    (ofK (addressOfIndex (vbgEO fs depth fp)), 33), (ofK (addressOfIndex (vbgEB fs depth fp)), 33),
    (ofK (addressOfIndex (vbgEM fs depth fp)), 33), (ofK (addressOfIndex (vbgEV fs depth fp)), 3)]

theorem vbg_bufL (fs : FnId → ℕ) (depth : ℕ) (cap0 xs : List E) (cur : E) (fp : ℕ) :
    bufL (fp + fs fn_idx% «verify_bus_gkr») (vbgSizes depth)
      (vbgOwnW depth cap0 xs cur) =
      [(vbgEL fs fp, vbgLayersW depth cap0 xs cur), (vbgES fs depth fp, vbgSizesW),
        (vbgER fs depth fp, vbgRoundsW depth cap0 xs cur),
        (vbgEP fs depth fp, vbgRowsW depth cap0 xs),
        (vbgEO fs depth fp, vbgOddW), (vbgEB fs depth fp, vbgBndW),
        (vbgEM fs depth fp, vbgRemW),
        (vbgEV fs depth fp, vbgValsW depth cap0 xs)] := by
  simp [bufL, bases, vbgSizes, vbgOwnW, vbgEL, vbgES, vbgER, vbgEP, vbgEO, vbgEB, vbgEM, vbgEV,
    Nat.add_assoc]

/-- **What `verify_bus_gkr`'s placed lift needs**: its buffers' honest words fit their sizes, the
buffers it loads from lie in its layout, and on every memory defined below `2^κ` holding the layout
its honest valuation runs (`vbg_run` at the bump allocator's bases), its calls' values
(`VbgVals`) and its buffers' words (`vbgLay`). -/
theorem vbg_lift_facts {κ depth : ℕ} (hd2 : 2 ≤ depth) (hd : depth ≤ 32) (hκ : 6 ≤ κ)
    {cap0 xs : List E} {r : E × List E × List E} {cap' : List E}
    (hrun : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r ⟨cap', []⟩)
    (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) (tabs stream : E) (ec ez : ℕ) :
    (∀ _fp : ℕ, List.Forall₂ (fun c s => c.length ≤ s)
      (vbgOwnW depth cap0 xs (ofK (addressOfIndex ec))) (vbgSizes depth)) ∧
    (∀ fp, ∀ q ∈ vbgBufs fs depth xs ec fp, ∃ b, q.1 = ofK (addressOfIndex b) ∧
      ∀ i < q.2, RegionL (vbgL fs depth cap0 xs r.2.1 ec ez fp) (b + i)) ∧
    (∀ fp rd, LowDef κ rd → MemL rd (vbgL fs depth cap0 xs r.2.1 ec ez fp) →
      let σ := vbgσ rd depth cap0 tabs stream ec ez (vbgEL fs fp) (vbgER fs depth fp)
        (vbgEP fs depth fp) (vbgEO fs depth fp) (vbgEB fs depth fp) (vbgEM fs depth fp)
        (vbgEV fs depth fp) (vbgES fs depth fp)
      ((∀ s ∈ vbgPre, VSH (coreProgram.RelIn rd (RegionL (vbgL fs depth cap0 xs r.2.1 ec ez fp)))
          rd σ s) ∧
        LoadsInBuf σ (vbgBufs fs depth xs ec fp) vbgEvL ∧
        (vbgPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) =
          vbgSizes depth ∧
        ((vbgPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs fn_idx% «verify_bus_gkr») (vbgSizes depth)).map (fun b
              => ofK (addressOfIndex b)) ∧
        vbgRets.map σ = cap' ++ [ofK (addressOfIndex ec) * gen ^ xs.length,
          ofK (addressOfIndex (vbgEV fs depth fp))]) ∧
      VbgVals σ depth (vbgEL fs fp) (vbgER fs depth fp) (vbgEP fs depth fp) tabs stream ∧
      MemLay rd (vbgLay depth cap0 xs (ofK (addressOfIndex ec)) (vbgEL fs fp) (vbgER fs depth fp)
        (vbgEP fs depth fp) (vbgEO fs depth fp) (vbgEB fs depth fp) (vbgEM fs depth fp)
        (vbgEV fs depth fp) (vbgES fs depth fp))) := by
  have hcl : cap0.length = 5 := by
    obtain ⟨sp, hsp⟩ := hc
    have hsc : capOf sp.state = cap0 := hsp.1
    rw [← hsc]; simp [capOf]
  have hpl : ∀ j ≤ depth / 2, (gkSl cap0 xs (depth % 2) j).2.1.point.length = 2 * j + depth % 2 := by
    obtain ⟨-, -, -, hsteps, -⟩ := gk_walk hrun hc
    exact gkSl_point_len (gkSl0_point_len cap0 xs (depth % 2) (by omega)) fun j hj ↦ (hsteps j hj).1
  have hrp : r.2.1.length = depth := by
    obtain ⟨-, -, -, -, -, -, hr, hpl'⟩ := gk_walk hrun hc
    rw [hr]; exact hpl'
  have hvl : (vbgValsW depth cap0 xs).length = 3 :=
    (gkSl_inv (xs := xs) (sh := depth % 2) hcl (depth / 2)).2.1
  have hlr : (vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))).length = 7 * gkRecCount depth :=
    vbgRoundsW_length hd
  have hlp : (vbgRowsW depth cap0 xs).length = (depth / 2 + 2) * 40 := vbgRowsW_length hd hpl
  have hls : vbgSizesW.length = 66 := by simp [vbgSizesW]
  have hown : ∀ _fp : ℕ, List.Forall₂ (fun c s => c.length ≤ s)
      (vbgOwnW depth cap0 xs (ofK (addressOfIndex ec))) (vbgSizes depth) := by
    intro fp
    simp only [vbgOwnW, vbgSizes, List.forall₂_cons, List.Forall₂.nil, and_true]
    exact ⟨by rw [vbgLayersW_length hcl], by rw [hls], by rw [hlr], by rw [hlp],
      by simp [vbgOddW], by simp [vbgBndW], by simp [vbgRemW], by rw [hvl]⟩
  have hreg : ∀ fp, vbgL fs depth cap0 xs r.2.1 ec ez fp = [(ec, xs), (ez, r.2.1)] ++
      [(vbgEL fs fp, vbgLayersW depth cap0 xs (ofK (addressOfIndex ec))), (vbgES fs depth fp, vbgSizesW),
        (vbgER fs depth fp, vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))),
        (vbgEP fs depth fp, vbgRowsW depth cap0 xs),
        (vbgEO fs depth fp, vbgOddW), (vbgEB fs depth fp, vbgBndW),
        (vbgEM fs depth fp, vbgRemW),
        (vbgEV fs depth fp, vbgValsW depth cap0 xs)] := fun fp ↦ by
    rw [← vbg_bufL]; rfl
  have own : ∀ fp b (ws : List E), (b, ws) ∈
      [(vbgEL fs fp, vbgLayersW depth cap0 xs (ofK (addressOfIndex ec))), (vbgES fs depth fp, vbgSizesW),
        (vbgER fs depth fp, vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))),
        (vbgEP fs depth fp, vbgRowsW depth cap0 xs),
        (vbgEO fs depth fp, vbgOddW), (vbgEB fs depth fp, vbgBndW),
        (vbgEM fs depth fp, vbgRemW),
        (vbgEV fs depth fp, vbgValsW depth cap0 xs)] →
      ∀ i < ws.length, RegionL (vbgL fs depth cap0 xs r.2.1 ec ez fp) (b + i) :=
    fun fp b ws hm i hi ↦ by
      rw [hreg]; exact regionL_append_right ⟨(b, ws), hm, by omega, by simpa using hi⟩
  refine ⟨hown, ?_, ?_⟩
  · -- the buffers lie in the layout
    intro fp q hq
    simp only [vbgBufs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ec, rfl, fun i hi ↦ by
        rw [hreg]; exact regionL_append_left ⟨(ec, xs), by simp, by omega, by simpa using hi⟩⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgEL fs fp) (vbgLayersW depth cap0 xs (ofK (addressOfIndex ec))) (by simp) i (by rw [vbgLayersW_length hcl]; exact hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgES fs depth fp) vbgSizesW (by simp) i (by rw [hls]; exact hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgER fs depth fp) (vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))) (by simp) i (by rw [hlr]; exact hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgEP fs depth fp) (vbgRowsW depth cap0 xs) (by simp) i (by rw [hlp]; exact hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgEO fs depth fp) vbgOddW (by simp) i (by simpa [vbgOddW] using hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgEB fs depth fp) vbgBndW (by simp) i (by simpa [vbgBndW] using hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgEM fs depth fp) vbgRemW (by simp) i (by simpa [vbgRemW] using hi)⟩
    · exact ⟨_, rfl, fun i hi ↦ own fp (vbgEV fs depth fp) (vbgValsW depth cap0 xs) (by simp) i (by rw [hvl]; exact hi)⟩
  · -- the run
    intro fp rd hlow hL
    have hL' := hL
    rw [hreg] at hL'
    obtain ⟨hLin, hB⟩ := Main.memL_append.mp hL'
    have hx : ReadsAt rd (ofK (addressOfIndex ec)) xs := hLin (ec, xs) (by simp)
    have hz : ReadsAt rd (ofK (addressOfIndex ez)) r.2.1 := hLin (ez, r.2.1) (by simp)
    have hw : ∀ b ws, (b, ws) ∈ [(vbgEL fs fp, vbgLayersW depth cap0 xs (ofK (addressOfIndex ec))), (vbgES fs depth fp, vbgSizesW), (vbgER fs depth fp, vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))),
        (vbgEP fs depth fp, vbgRowsW depth cap0 xs),
        (vbgEO fs depth fp, vbgOddW), (vbgEB fs depth fp, vbgBndW),
        (vbgEM fs depth fp, vbgRemW),
        (vbgEV fs depth fp, vbgValsW depth cap0 xs)] → ReadsAt rd (ofK (addressOfIndex b)) ws :=
      fun b ws h ↦ hB (b, ws) h
    have hReg : VbgR (RegionL (vbgL fs depth cap0 xs r.2.1 ec ez fp)) depth xs ec ez
        (vbgEL fs fp) (vbgER fs depth fp) (vbgEP fs depth fp) :=
      ⟨fun i hi ↦ by
          rw [hreg]; exact regionL_append_left ⟨(ez, r.2.1), by simp, by simp, by rw [hrp]; omega⟩,
        fun i hi ↦ own fp (vbgEP fs depth fp) (vbgRowsW depth cap0 xs) (by simp) i (by rw [hlp]; exact hi),
        fun i hi ↦ by
          rw [hreg]; exact regionL_append_left ⟨(ec, xs), by simp, by simp, by simpa using hi⟩,
        fun i hi ↦ own fp (vbgEL fs fp) (vbgLayersW depth cap0 xs (ofK (addressOfIndex ec))) (by simp) i (by rw [vbgLayersW_length hcl]; exact hi),
        fun i hi ↦ own fp (vbgER fs depth fp) (vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))) (by simp) i (by rw [hlr]; exact hi)⟩
    have hLw := hw (vbgEL fs fp) (vbgLayersW depth cap0 xs (ofK (addressOfIndex ec))) (by simp)
    have hRw := hw (vbgER fs depth fp) (vbgRoundsW depth cap0 xs (ofK (addressOfIndex ec))) (by simp)
    have hPw := hw (vbgEP fs depth fp) (vbgRowsW depth cap0 xs) (by simp)
    have hOw := hw (vbgEO fs depth fp) vbgOddW (by simp)
    have hBw := hw (vbgEB fs depth fp) vbgBndW (by simp)
    have hMw := hw (vbgEM fs depth fp) vbgRemW (by simp)
    have hVw := hw (vbgEV fs depth fp) (vbgValsW depth cap0 xs) (by simp)
    have hSw := hw (vbgES fs depth fp) vbgSizesW (by simp)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := vbg_run (tabs := tabs) (stream := stream) hd2 hd hκ hrun hc
      hlow hx hz hLw hRw hPw hOw hBw hMw hVw hSw hReg
    refine ⟨⟨h1, h2, h3, h4.trans ?_, h5⟩, h6,
      vbg_memLay hd hcl hpl hLw hRw hPw hOw hBw hMw hVw hSw⟩
    simp [bases, vbgSizes, vbgEL, vbgES, vbgER, vbgEP, vbgEO, vbgEB, vbgEM, vbgEV, Nat.add_assoc]

/-- What `verify_bus_gkr` returns: the capacity `cap'`, the cursor `cur` and a pointer to a buffer
of its returned layout holding the values `vals`. -/
def VbgOut (cap' : List E) (cur : E) (vals : List E) (rets : List E) (Lout : List (ℕ × List E)) :
    Prop :=
  ∃ b, rets = cap' ++ [cur, ofK (addressOfIndex b)] ∧ (b, vals) ∈ Lout

end
end LeanVM.Guest.B1.Tables
