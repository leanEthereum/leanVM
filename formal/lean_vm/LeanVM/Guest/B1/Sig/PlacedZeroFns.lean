/-
  LeanVM.Guest.B1.Sig.PlacedZeroFns

  The signature functions' placed writes into fresh slots: `__loop2_main` (leanXMSS), `__loop3_main`
  (leanSPHINCS) and `sp_layer`, by `PlacedZero`'s dataflow.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZero
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreRef
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Memory.SizeTotal
import LeanVM.Guest.Memory
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.sp_layer

/-!
# The signature functions' placed writes

The only functions with placed `KECCAK`s are leanXMSS's loop (`main_loop2`), leanSPHINCS's (`main_loop3`) and
`sp_layer`. Each has its bad values (`xBad`, `lBad`, `spBad`: `badOf` after `nPasses` passes): the writes into
the hinted key grids and claim cells, whose indices `badList` lists (`xBad_sub`, `lBad_sub`, `spBad_sub`, by the
kernel). Every other placed write is at byte `0` and its second cell a canonical slot tail (`placed_loop2`,
`placed_loop3`, `placed_spLayer`). `sp_layer` returns its leaf, a fresh slot whose second cell only its caller's
next node checks: its fact asks that of its returned values, which `main_loop3` gives at each call
(`calls_loop3`). `placedZero_insts`: on every instance of a valid tree of `main`, through the instance's caller
(`insts_parent`), `main_loop3` the only caller of `sp_layer` (`SpCallers`). The analysis finds no argument
`sp_layer` pins (`spPins`), so the slots `main_loop3` hands it are among `lBad`'s values.
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak (SlotTail)

@[expose] public section

/-- The analysis' passes before the check: the check gives their return facts to the copies before them. -/
abbrev nPasses : ℕ := 1

/-- No callee pins anything. -/
abbrev noPins : FnId → List ℕ := fun _ ↦ []

/-- `sp_layer`'s caller pins its returned leaf's second cell. -/
abbrev spRet : List ℕ := [1]

/-- **`sp_layer`'s argument positions it pins.** -/
noncomputable def spPins : List ℕ := paramPins noPins nPasses (fn% «sp_layer»)

/-- What `main_loop3`'s callees pin of their arguments. -/
noncomputable def l3Sm (g : FnId) : List ℕ := if g = fn_idx% «sp_layer» then spPins else []

/-- What `main_loop3`'s callees require of their returned values. -/
def l3Rp (g : FnId) : List ℕ := if g = fn_idx% «sp_layer» then spRet else []

/-- **`sp_layer`'s bad values.** -/
noncomputable def spBad : List Tag := badOf noPins noPins spRet nPasses (fn% «sp_layer»).body

/-- **`main_loop2`'s bad values.** -/
noncomputable def xBad : List Tag := badOf noPins noPins [] nPasses (fn% «main_loop2»).body

/-- **`main_loop3`'s bad values.** -/
noncomputable def lBad : List Tag := badOf l3Sm l3Rp [] nPasses (fn% «main_loop3»).body

theorem spLayer_found : coreProgram.find? (fn_idx% «sp_layer») = some (fn% «sp_layer») :=
  coreProgram_find?_at (j := idx% «sp_layer») rfl

theorem loop2_found : coreProgram.find? (fn_idx% «main_loop2») = some (fn% «main_loop2») :=
  coreProgram_find?_at (j := idx% «main_loop2») rfl

theorem loop3_found : coreProgram.find? (fn_idx% «main_loop3») = some (fn% «main_loop3») :=
  coreProgram_find?_at (j := idx% «main_loop3») rfl

theorem smOk_noPins (rd : Reader) : SmOk coreProgram rd noPins := fun _ _ _ _ _ h ↦ by cases h

theorem smOk_l3 (rd : Reader) : SmOk coreProgram rd l3Sm := by
  intro t args rets hv k hk w hw
  unfold l3Sm at hk
  split_ifs at hk with hn
  · exact paramPins_sound spLayer_found nPasses (smOk_noPins rd) hv hn k hk w hw
  · cases hk

variable {rd : Reader} {σ : Val} {bufs : List ℕ} {kids : List Tree} {args rets : List E}

/-- **`main_loop2`'s placed writes outside `xBad`** are at byte `0`, their second cells canonical slot tails. -/
theorem placed_loop2 (hv : (Tree.node (fn_idx% «main_loop2») σ bufs kids).Valid coreProgram rd args rets) :
    PlacedOk σ xBad ((Tree.node (fn_idx% «main_loop2») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := noPins) (rp0 := []) loop2_found nPasses (smOk_noPins rd) hv fun _ h ↦ by cases h).1

/-- **`main_loop3`'s placed writes outside `lBad`.** -/
theorem placed_loop3 (hv : (Tree.node (fn_idx% «main_loop3») σ bufs kids).Valid coreProgram rd args rets) :
    PlacedOk σ lBad ((Tree.node (fn_idx% «main_loop3») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := l3Rp) (rp0 := []) loop3_found nPasses (smOk_l3 rd) hv fun _ h ↦ by cases h).1

/-- **`main_loop3`'s calls of `sp_layer` return a canonical slot**: the second cell, outside `lBad`. -/
theorem calls_loop3 (hv : (Tree.node (fn_idx% «main_loop3») σ bufs kids).Valid coreProgram rd args rets) :
    CallOk σ l3Rp lBad ((Tree.node (fn_idx% «main_loop3») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := l3Rp) (rp0 := []) loop3_found nPasses (smOk_l3 rd) hv fun _ h ↦ by cases h).2

/-- **`sp_layer`'s placed writes outside `spBad`**, when its caller pins its returned leaf's second cell. -/
theorem placed_spLayer (hv : (Tree.node (fn_idx% «sp_layer») σ bufs kids).Valid coreProgram rd args rets)
    (hpre : SlotTail (rets.getD 1 0)) :
    PlacedOk σ spBad ((Tree.node (fn_idx% «sp_layer») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := noPins) (rp0 := spRet) spLayer_found nPasses (smOk_noPins rd) hv fun k hk w hw ↦ by
    simp only [spRet, List.mem_singleton] at hk
    subst hk
    simpa [List.getD_eq_getElem?_getD, hw] using hpre).1

/-! ## The bad values, by function -/

/-- `main_loop2`'s bad values' indices: the cells its placed writes land on that no check pins, the second cells of
`range_row`'s four unused outputs (`spare[1]`), the digest input's cells `dg[2]` and `dg[3]` (the root's bytes `8` to
`28`, written at byte `8`), and the one-time key's grid, `grid[0]` to `grid[96]` and `grid[97]` (its chains' last
steps, at bytes past the slot's start). -/
def xBadIdx : List ℕ :=
  [val% «main_loop2» "spare[1]@1", val% «main_loop2» "spare[1]@2", val% «main_loop2» "spare[1]@3",
    val% «main_loop2» "spare[1]@4", val% «main_loop2» "dg[2]", val% «main_loop2» "dg[3]"] ++
    (List.range 97).map (val% «main_loop2» "grid[0]" + ·) ++ [val% «main_loop2» "grid[97]"]

/-- `main_loop3`'s bad values' indices: the second cells of the four `range_row`s' unused outputs (`spare[1]`),
the digest input's cells `dg[2]`, `dg[3]` (the top root's node), the FORS key's stream (the FORS trees' roots) and
the slots `signed0` to `signed2` the hashes below a layer write, whose second cells `sp_layer` reads only through
a copy (`spPins` pins none of its arguments). -/
def lBadIdx : List ℕ :=
  [val% «main_loop3» "verify_lean_sphincs.spare[1]", val% «main_loop3» "spare[1]@2",
    val% «main_loop3» "spare[1]@3", val% «main_loop3» "spare[1]@4", val% «main_loop3» "dg[2]",
    val% «main_loop3» "dg[3]"] ++
    (List.range 18).map (val% «main_loop3» "rgrid[0]" + ·) ++
    [val% «main_loop3» "rgrid[18]", val% «main_loop3» "signed0[1]", val% «main_loop3» "signed1[1]",
      val% «main_loop3» "signed2[1]"]

/-- `sp_layer`'s bad values' indices: the one-time key's stream, the cells the chains' ends land on. -/
def spBadIdx : List ℕ := (List.range 47).map (val% «sp_layer» "grid[0]" + ·) ++ [val% «sp_layer» "grid[47]"]

/-- **The values whose placed writes are not fresh slots**, by function: the hinted grids and claim cells. -/
def badList (f : FnId) : List V :=
  if f = fn_idx% «main_loop2» then xBadIdx.map V.n
  else if f = fn_idx% «main_loop3» then lBadIdx.map V.n
  else if f = fn_idx% «sp_layer» then spBadIdx.map V.n
  else []

set_option maxRecDepth 100000 in
theorem xBad_sub : ∀ p ∈ xBad, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by decide +kernel

set_option maxRecDepth 100000 in
theorem lBad_sub : ∀ p ∈ lBad, p.2 = false ∧ p.1 ∈ lBadIdx.map V.n := by decide +kernel

set_option maxRecDepth 100000 in
theorem spBad_sub : ∀ p ∈ spBad, p.2 = false ∧ p.1 ∈ spBadIdx.map V.n := by decide +kernel

theorem not_bad {B : List Tag} {L : List V} (h : ∀ p ∈ B, p.2 = false ∧ p.1 ∈ L) {v : V} (hv : v ∉ L) (b : Bool) :
    (v, b) ∉ B := fun hm ↦ hv (h _ hm).2

theorem not_ret_bad {B : List Tag} {L : List V} (h : ∀ p ∈ B, p.2 = false ∧ p.1 ∈ L) (v : V) : (v, true) ∉ B :=
  fun hm ↦ by cases (h _ hm).1

/-- **`sp_layer` is called by `main_loop3` alone.** -/
def SpCallers : Prop :=
  ∀ g fn, coreProgram.find? g = some fn → fn_idx% «sp_layer» ∈ Memory.Stmt.blockCallees fn.body → g = fn_idx% «main_loop3»

set_option maxRecDepth 100000 in
theorem spCallers_check : (coreProgram.all fun fn ↦ fn.id == fn_idx% «main_loop3» ||
    !(Memory.Stmt.blockCallees fn.body).contains (fn_idx% «sp_layer»)) = true := by decide +kernel

/-- **`main_loop3` is `sp_layer`'s only caller.** -/
theorem spCallers_guest : SpCallers := by
  intro g fn hf hm
  unfold Program.find? at hf
  have hid : fn.id = g := by simpa using List.find?_some hf
  have h := List.all_eq_true.mp spCallers_check fn (List.mem_of_find?_eq_some hf)
  have hc : (Memory.Stmt.blockCallees fn.body).contains (fn_idx% «sp_layer») = true := by simp [hm]
  rw [hc, Bool.not_true, Bool.or_false, beq_iff_eq] at h
  rw [← hid, h]

theorem mem_events_of_calls {es : List Ev} {c : Call} (h : c ∈ calls es) (ht : c.taken = true) :
    Ev.call c.f c.args c.rets ∈ es := by
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp h
  cases e with
  | call f args rets => simp only [Ev.call?, Option.some.injEq] at hc; subst hc; exact he
  | skip f args => simp only [Ev.call?, Option.some.injEq] at hc; subst hc; cases ht
  | _ => cases hc

/-- **A placed write of an instance of a signature function outside its bad values** is at byte `0`, its second
cell a canonical slot tail, its cell in the frame's `2^30` words: on every instance of a valid tree of `main`. -/
theorem placedZero_insts {t : Tree} (hv : t.Valid coreProgram rd [] []) (hm : t.name = fn_idx% «main»)
    (hcall : SpCallers) (fs : FnId → ℕ) (H : Inst → ℕ → E × E) (p : ℕ × ℕ) (hdr : E × E) :
    ∀ I ∈ t.insts fs coreProgram.loop H p hdr, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
      f = fn_idx% «main_loop2» ∨ f = fn_idx% «main_loop3» ∨ f = fn_idx% «sp_layer» →
      ∀ ins outs fl c, Ev.atom (.keccak ins outs fl) ∈ I.t.events coreProgram → fl.place = some c →
        ∀ k (hk : k < outs.length), outs[k] ∉ badList f →
          c.val = 0 ∧ (k = 1 → SlotTail (σ outs[k])) ∧ outs[k].idx < 2 ^ 30 := by
  intro I hI f σ bufs kids hIt hf ins outs fl c hmem hpl k hk hnb
  unfold SpCallers at hcall
  have hfar : farBound = 2 ^ 30 := rfl
  rw [← hfar]
  have hok := insts_good t p hdr hv I hI
  rcases hok with ⟨a, r, hval⟩ | ⟨_, _, hph⟩
  swap
  · rw [hIt] at hph; cases hph
  rw [hIt] at hval hmem
  have hget : outs[k]? = some outs[k] := List.getElem?_eq_getElem hk
  rcases hf with rfl | rfl | rfl
  · exact placed_loop2 hval ins outs fl hmem c hpl k _ hget
      (not_bad xBad_sub (by simpa [badList] using hnb) false)
  · exact placed_loop3 hval ins outs fl hmem c hpl k _ hget
      (not_bad lBad_sub (by simpa [badList] using hnb) false)
  · have hnb' : outs[k] ∉ spBadIdx.map V.n := by simpa [badList] using hnb
    rcases insts_parent t p hdr hv I hI ⟨_, σ, bufs, kids, hIt⟩ with he | hpar
    · rw [hIt] at he
      rw [← he] at hm
      simp [Tree.name] at hm
    obtain ⟨J, hJ, g, σ', bufs', kids', args', rets', hJt, hJv, c0, hc0, ht, hname, hIv⟩ := hpar
    rw [hIt] at hname hIv
    simp only [Tree.name] at hname
    rw [hJt] at hJv hc0
    have hg : g = fn_idx% «main_loop3» := by
      obtain ⟨fnJ, hfJ, -, es, vs, hw, -⟩ := hJv
      refine hcall g fnJ hfJ ?_
      rw [events_node hfJ hw] at hc0
      have := walk_callees (σ := σ') fnJ.body (c := c0) (by rw [hw]; exact hc0)
      rw [← hname] at this
      exact this
    subst hg
    have hcl := calls_loop3 hJv c0.f c0.args c0.rets (mem_events_of_calls hc0 ht)
    refine placed_spLayer hIv ?_ ins outs fl hmem c hpl k _ hget (not_bad spBad_sub hnb' false)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h1 : c0.rets[1]? with
    | none => exact slotTail_zero
    | some v =>
      exact hcl 1 (by rw [← hname]; simp [l3Rp, spRet]) v h1 (not_ret_bad lBad_sub v)

end

end LeanVM.Guest.B1.Sig.PlacedZero
