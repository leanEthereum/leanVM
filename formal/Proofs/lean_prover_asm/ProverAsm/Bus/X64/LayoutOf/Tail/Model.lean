module

public import ProverAsm.Bus.X64.LayoutOf.Tail.CutsD
public import ProverAsm.Bus.X64.LayoutOf.Tail.Env
public import ProverAsm.Bus.X64.LayoutOf.Tail.Kit
import ProverAsm.Heavy

/-!
# `layout_of`, the loop over the tables: what the model does in it

- `accD t`: `push`, `pull` and `count` after `t` tables, `accD_succ` one step and `accD_layout` the end;
- `cnt_image`: the slice of table `t` in the image has the columns `countColumnsRs`;
- `countTo`: `count_columns` in the form `CTo`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.CountColumns (CountColumnsSpec)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk heightsOf inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- The three lists of blocks. -/
abbrev Tri := List Block × List Block × List Block

/-- Table `t`'s height and rows. -/
def kaT (rows : Vector Nat 6) (t : Nat) : Nat := (heightsOf rows).getD t 0
def roT (rows : Vector Nat 6) (t : Nat) : Nat := rows.toList.getD t 0

/-- The read-count columns of table `t`, and their blocks. -/
def colsT (t : Nat) : List Nat := countColumnsRs.getD t []
def cntB (t ka ro c : Nat) : Block := ⟨ka, ro, [offsetCoord (baseT t) (.col c)]⟩

/-- One table of `layout_of`'s loop. -/
def stepD (rows : Vector Nat 6) (acc : Tri) (x : (List Nat × List (List Coord) × List (List Coord)) × Nat) : Tri :=
  (acc.1 ++ tabBlocks x.2 (kaT rows x.2) (roT rows x.2) x.1.2.1,
    acc.2.1 ++ tabBlocks x.2 (kaT rows x.2) (roT rows x.2) x.1.2.2,
    acc.2.2 ++ x.1.1.map (cntB x.2 (kaT rows x.2) (roT rows x.2)))

/-- **After `t` tables.** -/
def accD (rows : Vector Nat 6) (lb lm t : Nat) : Tri :=
  ((countColumnsRs.zip flushesRs).zipIdx.take t).foldl (stepD rows) (frameworkPush lb lm, frameworkPull lb lm, [])

end

public section

variable {rows : Vector Nat 6} {lb lm t : Nat}

theorem prs_flushes : prs = flushesRs := rfl

theorem flushes_len : flushesRs.length = 6 := prs_flushes ▸ prs_len

theorem accD_succ (ht : t < 6) : accD rows lb lm (t + 1) =
    ((accD rows lb lm t).1 ++ tabBlocks t (kaT rows t) (roT rows t) (flushesRs.getD t ([], [])).1,
      (accD rows lb lm t).2.1 ++ tabBlocks t (kaT rows t) (roT rows t) (flushesRs.getD t ([], [])).2,
      (accD rows lb lm t).2.2 ++ (colsT t).map (cntB t (kaT rows t) (roT rows t))) := by
  have h1 : t < countColumnsRs.length := ht
  have h2 : t < flushesRs.length := by rw [flushes_len]; exact ht
  have h0 : (countColumnsRs.zip flushesRs)[t]? = some (countColumnsRs[t], flushesRs[t]) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2⟩
  have h3 : (countColumnsRs.zip flushesRs).zipIdx[t]? = some ((countColumnsRs[t], flushesRs[t]), t) := by
    rw [List.getElem?_zipIdx, h0, Option.map_some, Nat.zero_add]
  unfold accD
  rw [List.take_add_one, h3, List.foldl_append]
  simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, stepD, colsT, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some]
  rfl

theorem getD_ofFn {l : List Nat} (h : l.length = 6) (t : Nat) :
    (Vector.ofFn fun t : Fin 6 ↦ l.getD t 0).toList.getD t 0 = l.getD t 0 := by
  congr 1
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **The end of the loop is the model's layout.** -/
theorem accD_layout (hr : (heightsOf rows).length = 6) : (layoutOf lb lm rows).push = (accD rows lb lm 6).1 ∧
    (layoutOf lb lm rows).pull = (accD rows lb lm 6).2.1 ∧ (layoutOf lb lm rows).count = (accD rows lb lm 6).2.2 := by
  have h6 : (countColumnsRs.zip flushesRs).zipIdx.take 6 = (countColumnsRs.zip flushesRs).zipIdx :=
    List.take_of_length_le (by rw [List.length_zipIdx, List.length_zip, flushes_len]; exact Nat.min_le_right _ _)
  have hs : stepD rows = fun (acc : Tri) (x : (List Nat × List (List Coord) × List (List Coord)) × Nat) ↦
      let base := globalColumnBases.getD x.2 0
      let block := fun coords : List Coord ↦
        ({ kappa := (Vector.ofFn fun t : Fin 6 ↦ (tableLogHeightsRs rows.toList).getD t 0).toList.getD x.2 0,
           rows := rows.toList.getD x.2 0, coords := coords.map (offsetCoord base) } : Block)
      (acc.1 ++ x.1.2.1.map block, acc.2.1 ++ x.1.2.2.map block,
        acc.2.2 ++ x.1.1.map fun c ↦ block [.col c]) := by
    funext acc x
    have := getD_ofFn hr x.2
    simp only [stepD, tabBlocks, kaT, roT, heightsOf] at this ⊢
    rw [this]
    rfl
  unfold accD
  rw [h6, hs]
  exact ⟨rfl, rfl, rfl⟩

theorem push_sum : (flushesRs.map (·.1.length)).sum ≤ 509 ∧ (flushesRs.map (·.2.length)).sum ≤ 509 := by decide +kernel

theorem accD_len : ∀ t ≤ 6, (accD rows lb lm t).1.length = 3 + ((flushesRs.take t).map (·.1.length)).sum ∧
    (accD rows lb lm t).2.1.length = 3 + ((flushesRs.take t).map (·.2.length)).sum ∧
    (accD rows lb lm t).2.2.length = ((countColumnsRs.take t).map List.length).sum
  | 0, _ => ⟨rfl, rfl, rfl⟩
  | t + 1, ht => by
    obtain ⟨h1, h2, h3⟩ := accD_len t (by omega)
    have l1 : t < countColumnsRs.length := ht
    have l2 : t < flushesRs.length := by rw [flushes_len]; exact ht
    rw [accD_succ ht]
    simp only [List.length_append, h1, h2, h3, tabBlocks, colsT, List.length_map, List.take_add_one,
      List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2, List.getD_eq_getElem?_getD, Option.getD_some,
      Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **Room**: at most 512 blocks in `push` and in `pull`, at most 49 in `count`. -/
theorem accD_room (ht : t < 6) :
    (accD rows lb lm t).1.length + (flushesRs.getD t ([], [])).1.length ≤ 512 ∧
      (accD rows lb lm t).2.1.length + (flushesRs.getD t ([], [])).2.length ≤ 512 ∧
      (accD rows lb lm t).2.2.length + (colsT t).length ≤ 49 := by
  obtain ⟨h1, h2, h3⟩ := accD_len (rows := rows) (lb := lb) (lm := lm) (t + 1) ht
  rw [accD_succ ht] at h1 h2 h3
  simp only [List.length_append, tabBlocks, List.length_map] at h1 h2 h3
  have key : ∀ (l : List Nat) n, (l.take n).sum ≤ l.sum := fun l n ↦ by
    have := congrArg List.sum (List.take_append_drop n l)
    rw [List.sum_append] at this
    omega
  have k1 := key (flushesRs.map (·.1.length)) (t + 1)
  have k2 := key (flushesRs.map (·.2.length)) (t + 1)
  have k3 := key (countColumnsRs.map List.length) (t + 1)
  rw [← List.map_take] at k1 k2 k3
  have k4 : (countColumnsRs.map List.length).sum = 49 := by decide +kernel
  have := push_sum
  omega

/-- The slice of table `t` in the image. -/
theorem cnt_image : ∀ t < 6, ((ccT t).2.1, EntryImage.usizes (colsT t)) ∈ EntryImage.layoutImage.tables ∧
    (colsT t).length = nT t ∧ (∀ c ∈ colsT t, c < 200) ∧ baseT t < 200 := by decide +kernel

/-- The slot 32 of table `t`'s vtable. -/
theorem vt_image : ∀ t < 6, (vtT t, 32, (ccT t).1) ∈ EntryImage.layoutImage.slots := by decide +kernel

theorem cc_mem : ∀ t < 6, ccT t ∈ CountColumns.countSlices := by decide +kernel

/-- The table of the bases. -/
theorem base_image : (".Lanon.fa7bb112913a791c48da4d7d7df50f96.222", EntryImage.usizes ((List.range 6).map baseT)) ∈
    EntryImage.layoutImage.tables := by decide +kernel

/-- **`count_columns`.** -/
theorem countTo [Host] {Stp : MachineState → Prop} {rt : Runtime} {S : Nat} (h : CountColumnsSpec)
    {x : Label × Label × Nat} (hx : x ∈ CountColumns.countSlices) :
    CTo Stp rt S x.1 (fun _ ↦ []) (fun _ ↦ []) [] (fun _ _ ↦ True) fun _ came m' ↦
      came = [] ∧ reg m' .rax = addrOf x.2.1 ∧ (reg m' .rdx).toNat = x.2.2 := by
  intro σ m ⟨hc, _⟩
  refine (h x hx S m hc.pre.1).mono fun st ⟨e1, e2, hs, hr, hd, ho, hdf⟩ ↦ .inl ⟨e1, e2, σ, [], ⟨?_, hs.1, ?_, ?_,
    ⟨σ.live, .rfl, .rfl⟩, fun _ hb ↦ nomatch hb⟩, rfl, hr, hd⟩
  · exact (ProverX64V3Clmul.KeccakGkr.Frame.of_writes hc.pre hs.2 ho fun a ↦
      ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch).mono (fun _ h ↦ .inl h) fun _ h ↦ h.elim
  · rw [hdf]
    exact hc.df
  · intro p hp hn
    rw [ho p fun h ↦ ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (ProverX64V3Clmul.KeccakGkr.stackOk_mapped hc.pre.1
      (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch h)) hn]
    exact hn

end

#guard_axioms accD_layout
#guard_axioms accD_room
#guard_axioms countTo

end ProverAsm.Bus.X64.LayoutOf.Tail
