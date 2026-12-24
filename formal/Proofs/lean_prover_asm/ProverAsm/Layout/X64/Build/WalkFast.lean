module

public import ProverAsm.Layout.X64.Build.D2Cuts
public import ProverAsm.Layout.X64.Build.WalkOk
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `split_stack`'s and D2's walk checks, and their forms for the kernel

`walkOkS` (S2's allocations), `walkOkB` (its placements) and `walkOkD` (D2) check every leaf of a cut's walk
(`leafOkS`, `leafOkB`, `leafOkD`). The kernel checks them (`decide +kernel`) in their fast forms `walkOkSF`,
`walkOkBF`, `walkOkDF`: each edge's words by `edgeOkF 93` (every edge ghost from 93 on), else by `edgeOk2`, a call
with no results by `callOkF 93`, else by `callOk2`, and
`walkOkS_of_F`, `walkOkB_of_F`, `walkOkD_of_F` give the checks back.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-! ## The checks -/

/-- The walk from `A` ends, every leaf an edge to `tgt` (a call's result ghost `res`), its writes in `A`'s dirty
ranges but the `Pool`'s (`limS2`). -/
def walkOkS (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) : Bool :=
  match run code jt cutsS2 A.i A.S with
  | some lv => lv.all (leafOkS A tgt res (limS2 A))
  | none => false

/-- The walk from `A` ends, every leaf an edge to `tgt` or a stop call, its writes in `limS2 A`. -/
def walkOkB (A : Cut2) (tgt : Nat → Option EdgeB) : Bool :=
  match run code jt cutsB A.i A.S with
  | some lv => lv.all (leafOkB A tgt (limS2 A))
  | none => false

/-- **A leaf of a walk from `A`**, `leafOkB`'s (writes in `A`'s dirty ranges, the `Pool` among them), or a `div` of
`divs2` by `65536` with RDX `0`, the walk going on from the state after it, its leaves `leafOkB`'s. -/
def leafOkD (A : Cut2) (tgt : Nat → Option EdgeB) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck i => divs2.contains i && lf.S.reg .rdx == some (.lit 0) && lf.S.reg .rcx == some (.lit 65536) &&
      match run code jt cutsD2 (i + 1) (afterDiv2 lf.S) with
      | some lv => lv.all (leafOkB A tgt A.dirty)
      | none => false
  | _ => leafOkB A tgt A.dirty lf

/-- The walk from `A` ends, every leaf an edge to `tgt` (`leafOkD`). -/
def walkOkD (A : Cut2) (tgt : Nat → Option EdgeB) : Bool :=
  match run code jt cutsD2 A.i A.S with
  | some lv => lv.all (leafOkD A tgt)
  | none => false

/-- **A call leaf `leafOkD` accepts** returns to the cut's `ret`. -/
theorem leafOkD_ret [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {A : Cut2} {tgt : Nat → Option EdgeB}
    {lf : Leaf} (h : leafOkD A tgt lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold leafOkD at h
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | stuck i => trivial
  | _ => exact leafOkB_ret h

/-! ## A family from its members -/

/-- No number is below `0`. -/
theorem all_lt_zero {P : Nat → Prop} : ∀ k < 0, P k := fun _ h => absurd h (Nat.not_lt_zero _)

/-- A family's checks below `n + 1` from those below `n` and the one at `n`, so that each is its own declaration. -/
theorem all_lt_succ {P : Nat → Prop} {n : Nat} (h : ∀ k < n, P k) (hn : P n) : ∀ k < n + 1, P k :=
  fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h k) fun e => e ▸ hn

/-- **A list's every entry passes `f`** from each index's. -/
theorem all_of_idx {α : Type} {f : α → Bool} {l : List α} (h : ∀ i < l.length, (l[i]?).all f = true) :
    l.all f = true :=
  List.all_eq_true.mpr fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i hi
    rwa [List.getElem?_eq_getElem hi, Option.all_some] at this

/-! ## The fast forms -/

/-- `leafOkS` with each edge by `edgeOkF 93` first. -/
def leafOkSF (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) (lim : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    if stopSites.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    match tgt i with
    | some B => (edgeOkF 93 (σOfX [] B lf.S) A B (pOf A B) lf.S lim ||
          edgeOk2 (σOfX [] B lf.S) A B (pOf A B) lf.S lim) &&
        (A.dirty ++ lim).all (covered (σOfX [] B lf.S) [] A B)
    | none => false
  | _ => leafOkS A tgt res lim lf

theorem leafOkS_of_F {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkSF A tgt res lim lf = true) : leafOkS A tgt res lim lf = true := by
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | «at» i =>
    unfold leafOkSF at h
    unfold leafOkS
    simp only at h ⊢
    split at h
    · rename_i hs
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · rename_i hs
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      split at h
      · rename_i B hB
        rw [hB]
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
        exact ⟨h.1.elim edgeOk2_of_edgeOkF id, h.2⟩
      · cases h
  | _ => exact h

/-- `walkOkS` with the leaves by `leafOkSF`. -/
def walkOkSF (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) : Bool :=
  match run code jt cutsS2 A.i A.S with
  | some lv => lv.all (leafOkSF A tgt res (limS2 A))
  | none => false

theorem walkOkS_of_F {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} (h : walkOkSF A tgt res = true) :
    walkOkS A tgt res = true := by
  unfold walkOkSF at h
  unfold walkOkS
  split at h
  · rename_i lv _
    exact List.all_eq_true.mpr fun lf hl => leafOkS_of_F (List.all_eq_true.mp h lf hl)
  · cases h

/-- `cwordOk2` for a call with no results, its kept words by `wordOkF`. -/
def cwordOkF (k0 : Nat) (σ : List (Nat × Sym)) (A B : Cut) (S : SState) (clim : List (Nat × Nat × Nat)) (p : Nat)
    (w : Write) : Bool :=
  (decide (w.r < p) && decide (w.off + w.n ≤ sizeAt B w.r) && wordOkF k0 σ A B S w &&
    match rmap σ [] A B w.r with
    | some r' => avoid A r' w.off (w.off + w.n) clim
    | none => false) ||
  (decide (p ≤ w.r) && copyWord σ [] A B S [] w) || resWord σ [] [] [] A B p w

/-- `callOk2` for a call with no results and no copies, its kept words by `cwordOkF`, `σ`'s ghosts all from
`k0 ≥ 18`. -/
def callOkF (k0 : Nat) (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim clim : List (Nat × Nat × Nat)) : Bool :=
  (Nat.ble 18 k0 && σ.all (fun q => Nat.ble k0 q.1)) &&
    B.regs.all (cregOk2 σ [] [] A.toCut B.toCut S) && B.vregs.isEmpty &&
    B.words.all (cwordOkF k0 σ A.toCut B.toCut S clim p) &&
    inherits σ [] A.toCut B.toCut p && roOk σ [] A.toCut B.toCut p && writesWithin S lim &&
    bornOk σ [] A B p && labelsOk σ [] A B && newDirty B p && newRw B p

theorem cwordOk2_of_F {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut} {S : SState} {clim : List (Nat × Nat × Nat)}
    {p : Nat} (hk : σ.all (fun q => Nat.ble k0 q.1) = true) {w : Write} (h : cwordOkF k0 σ A B S clim p w = true) :
    cwordOk2 σ [] [] A B S clim [] p w = true := by
  unfold cwordOkF at h
  unfold cwordOk2
  simp only [exOf, List.map_nil, List.append_nil, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with (⟨⟨⟨ha, hb⟩, hc⟩, hm⟩ | h) | h
  · exact Or.inl (Or.inl ⟨⟨⟨ha, hb⟩, wordOk_of_wordOkF hk hc⟩, hm⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **The fast call check implies `callOk2`** (no results, no copies). -/
theorem callOk2_of_F {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim clim : List (Nat × Nat × Nat)} (h : callOkF k0 σ A B p S lim clim = true) :
    callOk2 σ [] [] A B p S lim clim [] = true := by
  unfold callOkF at h
  unfold callOk2
  simp only [exOf, List.map_nil, List.append_nil, List.all_nil, Bool.and_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h18, hk⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨List.all_eq_true.mpr fun q hq => ?_, h2⟩, h3⟩,
    List.all_eq_true.mpr fun w hw => cwordOk2_of_F hk (List.all_eq_true.mp h4 w hw)⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩,
    h10⟩, h11⟩
  have := List.all_eq_true.mp hk q hq
  simp only [Nat.ble_eq] at h18 this
  simpa using (by omega : 18 ≤ q.1)

/-- `callOkB` with the call by `callOkF 93` first when it has no results. -/
def callOkBF (A : Cut2) (tgt : Nat → Option EdgeB) (lim : List (Nat × Nat × Nat)) (l : Label) (r : Nat) (S : SState) :
    Bool :=
  r == A.ret && match tgt r with
    | some e => e.call == some l &&
        let σ := σB e S
        let ex := exOf e.res e.resM
        let p := pB σ ex A e.B
        ((e.res.isEmpty && e.resM.isEmpty && callOkF 93 σ A e.B p S lim e.clim) ||
            callOk2 σ e.res e.resM A e.B p S lim e.clim []) &&
          (covL A p (A.dirty ++ e.clim)).all (covered σ ex A e.B)
    | none => false

theorem callOkB_of_F {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {l : Label} {r : Nat}
    {S : SState} (h : callOkBF A tgt lim l r S = true) : callOkB A tgt lim l r S = true := by
  unfold callOkBF at h
  unfold callOkB
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  split at h2
  · rename_i e he
    rw [he]
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h2 ⊢
    refine ⟨h2.1, ?_, h2.2.2⟩
    rcases h2.2.1 with ⟨⟨hr, hm⟩, hf⟩ | hc
    · rw [hr, hm] at hf ⊢
      exact callOk2_of_F hf
    · exact hc
  · cases h2

/-- `leafOkB` with each edge by `edgeOkF 93` first, each call with no results by `callOkF 93` first. -/
def leafOkBF (A : Cut2) (tgt : Nat → Option EdgeB) (lim : List (Nat × Nat × Nat)) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i =>
    if stopSites.contains i then lf.S.reg .rsp == some (.ptr 0 8) else
    match tgt i with
    | some e =>
        let σ := σB e lf.S
        let p := pB σ [] A e.B
        (edgeOkF 93 σ A e.B p lf.S lim || edgeOk2 σ A e.B p lf.S lim) &&
          (covL A p A.dirty).all (covered σ [] A e.B)
    | none => false
  | .call l r => callOkBF A tgt lim l r lf.S
  | .callAt (.label l) r => callOkBF A tgt lim l r lf.S
  | _ => leafOkB A tgt lim lf

theorem leafOkB_of_F {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkBF A tgt lim lf = true) : leafOkB A tgt lim lf = true := by
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | «at» i =>
    unfold leafOkBF at h
    unfold leafOkB
    simp only at h ⊢
    split at h
    · rename_i hs
      rwa [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · rename_i hs
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      split at h
      · rename_i e he
        rw [he]
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
        exact ⟨h.1.elim edgeOk2_of_edgeOkF id, h.2⟩
      · cases h
  | call l r => exact callOkB_of_F h
  | callAt t r =>
    cases t with
    | label l => exact callOkB_of_F h
    | _ => exact h
  | _ => exact h

/-- `walkOkB` with the leaves by `leafOkBF`. -/
def walkOkBF (A : Cut2) (tgt : Nat → Option EdgeB) : Bool :=
  match run code jt cutsB A.i A.S with
  | some lv => lv.all (leafOkBF A tgt (limS2 A))
  | none => false

/-- **`walkOkBF` leaf by leaf**: each of the walk's leaves passes `leafOkBF`, one check an index. -/
theorem walkOkBF_of_idx {A : Cut2} {tgt : Nat → Option EdgeB} {lv : List Leaf}
    (hw : run code jt cutsB A.i A.S = some lv)
    (h : ∀ i < lv.length, (lv[i]?).all (leafOkBF A tgt (limS2 A)) = true) :
    walkOkBF A tgt = true := by
  unfold walkOkBF
  rw [hw]
  exact all_of_idx h

theorem walkOkB_of_F {A : Cut2} {tgt : Nat → Option EdgeB} (h : walkOkBF A tgt = true) : walkOkB A tgt = true := by
  unfold walkOkBF at h
  unfold walkOkB
  split at h
  · rename_i lv _
    exact List.all_eq_true.mpr fun lf hl => leafOkB_of_F (List.all_eq_true.mp h lf hl)
  · cases h

/-- `leafOkD` with the leaves by `leafOkBF`. -/
def leafOkDF (A : Cut2) (tgt : Nat → Option EdgeB) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck i => divs2.contains i && lf.S.reg .rdx == some (.lit 0) && lf.S.reg .rcx == some (.lit 65536) &&
      match run code jt cutsD2 (i + 1) (afterDiv2 lf.S) with
      | some lv => lv.all (leafOkBF A tgt A.dirty)
      | none => false
  | _ => leafOkBF A tgt A.dirty lf

theorem leafOkD_of_F {A : Cut2} {tgt : Nat → Option EdgeB} {lf : Leaf} (h : leafOkDF A tgt lf = true) :
    leafOkD A tgt lf = true := by
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | stuck i =>
    unfold leafOkDF at h
    unfold leafOkD
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · rename_i lv _
      exact List.all_eq_true.mpr fun lf hl => leafOkB_of_F (List.all_eq_true.mp h2 lf hl)
    · cases h2
  | _ =>
    simp only [leafOkDF] at h
    simp only [leafOkD]
    exact leafOkB_of_F h

/-- `walkOkD` with the leaves by `leafOkDF`. -/
def walkOkDF (A : Cut2) (tgt : Nat → Option EdgeB) : Bool :=
  match run code jt cutsD2 A.i A.S with
  | some lv => lv.all (leafOkDF A tgt)
  | none => false

theorem walkOkD_of_F {A : Cut2} {tgt : Nat → Option EdgeB} (h : walkOkDF A tgt = true) : walkOkD A tgt = true := by
  unfold walkOkDF at h
  unfold walkOkD
  split at h
  · rename_i lv _
    exact List.all_eq_true.mpr fun lf hl => leafOkD_of_F (List.all_eq_true.mp h lf hl)
  · cases h

end

end ProverAsm.Layout.X64.Build
