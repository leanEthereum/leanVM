module

public import ProverAsm.Bus.X64.Sort.SmallP.Merge

/-!
# `small_sort_general<(usize, Placement)>`: the merge's end

`od_step`: after `h` steps from each end, for an odd length the front's next element (the left run's when it is not
spent, `odd_next`) is the output's middle; the ends meet (`meet`), so the check that they did passes, the panic is
ruled out, and the slice holds the merge's output, a sorted permutation of the elements (`out_perm`, `out_sorted`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The ends' check, as the code computes it -/

theorem low8_replaceLow (x : BitVec 64) (y : BitVec 8) : low .W8 (x.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  change (decide (i < 8) && (decide (i < 64) && ((x.drop 8) ++ y).getLsbD i)) = _
  rw [BitVec.getLsbD_append]
  simp [hi8, show i < 64 by omega]

section
variable [Kraken.Labels] {E : Env}

/-- `setne` into a byte, then `test`: the condition. -/
theorem ev_testc (x : Sym) (c : SBool) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))
      (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))) (.lit 0)).eval E = !c.eval E := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 (x.eval E)
    (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low8_replaceLow]
  cases c.eval E <;> decide

/-- A byte set to `1`, then `test`: not zero. -/
theorem ev_test1 (x : Sym) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 x (.lit 1)) (.bin .merge .W8 x (.lit 1))) (.lit 0)).eval E =
      false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1))
    (BinOp.apply .merge .W8 (x.eval E) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = _
  simp only [BinOp.apply, CmpOp.apply, low8_replaceLow]
  decide

/-- The length's parity, as `test $1`. -/
theorem ev_odd {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var 4) (.lit 1)) (.lit 0)).eval E = decide (n % 2 = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.vars 4) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
  rw [h4]
  simp only [BinOp.apply, CmpOp.apply, low, ext]
  by_cases h : n % 2 = 0
  · rw [decide_eq_true h]
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits] at this
    rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod] at this
    omega

end

/-! ## The merge's output -/

/-- **The output is a sorted permutation of the elements**, when the halves are sorted permutations of theirs. -/
theorem out_sorted_perm {xs W : List T} (hWl : W.length = xs.length) (hWlp : (W.take (hl xs)).Perm (srcL xs))
    (hWls : (W.take (hl xs)).Pairwise Le) (hWrp : (W.drop (hl xs)).Perm (srcR xs))
    (hWrs : (W.drop (hl xs)).Pairwise Le) :
    (out tripleKey.key W (hl xs)).Perm xs ∧ (out tripleKey.key W (hl xs)).Pairwise Le := by
  have hh : hl xs ≤ W.length := by rw [hWl]; exact Nat.div_le_self _ _
  refine ⟨(out_perm _ hh).trans ?_, out_sorted _ hh hWls hWrs⟩
  exact (List.Perm.of_eq (List.take_append_drop (hl xs) W).symm).trans
    ((hWlp.append hWrp).trans (List.Perm.of_eq (List.take_append_drop (hl xs) xs)))

/-- **The ends after `h` steps**: for an even length they met; for an odd one, one element is left, the left run's
when it is not spent, and after it they meet. -/
theorem od_lists {xs W V : List T} {a b p q : Nat} (hWl : W.length = xs.length) (h1 : 1 ≤ hl xs)
    (hE : a ≤ hl xs ∧ p ≤ hl xs ∧ b ≤ xs.length - hl xs ∧ q ≤ xs.length - hl xs ∧
      (mT tripleKey.key W (hl xs)).drop (hl xs) =
        ((lT (hl xs)).drop a).merge ((rT (hl xs) xs.length).drop b) (tle tripleKey.key W) ∧
      (mT tripleKey.key W (hl xs)).take (xs.length - hl xs) =
        ((lT (hl xs)).take p).merge ((rT (hl xs) xs.length).take q) (tle tripleKey.key W) ∧
      V.length = xs.length ∧ V.take (hl xs) = (out tripleKey.key W (hl xs)).take (hl xs) ∧
      V.drop (xs.length - hl xs) = (out tripleKey.key W (hl xs)).drop (xs.length - hl xs)) :
    a + b = hl xs ∧ p + q = xs.length - hl xs ∧
      (xs.length % 2 = 0 → p = a ∧ q = b ∧ V = out tripleKey.key W (hl xs)) ∧
      (xs.length % 2 = 1 → (if a < p then p = a + 1 ∧ q = b else p = a ∧ q = b + 1) ∧
        (if a < p then a < hl xs else hl xs + b < xs.length) ∧
        V.set (hl xs) (W.getD (if a < p then a else hl xs + b) default) = out tripleKey.key W (hl xs)) := by
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨ha, hp, hb, hq, hD, hT, hVl, hVt, hVd⟩ := hE
  rw [← hWl] at hD hT hb hq hVd hVl
  have hmL := mT_length tripleKey.key (L := W) (h := hl xs) (by omega)
  have hoL : (out tripleKey.key W (hl xs)).length = W.length := by rw [out, List.length_map, hmL]
  obtain ⟨hab, hpq⟩ := ends_counts _ (by omega) (by omega) ha hb hp hq hD hT
  refine ⟨hab, by omega, fun he => ?_, fun ho => ?_⟩
  · rw [show W.length - hl xs = hl xs by omega] at hT hVd
    have := meet tripleKey.key hD hT ha hp
    exact ⟨this, by omega, eq_of_ends (k := hl xs) hVt (by rw [hVd])⟩
  · rw [show W.length - hl xs = hl xs + 1 by omega] at hT hVd
    have hc := count_between tripleKey.key (i := hl xs) (j := hl xs + 1) (by omega) hD hT ha hp
    have hle : (((mT tripleKey.key W (hl xs)).drop (hl xs)).take (hl xs + 1 - hl xs)).countP
        (fun x => decide (x < hl xs)) ≤ 1 :=
      (List.countP_le_length).trans (by simp only [List.length_take]; omega)
    obtain ⟨h1', h2'⟩ := odd_next tripleKey.key hD hT ha hp (by omega)
    have hk : hl xs < (mT tripleKey.key W (hl xs)).length := by omega
    have hx : (out tripleKey.key W (hl xs)).getD (hl xs) default =
        W.getD (if a < p then a else hl xs + b) default := by
      rw [out_getD _ hk]
      by_cases hap : a < p
      · rw [(h1' hap).2.1]; simp only [hap, ↓reduceIte]
      · rw [(h2' hap).2.1]; simp only [hap, ↓reduceIte]
    refine ⟨?_, ?_, eq_of_ends (k := hl xs + 1)
      (set_front (by rw [hVl, hoL]) (by omega) hVt hx) ?_⟩
    · by_cases hap : a < p
      · simp only [hap, ↓reduceIte]; omega
      · simp only [hap, ↓reduceIte]; omega
    · by_cases hap : a < p
      · simp only [hap, ↓reduceIte]; exact (h1' hap).1
      · simp only [hap, ↓reduceIte]; have := (h2' hap).1; omega
    · rw [drop_set_lt (by omega), hVd]

/-! ## The step -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **From the merge's end**: the odd element, the ends' check, the return with the slice sorted. -/
theorem od_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 od (POd rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 11 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, h1, W, a, b, p, q, V, ⟨hWl, hWlp, hWls, hWrp, hWrs, hW⟩, hE, g38, g37, g40, g39, g41⟩ :=
    hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨hS0, -⟩ := stack_bounds hpre.1
  have hV := hE.2.2.2.2.2.2.2.2.2
  obtain ⟨hab, hpq, hev, hodd⟩ := od_lists hWl h1 (by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := hE
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩)
  have ha := hE.1
  have hpp := hE.2.1
  have hb := hE.2.2.1
  have hq := hE.2.2.2.1
  have hVl := hE.2.2.2.2.2.2.1
  obtain ⟨hop, hos⟩ := out_sorted_perm hWl hWlp hWls hWrp hWrs
  -- the cut's regions and values
  let E := od.envAt k g st.data
  have hR : ∀ r, E.regions[r]? = (od.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) := Cut.regions_get od.toCut g
  have r1 : E.regions[1]? = some (el (sp m0) a, 24) := by rw [hR]; show some (g 38, 24) = _; rw [g38]
  have r2 : E.regions[2]? = some (el (sp m0) (hl xs + b), 24) := by rw [hR]; show some (g 37, 24) = _; rw [g37]
  have r3 : E.regions[3]? = some (el (reg m0 .rdi) (hl xs), 24) := by rw [hR]; show some (g 41, 24) = _; rw [g41]
  have hr4 : E.vars 4 = BitVec.ofNat 64 xs.length := (fixed45 hpre hA).1
  have v38 : (Sym.var 38).eval E = el (sp m0) a := g38
  have v37 : (Sym.var 37).eval E = el (sp m0) (hl xs + b) := g37
  have lend : (Sym.bin .add .W64 (.lit 24) (.var 40)).eval E = el (sp m0) p := by
    rw [ev_add, ev_lit, ev_var, BitVec.add_comm]; exact g40
  have rend : (Sym.bin .add .W64 (.lit 24) (.var 39)).eval E = el (sp m0) (hl xs + q) := by
    rw [ev_add, ev_lit, ev_var, BitVec.add_comm]; exact g39
  have hsl : ∀ {i j : Nat}, i ≤ 47 → j ≤ 47 → (el (sp m0) i = el (sp m0) j ↔ i = j) := fun hi hj => by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [el_sp_toNat hpre hSt (by omega), el_sp_toNat hpre hSt (by omega)] at this
      omega
    · rintro rfl; rfl
  have hcO : (SBool.cmp .ult .W64 (.var 38) (.bin .add .W64 (.lit 24) (.var 40))).eval E = decide (a < p) := by
    rw [ev_ult, v38, lend, el_sp_toNat hpre hSt (by omega), el_sp_toNat hpre hSt (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have nl : (Sym.ite (.cmp .ult .W64 (.var 38) (.bin .add .W64 (.lit 24) (.var 40)))
      (.bin .add .W64 (.var 38) (.lit 24)) (.var 38)).eval E = el (sp m0) (if a < p then a + 1 else a) := by
    rw [ev_ite, hcO, ev_add, ev_lit, v38]
    by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [el_succ]
  have nr : (Sym.ite (.not (.cmp .ult .W64 (.var 38) (.bin .add .W64 (.lit 24) (.var 40))))
      (.bin .add .W64 (.var 37) (.lit 24)) (.var 37)).eval E =
        el (sp m0) (if a < p then hl xs + b else hl xs + b + 1) := by
    rw [ev_ite, ev_not, hcO, ev_add, ev_lit, v37]
    by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [el_succ]
  have hmo : (ProverAsm.Bus.X64.Sort.SmallP.cO).eval E = decide (a < p) := hcO
  -- the ends meet
  have meetO : xs.length % 2 = 1 →
      el (sp m0) (if a < p then a + 1 else a) = el (sp m0) p ∧
        el (sp m0) (if a < p then hl xs + b else hl xs + b + 1) = el (sp m0) (hl xs + q) := fun ho => by
    have := (hodd ho).1
    by_cases hap : a < p <;> simp only [hap, ↓reduceIte] at this ⊢ <;> constructor <;> congr 1 <;> omega
  have meetE : xs.length % 2 = 0 → el (sp m0) a = el (sp m0) p ∧ el (sp m0) (hl xs + b) = el (sp m0) (hl xs + q) :=
    fun he => by obtain ⟨e1, e2, -⟩ := hev he; rw [e1, e2]; exact ⟨rfl, rfl⟩
  -- the return
  have ret : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval E) → exitOk 40 od.toCut Sy (.var 16) (limR 3 0 24) = true →
      rt.Inv σ st'.data.dmem → EAt st'.data (reg m0 .rdi) (out tripleKey.key W (hl xs)) →
      Next k S rt σ xs m0 11 g st.data st' := by
    intro st' Sy hm hpc hok hinv' hv'
    obtain ⟨e1, e2, e3, e5⟩ := hA.exit hm hpc hok
    refine .inl (.inl ⟨e1, e2, post_of hpre.1 (show 40 ≤ S by omega) hA rfl rfl (lim := [(3, 0, 24)])
      (fun a h => rest_sl hpre r3 (by omega) h g) e3 ((Coarsen.df_leaf hm).trans hdf)
      (hA.kept.trans (hm.kept_ro hA.wf)) (e5.mono fun a h => h.imp_left fun h => ?_) hinv' hv' hop hos⟩)
    rcases inLim_append.mp h with h | h
    · exact inLim_append.mpr (.inl h)
    rcases inLim_append.mp h with h | h
    · exact inLim_append.mpr (.inl h)
    · exact inLim_append.mpr (.inr h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOd
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
  · -- odd, the right end missed: ruled out
    rw [ev_not, ev_odd hr4, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, nr, rend, (meetO (by omega)).2] at c1
    simp at c1
  · -- odd: the middle element, the return
    rw [ev_not, ev_odd hr4, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨-, hlt, hset⟩ := hodd (by omega)
    have hx : TripleAt E.mem0 (E.base (if cO.eval E then 1 else 2) + BitVec.ofNat 64 0)
        (W.getD (if a < p then a else hl xs + b) default) := by
      rw [hmo]
      by_cases hap : a < p <;> simp only [hap, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      · rw [Env.base_eq r1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, getD_eq (by omega)]
        exact hW _ (by omega)
      · rw [Env.base_eq r2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, getD_eq (by omega)]
        exact hW _ (by omega)
    have px := put_elem tripleAt_moves tripleAt_mapped hm r3 cOd1 (by omega)
      (fun w _ => by rw [Nat.zero_add]; exact ev_iteLoad cO 1 2 (8 * w)) hx
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at px
    obtain ⟨hinv', hv', -, -⟩ := leaf_two hpre hSt hA rfl hm r3 r3 wwOd1 hVl (by omega) (by omega) hinv hV px px
      (M := W) (by omega) hW
    rw [List.set_set, hset] at hv'
    exact .done _ (ret hm hpc okOdRet1 hinv' hv')
  · -- odd, the left end missed: ruled out
    rw [ev_test1] at c1
    cases c1
  · rw [ev_not, ev_odd hr4, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    rw [ev_eq, nl, lend, (meetO (by omega)).1] at c2
    simp at c2
  · rw [ev_test1] at c1
    cases c1
  · rw [ev_not, ev_odd hr4, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, ev_eq, v38, lend, (meetE c3).1] at c2
    simp at c2
  · rw [ev_not, ev_odd hr4, Bool.not_eq_false', decide_eq_true_eq] at c3
    rw [ev_not, ev_testc, Bool.not_not, ev_not, ev_eq, v37, rend, (meetE c3).2] at c1
    simp at c1
  · -- even: the return
    rw [ev_not, ev_odd hr4, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨-, -, hVo⟩ := hev c3
    obtain ⟨hinv', hv'⟩ := leaf_fr hpre.1 (show 40 ≤ S by omega) tripleAt_local hA rfl hm wwOd7 (by decide) hinv
      hVl hV
    rw [hVo] at hv'
    exact .done _ (ret hm hpc okOdRet7 hinv' hv')

end

end

end ProverAsm.Bus.X64.Sort.SmallP
