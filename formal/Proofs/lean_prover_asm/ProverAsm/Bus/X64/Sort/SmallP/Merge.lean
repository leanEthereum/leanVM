module

public import ProverAsm.Bus.X64.Sort.SmallP.Mid

/-!
# `small_sort_general<(usize, Placement)>`: the merge's loop

`mg_step`: one step of `bidirectional_merge` from each end: the fronts' smaller (the left one's on a tie) to the
output's front, the backs' larger (the right one's on a tie) to its back (`front_step`, `back_step` on the merge of
the halves' tags); then the loop again, or its end `od` after `h` steps.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

/-- The right back's step: `0` when it is taken from the left back, else one element back. -/
theorem ev_backR (c : SBool) :
    (x8 (x3 (.bin .add .W64 (.lit (2 ^ 64 - 1)) (bit1 c)))).eval E =
      if c.eval E then 0#64 else BitVec.ofNat 64 (2 ^ 64 - 24) := by
  show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 1))
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .mul .W64
    (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 1)) (if c.eval E = true then BitVec.ofNat 64 1 else
    BitVec.ofNat 64 0)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
  cases c.eval E <;> decide

/-- The left back's step: one element back when it is taken, else `0`. -/
theorem ev_backL (c : SBool) :
    (x8 (x3 (.bin .sub .W64 (.lit 0) (bit1 c)))).eval E =
      if c.eval E then BitVec.ofNat 64 (2 ^ 64 - 24) else 0#64 := by
  show BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 0)
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.apply .mul .W64
    (BinOp.apply .sub .W64 (BitVec.ofNat 64 0) (if c.eval E = true then BitVec.ofNat 64 1 else
    BitVec.ofNat 64 0)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) = _
  cases c.eval E <;> decide

theorem ev_ite (c : SBool) (x y : Sym) : (Sym.ite c x y).eval E = if c.eval E then x.eval E else y.eval E := rfl

/-- A count less one. -/
theorem ev_dec {x : Sym} {v : Nat} (hx : x.eval E = BitVec.ofNat 64 v) (h1 : 1 ≤ v) (hv : v < 2 ^ 64) :
    (Sym.bin .sub .W64 x (.lit 1)).eval E = BitVec.ofNat 64 (v - 1) := by
  rw [ev_sub, hx, ev_lit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show v - 1 < 2 ^ 64 by omega)]
  omega

end

/-- An element `24` bytes on, as a ghost plus `24`. -/
theorem el_succ' (b : BitVec 64) (j : Nat) : BitVec.ofNat 64 24 + el b j = el b (j + 1) := by
  rw [BitVec.add_comm, el_succ]

/-! ## The merge's leaf -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **A leaf that writes two elements of the slice**: regions `r1`, `r2` at its elements `k1`, `k2`, its range
`[0, 24)` of each: the runtime kept, the slice the two set, the scratch kept. -/
theorem leaf_two (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtP k S xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data) {r1 r2 k1 k2 : Nat}
    (hr1 : (A.envAt k g st.data).regions[r1]? = some (el (reg m0 .rdi) k1, 24))
    (hr2 : (A.envAt k g st.data).regions[r2]? = some (el (reg m0 .rdi) k2, 24))
    (hw : writesWithin Sy (frD ++ [(r1, 0, 24), (r2, 0, 24)]) = true) {V : List T}
    (hVl : V.length = xs.length) (hk1 : k1 < xs.length) (hk2 : k2 < xs.length) (hinv : rt.Inv σ st.data.dmem)
    (hv : EAt st.data (reg m0 .rdi) V) {x1 x2 : T}
    (hx1 : TripleAt st'.data.dmem (el (reg m0 .rdi) k1) x1) (hx2 : TripleAt st'.data.dmem (el (reg m0 .rdi) k2) x2)
    {M : List T} (hM : 24 * M.length ≤ 1152) (hsc : EAt st.data (sp m0) M) :
    rt.Inv σ st'.data.dmem ∧ EAt st'.data (reg m0 .rdi) ((V.set k1 x1).set k2 x2) ∧ EAt st'.data (sp m0) M ∧
      ∀ a, InLim (A.envAt k g st.data) [(r1, 0, 24), (r2, 0, 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre.1
  have hend := slice_end hpre.1
  have h0 := env0 hA hA0 (d := st.data)
  have hso := hm.sameOutside_within hA.wf hw
  have hoff := (slice_facts hpre.1).1
  -- where a written byte lies
  have hwhere : ∀ a, InLim (A.envAt k g st.data) (frD ++ [(r1, 0, 24), (r2, 0, 24)]) a →
      ((rspOf m0).toNat - 40 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
        ∃ j, (j = k1 ∨ j = k2) ∧ ∃ t < 24, a = reg m0 .rdi + BitVec.ofNat 64 (24 * j + t) := by
    intro a ⟨q, hq, b, n, hb, h1, h2⟩
    simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [rsp_sub (by omega)] at h1 h2
      simp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
    · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [el_v_toNat hpre (by omega)] at h1 h2
      refine .inr ⟨k1, .inl rfl, a.toNat - (reg m0 .rdi).toNat - 24 * k1, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [el_v_toNat hpre (by omega)] at h1 h2
      refine .inr ⟨k2, .inr rfl, a.toNat - (reg m0 .rdi).toNat - 24 * k2, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hinv' : rt.Inv σ st'.data.dmem := rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => by
    rcases hwhere a ha with ⟨h1, h2⟩ | ⟨j, hj, t, ht, rfl⟩
    · exact frame_not_own hpre.1 (show 40 ≤ S by omega) h1 h2 ho
    · exact slice_not_own hpre.1 (i := 24 * j + t) (by rcases hj with rfl | rfl <;> omega) ho
  refine ⟨hinv', fun i hi => ?_, ElemsAt.of_eq tripleAt_local hsc fun j hj => hso _ fun ha => ?_,
    fun a ⟨q, hq, h⟩ => .inr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact rest_sl hpre hr1 (by omega) ⟨_, List.mem_singleton_self _, h⟩ g
      · exact rest_sl hpre hr2 (by omega) ⟨_, List.mem_singleton_self _, h⟩ g)⟩
  · -- the slice
    simp only [List.length_set] at hi
    by_cases h2 : i = k2
    · subst h2
      rw [List.getElem_set_self]
      exact hx2
    rw [List.getElem_set_ne (Ne.symm h2)]
    by_cases h1 : i = k1
    · subst h1
      rw [List.getElem_set_self]
      exact hx1
    rw [List.getElem_set_ne (Ne.symm h1)]
    refine tripleAt_local _ _ _ _ (hv i (by rw [hVl]; omega)) fun t ht => ?_
    rw [off, addr_add]
    refine hso _ fun ha => ?_
    rcases hwhere _ ha with ⟨h3, h4⟩ | ⟨j, hj, t', ht', he⟩
    · exact (off_frame hpre.1 (show 40 ≤ S by omega) hoff (i := 24 * i + t) (by omega)).1
        (by rw [← addr_add] at h3 h4 ⊢; exact ⟨h3, h4⟩)
    · have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rcases hj with rfl | rfl <;> omega)] at this
      rcases hj with rfl | rfl <;> omega
  · -- the scratch
    rcases hwhere _ ha with ⟨h3, h4⟩ | ⟨i, hi, t, ht, he⟩
    · rw [sp_add_toNat hpre hSt (by omega), sp_toNat (by omega)] at h3
      omega
    · have hout : Out S 40 m0 (sp m0 + BitVec.ofNat 64 j) :=
        out_of_sp hpre hSt (by rw [sp_add_toNat hpre hSt (by omega)]; omega)
          (by rw [sp_add_toNat hpre hSt (by omega)]; omega)
      rw [he] at hout
      exact (off_frame hpre.1 (show 40 ≤ S by omega) hoff (i := 24 * i + t)
        (by rcases hi with rfl | rfl <;> omega)).2 hout

omit [Host] in
/-- A comparison of two scratch elements' keys. -/
theorem c_sc [Kraken.Labels] {E : Env} {W : List T} (hW : ElemsAt TripleAt 24 E.mem0 (sp m0) W) {r1 r2 i j : Nat}
    (h1 : E.regions[r1]? = some (el (sp m0) i, 24)) (h2 : E.regions[r2]? = some (el (sp m0) j, 24))
    (hi : i < W.length) (hj : j < W.length) :
    (SBool.cmp .ult .W64 (.load r1 16 8) (.load r2 16 8)).eval E =
      !tle tripleKey.key W j i := by
  rw [ev_ultN (x := (W.getD i default).2.2) (y := (W.getD j default).2.2)
    (by rw [ev_load, load_key (K := tripleKey) h1 hW hi (by rw [addr_add]), kb_eq])
    (by rw [ev_load, load_key (K := tripleKey) h2 hW hj (by rw [addr_add]), kb_eq])
    (kw_lt (K := tripleKey) hW hi) (kw_lt (K := tripleKey) hW hj)]
  show _ = !decide ((W.getD j default).2.2 ≤ (W.getD i default).2.2)
  generalize (W.getD i default).2.2 = X
  generalize (W.getD j default).2.2 = Y
  by_cases h : X < Y
  · rw [decide_eq_true h, decide_eq_false (Nat.not_le.mpr h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (Nat.not_lt.mp h)]; rfl

/-- **From the merge's loop**: one step from each end, then the loop again, or after `h` steps its end. -/
theorem mg_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 mg (PMg rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 10 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, W, kk, a, b, p, q, V, ⟨hWl, hWlp, hWls, hWrp, hWrs, hW⟩, hkh,
    ⟨ha, hpp, hb, hq, hD, hT, hVl, hVt, hVd, hV⟩, g31, g30, g33, g32, g34, g35, g36⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨hS0, -⟩ := stack_bounds hpre.1
  rw [← hWl] at hD hT hVd hb hq hVl
  rw [show tripleKey.key = fun x : T => x.2.2 from rfl] at *
  obtain ⟨hab, hpq⟩ := ends_counts _ (by omega) (by omega) ha hb hpp hq hD hT
  have hst := ends_step (fun x : T => x.2.2) (L := W) (V := V) (by omega) hWls hWrs hkh (by omega) ha hb hpp hq hD hT
    hVl hVt hVd
  obtain ⟨ha1, hb1, hp1, hq1, ha', hb', hp', hq', hD', hT', hVl', hVt', hVd'⟩ := hst
  -- the cut's regions
  have h0 := env0 hA (A := mg) rfl (d := st.data)
  have hR : ∀ r, (mg.envAt k g st.data).regions[r]? = (mg.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get mg.toCut g
  have r1 : (mg.envAt k g st.data).regions[1]? = some (el (sp m0) a, 24) := by
    rw [hR]; show some (g 31, 24) = _; rw [g31]
  have r2 : (mg.envAt k g st.data).regions[2]? = some (el (sp m0) (hl xs + b), 24) := by
    rw [hR]; show some (g 30, 24) = _; rw [g30]
  have r3 : (mg.envAt k g st.data).regions[3]? = some (el (sp m0) (p - 1), 24) := by
    rw [hR]; show some (g 33, 24) = _; rw [pred_of hp1 g33]
  have r4 : (mg.envAt k g st.data).regions[4]? = some (el (sp m0) (hl xs + q - 1), 24) := by
    rw [hR]; show some (g 32, 24) = _; rw [pred_of (by omega) g32]
  have r5 : (mg.envAt k g st.data).regions[5]? = some (el (reg m0 .rdi) kk, 24) := by
    rw [hR]; show some (g 34, 24) = _; rw [g34]
  have r6 : (mg.envAt k g st.data).regions[6]? = some (el (reg m0 .rdi) (xs.length - kk - 1), 24) := by
    rw [hR]; show some (g 35, 24) = _; rw [g35, show xs.length - 1 - kk = xs.length - kk - 1 by omega]
  -- the comparisons
  have hcF : cF.eval (mg.envAt k g st.data) = !tle (fun x : T => x.2.2) W a (hl xs + b) :=
    c_sc hW r2 r1 (by omega) (by omega)
  have hcB : cB.eval (mg.envAt k g st.data) = !tle (fun x : T => x.2.2) W (p - 1) (hl xs + q - 1) :=
    c_sc hW r4 r3 (by omega) (by omega)
  set TF := tle (fun x : T => x.2.2) W a (hl xs + b) with hTF
  set TB := tle (fun x : T => x.2.2) W (p - 1) (hl xs + q - 1) with hTB
  -- the elements the leaf stores
  have hsc : ∀ {r i : Nat}, (mg.envAt k g st.data).regions[r]? = some (el (sp m0) i, 24) → i < W.length →
      TripleAt (mg.envAt k g st.data).mem0 ((mg.envAt k g st.data).base r + BitVec.ofNat 64 0) (W.getD i default) :=
    fun hr hi => by
      rw [Env.base_eq hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, getD_eq hi]
      exact hW _ hi
  have x1 : TripleAt (mg.envAt k g st.data).mem0 ((mg.envAt k g st.data).base (if cF.eval (mg.envAt k g st.data)
      then 2 else 1) + BitVec.ofNat 64 0) (W.getD (if TF then a else hl xs + b) default) := by
    rw [hcF]; rcases Bool.eq_false_or_eq_true TF with hT | hT <;> rw [hT] <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · exact hsc r1 (by omega)
    · exact hsc r2 (by omega)
  have x2 : TripleAt (mg.envAt k g st.data).mem0 ((mg.envAt k g st.data).base (if cB.eval (mg.envAt k g st.data)
      then 3 else 4) + BitVec.ofNat 64 0) (W.getD (if TB then hl xs + q - 1 else p - 1) default) := by
    rw [hcB]; rcases Bool.eq_false_or_eq_true TB with hT | hT <;> rw [hT] <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · exact hsc r4 (by omega)
    · exact hsc r3 (by omega)
  have hsrc : ∀ (c : SBool) r1 r2, ∀ w, 8 * w < 24 → (iteW c r1 r2 w).eval (mg.envAt k g st.data) =
      (mg.envAt k g st.data).load (if c.eval (mg.envAt k g st.data) then r1 else r2) (0 + 8 * w) 8 :=
    fun c r1 r2 w _ => by rw [Nat.zero_add]; exact ev_iteLoad c r1 r2 (8 * w)
  -- the leaf's registers
  have rr := rMg0
  simp only [mgStep, mgStep2, Bool.and_eq_true, beq_iff_eq] at rr
  obtain ⟨⟨⟨⟨⟨e30, e31⟩, e32⟩, e33⟩, e34⟩, e35, e36⟩ := rr
  let E := mg.envAt k g st.data
  have z24 : BitVec.ofNat 64 (2 ^ 64 - 24) + BitVec.ofNat 64 24 = 0#64 := by decide
  have v30 : (rg wMg.S0 .rcx).eval E = el (sp m0) (hl xs + (if TF then b else b + 1)) := by
    rw [e30, ev_ite, ev_not, hcF, Bool.not_not, ev_add, ev_lit, ev_var, Coarsen.envAt_vars, g30]
    rcases Bool.eq_false_or_eq_true TF with hT | hT <;> rw [hT] <;> simp only [Bool.false_eq_true, ↓reduceIte]
    rw [el_succ']; rfl
  have v31 : (rg wMg.S0 .rdi).eval E = el (sp m0) (if TF then a + 1 else a) := by
    rw [e31, ev_ite, hcF, ev_addL, ev_var, Coarsen.envAt_vars, g31]
    rcases Bool.eq_false_or_eq_true TF with hT | hT <;> rw [hT] <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [el_succ]
  have v33 : (rg wMg.S0 .rdx).eval E + BitVec.ofNat 64 24 = el (sp m0) (if TB then p else p - 1) := by
    rw [e33, ev_add, ev_var, Coarsen.envAt_vars, ev_backL, hcB]
    rcases Bool.eq_false_or_eq_true TB with hT | hT <;> rw [hT] <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · rw [BitVec.add_zero, g33]
    · rw [pred_of hp1 g33, BitVec.add_assoc, z24, BitVec.add_zero]
  have v32 : (rg wMg.S0 .rsi).eval E + BitVec.ofNat 64 24 =
      el (sp m0) (hl xs + (if TB then q - 1 else q)) := by
    rw [e32, ev_add, ev_var, Coarsen.envAt_vars, ev_backR, hcB]
    rcases Bool.eq_false_or_eq_true TB with hT | hT <;> rw [hT] <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    · rw [BitVec.add_assoc, z24, BitVec.add_zero, pred_of (by omega) g32, show hl xs + q - 1 = hl xs + (q - 1) by omega]
    · rw [BitVec.add_zero, g32]
  have v34 : (rg wMg.S0 .r8).eval E = el (reg m0 .rdi) (kk + 1) := by
    rw [e34, ev_add, ev_lit, ev_var, Coarsen.envAt_vars, g34, el_succ']
  have v35 : (rg wMg.S0 .r9).eval E = el (reg m0 .rdi) (xs.length - 1 - (kk + 1)) := by
    rw [e35, ev_add, ev_lit, ev_var, Coarsen.envAt_vars, g35, BitVec.add_comm, el_pred _ (by omega),
      show xs.length - 1 - kk - 1 = xs.length - 1 - (kk + 1) by omega]
  have hg36 : (Sym.var 36).eval E = BitVec.ofNat 64 (hl xs - kk) := g36
  have v36 : (rg wMg.S0 .rax).eval E = BitVec.ofNat 64 (hl xs - (kk + 1)) := by
    rw [e36, ev_dec hg36 (by omega) (by omega), show hl xs - kk - 1 = hl xs - (kk + 1) by omega]
  rw [hWl] at hD' hT' hVl' hVt' hVd' hb' hq'
  have e17 : gOf (σMg wMg.S0) E 17 = g 17 := rfl
  have e17' : gOf (σOd wMg.S0) E 17 = g 17 := rfl
  -- the leaf
  have leaf : ∀ {st' : MachineState}, Match E wMg.S0 st'.data →
      Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) ((V.set kk (W.getD (if TF then a else hl xs + b) default)).set
        (xs.length - kk - 1) (W.getD (if TB then hl xs + q - 1 else p - 1) default)) ∧ EAt st'.data (sp m0) W ∧
      ∀ a, InLim E [(5, 0, 24), (6, 0, 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro st' hm
    have hc := cMg0
    simp only [Bool.and_eq_true] at hc
    have p1 := put_elem tripleAt_moves tripleAt_mapped hm r5 hc.1 (by omega) (hsrc cF 2 1) x1
    have p2 := put_elem tripleAt_moves tripleAt_mapped hm r6 hc.2 (by omega) (hsrc cB 3 4) x2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at p1 p2
    obtain ⟨hinv', hv', hsc', hrest⟩ := leaf_two hpre hSt hA rfl hm r5 r6 (ww_edge okMgMg)
      (hVl.trans hWl) (by omega) (by omega) hinv hV p1 p2 (by omega) hW
    exact ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', hsc', hrest⟩
  have hg36' : (g 36).toNat = hl xs - kk := by rw [g36, toNat_small (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMg ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the loop again
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, ev_eqN (ev_dec hg36 (by omega) (by omega)) (y := 0) rfl (by omega) (by decide), Bool.not_eq_true',
      decide_eq_false_iff_not] at c1
    obtain ⟨hb, hv', hsc', hrest⟩ := leaf hm
    have hfr := fresh_mg (m0 := m0) (B := mg) (g' := gOf (σMg wMg.S0) E) (d := st'.data) hpre hSt
      (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl rfl (e17.trans (base17 hA))
      (a1 := if TF then a + 1 else a) (a2 := hl xs + (if TF then b else b + 1))
      (a3 := (if TB then p else p - 1) - 1) (a4 := hl xs + (if TB then q - 1 else q) - 1)
      (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega) v31 v30
      (pred_of (by split <;> omega) v33) ((pred_of (by split <;> omega) v32).trans (by congr 1))
      (k1 := kk + 1) (k2 := xs.length - 1 - (kk + 1)) (by omega) (by omega) (by omega) v34 v35
    have hA' : AtP k S xs m0 mg (PMg rt σ xs m0) (gOf (σMg wMg.S0) E) st' :=
      to_cut hA hm hpc okMgMg rfl rfl rfl rfl e17 hrest hfr (al_of (by decide) _ _) (fun q hq => by cases hq)
        ⟨hb, W, kk + 1, _, _, _, _, _, ⟨hWl, hWlp, hWls, hWrp, hWrs, hsc'⟩, by omega,
          ⟨ha', hp', hb', hq', hD', hT', hVl', hVt', hVd', hv'⟩, v31, v30, v33, v32, v34,
          v35, v36⟩
    have h36 : (gOf (σMg wMg.S0) E 36).toNat = hl xs - (kk + 1) := by
      rw [show gOf (σMg wMg.S0) E 36 = _ from v36, toNat_small (by omega)]
    have hμ : μ 10 (gOf (σMg wMg.S0) E) st'.data < μ 10 g st.data :=
      μ_inner (n := 10) (n' := 10) rfl (by simp only [inner, h36, hg36']; omega) _ _
    exact .done _ (Next.to 10 hA' hμ)
  · -- after `h` steps: the merge's end
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, ev_eqN (ev_dec hg36 (by omega) (by omega)) (y := 0) rfl (by omega) (by decide), Bool.not_eq_false',
      decide_eq_true_eq] at c1
    obtain ⟨hb, hv', hsc', hrest⟩ := leaf hm
    have hfr := fresh_od (m0 := m0) (B := od) (g' := gOf (σOd wMg.S0) E) (d := st'.data) hpre hSt
      (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl rfl (e17'.trans (base17 hA))
      (a1 := if TF then a + 1 else a) (a2 := hl xs + (if TF then b else b + 1))
      (by split <;> omega) (by split <;> omega) v31 v30 (k1 := hl xs) (by omega)
      (v34.trans (by rw [show kk + 1 = hl xs by omega]))
    have hA' : AtP k S xs m0 od (POd rt σ xs m0) (gOf (σOd wMg.S0) E) st' :=
      to_cut hA hm hpc okMgOd rfl rfl rfl rfl e17' hrest hfr (al_of (by decide) _ _) (fun q hq => by cases hq)
        ⟨hb, by omega, W, _, _, _, _, _, ⟨hWl, hWlp, hWls, hWrp, hWrs, hsc'⟩,
          by rw [show hl xs = kk + 1 by omega]; exact ⟨ha', hp', hb', hq', hD', hT', hVl', hVt', hVd', hv'⟩,
          v31, v30, v33, v32, v34.trans (by rw [show kk + 1 = hl xs by omega])⟩
    exact .done _ (Next.to 11 hA' (μ_rank (n' := 11) (n := 10) (by decide) _ _ _ _))

end

end

end ProverAsm.Bus.X64.Sort.SmallP
