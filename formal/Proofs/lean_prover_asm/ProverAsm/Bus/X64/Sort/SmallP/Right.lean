module

public import ProverAsm.Bus.X64.Sort.SmallP.Left

/-!
# `small_sort_general<(usize, Placement)>`: the right half's insertion

`ra_step`, `rb_step`, `rz_step`: as the left half's (`SmallP.Left`), the right half from the scratch's `[h]`, the left
half sorted; after its last element the merge.
-/

namespace ProverAsm.Bus.X64.Sort.SmallP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-! ## The exits after a step -/

/-- **Both halves sorted: to the merge.** -/
theorem outR_mg (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σMg Sy) A mg 1 Sy (frD ++ rest) = true) (hr : toMg Sy (.var 28) (subL (.var 28) 24) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    (g28 : g 28 = el (sp m0) (hl xs)) {i : Nat} {L SL : List T} (hD : RightDone rt σ xs m0 i L SL st'.data)
    (hend : i + 1 = xs.length - hl xs) (h2 : 2 ≤ xs.length) {n : Nat} (hn : 1 < rank n) :
    Next k S rt σ xs m0 n g st.data st' := by
  have hh : hl xs = xs.length / 2 := rfl
  have v28 : (Sym.var 28).eval (A.envAt k g st.data) = el (sp m0) (hl xs) := g28
  obtain ⟨hRp, hRs, hRsc⟩ := hD.sorted hend
  obtain ⟨g', hA'⟩ := to_mg hpre hSt hA hA0 hdA hm hpc hok hr hrest v28 (by rw [ev_subL, v28, endA_succ])
    h2 hD.base hD.v hD.slp hD.sls hRp hRs hD.sl hRsc
  exact Next.to 10 hA' (μ_rank (n' := 10) (n := n) hn _ _ _ _)

/-- **To the right half's next element.** -/
theorem outR_ra (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true)
    (hr : toRa Sy (addL (.var 22) 1) (.var 27) (.var 28) nx24 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i : Nat} {L SL : List T} (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (24 * i))
    (g27 : g 27 = el (reg m0 .rdi) (hl xs)) (g28 : g 28 = el (sp m0) (hl xs))
    (hD : RightDone rt σ xs m0 i L SL st'.data) (hnx : i + 1 < xs.length - hl xs) {n : Nat} (hn : rank n = 3)
    (hin : (64 - i) * 2048 ≤ inner n g) : Next k S rt σ xs m0 n g st.data st' := by
  have h32 := hpre.2
  obtain ⟨g', hA', h22⟩ := right_to_ra hpre hSt hA hA0 hdA hm hpc hok hr hrest g22 g29 g27 g28 hD hnx
  refine Next.to 7 hA' (μ_inner (n := n) (n' := 7) (hn.symm ▸ rfl) ?_ _ _)
  show (64 - min 64 (g' 22).toNat) * 2048 + 1000 < inner n g
  rw [h22, toNat_small (show i + 1 < 2 ^ 64 by omega)]
  omega

/-- The left half sorted, kept by a leaf that writes the scratch's right half. -/
theorem keepL (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) [Kraken.Labels] {E : Env} {t n lo : Nat}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48)) (hr : E.regions[2]? = some (el (sp m0) t, n))
    (hlo : 24 * hl xs ≤ 24 * t + lo) (hhi : 24 * t + (lo + 24) ≤ 1152) {d d' : DataMem}
    (hso : SameOutside d d' (InLim E (frD ++ [(2, lo, lo + 24)]))) {SL : List T} (hSL : SL.Perm (srcL xs))
    (hsl : ElemsAt TripleAt 24 d (sp m0) SL) : ElemsAt TripleAt 24 d' (sp m0) SL := by
  have hlen := hSL.length_eq
  rw [srcL_length hpre] at hlen
  rw [← el0 (sp m0)] at hsl ⊢
  exact sp_eat_keep hpre hSt h0 hr hhi hso (by have := hpre.2; have : hl xs = xs.length / 2 := rfl; omega)
    (.inl (by omega)) hsl

/-! ## The head -/

/-- **From the right half's head of step `i`**: as `la_step`. -/
theorem ra_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 ra (PRa rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 7 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hsc, g22, g29, g23, g24⟩, ⟨SL, hSLp, hSLs, hSL, g27, g28⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rw [srcR_length] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have h0 := env0 hA (A := ra) rfl (d := st.data)
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g) (d := st.data) (B := ra) rfl
  rw [g23] at r1
  rw [g24] at r2
  have hLl : L.length = xs.length - hl xs := hI.1.trans srcR_length
  have hLi : (L.take i).length = i := by simp only [List.length_take, hLl]; omega
  have hxi : xs.getD (hl xs + i) default = L.getD i default := by rw [ins_get hI (by rw [srcR_length]; omega), srcR_get]
  have k1 : (ra.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 (L.getD i default).2.2 := by
    rw [load_key (K := tripleKey) (xs := xs) (i := hl xs + i) r1 hv (by omega) (by rw [addr_add]), kb_eq, hxi]
  have k2 : (ra.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 (L.getD (i - 1) default).2.2 := by
    rw [load_key (K := tripleKey) (xs := L.take i) r2 hsc (i := i - 1) (by omega)
      (by rw [← addr_add, el_add, show hl xs + (i - 1) = hl xs + i - 1 by omega]), kb_eq, getD_take (by omega)]
  have hti : (L.getD i default).2.2 < 2 ^ 64 := by rw [← hxi]; exact kw_lt (K := tripleKey) hv (by omega)
  have htp : (L.getD (i - 1) default).2.2 < 2 ^ 64 := by
    rw [← getD_take (n := i) (by omega)]; exact kw_lt (K := tripleKey) hsc (by omega)
  have ck := c_key (E := ra.envAt k g st.data) k1 k2 hti htp
  have hr22 : (ra.envAt k g st.data).vars 22 = BitVec.ofNat 64 i := g22
  have hr29 : (ra.envAt k g st.data).vars 29 = BitVec.ofNat 64 (24 * i) := g29
  have hr4 : (ra.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hpt : 24 * (hl xs + i - 1) + 48 ≤ 1152 := by omega
  have ea : el (sp m0) (hl xs + i - 1) + BitVec.ofNat 64 24 = el (el (sp m0) (hl xs)) (L.take i).length := by
    rw [el_succ, el_el, hLi, show hl xs + i - 1 + 1 = hl xs + i by omega]
  have hsrc : ∀ r, ∀ w, 8 * w < 24 → (ldW r w).eval (ra.envAt k g st.data) =
      (ra.envAt k g st.data).load r (0 + 8 * w) 8 := fun _ w _ => by rw [Nat.zero_add]; rfl
  -- the new element `v[h + i]`, or the scratch's `[h + i - 1]`, at the scratch's `[h + i]`
  have put : ∀ {Sy : SState} {st' : MachineState} {r : Nat} {x : T}, Match (ra.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW r) = true →
      TripleAt (ra.envAt k g st.data).mem0 ((ra.envAt k g st.data).base r + BitVec.ofNat 64 0) x →
      Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧ EAt st'.data (el (sp m0) (hl xs)) (L.take i ++ [x]) ∧
        EAt st'.data (sp m0) SL ∧
        ∀ a, InLim (ra.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' r x hm hw hcp hx
    obtain ⟨hb, hv', hso, hrest⟩ := ins_leaf hpre hSt hA rfl hm r2 hpt hw hdf hinv hv
    have hput := put_elem tripleAt_moves tripleAt_mapped hm r2 hcp (by omega) (hsrc r) hx
    rw [ea] at hput
    exact ⟨hb, hv', sp_eat_snoc hpre hSt h0 (by omega) (by rw [hLi]; exact r2) (by omega) hso hsc hput,
      keepL hpre hSt h0 r2 (by omega) (by omega) hso hSLp hSL, hrest⟩
  have done : ∀ {Sy : SState} {st' : MachineState}, Match (ra.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW 1) = true →
      (L.getD (i - 1) default).2.2 ≤ (L.getD i default).2.2 →
      RightDone rt σ xs m0 i L SL st'.data ∧
        ∀ a, InLim (ra.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hsc', hsl', hrest⟩ := put hm hw hcp (by rw [Env.base_eq r1]; exact elem_at hv (by omega))
    rw [hxi, getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc'
    have := ins_step (src := srcR xs) (h := i) (by rw [srcR_length]; omega) hI (Nat.le_refl i) (fun _ => hle)
      (fun r h1 h2 => by omega)
    rw [holeAt_self (by omega)] at this
    exact ⟨⟨hb, hv', this, hsc', by omega, hSLp, hSLs, hsl'⟩, hrest⟩
  have hole : ∀ {Sy : SState} {st' : MachineState}, Match (ra.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW 2) = true →
      (L.getD i default).2.2 < (L.getD (i - 1) default).2.2 →
      RightHole rt σ xs m0 i i L SL st'.data ∧
        ∀ a, InLim (ra.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hlt
    have hx2 : TripleAt (ra.envAt k g st.data).mem0 ((ra.envAt k g st.data).base 2 + BitVec.ofNat 64 0)
        (L.getD (i - 1) default) := by
      have := hsc (i - 1) (by omega)
      rw [List.getElem_take, ← getD_eq (by omega)] at this
      rw [Env.base_eq r2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        show hl xs + i - 1 = hl xs + (i - 1) by omega, ← el_el]
      exact this
    obtain ⟨hb, hv', hsc', hsl', hrest⟩ := put hm hw hcp hx2
    rw [← holeAt_first hi1 (by omega)] at hsc'
    exact ⟨⟨hb, hv', hI, hi1, hil, hi1, Nat.le_refl i, hsc', fun r h1 h2 => by
      obtain rfl : r = i - 1 := by omega
      exact hlt, hSLp, hSLs, hsl'⟩, hrest⟩
  have hx10 : (Sym.bin .add .W64 (.var 27) (x24 (.var 22))).eval (ra.envAt k g st.data) =
      el (reg m0 .rdi) (hl xs + i) := by
    rw [ev_add, ev_var, Coarsen.envAt_vars, g27, ev_x24n (by rw [ev_var]; exact hr22), el_add]
  have hg22 : (g 22).toNat = i := by rw [g22, toNat_small (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRa ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element: the merge
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_endR hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := done hm (ww_edge okRaMg) cRa0 (by omega)
    exact .done _ (outR_mg hpre hSt hA rfl rfl hm hpc okRaMg rRa0 hrest g28 hD (by omega) (by omega) (by decide))
  · -- the next element
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_endR hr22 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    obtain ⟨hD, hrest⟩ := done hm (ww_edge okRaRa) cRa1 (by omega)
    exact .done _ (outR_ra hpre hSt hA rfl rfl hm hpc okRaRa rRa1 hrest g22 g29 g27 g28 hD (by omega) rfl
      (by simp only [inner, hg22]; omega))
  · -- below, `i = 1`: the hole at `0`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr29 (by omega), decide_eq_true_eq] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨hH, hrest⟩ := hole hm (ww_edge okRaRz) cRa2 c3
    subst c1
    obtain ⟨g', hA', h22⟩ := right_to_rz hpre hSt hA rfl rfl hm hpc okRaRz rRa2 hrest g22 g29 g27 g28 hx10 g29 k1 hH
    have hμ : μ 9 g' st'.data < μ 7 g st.data :=
      μ_inner (n := 7) (n' := 9) rfl (by simp only [inner, h22]; omega) _ _
    exact .done _ (Next.to 9 hA' hμ)
  · -- below: the hole at `i - 1`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr29 (by omega), decide_eq_false_iff_not] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    obtain ⟨hH, hrest⟩ := hole hm (ww_edge okRaRb) cRa2 c3
    obtain ⟨g', hA', h22, h25⟩ := right_to_rb hpre hSt hA rfl rfl hm hpc okRaRb rRa2 hrest g22 g29 g27 g28 hx10 g29
      k1 hH (by omega)
    have hμ : μ 8 g' st'.data < μ 7 g st.data := μ_inner (n := 7) (n' := 8) rfl
      (by simp only [inner, h22, h25, toNat_small (show 24 * i < 2 ^ 64 by omega)]; omega) _ _
    exact .done _ (Next.to 8 hA' hμ)

/-! ## The inner loop and the hole at `0` -/

/-- **From the right half's inner loop**: as `lb_step`. -/
theorem rb_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 rb (PRb rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 8 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨p, hp2, i, L, hi1, hil, hI, hp1, hpi, hsc, g22, g29, g23, g25, g26, g24, hlt⟩,
    ⟨SL, hSLp, hSLs, hSL, g27, g28⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rw [srcR_length] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hLl : L.length = xs.length - hl xs := hI.1.trans srcR_length
  have h0 := env0 hA (A := rb) rfl (d := st.data)
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g) (d := st.data) (B := rb) rfl
  rw [g23] at r1
  rw [g24] at r2
  have hxi : xs.getD (hl xs + i) default = L.getD i default := by rw [ins_get hI (by rw [srcR_length]; omega), srcR_get]
  have hti : (L.getD i default).2.2 < 2 ^ 64 := by rw [← hxi]; exact kw_lt (K := tripleKey) hv (by omega)
  have k1 : (rb.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 (L.getD i default).2.2 := by
    rw [load_key (K := tripleKey) (xs := xs) (i := hl xs + i) r1 hv (by omega) (by rw [addr_add]), kb_eq, hxi]
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) (show i < L.length by omega)
  have hHp : ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)).getD (p - 2) default =
      L.getD (p - 2) default := holeAt_take_get (by omega) (by omega) (by omega)
  have k2 : (rb.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 (L.getD (p - 2) default).2.2 := by
    rw [load_key (K := tripleKey) r2 hsc (i := p - 2) (by omega) (by rw [← addr_add, el_add]), kb_eq, hHp]
  have htp : (L.getD (p - 2) default).2.2 < 2 ^ 64 := by
    rw [← hHp]; exact kw_lt (K := tripleKey) hsc (by omega)
  have hr4 : (rb.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr22 : (rb.envAt k g st.data).vars 22 = BitVec.ofNat 64 i := g22
  have hr25 : (rb.envAt k g st.data).vars 25 = BitVec.ofNat 64 (24 * p) := g25
  have hr26 : (rb.envAt k g st.data).vars 26 = BitVec.ofNat 64 (L.getD i default).2.2 := g26
  have ck := c_below hr26 k2 hti htp
  have hg22 : (g 22).toNat = i := by rw [g22, toNat_small (by omega)]
  have hg25 : (g 25).toNat = 24 * p := by rw [g25, toNat_small (by omega)]
  have h10 : (Sym.var 23).eval (rb.envAt k g st.data) = el (reg m0 .rdi) (hl xs + i) := g23
  have h11 : (subL (.var 25) 24).eval (rb.envAt k g st.data) = BitVec.ofNat 64 (24 * (p - 1)) := by
    rw [ev_subL, ev_var, hr25]; exact ofNat_pred (by omega)
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match (rb.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 24 + 24)]) = true → cpW Sy 2 24 tmpW = true →
      (L.getD (p - 2) default).2.2 ≤ (L.getD i default).2.2 →
      RightDone rt σ xs m0 i (holeAt L (p - 1) i (L.getD i default)) SL st'.data ∧
        ∀ a, InLim (rb.envAt k g st.data) [(2, 24, 24 + 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hI', hsc', hso, hrest⟩ := fillC hpre hSt hA rfl hm (o := hl xs) (t := hl xs + (p - 2)) r1 r2
      (by omega) (by decide) hw hcp hdf hinv hv (hr26.trans k1.symm) hI (by rw [srcR_length]; omega) (by omega)
      srcR_get (by omega) hp1 hpi hsc hlt (fun _ => hle)
    exact ⟨⟨hb, hv', hI', hsc', by omega, hSLp, hSLs, keepL hpre hSt h0 r2 (by omega) (by omega) hso hSLp hSL⟩,
      hrest⟩
  have move : ∀ {Sy : SState} {st' : MachineState}, Match (rb.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 24, 48)]) = true → cpW Sy 2 24 (ldW 2) = true →
      (L.getD i default).2.2 < (L.getD (p - 2) default).2.2 →
      RightHole rt σ xs m0 i (p - 1) L SL st'.data ∧
        ∀ a, InLim (rb.envAt k g st.data) [(2, 24, 48)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp hbl
    obtain ⟨hb, hv', hsc', hlt', hso, hrest⟩ := moveC hpre hSt hA rfl hm (o := hl xs) r2 (by decide) hw hcp hdf hinv
      hv (by omega) (by omega) hp2 hpi hsc hlt hbl
    exact ⟨⟨hb, hv', hI, hi1, by omega, by omega, by omega, hsc', hlt', hSLp, hSLs,
      keepL hpre hSt h0 r2 (lo := 24) (by omega) (by omega) hso hSLp hSL⟩, hrest⟩
  have hin : (64 - i) * 2048 ≤ inner 8 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRb ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below, the hole at `1`: to `0`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr25 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [ck, decide_eq_true_eq] at c2
    obtain ⟨hH, hrest⟩ := move hm (ww_edge okRbRz) cRb0 c2
    subst c1
    obtain ⟨g', hA', h22⟩ := right_to_rz hpre hSt hA rfl rfl hm hpc okRbRz rRb0 hrest g22 g29 g27 g28 h10 h11 g26 hH
    have hμ : μ 9 g' st'.data < μ 8 g st.data :=
      μ_inner (n := 8) (n' := 9) rfl (by simp only [inner, h22, hg25]; omega) _ _
    exact .done _ (Next.to 9 hA' hμ)
  · -- below: the hole one place left
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr25 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [ck, decide_eq_true_eq] at c2
    obtain ⟨hH, hrest⟩ := move hm (ww_edge okRbRb) cRb0 c2
    obtain ⟨g', hA', h22, h25⟩ := right_to_rb hpre hSt hA rfl rfl hm hpc okRbRb rRb0 hrest g22 g29 g27 g28 h10 h11 g26
      hH (by omega)
    have hμ : μ 8 g' st'.data < μ 8 g st.data := μ_inner (n := 8) (n' := 8) rfl
      (by simp only [inner, h22, h25, hg25, toNat_small (show 24 * (p - 1) < 2 ^ 64 by omega)]; omega) _ _
    exact .done _ (Next.to 8 hA' hμ)
  · -- not below, the last element: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_endR hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [ck, decide_eq_false_iff_not] at c2
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okRbMg) cRb1 (by omega)
    exact .done _ (outR_mg hpre hSt hA rfl rfl hm hpc okRbMg rRb1 hrest g28 hD (by omega) (by omega) (by decide))
  · -- not below: the next element
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_endR hr22 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [ck, decide_eq_false_iff_not] at c2
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okRbRa) cRb2 (by omega)
    exact .done _ (outR_ra hpre hSt hA rfl rfl hm hpc okRbRa rRb2 hrest g22 g29 g27 g28 hD (by omega) rfl hin)

/-- **From the right half's hole at `0`**: as `lz_step`. -/
theorem rz_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 rz (PRz rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 9 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hp1, hpi, hsc, g22, g29, g23, g25, g26, g24, hlt⟩,
    ⟨SL, hSLp, hSLs, hSL, g27, g28⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rw [srcR_length] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have h0 := env0 hA (A := rz) rfl (d := st.data)
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g) (d := st.data) (B := rz) rfl
  rw [g23] at r1
  rw [g24, show hl xs + (1 - 2) = hl xs + 0 from rfl] at r2
  have hxi : xs.getD (hl xs + i) default = L.getD i default := by rw [ins_get hI (by rw [srcR_length]; omega), srcR_get]
  have k1 : (rz.envAt k g st.data).load 1 16 8 = BitVec.ofNat 64 (L.getD i default).2.2 := by
    rw [load_key (K := tripleKey) (xs := xs) (i := hl xs + i) r1 hv (by omega) (by rw [addr_add]), kb_eq, hxi]
  have hr4 : (rz.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr22 : (rz.envAt k g st.data).vars 22 = BitVec.ofNat 64 i := g22
  have hr26 : (rz.envAt k g st.data).vars 26 = BitVec.ofNat 64 (L.getD i default).2.2 := g26
  have hg22 : (g 22).toNat = i := by rw [g22, toNat_small (by omega)]
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match (rz.envAt k g st.data) Sy st'.data →
      writesWithin Sy (frD ++ [(2, 0, 0 + 24)]) = true → cpW Sy 2 0 tmpW = true →
      RightDone rt σ xs m0 i (holeAt L (1 - 1) i (L.getD i default)) SL st'.data ∧
        ∀ a, InLim (rz.envAt k g st.data) [(2, 0, 0 + 24)] a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a := by
    intro Sy st' hm hw hcp
    obtain ⟨hb, hv', hI', hsc', hso, hrest⟩ := fillC hpre hSt hA rfl hm (o := hl xs) (t := hl xs + 0) (p := 1) r1 r2
      (by omega) (by decide) hw hcp hdf hinv hv (hr26.trans k1.symm) hI (by rw [srcR_length]; omega) (by omega)
      srcR_get (by omega) hp1 hpi hsc hlt (fun h => absurd h (by decide))
    exact ⟨⟨hb, hv', hI', hsc', by omega, hSLp, hSLs, keepL hpre hSt h0 r2 (by omega) (by omega) hso hSLp hSL⟩,
      hrest⟩
  have hin : (64 - i) * 2048 ≤ inner 9 g := by simp only [inner, hg22]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRz ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c1 := hc.1
    dsimp only at c1
    rw [c_endR hr22 hr4 (by omega) (by omega), decide_eq_true_eq] at c1
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okRzMg) cRz0
    exact .done _ (outR_mg hpre hSt hA rfl rfl hm hpc okRzMg rRz0 hrest g28 hD (by omega) (by omega) (by decide))
  · have c1 := hc.1
    dsimp only at c1
    rw [c_endR hr22 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c1
    obtain ⟨hD, hrest⟩ := fill hm (ww_edge okRzRa) cRz1
    exact .done _ (outR_ra hpre hSt hA rfl rfl hm hpc okRzRa rRz1 hrest g22 g29 g27 g28 hD (by omega) rfl hin)

end

end

end ProverAsm.Bus.X64.Sort.SmallP
