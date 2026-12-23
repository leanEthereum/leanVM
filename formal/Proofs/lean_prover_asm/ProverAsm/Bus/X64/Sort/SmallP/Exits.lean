module

public import ProverAsm.Bus.X64.Sort.SmallP.Table

/-!
# `small_sort_general<(usize, Placement)>`: the edges out of an insertion step

The edges every insertion leaf shares, from any cut `A` whose ghosts hold `p0` (21), `i` (22) and `24 i` (29) and
whose leaf has stored `tmp` (`LeftDone`, `RightDone`): to the next element's head (`left_to_la`, `right_to_ra`), from
the left half to the right half's head (`left_to_ra`), to the merge (`left_to_mg`, `right_to_mg`); and into a hole
(`left_to_hole`, `right_to_hole`).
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

theorem ofNat_add1 (i : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) :=
  (BitVec.ofNat_add _ _).symm

theorem ofNat_24add (i : Nat) :
    BitVec.ofNat 64 24 + BitVec.ofNat 64 (24 * i) = BitVec.ofNat 64 (24 * (i + 1)) := by
  rw [← BitVec.ofNat_add]; congr 1; ring

theorem el0 (b : BitVec 64) : el b 0 = b := BitVec.add_zero b

/-- An element's address with `o + j` split. -/
theorem el_el (b : BitVec 64) (o j : Nat) : el (el b o) j = el b (o + j) := el_add b o j

section
variable [Kraken.Labels] {E : Env}

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- `n - h`. -/
theorem ev_nh {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.var 4) hS).eval E = BitVec.ofNat 64 (n - n / 2) := by
  rw [ev_sub, ev_var, ev_hS h4 hn, h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n - n / 2 < 2 ^ 64 by omega)]
  omega

/-- An unsigned comparison of small numbers. -/
theorem ev_ultN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval E = decide (x < y) := by
  rw [ev_ult, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- An equality of small numbers. -/
theorem ev_eqN {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ha, hb]
  exact decide_eq_decide.mpr (ofNat_inj hx hy)

/-- `24 p0`, from the presorted count's low 32 bits. -/
theorem ev_p24 {p0 : Nat} (h21 : E.vars 21 = BitVec.ofNat 64 p0) (hp : p0 = 1 ∨ p0 = 4) :
    p24.eval E = BitVec.ofNat 64 (24 * p0) := by
  show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (E.vars 21) (BitVec.ofNat 64 8)))
    (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (E.vars 21) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 2)) = _
  rw [h21]
  rcases hp with rfl | rfl <;> decide

end

/-! ## A left-half leaf that stored `tmp` -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- After the left half's step `i`: the slice, the runtime, the first `i + 1` sorted in the scratch, the right half's
presorted `p0` kept. -/
structure LeftDone (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (i p0 : Nat) (L R : List T)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : Ins (srcL xs) L (i + 1)
  sc : EAt d (el (sp m0) 0) (L.take (i + 1))
  hi : i < hl xs
  hp0 : P0 xs p0
  hp0i : p0 ≤ i
  insR : Ins (srcR xs) R p0
  scR : EAt d (el (sp m0) (hl xs)) (R.take p0)

/-- The left half's length. -/
theorem srcL_length (hpre : Pre rt S σ xs m0) : (srcL xs).length = hl xs := by
  simp only [srcL, hl, List.length_take]; omega

omit [Host] in
theorem srcR_length : (srcR xs).length = xs.length - hl xs := List.length_drop

/-- The frame's region of a cut, in its environment. -/
theorem env0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) {d : MachineData} :
    (A.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 40, 48) := by
  have h : (A.envAt k g d).regions[0]? = (A.rs[0]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get A.toCut g 0
  rw [h, hA0]; simp [fr, base17 hA]

/-- The fixed ghosts: `n`, `v`. -/
theorem fixed45 (hpre : Pre rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtP k S xs m0 A P g st) :
    g 4 = BitVec.ofNat 64 xs.length ∧ g 5 = reg m0 .rdi :=
  ⟨(hA.fixed.regs .rsi).trans (rsi_eq hpre), hA.fixed.regs .rdi⟩

/-- **To the left half's next element.** -/
theorem left_to_la (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + la.i))
    (hok : edgeOk2 (σLa Sy) A la 1 Sy (frD ++ rest) = true)
    (hr : toLa Sy (.var 21) (addL (.var 22) 1) nx24 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p0 : Nat} {L R : List T} (g21 : g 21 = BitVec.ofNat 64 p0) (g22 : g 22 = BitVec.ofNat 64 i)
    (g29 : g 29 = BitVec.ofNat 64 (24 * i)) (hD : LeftDone rt σ xs m0 i p0 L R st'.data) (hnx : i + 1 < hl xs) :
    ∃ g', AtP k S xs m0 la (PLa rt σ xs m0) g' st' ∧ g' 22 = BitVec.ofNat 64 (i + 1) := by
  have hlb := len_bound hpre
  have h32 := hpre.2
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have h0 := env0 hA hA0 (d := st.data)
  obtain ⟨f21, f22, f29, f23, f24⟩ := gLa (E := A.envAt k g st.data) hr
  have v22 : (addL (.var 22) 1).eval (A.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := by
    rw [ev_addL, ev_var, Coarsen.envAt_vars, g22, ofNat_add1]
  rw [ev_var, Coarsen.envAt_vars, g21] at f21
  rw [v22] at f22
  rw [nx24, ev_add, ev_lit, ev_var, Coarsen.envAt_vars, g29, ofNat_24add] at f29
  rw [ev_add, ev_var, Coarsen.envAt_vars, e5, ev_x24n v22] at f23
  rw [ev_subL, ev_add, ev_spS h0, ev_x24n v22, el_pred _ (by omega), Nat.add_sub_cancel] at f24
  let g' := gOf (σLa Sy) (A.envAt k g st.data)
  have e17 : g' 17 = g 17 := rfl
  have hsl := srcL_length hpre
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨r0, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := la) rfl
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := 0 + (i + 1)) (by omega)
    (by rw [Nat.zero_add]; exact f23) (o := i) (by omega) (by decide) f24
    (al_la (m0 := m0) (i := i + 1) (by omega) (by rw [r0, e17, base17 hA]) (e5 : g' 5 = _) f22 f29
      ((Env.base_eq r1).trans f23) ((Env.base_eq r2).trans (f24.trans (by rw [Nat.add_sub_cancel]))))
    ⟨hD.base, hD.v, ⟨i + 1, L, by omega, by omega, hD.ins, hD.sc, f22, f29, by rw [Nat.zero_add]; exact f23,
      by rw [Nat.zero_add, Nat.add_sub_cancel]; exact f24⟩,
      ⟨p0, R, hD.hp0, by rw [f22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := hD.hp0i; omega, f21,
        hD.insR, hD.scR⟩⟩, f22⟩

/-- At the left half's end: its elements sorted in the scratch. -/
theorem LeftDone.sorted (hpre : Pre rt S σ xs m0) {i p0 : Nat} {L R : List T} {d : MachineData}
    (hD : LeftDone rt σ xs m0 i p0 L R d) (hend : i + 1 = hl xs) :
    L.Perm (srcL xs) ∧ L.Pairwise Le ∧ EAt d (sp m0) L := by
  have hsl := srcL_length hpre
  have hI := hD.ins
  rw [hend, ← hsl] at hI
  obtain ⟨hp, hs⟩ := ins_done hI
  have hsc := hD.sc
  rw [hend, el0, List.take_of_length_le (by rw [hI.1, hsl])] at hsc
  exact ⟨hp, hs, hsc⟩

/-- **From the left half's end to the right half's head**, at its presorted `p0`. -/
theorem left_to_ra (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true) (hr : toRa Sy (.var 21) vH spH p24 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p0 : Nat} {L R : List T} (g21 : g 21 = BitVec.ofNat 64 p0) (hD : LeftDone rt σ xs m0 i p0 L R st'.data)
    (hend : i + 1 = hl xs) (hp0 : p0 < xs.length - hl xs) :
    ∃ g', AtP k S xs m0 ra (PRa rt σ xs m0) g' st' := by
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have h0 := env0 hA hA0 (d := st.data)
  have h4 : (A.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have h5 : (A.envAt k g st.data).vars 5 = reg m0 .rdi := e5
  have hP0 := hD.hp0
  have hp01 : p0 = 1 ∨ p0 = 4 := by unfold P0 at hP0; omega
  obtain ⟨f22, f27, f28, f29, f23, f24⟩ := gRa (E := A.envAt k g st.data) hr
  have v21 : (Sym.var 21).eval (A.envAt k g st.data) = BitVec.ofNat 64 p0 := g21
  rw [v21] at f22
  rw [ev_vH h5 h4 (by omega)] at f27
  rw [spH, ev_spH h0 h4 (by omega)] at f28
  rw [ev_p24 g21 hp01] at f29
  rw [ev_add, ev_vH h5 h4 (by omega), ev_x24n v21, el_add] at f23
  rw [ev_subL, ev_add, spH, ev_spH h0 h4 (by omega), ev_x24n v21, el_add, el_pred _ (by omega)] at f24
  obtain ⟨hLp, hLs, hLsc⟩ := hD.sorted hpre hend
  let g' := gOf (σRa Sy) (A.envAt k g st.data)
  have e17 : g' 17 = g 17 := rfl
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := ra) rfl
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := xs.length / 2 + p0)
    (by omega) f23 (o := xs.length / 2 + p0 - 1) (by omega) (by decide) f24
    (al_ra (m0 := m0) (h := hl xs) (i := p0) (by omega) f27 f28 f22 f29 ((Env.base_eq r1).trans f23)
      ((Env.base_eq r2).trans f24))
    ⟨hD.base, hD.v, ⟨p0, R, by omega, by rw [srcR_length]; omega, hD.insR, hD.scR, f22, f29, f23, f24⟩,
      ⟨L, hLp, hLs, hLsc, f27, f28⟩⟩⟩

omit [Host] in
/-- Elements at `a` and after them. -/
theorem eat_append {d : MachineData} {a : BitVec 64} {L R : List T} (h1 : EAt d a L) (h2 : EAt d (el a L.length) R) :
    EAt d a (L ++ R) := fun j hj => by
  rcases Nat.lt_or_ge j L.length with h | h
  · rw [List.getElem_append_left h]; exact h1 j h
  · rw [List.getElem_append_right h]
    have hjR : j - L.length < R.length := by simp only [List.length_append] at hj; omega
    have : TripleAt d.dmem (el (el a L.length) (j - L.length)) R[j - L.length] := h2 (j - L.length) hjR
    rw [el_el, Nat.add_sub_cancel' h] at this
    exact this

omit [Host] in
/-- The element before `j`, from the one past it. -/
theorem pred_of {x b : BitVec 64} {j : Nat} (hj : 1 ≤ j) (h : x + BitVec.ofNat 64 24 = el b j) : x = el b (j - 1) := by
  have e : el b j = el b (j - 1) + BitVec.ofNat 64 24 := by rw [el_succ, Nat.sub_add_cancel hj]
  rw [e] at h
  simpa using congrArg (· - BitVec.ofNat 64 24) h

omit [Host] in
/-- **A cut's aliases at its ghosts**: each `(var j, r, 0)`, region `r` at ghost `j`. -/
theorem al_of [Host] {B : Cut2}
    (h : B.aliases.all (fun q => match q.1 with
      | .var j => q.2.2 == 0 && (B.rs[q.2.1]?).map Prod.fst == some j
      | _ => false) = true) (g' : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  obtain ⟨x, r, o⟩ := q
  cases x with
  | var j =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hq'
    obtain ⟨rfl, hr⟩ := hq'
    cases hp : B.rs[r]? with
    | none => rw [hp] at hr; cases hr
    | some p =>
      rw [hp, Option.map_some, Option.some.injEq] at hr
      have hreg : (B.envAt k g' d).regions[r]? = some (g' j, p.2) := by
        show (B.regions g')[r]? = _
        rw [Cut.regions_get B.toCut g' r]
        show (B.rs[r]?).map _ = _
        rw [hp, Option.map_some, ← hr]
      show g' j = _
      rw [Env.base_eq hreg]
      exact (z0 _).symm
  | _ => simp at hq'

omit [Host] in
/-- `b + 24 n - 24` and `24` past it. -/
theorem endA_succ (x : BitVec 64) : x + BitVec.ofNat 64 (2 ^ 64 - 24) + BitVec.ofNat 64 24 = x := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (2 ^ 64 - 24) + BitVec.ofNat 64 24 = 0#64 by decide, BitVec.add_zero]

/-- **Into the merge**: the halves sorted in the scratch, the slice as it was. -/
theorem to_mg (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σMg Sy) A mg 1 Sy (frD ++ rest) = true) {rf lb : Sym} (hr : toMg Sy rf lb = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    (hrf : rf.eval (A.envAt k g st.data) = el (sp m0) (hl xs))
    (hlbk : lb.eval (A.envAt k g st.data) + BitVec.ofNat 64 24 = el (sp m0) (hl xs)) (h2 : 2 ≤ xs.length)
    (hb : Base rt σ st'.data) (hv : EAt st'.data (reg m0 .rdi) xs) {L R : List T} (hLp : L.Perm (srcL xs))
    (hLs : L.Pairwise Le) (hRp : R.Perm (srcR xs)) (hRs : R.Pairwise Le) (hsL : EAt st'.data (sp m0) L)
    (hsR : EAt st'.data (el (sp m0) (hl xs)) R) :
    ∃ g', AtP k S xs m0 mg (PMg rt σ xs m0) g' st' := by
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have h0 := env0 hA hA0 (d := st.data)
  have h4 : (A.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  obtain ⟨f30, f31, f32, f33, f34, f35, f36⟩ := gMg (E := A.envAt k g st.data) hr
  have hLl : L.length = hl xs := by rw [hLp.length_eq, srcL_length hpre]
  have hRl : R.length = xs.length - hl xs := by rw [hRp.length_eq, srcR_length]
  rw [hrf] at f30
  rw [ev_spS h0] at f31
  rw [ev_endA h4, ev_spS h0] at f32
  rw [ev_endA h4, ev_var, Coarsen.envAt_vars, e5] at f35
  rw [ev_hS h4 (by omega)] at f36
  rw [Coarsen.envAt_vars, e5] at f34
  set g' := gOf (σMg Sy) (A.envAt k g st.data) with hg'
  have k32 : g' 32 + BitVec.ofNat 64 24 = el (sp m0) (hl xs + (xs.length - hl xs)) := by
    rw [f32, endA_succ, Nat.add_sub_cancel' (by omega)]
  have k33 : g' 33 + BitVec.ofNat 64 24 = el (sp m0) (hl xs) := by rw [f33]; exact hlbk
  have e17 : g' 17 = g 17 := rfl
  have hfr := fresh_mg (m0 := m0) (B := mg) (g' := g') (d := st'.data) hpre hSt
    (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl rfl (e17.trans (base17 hA)) (a1 := 0) (a2 := hl xs)
    (a3 := hl xs - 1) (a4 := xs.length - 1) (by omega) (by omega) (by omega) (by omega) (by rw [f31, el0])
    f30 (pred_of (by omega) k33) (by rw [pred_of (by omega) k32, Nat.add_sub_cancel' (by omega)])
    (k1 := 0) (k2 := xs.length - 1) (by omega) (by omega) (by omega) (by rw [f34, el0])
    (by rw [f35, el_pred _ (by omega)])
  refine ⟨g', to_cut hA hm hpc hok hA0 rfl hdA rfl e17 hrest hfr (al_of (by decide) _ _)
    (fun q hq => by cases hq) ⟨hb, L ++ R, 0, 0, 0, hl xs, xs.length - hl xs, xs, ?_, by omega, ?_,
      f31.trans (el0 _).symm, f30.trans (by rw [Nat.add_zero]), k33, k32, f34.trans (el0 _).symm,
      f35.trans (by rw [el_pred _ (by omega), Nat.sub_zero]), f36.trans (by rw [Nat.sub_zero])⟩⟩
  · -- the halves
    have hW : (L ++ R).take (hl xs) = L ∧ (L ++ R).drop (hl xs) = R :=
      ⟨List.take_left' hLl, List.drop_left' hLl⟩
    exact ⟨by rw [List.length_append, hLl, hRl]; omega, by rw [hW.1]; exact hLp, by rw [hW.1]; exact hLs,
      by rw [hW.2]; exact hRp, by rw [hW.2]; exact hRs, eat_append hsL (by rw [hLl]; exact hsR)⟩
  · -- no step yet
    have hn : (L ++ R).length = xs.length := by rw [List.length_append, hLl, hRl]; omega
    have hmT : (mT tripleKey.key (L ++ R) (hl xs)).length = xs.length := by
      rw [mT, List.length_merge, lT_length, rT_length, hn]; omega
    refine ⟨by omega, by omega, by omega, Nat.le_refl _, ?_, ?_, rfl, rfl, ?_, hv⟩
    · rw [List.drop_zero, List.drop_zero, List.drop_zero, mT, hn]
    · rw [Nat.sub_zero, List.take_of_length_le (by omega), mT, hn,
        List.take_of_length_le (by rw [lT_length]), List.take_of_length_le (by rw [rT_length])]
    · rw [Nat.sub_zero, List.drop_of_length_le (by omega), List.drop_of_length_le (by rw [out, List.length_map]; omega)]

omit [Host] in
/-- Two elements back. -/
theorem el_pred2 (b : BitVec 64) {p : Nat} (hp : 2 ≤ p) :
    el b p + BitVec.ofNat 64 (2 ^ 64 - 48) = el b (p - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel, ← el_add b j 2, BitVec.add_assoc,
    show BitVec.ofNat 64 (24 * 2) + BitVec.ofNat 64 (2 ^ 64 - 48) = 0#64 by decide, BitVec.add_zero]

/-- A hole at `p - 1` in the left half's step `i`: the slice, the runtime, the scratch's first `i + 1` the hole's,
`tmp` below `L[p - 1 .. i)`, the right half's presorted `p0` kept. -/
structure LeftHole (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (i p p0 : Nat) (L R : List T)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : Ins (srcL xs) L i
  hi1 : 1 ≤ i
  hi : i < hl xs
  hp1 : 1 ≤ p
  hpi : p ≤ i
  sc : EAt d (el (sp m0) 0) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1))
  lt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2
  hp0 : P0 xs p0
  hp0i : p0 ≤ i
  insR : Ins (srcR xs) R p0
  scR : EAt d (el (sp m0) (hl xs)) (R.take p0)

/-- **Into the left half's inner loop**, the hole at `p - 1 ≥ 1`. -/
theorem left_to_lb (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lb.i))
    (hok : edgeOk2 (σLb Sy) A lb 1 Sy (frD ++ rest) = true) {r10 r11 r9 : Sym} (hr : toLh Sy r10 r11 r9 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p p0 : Nat} {L R : List T} (g21 : g 21 = BitVec.ofNat 64 p0) (g22 : g 22 = BitVec.ofNat 64 i)
    (g29 : g 29 = BitVec.ofNat 64 (24 * i)) (h10 : r10.eval (A.envAt k g st.data) = el (reg m0 .rdi) i)
    (h11 : r11.eval (A.envAt k g st.data) = BitVec.ofNat 64 (24 * p))
    (h9 : r9.eval (A.envAt k g st.data) = BitVec.ofNat 64 (L.getD i default).2.2)
    (hD : LeftHole rt σ xs m0 i p p0 L R st'.data) (hp2 : 2 ≤ p) :
    ∃ g', AtP k S xs m0 lb (PLb rt σ xs m0) g' st' ∧ g' 22 = g 22 ∧ g' 25 = BitVec.ofNat 64 (24 * p) := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  have h0 := env0 hA hA0 (d := st.data)
  obtain ⟨⟨f21, f22, f29, f23, f25, f26, f24⟩, -⟩ := gLh (E := A.envAt k g st.data) hr
  rw [h10] at f23
  rw [h11] at f25
  rw [h9] at f26
  rw [ev_subL, ev_add, ev_spS h0, h11, el_pred2 _ hp2] at f24
  set g' := gOf (σLb Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = g 17 := rfl
  obtain ⟨r0, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := lb) rfl
  have hi := hD.hi
  have hpi := hD.hpi
  have f21' : g' 21 = BitVec.ofNat 64 p0 := f21.trans g21
  have hp0g : p0 ≤ (g' 22).toNat := by
    rw [f22.trans g22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hD.hp0i
  have f22' : g' 22 = BitVec.ofNat 64 i := f22.trans g22
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := i) (by omega) f23
    (o := p - 2) (by omega) (by decide) f24
    (al_lb (m0 := m0) hp2 (r0.trans (by rw [e17, base17 hA])) f25
      (Env.base_eq r1) ((Env.base_eq r2).trans f24))
    ⟨hD.base, hD.v, ⟨p, hp2, i, L, hD.hi1, by omega, hD.ins, hD.hp1, hD.hpi, hD.sc, f22', f29.trans g29,
      by rw [Nat.zero_add]; exact f23, f25, f26, by rw [Nat.zero_add]; exact f24, hD.lt⟩,
      ⟨p0, R, hD.hp0, hp0g, f21', hD.insR, hD.scR⟩⟩, f22.trans rfl, f25⟩

/-- **Into the left half's hole at `0`.** -/
theorem left_to_lz (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + lz.i))
    (hok : edgeOk2 (σLz Sy) A lz 1 Sy (frD ++ rest) = true) {r10 r11 r9 : Sym} (hr : toLh Sy r10 r11 r9 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p0 : Nat} {L R : List T} (g21 : g 21 = BitVec.ofNat 64 p0) (g22 : g 22 = BitVec.ofNat 64 i)
    (g29 : g 29 = BitVec.ofNat 64 (24 * i)) (h10 : r10.eval (A.envAt k g st.data) = el (reg m0 .rdi) i)
    (h11 : r11.eval (A.envAt k g st.data) = BitVec.ofNat 64 24)
    (h9 : r9.eval (A.envAt k g st.data) = BitVec.ofNat 64 (L.getD i default).2.2)
    (hD : LeftHole rt σ xs m0 i 1 p0 L R st'.data) :
    ∃ g', AtP k S xs m0 lz (PLz rt σ xs m0) g' st' ∧ g' 22 = g 22 := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  have h0 := env0 hA hA0 (d := st.data)
  obtain ⟨-, ⟨f21, f22, f29, f23, f25, f26, f24⟩⟩ := gLh (E := A.envAt k g st.data) hr
  rw [h10] at f23
  rw [h11] at f25
  rw [h9] at f26
  rw [ev_spS h0] at f24
  set g' := gOf (σLz Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = g 17 := rfl
  obtain ⟨r0, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := lz) rfl
  have hi := hD.hi
  have f22' : g' 22 = BitVec.ofNat 64 i := f22.trans g22
  have hp0g : p0 ≤ (g' 22).toNat := by
    rw [f22', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hD.hp0i
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := i) (by omega) f23
    (o := 0) (by omega) (by decide) (f24.trans (el0 _).symm)
    (al_lz (m0 := m0) (r0.trans (by rw [e17, base17 hA])) f25
      (Env.base_eq r1) ((Env.base_eq r2).trans f24))
    ⟨hD.base, hD.v, ⟨i, L, hD.hi1, by omega, hD.ins, le_refl 1, hD.hi1, hD.sc, f22', f29.trans g29,
      by rw [Nat.zero_add]; exact f23, f25.trans rfl, f26, f24.trans (el0 _).symm, hD.lt⟩,
      ⟨p0, R, hD.hp0, hp0g, f21.trans g21, hD.insR, hD.scR⟩⟩, f22.trans rfl⟩

/-! ## A right-half leaf -/

/-- After the right half's step `i`: the slice, the runtime, the first `i + 1` sorted in the scratch's right half,
the left half sorted. -/
structure RightDone (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (i : Nat) (L SL : List T)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : Ins (srcR xs) L (i + 1)
  sc : EAt d (el (sp m0) (hl xs)) (L.take (i + 1))
  hi : i < xs.length - hl xs
  slp : SL.Perm (srcL xs)
  sls : SL.Pairwise Le
  sl : EAt d (sp m0) SL

/-- **To the right half's next element.** -/
theorem right_to_ra (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true)
    (hr : toRa Sy (addL (.var 22) 1) (.var 27) (.var 28) nx24 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i : Nat} {L SL : List T} (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (24 * i))
    (g27 : g 27 = el (reg m0 .rdi) (hl xs)) (g28 : g 28 = el (sp m0) (hl xs))
    (hD : RightDone rt σ xs m0 i L SL st'.data) (hnx : i + 1 < xs.length - hl xs) :
    ∃ g', AtP k S xs m0 ra (PRa rt σ xs m0) g' st' ∧ g' 22 = BitVec.ofNat 64 (i + 1) := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨f22, f27, f28, f29, f23, f24⟩ := gRa (E := A.envAt k g st.data) hr
  have v22 : (addL (.var 22) 1).eval (A.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := by
    rw [ev_addL, ev_var, Coarsen.envAt_vars, g22, ofNat_add1]
  have v27 : (Sym.var 27).eval (A.envAt k g st.data) = el (reg m0 .rdi) (hl xs) := g27
  have v28 : (Sym.var 28).eval (A.envAt k g st.data) = el (sp m0) (hl xs) := g28
  rw [v22] at f22
  rw [v27] at f27
  rw [v28] at f28
  rw [nx24, ev_add, ev_lit, ev_var, Coarsen.envAt_vars, g29, ofNat_24add] at f29
  rw [ev_add, v27, ev_x24n v22, el_add] at f23
  rw [ev_subL, ev_add, v28, ev_x24n v22, el_add, el_pred _ (by omega), Nat.add_sub_assoc (by omega),
    Nat.add_sub_cancel] at f24
  set g' := gOf (σRa Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = g 17 := rfl
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := ra) rfl
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := hl xs + (i + 1))
    (by omega) f23 (o := hl xs + i) (by omega) (by decide) f24
    (al_ra (m0 := m0) (h := hl xs) (i := i + 1) (by omega) f27 f28 f22 f29 ((Env.base_eq r1).trans f23)
      ((Env.base_eq r2).trans (f24.trans (by rw [Nat.add_sub_assoc (by omega), Nat.add_sub_cancel]))))
    ⟨hD.base, hD.v, ⟨i + 1, L, by omega, by rw [srcR_length]; omega, hD.ins, hD.sc, f22, f29, f23,
      f24.trans (by rw [Nat.add_sub_assoc (by omega), Nat.add_sub_cancel])⟩,
      ⟨SL, hD.slp, hD.sls, hD.sl, f27, f28⟩⟩, f22⟩

omit [Host] in
/-- At the right half's end: its elements sorted in the scratch. -/
theorem RightDone.sorted {i : Nat} {L SL : List T} {d : MachineData} (hD : RightDone rt σ xs m0 i L SL d)
    (hend : i + 1 = xs.length - hl xs) : L.Perm (srcR xs) ∧ L.Pairwise Le ∧ EAt d (el (sp m0) (hl xs)) L := by
  have hI := hD.ins
  rw [hend, ← srcR_length] at hI
  obtain ⟨hp, hs⟩ := ins_done hI
  have hsc := hD.sc
  rw [hend, ← srcR_length, List.take_of_length_le (by rw [hI.1])] at hsc
  exact ⟨hp, hs, hsc⟩

/-- A hole at `p - 1` in the right half's step `i`. -/
structure RightHole (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (i p : Nat) (L SL : List T)
    (d : MachineData) : Prop where
  base : Base rt σ d
  v : EAt d (reg m0 .rdi) xs
  ins : Ins (srcR xs) L i
  hi1 : 1 ≤ i
  hi : i < xs.length - hl xs
  hp1 : 1 ≤ p
  hpi : p ≤ i
  sc : EAt d (el (sp m0) (hl xs)) ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1))
  lt : ∀ r, p - 1 ≤ r → r < i → (L.getD i default).2.2 < (L.getD r default).2.2
  slp : SL.Perm (srcL xs)
  sls : SL.Pairwise Le
  sl : EAt d (sp m0) SL

/-- **Into the right half's inner loop**, the hole at `p - 1 ≥ 1`. -/
theorem right_to_rb (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rb.i))
    (hok : edgeOk2 (σRb Sy) A rb 1 Sy (frD ++ rest) = true) {r10 r11 r9 : Sym} (hr : toRh Sy r10 r11 r9 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i p : Nat} {L SL : List T} (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (24 * i))
    (g27 : g 27 = el (reg m0 .rdi) (hl xs)) (g28 : g 28 = el (sp m0) (hl xs))
    (h10 : r10.eval (A.envAt k g st.data) = el (reg m0 .rdi) (hl xs + i))
    (h11 : r11.eval (A.envAt k g st.data) = BitVec.ofNat 64 (24 * p))
    (h9 : r9.eval (A.envAt k g st.data) = BitVec.ofNat 64 (L.getD i default).2.2)
    (hD : RightHole rt σ xs m0 i p L SL st'.data) (hp2 : 2 ≤ p) :
    ∃ g', AtP k S xs m0 rb (PRb rt σ xs m0) g' st' ∧ g' 22 = g 22 ∧ g' 25 = BitVec.ofNat 64 (24 * p) := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨⟨f22, f27, f28, f29, f23, f25, f26, f24⟩, -⟩ := gRh (E := A.envAt k g st.data) hr
  rw [h10] at f23
  rw [h11] at f25
  rw [h9] at f26
  have v28 : (Sym.var 28).eval (A.envAt k g st.data) = el (sp m0) (hl xs) := g28
  rw [ev_subL, ev_add, v28, h11, el_pred2 _ hp2, el_el] at f24
  set g' := gOf (σRb Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = g 17 := rfl
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := rb) rfl
  have hi := hD.hi
  have hpi := hD.hpi
  have f22' : g' 22 = BitVec.ofNat 64 i := f22.trans g22
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := hl xs + i) (by omega) f23
    (o := hl xs + (p - 2)) (by omega) (by decide) f24
    (al_rb (m0 := m0) (h := hl xs) hp2 (f28.trans g28) f25 (Env.base_eq r1) ((Env.base_eq r2).trans f24))
    ⟨hD.base, hD.v, ⟨p, hp2, i, L, hD.hi1, by rw [srcR_length]; exact hD.hi, hD.ins, hD.hp1, hD.hpi, hD.sc, f22',
      f29.trans g29, f23, f25, f26, f24, hD.lt⟩, ⟨SL, hD.slp, hD.sls, hD.sl, f27.trans g27, f28.trans g28⟩⟩,
    f22.trans rfl, f25⟩

/-- **Into the right half's hole at `0`.** -/
theorem right_to_rz (hpre : Pre rt S σ xs m0) (hSt : 1192 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rz.i))
    (hok : edgeOk2 (σRz Sy) A rz 1 Sy (frD ++ rest) = true) {r10 r11 r9 : Sym} (hr : toRh Sy r10 r11 r9 = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 40 m0 a ∨ Hs m0 24 xs.length g a)
    {i : Nat} {L SL : List T} (g22 : g 22 = BitVec.ofNat 64 i) (g29 : g 29 = BitVec.ofNat 64 (24 * i))
    (g27 : g 27 = el (reg m0 .rdi) (hl xs)) (g28 : g 28 = el (sp m0) (hl xs))
    (h10 : r10.eval (A.envAt k g st.data) = el (reg m0 .rdi) (hl xs + i))
    (h11 : r11.eval (A.envAt k g st.data) = BitVec.ofNat 64 24)
    (h9 : r9.eval (A.envAt k g st.data) = BitVec.ofNat 64 (L.getD i default).2.2)
    (hD : RightHole rt σ xs m0 i 1 L SL st'.data) :
    ∃ g', AtP k S xs m0 rz (PRz rt σ xs m0) g' st' ∧ g' 22 = g 22 := by
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨-, ⟨f22, f27, f28, f29, f23, f25, f26, f24⟩⟩ := gRh (E := A.envAt k g st.data) hr
  rw [h10] at f23
  rw [h11] at f25
  rw [h9] at f26
  set g' := gOf (σRz Sy) (A.envAt k g st.data) with hg'
  have e17 : g' 17 = g 17 := rfl
  have f24' : g' 24 = el (sp m0) (hl xs) := f24.trans g28
  obtain ⟨-, r1, r2⟩ := ins_regs (k := k) (g' := g') (d := st'.data) (B := rz) rfl
  have hi := hD.hi
  have f22' : g' 22 = BitVec.ofNat 64 i := f22.trans g22
  refine ⟨g', to_ins hpre hSt hA hm hpc hok hA0 hdA rfl rfl rfl rfl e17 hrest (i := hl xs + i) (by omega) f23
    (o := hl xs) (by omega) (by decide) f24'
    (al_rz (m0 := m0) (h := hl xs) (f28.trans g28) f25 (Env.base_eq r1) ((Env.base_eq r2).trans f24'))
    ⟨hD.base, hD.v, ⟨i, L, hD.hi1, by rw [srcR_length]; exact hD.hi, hD.ins, le_refl 1, hD.hi1, hD.sc, f22',
      f29.trans g29, f23, f25.trans rfl, f26, f24'.trans (by rw [show 1 - 2 = 0 from rfl, Nat.add_zero]), hD.lt⟩,
      ⟨SL, hD.slp, hD.sls, hD.sl, f27.trans g27, f28.trans g28⟩⟩, f22.trans rfl⟩

end

end

end ProverAsm.Bus.X64.Sort.SmallP
