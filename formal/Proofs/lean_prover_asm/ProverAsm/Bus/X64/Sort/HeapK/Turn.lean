module

public import ProverAsm.Bus.X64.Sort.HeapK.Steps

/-!
# `heapsort`: a turn's swap and sift

`sw_step`, `sw0_step`: the turn `i < len` swaps the elements `0` and `i`, then sifts the first `i` at `0`.
`sf_step`, `sf2_step`: the sift at `node` picks a child (`pick`). `c7_step`: the node below the child picked swaps with
it and the sift goes on there; otherwise the turn ends, at the return when it was the last.
-/

namespace ProverAsm.Bus.X64.Sort.HeapK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {At : DataMem → BitVec 64 → α → Prop}
  {le : α → α → Prop} [DecidableRel le] {C : Code s At le} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List α}
  {m0 : MachineData} {k : Nat}

/-! ### The swap -/

/-- **The swap of the elements `0` and `i > 0`**, then the next turn (`i = 1`) or the sift of the first `i` at `0`. -/
theorem sw_step (h : Hyp C rt S σ xs m0 k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtH s k S xs m0 (sw s) (PSw s rt σ At le xs m0) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k 1 g st) st := by
  obtain ⟨L, i, ⟨hdf, hinv, hv, hL⟩, hi0, hi, h18, h19, hE⟩ := hA.p
  obtain ⟨S0, S1, S2, hw, -, ok1, ok2, -, sw1, sw2⟩ := C.wSw
  have hn := h.len_lt
  have hlen := h.len_pos
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans h.rsi
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (sw s).envAt k g st.data
  have hib : i < 2 ^ 64 := by omega
  have hr1 : E.regions[1]? = some (ea s m0 0, s.sz) := by show some (g 5, s.sz) = _; rw [e5, ← ea_zero]
  have hr2 : E.regions[2]? = some (ea s m0 i, s.sz) := by show some (g 19, s.sz) = _; rw [h19]
  have hel : ElemRegs s xs m0 (sw s) g := elemRegs2 rfl (e5.trans (ea_zero m0)) hlen h19 hi
  have emin : (minS (.var 18)).eval E = BitVec.ofNat 64 (min i xs.length) := minS_of hib (by omega) e4 h18
  have ge1 : (geC (.lit 1) (minS (.var 18))).eval E = decide (min i xs.length ≤ 1) :=
    geC_of (by decide) (by omega) rfl emin
  have hmin : min i xs.length = i := Nat.min_eq_left (by omega)
  have hs : step le xs.length L i = sift le i (swapL L 0 i) 0 := by unfold step; rw [ite_eq_right (by omega)]
  have hsw : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data → writesWithin Sy (swW s) = true →
      swapOk s.sz Sy = true → Base s rt σ At xs m0 (swapL L 0 i) st'.data := fun hm hw' hk => by
    obtain ⟨hinv', hv'⟩ := swap_leaf h.pre h.hS h.mov h.map hA rfl hL hv hinv hlen hi hr1 hr2 hm hw' hk
    exact ⟨(Coarsen.df_leaf hm).trans hdf, hinv', hv', by rw [swapL_length, hL]⟩
  have hd := dirty_fr (c := sw s) rfl
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return: none, `i > 0`
    have c1 : (zeroC (.var 18)).eval E = true := hc.1
    rw [zeroC_of (E := E) (x := .var 18) hib h18, decide_eq_true_eq] at c1
    omega
  · -- `i = 1`: the next turn
    have c2 : (geC (.lit 1) (minS (.var 18))).eval E = true := hc.2.1
    rw [ge1, decide_eq_true_eq, hmin] at c2
    have hs1 : step le xs.length L i = swapL L 0 i := by rw [hs, sift_no (by omega)]
    refine .done _ (.inr ⟨0, _, to_cut (B := top s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok1
      (limOk_swW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨swapL L 0 i, i, hsw hm (ww_edge ok1) sw1, by omega, by omega, h18, by rw [← hs1]; exact hE⟩,
      μ_same rfl (by simp only [ph]; omega)⟩)
  · -- the sift of the first `i` at `0`
    have c2 : (geC (.lit 1) (minS (.var 18))).eval E = false := hc.1
    rw [ge1, decide_eq_false_iff_not, hmin] at c2
    refine .done _ (.inr ⟨3, _, to_cut (B := sf s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok2
      (limOk_swW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨swapL L 0 i, i, 0, hsw hm (ww_edge ok2) sw2,
        ⟨by omega, h18, emin, rfl, by omega, by show outer _ _ _ _ = _; rw [hmin, ← hs]; exact hE⟩, rfl, rfl⟩,
      μ_same rfl (by have := ph_sf_lt (gOf σWS E); simp only [ph] at this ⊢; omega)⟩)

/-- **The swap of element `0` with itself**: the last turn, the return. -/
theorem sw0_step (h : Hyp C rt S σ xs m0 k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtH s k S xs m0 (sw0 s) (PSw0 s rt σ At le xs m0) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k 2 g st) st := by
  obtain ⟨L, ⟨hdf, hinv, hv, hL⟩, h18, hE⟩ := hA.p
  obtain ⟨S0, S1, S2, hw, ok0, -, -, sw0', -, -⟩ := C.wSw0
  have hn := h.len_lt
  have hlen := h.len_pos
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans h.rsi
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (sw0 s).envAt k g st.data
  have h18' : g 18 = BitVec.ofNat 64 0 := h18
  have hr1 : E.regions[1]? = some (ea s m0 0, s.sz) := by show some (g 5, s.sz) = _; rw [e5, ← ea_zero]
  have hel : ElemRegs s xs m0 (sw0 s) g := elemRegs1 rfl (e5.trans (ea_zero m0)) hlen
  have emin : (minS (.var 18)).eval E = BitVec.ofNat 64 (min 0 xs.length) := minS_of (by decide) (by omega) e4 h18'
  have hs : step le xs.length L 0 = L := by
    unfold step; rw [ite_eq_right (by omega), sift_no (by omega), swapL_self (by omega)]
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- the return
    obtain ⟨hinv', hv'⟩ := swap0_leaf h.pre h.hS h.loc h.map hA rfl hL hv hinv hlen hr1 hm (ww_ret ok0) sw0'
    have hH : L = heapsort le xs := by rw [← hs]; exact hE
    exact .done _ (.inl (exit_done h.pre h.hS h.sorted hA rfl rfl hel hm hpc ok0 (limOk_sw0W s)
      ((Coarsen.df_leaf hm).trans hdf) hinv' (hH ▸ hv')))
  · have c1 : (zeroC (.var 18)).eval E = false := hc.1
    rw [zeroC_of (E := E) (x := .var 18) (a := 0) (by decide) h18', decide_eq_false_iff_not] at c1
    exact absurd rfl c1
  · have c2 : (geC (.lit 1) (minS (.var 18))).eval E = false := hc.1
    rw [geC_of (by decide) (by omega) rfl emin, decide_eq_false_iff_not] at c2
    omega

/-! ### The sift -/

/-- **The sift at `node`**: the left child alone, or both. -/
theorem sf_step (h : Hyp C rt S σ xs m0 k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtH s k S xs m0 (sf s) (PSf s rt σ At le xs m0) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k 3 g st) st := by
  obtain ⟨L, i, nd, hb, hS', h23, h24⟩ := hA.p
  obtain ⟨hib, h18, h21, h22, hkid, hE⟩ := id hS'
  obtain ⟨S0, S1, hw, ok0, ok1⟩ := C.wSf
  have hn := h.len_lt
  have hL := hb.2.2.2
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (sf s).envAt k g st.data
  have hmn : min i xs.length ≤ xs.length := Nat.min_le_right _ _
  have e2 : (Sym.bin .add .W64 (.lit 2) (.var 24)).eval E = BitVec.ofNat 64 (2 * nd + 2) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (g 24) = _
    rw [Coarsen.add64, h24, ← BitVec.ofNat_add]; congr 1; omega
  have ge2 : (geC (.bin .add .W64 (.lit 2) (.var 24)) (.var 21)).eval E =
      decide (min i xs.length ≤ 2 * nd + 2) := geC_of (by omega) (by omega) e2 h21
  have hel : ElemRegs s xs m0 (sf s) g := elemRegs0 rfl
  have hd := dirty_fr (c := sf s) rfl
  have e27 : (s.elemAt (.var 22)).eval E = ea s m0 nd := elem_of C e5 (by omega) h22
  have hb' : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data → writesWithin Sy (frW s) = true →
      Base s rt σ At xs m0 L st'.data := fun hm hw' => base_fr h hA rfl hb hm hw'
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the left child alone
    have c1 : (geC (.bin .add .W64 (.lit 2) (.var 24)) (.var 21)).eval E = true := hc.1
    rw [ge2, decide_eq_true_eq] at c1
    have hp : pick le (min i xs.length) L nd = 2 * nd + 1 := pick_left (by omega)
    have e28 : (s.elemAt (.var 23)).eval E = ea s m0 (2 * nd + 1) := elem_of C e5 (by omega) h23
    have hne : ea s m0 nd ≠ ea s m0 (2 * nd + 1) := fun he => by
      have := ea_inj h.pre C.sz_pos (by omega) (by omega) he; omega
    refine .done _ (.inr ⟨5, _, to_cut (B := c7 s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok0
      (limOk_frW s) rfl rfl rfl rfl (elemRegs2 rfl e27 (by omega) e28 (by omega))
      (apart2 rfl fun he => hne (e27.symm.trans (he.trans e28))) (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨L, i, nd, hb' hm (ww_edge ok0), hS', by rw [hp]; exact h23, e27, by rw [hp]; exact e28⟩,
      μ_same rfl (by show 3 * (2 ^ 64 - (g 22).toNat) + 1 < 3 * (2 ^ 64 - (g 22).toNat) + 3; omega)⟩)
    simp only [c7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_at (show ((c7 s).envAt k (gOf (σ7 s (.var 23)) E) st'.data).regions[1]? = some (ea s m0 nd, s.sz)
        by show some ((s.elemAt (.var 22)).eval E, s.sz) = _; rw [e27]) (elem_of C e5 (by omega) h22)
    · exact alias_at (show ((c7 s).envAt k (gOf (σ7 s (.var 23)) E) st'.data).regions[2]? =
        some (ea s m0 (2 * nd + 1), s.sz) by show some ((s.elemAt (.var 23)).eval E, s.sz) = _; rw [e28])
        (elem_of C e5 (by omega) h23)
  · -- both children
    have c1 : (geC (.bin .add .W64 (.lit 2) (.var 24)) (.var 21)).eval E = false := hc.1
    rw [ge2, decide_eq_false_iff_not] at c1
    have e25 : gOf (σF2 s) E 25 = BitVec.ofNat 64 (2 * nd + 2) := e2
    have e27' : (s.elemAt (.var 23)).eval E = ea s m0 (2 * nd + 1) := elem_of C e5 (by omega) h23
    have e28 : (s.elemAt (.bin .add .W64 (.lit 2) (.var 24))).eval E = ea s m0 (2 * nd + 2) :=
      elem_of C e5 (by omega) e2
    have hne : ea s m0 (2 * nd + 1) ≠ ea s m0 (2 * nd + 2) := fun he => by
      have := ea_inj h.pre C.sz_pos (by omega) (by omega) he; omega
    refine .done _ (.inr ⟨4, _, to_cut (B := sf2 s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok1
      (limOk_frW s) rfl rfl rfl rfl (elemRegs2 rfl e27' (by omega) e28 (by omega))
      (apart2 rfl fun he => hne (e27'.symm.trans (he.trans e28))) (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨L, i, nd, hb' hm (ww_edge ok1), hS', h23, e25, by omega, e27', e28⟩,
      μ_same rfl (by show 3 * (2 ^ 64 - (g 22).toNat) + 2 < 3 * (2 ^ 64 - (g 22).toNat) + 3; omega)⟩)
    simp only [sf2, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_at (show ((sf2 s).envAt k (gOf (σF2 s) E) st'.data).regions[1]? =
        some (ea s m0 (2 * nd + 1), s.sz) by show some ((s.elemAt (.var 23)).eval E, s.sz) = _; rw [e27'])
        (elem_of C e5 (by omega) h23)
    · exact alias_at (show ((sf2 s).envAt k (gOf (σF2 s) E) st'.data).regions[2]? =
        some (ea s m0 (2 * nd + 2), s.sz) by
          show some ((s.elemAt (.bin .add .W64 (.lit 2) (.var 24))).eval E, s.sz) = _; rw [e28])
        (elem_of C e5 (by omega) e25)

/-- **The pick of a child of two.** -/
theorem sf2_step (h : Hyp C rt S σ xs m0 k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtH s k S xs m0 (sf2 s) (PSf2 s rt σ At le xs m0) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k 4 g st) st := by
  obtain ⟨L, i, nd, hb, hS', h23, h25, hr, h27, h28⟩ := hA.p
  obtain ⟨hib, h18, h21, h22, hkid, hE⟩ := id hS'
  obtain ⟨S0, hw, ok0⟩ := C.wSf2
  have hn := h.len_lt
  have hL := hb.2.2.2
  have hv := hb.2.2.1
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (sf2 s).envAt k g st.data
  have hmn : min i xs.length ≤ xs.length := Nat.min_le_right _ _
  have hr1 : E.regions[1]? = some (ea s m0 (2 * nd + 1), s.sz) := by show some (g 27, s.sz) = _; rw [h27]
  have hr2 : E.regions[2]? = some (ea s m0 (2 * nd + 2), s.sz) := by show some (g 28, s.sz) = _; rw [h28]
  have hp := pick_both (le := le) (L := L) hr
  set p := pick le (min i xs.length) L nd
  have hpn : p < min i xs.length := pick_lt hkid
  have e26 : C.pickS.eval E = BitVec.ofNat 64 p := by
    rw [C.hpick E _ _ hr1 hr2 (at_elem hv (by omega)) (at_elem hv (by omega)), show E.vars 23 = g 23 from rfl, h23,
      hp, ← BitVec.ofNat_add]
  have e27 : (s.elemAt (.var 22)).eval E = ea s m0 nd := elem_of C e5 (by omega) h22
  have e28 : (s.elemAt C.pickS).eval E = ea s m0 p := elem_of C e5 (by omega) e26
  have hne : ea s m0 nd ≠ ea s m0 p := fun he => by
    have := ea_inj h.pre C.sz_pos (by omega) (by omega) he
    have := pick_gt le (min i xs.length) L nd
    omega
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine .done _ (.inr ⟨5, _, to_cut (B := c7 s) h.pre h.hS h.map C.sz_pos hA rfl
    (elemRegs2 rfl h27 (by omega) h28 (by omega)) (dirty_fr rfl) hm hpc ok0
    (limOk_frW s) rfl rfl rfl rfl (elemRegs2 rfl e27 (by omega) e28 (by omega))
    (apart2 rfl fun he => hne (e27.symm.trans (he.trans e28))) (fun q hq => ?_) (fun q hq => by cases hq)
    ⟨L, i, nd, base_fr h hA rfl hb hm (ww_edge ok0), hS', e26, e27, e28⟩,
    μ_same rfl (by show 3 * (2 ^ 64 - (g 22).toNat) + 1 < 3 * (2 ^ 64 - (g 22).toNat) + 2; omega)⟩)
  simp only [c7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias_at (show ((c7 s).envAt k (gOf (σ7 s C.pickS) E) st'.data).regions[1]? = some (ea s m0 nd, s.sz)
      by show some ((s.elemAt (.var 22)).eval E, s.sz) = _; rw [e27]) (elem_of C e5 (by omega) h22)
  · exact alias_at (show ((c7 s).envAt k (gOf (σ7 s C.pickS) E) st'.data).regions[2]? = some (ea s m0 p, s.sz)
      by show some ((s.elemAt C.pickS).eval E, s.sz) = _; rw [e28]) (elem_of C e5 (by omega) e26)

/-- **The node and the child picked**: the node not below it ends the turn; else they swap and the sift goes on at
the child, or ends there. -/
theorem c7_step (h : Hyp C rt S σ xs m0 k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtH s k S xs m0 (c7 s) (PC7 s rt σ At le xs m0) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k 5 g st) st := by
  obtain ⟨L, i, nd, hb, hS', h26, h27, h28⟩ := hA.p
  obtain ⟨hib, h18, h21, h22, hkid, hE⟩ := id hS'
  obtain ⟨S0, S1, S2, S3, S4, hw, ok0, ok1, ok2, ok3, ok4, sw2, sw3, sw4⟩ := C.wC7
  have hn := h.len_lt
  have ⟨hdf, hinv, hv, hL⟩ := hb
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (c7 s).envAt k g st.data
  set n := min i xs.length
  have hmn : n ≤ xs.length := Nat.min_le_right _ _
  set p := pick le n L nd
  have hpn : p < n := pick_lt hkid
  have hnp : nd < p := pick_gt le n L nd
  have hr1 : E.regions[1]? = some (ea s m0 nd, s.sz) := by show some (g 27, s.sz) = _; rw [h27]
  have hr2 : E.regions[2]? = some (ea s m0 p, s.sz) := by show some (g 28, s.sz) = _; rw [h28]
  have hel : ElemRegs s xs m0 (c7 s) g := elemRegs2 rfl h27 (by omega) h28 (by omega)
  have hd := dirty_fr (c := c7 s) rfl
  have elt : C.ltC.eval E = decide (¬le (L.getD p default) (L.getD nd default)) :=
    C.hlt E _ _ hr1 hr2 (at_elem hv (by omega)) (at_elem hv (by omega))
  have ez : (zeroC (.var 18)).eval E = decide (i = 0) := zeroC_of (by omega) h18
  have ekid : kidC.eval E = decide (2 * p + 1 < n) := by
    show CmpOp.apply .ult .W64 ((kidS (.var 26)).eval E) (g 21) = _
    rw [kidS_of (E := E) (x := .var 26) h26, h21, Coarsen.ult64, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
  have hsw : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data → writesWithin Sy (swW s) = true →
      swapOk s.sz Sy = true → Base s rt σ At xs m0 (swapL L nd p) st'.data := fun hm hw' hk => by
    obtain ⟨hinv', hv'⟩ := swap_leaf h.pre h.hS h.mov h.map hA rfl hL hv hinv (by omega) (by omega) hr1 hr2 hm hw' hk
    exact ⟨(Coarsen.df_leaf hm).trans hdf, hinv', hv', by rw [swapL_length, hL]⟩
  have keep : le (L.getD p default) (L.getD nd default) → sift le n L nd = L := sift_keep hkid
  have swap : ¬le (L.getD p default) (L.getD nd default) → sift le n L nd = sift le n (swapL L nd p) p :=
    sift_swap hkid
  have hend : ∀ {L'}, i = 0 → sift le n L nd = L' → L' = heapsort le xs := fun hi he => by
    rw [← he, ← hE, hi]; rfl
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the node is not below: the return
    have c1 : (zeroC (.var 18)).eval E = true := hc.1
    have c2 : (SBool.not C.ltC).eval E = true := hc.2.1
    rw [ez, decide_eq_true_eq] at c1
    have c2' : le (L.getD p default) (L.getD nd default) := by
      simpa [SBool.eval, elt] using c2
    obtain ⟨hdf', hinv', hv', -⟩ := base_fr h hA rfl hb hm (ww_ret ok0)
    exact .done _ (.inl (exit_done h.pre h.hS h.sorted hA rfl rfl hel hm hpc ok0 (limOk_frW s) hdf' hinv'
      (hend c1 (keep c2') ▸ hv')))
  · -- the node is not below: the next turn
    have c1 : (zeroC (.var 18)).eval E = false := hc.1
    have c2 : (SBool.not C.ltC).eval E = true := hc.2.1
    rw [ez, decide_eq_false_iff_not] at c1
    have c2' : le (L.getD p default) (L.getD nd default) := by
      simpa [SBool.eval, elt] using c2
    refine .done _ (.inr ⟨0, _, to_cut (B := top s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok1
      (limOk_frW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨L, i, base_fr h hA rfl hb hm (ww_edge ok1), by omega, by omega, h18,
        by show outer _ _ _ _ = _; rw [← keep c2']; exact hE⟩,
      μ_same rfl (by simp only [ph]; omega)⟩)
  · -- the swap, the sift on at the child
    have c1 : kidC.eval E = true := hc.1
    have c2 : (SBool.not C.ltC).eval E = false := hc.2.1
    rw [ekid, decide_eq_true_eq] at c1
    have c2' : ¬le (L.getD p default) (L.getD nd default) := by
      simpa [SBool.eval, elt] using c2
    have e22 : gOf σ7S E 22 = BitVec.ofNat 64 p := h26
    have e23 : gOf σ7S E 23 = BitVec.ofNat 64 (2 * p + 1) := kidS_of (E := E) (x := .var 26) h26
    have e24 : gOf σ7S E 24 = BitVec.ofNat 64 (2 * p) := by
      show BinOp.apply .add .W64 (g 26) (g 26) = _
      rw [Coarsen.add64, h26, ← BitVec.ofNat_add, Nat.two_mul]
    refine .done _ (.inr ⟨3, _, to_cut (B := sf s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok2
      (limOk_swW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨swapL L nd p, i, p, hsw hm (ww_edge ok2) sw2,
        ⟨hib, h18, h21, e22, c1, by show outer _ _ _ _ = _; rw [← swap c2']; exact hE⟩, e23, e24⟩,
      μ_same rfl ?_⟩)
    simp only [ph]
    rw [e22, toNat_ofNat_of (by omega)]
    rw [h22, toNat_ofNat_of (by omega)]
    omega
  · -- the swap, the return
    have c1 : (zeroC (.var 18)).eval E = true := hc.1
    have c2 : kidC.eval E = false := hc.2.1
    have c3 : (SBool.not C.ltC).eval E = false := hc.2.2.1
    rw [ez, decide_eq_true_eq] at c1
    rw [ekid, decide_eq_false_iff_not] at c2
    have c3' : ¬le (L.getD p default) (L.getD nd default) := by
      simpa [SBool.eval, elt] using c3
    obtain ⟨hdf', hinv', hv', -⟩ := hsw hm (ww_ret ok3) sw3
    exact .done _ (.inl (exit_done h.pre h.hS h.sorted hA rfl rfl hel hm hpc ok3 (limOk_swW s) hdf' hinv'
      (hend c1 ((swap c3').trans (sift_no c2)) ▸ hv')))
  · -- the swap, the next turn
    have c1 : (zeroC (.var 18)).eval E = false := hc.1
    have c2 : kidC.eval E = false := hc.2.1
    have c3 : (SBool.not C.ltC).eval E = false := hc.2.2.1
    rw [ez, decide_eq_false_iff_not] at c1
    rw [ekid, decide_eq_false_iff_not] at c2
    have c3' : ¬le (L.getD p default) (L.getD nd default) := by
      simpa [SBool.eval, elt] using c3
    refine .done _ (.inr ⟨0, _, to_cut (B := top s) h.pre h.hS h.map C.sz_pos hA rfl hel hd hm hpc ok4
      (limOk_swW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨swapL L nd p, i, hsw hm (ww_edge ok4) sw4, by omega, by omega, h18,
        by show outer _ _ _ _ = _; rw [← (swap c3').trans (sift_no c2)]; exact hE⟩,
      μ_same rfl (by simp only [ph]; omega)⟩)

end

end

end ProverAsm.Bus.X64.Sort.HeapK
