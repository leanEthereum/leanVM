module

public import ProverAsm.Bus.X64.Sort.IpnP.Entry

/-!
# `ipnsort<(usize, Placement)>`: the scan of the first run

`c0_step`: the first two keys choose the run's direction. `scan_step`: the run goes on to the next element, ends the
slice (`fin`), or breaks, and the function tail-calls `quicksort`.
-/

namespace ProverAsm.Bus.X64.Sort.IpnP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure0

set_option Elab.async false

@[expose] public section

/-- The scan's cut: a strictly descending run's, or a non-descending one's. -/
def scanCut : Bool → Cut2
  | true => dn
  | false => up

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- The length, as the entry has it. -/
theorem rsi_eq (hpre : Pre rt S σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← hpre.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre rt S σ xs m0) : 24 * xs.length < 2 ^ 64 := by
  have := slice_end hpre; omega

/-- **A leaf at the scan's cut.** -/
theorem to_scan (hpre : Pre rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {down : Bool}
    (hpc : st'.pc = Host.addrOf (k + (scanCut down).i)) {σ' : List (Nat × Sym)}
    (hok : edgeOk2 σ' A (scanCut down) 1 Sy [] = true) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hP : PScan rt σ xs m0 down (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) (gOf σ' (A.envAt k g st.data)) st' := by
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, i, -, hi, -, -, -, -, h22, -⟩ := id hP
  have hrs : ∀ g', ((scanCut down).regions g') = [(g' 17, 8), (g' 22, 8)] := fun g' => by cases down <;> rfl
  refine hA.next hm hpc hok
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by rw [hrs, h17, base17 hA]; rfl) (by cases down <;> rfl)
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => by cases down <;> cases hq) (fun q hq => by cases down <;> cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim (by rw [hd]; decide))) .inr) hP
  · rw [hrs] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, _, List.mem_singleton_self _, 24 * i + 16, by omega, h22⟩
  · rw [hrs] at hb hb2
    match r, r2, hb, hb2 with
    | 1, 1, _, _ => exact absurd rfl hne

/-- **A leaf at `fin`.** -/
theorem to_fin {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [] A fin 1 Sy [] = true)
    (hP : PFin rt σ xs m0 (gOf [] (A.envAt k g st.data)) st'.data) :
    AtP k S xs m0 fin (PFin rt σ xs m0) (gOf [] (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim (by rw [hd]; decide))) .inr) hP

/-- **From `c0`**: the scan at `2`, its direction the first two keys'. -/
theorem c0_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S xs m0 c0 (PC0 rt σ xs m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ down g', AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g' st') st := by
  have hb : Base rt σ xs m0 st.data := hA.p
  have hv := hb.2.2
  have hn := hpre.2.2.2.1
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := c0.envAt k g st.data
  have hr1 : E.regions[1]? = some (reg m0 .rdi, 48) := by show some (g 5, 48) = _; rw [e5]
  have L16 : E.load 1 16 8 = kb xs 0 := load_key (env := E) hr1 hv (by omega) rfl
  have L40 : E.load 1 40 8 = kb xs 1 := load_key (env := E) hr1 hv (by omega) rfl
  have k0 := kb_toNat hv (show 0 < xs.length by omega)
  have k1 := kb_toNat hv (show 1 < xs.length by omega)
  have h22 : gOf σ0 E 22 = reg m0 .rdi + BitVec.ofNat 64 (24 * 2 + 16) := by
    show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 64) = _
    simp only [BinOp.apply, low_W64, ext_W64, e5]
  have x0 : xs[0]? = some xs[0] := List.getElem?_eq_getElem (by omega)
  have x1 : xs[1]? = some xs[1] := List.getElem?_eq_getElem (by omega)
  rw [kw_eq (by omega)] at k0
  rw [kw_eq (by omega)] at k1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wC0 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (SBool.not (.cmp .ult .W64 (.load 1 40 8) (.load 1 16 8))).eval E = true := hc.1
    simp only [ev_not, ev_ult, ev_load, L16, L40, k0, k1, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt] at hc1
    refine .done _ ⟨false, _, to_scan (down := false) hpre hA rfl hm hpc okC0Up rfl
      ⟨base_leaf hpre hA rfl hb hm wwC0, 2, le_rfl, by omega, rfl, L16, L40, L40, h22,
        by rw [kw_eq (by omega), kw_eq (by omega)]; simp [Nat.not_lt.2 hc1], adj_two x0 x1 hc1⟩⟩
  · have hc1 : (SBool.not (.cmp .ult .W64 (.load 1 40 8) (.load 1 16 8))).eval E = false := hc.1
    simp only [ev_not, ev_ult, ev_load, L16, L40, k0, k1, Bool.not_eq_false', decide_eq_true_eq] at hc1
    refine .done _ ⟨true, _, to_scan (down := true) hpre hA rfl hm hpc okC0Dn rfl
      ⟨base_leaf hpre hA rfl hb hm wwC0, 2, le_rfl, by omega, rfl, L16, L40, L40, h22,
        by rw [kw_eq (by omega), kw_eq (by omega)]; simp [hc1], adj_two x0 x1 hc1⟩⟩

/-- The scan's facts, unpacked, with the key at `i`. -/
theorem scan_facts (hpre : Pre rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g st) :
    ∃ i, 2 ≤ i ∧ i < xs.length ∧ g 20 = BitVec.ofNat 64 i ∧ g 4 = BitVec.ofNat 64 xs.length ∧
      ((scanCut down).envAt k g st.data).load 1 0 8 = kb xs i ∧ (g 21).toNat = kw xs (i - 1) ∧
      (kb xs i).toNat = kw xs i ∧ (if down then Desc xs i else Asc xs i) ∧
      down = decide (kw xs 1 < kw xs 0) ∧ g 22 = reg m0 .rdi + BitVec.ofNat 64 (24 * i + 16) ∧
      g 18 = kb xs 0 ∧ g 19 = kb xs 1 := by
  obtain ⟨⟨-, -, hv⟩, i, hi2, hi, h20, h18, h19, h21, h22, hdn, hrun⟩ := hA.p
  have hr1 : ((scanCut down).envAt k g st.data).regions[1]? = some (g 22, 8) := by cases down <;> rfl
  refine ⟨i, hi2, hi, h20, (hA.fixed.regs .rsi).trans (rsi_eq hpre), load_key hr1 hv hi (by rw [h22, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]),
    by rw [h21, kb_toNat hv (by omega)], kb_toNat hv hi, hrun, hdn, h22, h18, h19⟩

/-- Where a step of the scan goes: the function's end, the next element, or `fin`. -/
def ScanNext (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) (down : Bool)
    (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  DoneP rt S σ xs m0 st' ∨
    (∃ g', AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat) ∨
    ∃ g', AtP k S xs m0 fin (PFin rt σ xs m0) g' st'

omit [Host] in
/-- The run, one element longer. -/
theorem run_succ {down : Bool} {i : Nat} (hi : i < xs.length) (h1 : 1 ≤ i) (hrun : if down then Desc xs i else Asc xs i)
    (hd : down = true → kw xs i < kw xs (i - 1)) (hu : down = false → kw xs (i - 1) ≤ kw xs i) :
    if down then Desc xs (i + 1) else Asc xs (i + 1) := by
  have xa : xs[i - 1]? = some xs[i - 1] := List.getElem?_eq_getElem (by omega)
  have xb : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
  cases down
  · have := hu rfl
    rw [kw_eq (i := i - 1) (by omega), kw_eq (i := i) hi] at this
    exact adj_succ hrun h1 xa xb this
  · have := hd rfl
    rw [kw_eq (i := i - 1) (by omega), kw_eq (i := i) hi] at this
    exact adj_succ hrun h1 xa xb this

/-- **The scan's next element.** -/
theorem scan_next (hpre : Pre rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g st) {Sy : SState}
    (hm : Match ((scanCut down).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (scanCut down).i))
    (hok : edgeOk2 σ1 (scanCut down) (scanCut down) 1 Sy [] = true) (hw : writesWithin Sy [] = true) {i : Nat}
    (h20 : g 20 = BitVec.ofNat 64 i) (hi : i + 1 < xs.length)
    (hrun : if down then Desc xs (i + 1) else Asc xs (i + 1)) :
    ∃ g', AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat := by
  obtain ⟨i', hi2', hi', h20', -, hL, -, -, -, hdn, h22, h18, h19⟩ := scan_facts hpre hA
  obtain rfl : i' = i := by
    rw [h20', ofNat_inj (by have := len_bound hpre; omega) (by have := len_bound hpre; omega)] at h20; exact h20
  have hrs0 : (scanCut down).rs[0]? = some (17, 8) := by cases down <;> rfl
  have hr1 : ((scanCut down).envAt k g st.data).regions[1]? = some (g 22, 8) := by cases down <;> rfl
  have e20 : gOf σ1 ((scanCut down).envAt k g st.data) 20 = BitVec.ofNat 64 (i' + 1) := by
    show BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 1) = _
    rw [h20']; simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hb := hA.p.1
  refine ⟨_, to_scan hpre hA (by cases down <;> rfl) hm hpc hok rfl
    ⟨base_leaf hpre hA hrs0 hb hm hw, i' + 1, by omega, hi, e20, h18, h19, hL, ?_, hdn, hrun⟩, ?_⟩
  · show ((scanCut down).envAt k g st.data).base 1 + BitVec.ofInt 64 24 = _
    rw [Env.base_eq hr1, h22, BitVec.add_assoc, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, show 24 * i' + 16 + 24 = 24 * (i' + 1) + 16 by omega]
  · have := len_bound hpre
    rw [e20, h20', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The run is the whole slice.** -/
theorem scan_fin (hpre : Pre rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g st) {Sy : SState}
    (hm : Match ((scanCut down).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [] (scanCut down) fin 1 Sy [] = true) (hw : writesWithin Sy [] = true)
    (hrun : if down then Desc xs xs.length else Asc xs xs.length) :
    ∃ g', AtP k S xs m0 fin (PFin rt σ xs m0) g' st' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdn, -, h18, h19⟩ := scan_facts hpre hA
  have hrs0 : (scanCut down).rs[0]? = some (17, 8) := by cases down <;> rfl
  refine ⟨_, to_fin hA (by cases down <;> rfl) hm hpc hok ⟨base_leaf hpre hA hrs0 hA.p.1 hm hw, h18, h19, ?_, ?_⟩⟩
  · intro h; rw [show down = true by simp [hdn, h]] at hrun; exact hrun
  · intro h; rw [show down = false by simp [hdn, h]] at hrun; exact hrun

/-- A scan leaf's conditions, as facts on the keys and the lengths. -/
local macro "norm_conds " h:ident : tactic =>
  `(tactic| simp only [CondsOk, AllOf, ev_not, ev_eq, ev_ult, ev_load, ev_var, ev_add, ev_lit, Coarsen.envAt_vars,
    Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at $h:ident)

set_option linter.unusedSimpArgs false in
/-- **A step of the scan.** -/
theorem scan_step (hq : QuicksortSpec quicksortLabel rt S TripleAt 24 Le 127) (hp : Placed code k)
    (hpre : Pre rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S xs m0 (scanCut down) (PScan rt σ xs m0 down) g st) :
    Eventually (step1 Host.exe) (ScanNext k S rt σ xs m0 down g) st := by
  obtain ⟨i, hi2, hi, h20, h4, hL, h21, hki, hrun, -, -, -, -⟩ := scan_facts hpre hA
  have hb := hA.p.1
  have hlb := len_bound hpre
  have hrs0 : (scanCut down).rs[0]? = some (17, 8) := by cases down <;> rfl
  have e1 : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  have e1' : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := e1
  have q1 := ofNat_inj (a := i) (b := xs.length) (by omega) (by omega)
  have q2 := ofNat_inj (a := xs.length) (b := i + 1) (by omega) (by omega)
  have q3 := ofNat_inj (a := i + 1) (b := xs.length) (by omega) (by omega)
  have k21 : (g 21).toNat = kw xs (i - 1) := h21
  cases down
  · refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wUp ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    · exact Eventually.mono (tail_done hq hpre hA hrs0 rfl hb hm hpc okUpTail wwUp0 regsUp) fun _ h => .inl h
    · norm_conds hc
      simp only [hL, hki, k21, h20, h4, e1, e1', q1, q2, q3, decide_eq_true_eq, decide_eq_false_iff_not] at hc
      omega
    · norm_conds hc
      simp only [hL, hki, k21, h20, h4, e1, e1', q1, q2, q3, decide_eq_true_eq, decide_eq_false_iff_not] at hc
      exact .done _ (.inr (.inl (scan_next hpre hA hm hpc okUpUp wwUp2 h20 (by omega)
        (run_succ hi (by omega) hrun (fun h => by cases h) fun _ => by omega))))
    · norm_conds hc
      simp only [hL, hki, k21, h20, h4, e1, e1', q1, q2, q3, decide_eq_true_eq, decide_eq_false_iff_not] at hc
      have hrun' := run_succ hi (by omega) hrun (fun h => by cases h) fun _ => by omega
      rw [show i + 1 = xs.length by omega] at hrun'
      exact .done _ (.inr (.inr (scan_fin hpre hA hm hpc okUpFin wwUp2 hrun')))
  · refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wDn ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
    refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    · exact Eventually.mono (tail_done hq hpre hA hrs0 rfl hb hm hpc okDnTail wwDn0 regsDn) fun _ h => .inl h
    · norm_conds hc
      simp only [hL, hki, k21, h20, h4, e1, e1', q1, q2, q3, decide_eq_true_eq, decide_eq_false_iff_not] at hc
      omega
    · norm_conds hc
      simp only [hL, hki, k21, h20, h4, e1, e1', q1, q2, q3, decide_eq_true_eq, decide_eq_false_iff_not] at hc
      exact .done _ (.inr (.inl (scan_next hpre hA hm hpc okDnDn wwDn2 h20 (by omega)
        (run_succ hi (by omega) hrun (fun _ => by omega) fun h => by cases h))))
    · norm_conds hc
      simp only [hL, hki, k21, h20, h4, e1, e1', q1, q2, q3, decide_eq_true_eq, decide_eq_false_iff_not] at hc
      have hrun' := run_succ hi (by omega) hrun (fun _ => by omega) fun h => by cases h
      rw [show i + 1 = xs.length by omega] at hrun'
      exact .done _ (.inr (.inr (scan_fin hpre hA hm hpc okDnFin wwDn2 hrun')))

end

end

end ProverAsm.Bus.X64.Sort.IpnP
