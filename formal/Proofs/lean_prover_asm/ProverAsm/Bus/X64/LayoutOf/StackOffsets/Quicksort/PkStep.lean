module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Scan

/-!
# `quicksort`'s first partition: from the pivot's choice

`pk_step`: the limit less one saved; with an ancestor pivot to its comparison (`an`); without, the
scan from `cur`'s word `0` to the pivot: its unrolled loop (`a0`, at least four words before the
pivot), its single-word loop (`b0`), or the pivot's turn (`pv`, the pivot `cur`'s word `0`). The
pivot's bounds check, the scratch's (`k ≥ n`) and the copy at `pp = n` are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The ghosts the loop's facts read. -/
abbrev lfJ : List Nat := [22, 23, 24, 25, 26, 18, 19, 20, 21, 42]

/-- **The loop's facts at other ghosts** that agree on `lfJ`. -/
theorem LF.ghosts {ℓ : Nat} {A cur B : List Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : LF L ℓ m0 sizes xs A cur B e c g d) (f : ∀ j, j ∈ lfJ → g' j = g j) :
    LF L ℓ m0 sizes xs A cur B e c g' d := by
  obtain ⟨⟨e18, e19, e20, e21, e42⟩, ⟨e22, e23, hv, hperm, hks⟩, h33, e25, hℓ, hℓL, hanc⟩ := h
  refine ⟨⟨by rw [f 18 (by simp)]; exact e18, by rw [f 19 (by simp)]; exact e19,
    by rw [f 20 (by simp)]; exact e20, by rw [f 21 (by simp)]; exact e21,
    by rw [f 42 (by simp)]; exact e42⟩,
    ⟨by rw [f 22 (by simp)]; exact e22, by rw [f 23 (by simp)]; exact e23, hv, hperm, hks⟩, h33,
    by rw [f 25 (by simp)]; exact e25, hℓ, hℓL, ?_⟩
  unfold Anc; rw [f 24 (by simp)]; exact hanc

/-- An edge's ghosts outside `σ'` kept, on `J`. -/
theorem fix_of {σ' : List (Nat × Sym)} {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    {J : List Nat} (h : J.all (fun j => decide (sv σ' j = .var j)) = true) :
    ∀ j, j ∈ J → gOf σ' (B.envAt k g d) j = g j := fun j hj => by
  have := List.all_eq_true.mp h j hj
  simp only [decide_eq_true_eq] at this
  show (sv σ' j).eval _ = _
  rw [this]
  rfl

omit [Host] in
/-- The pivot at other ghosts that agree on `lfJ`. -/
theorem Piv.ghosts {cur : List Nat} {pp : Nat} {g g' : Nat → BitVec 64} (h : Piv cur pp g)
    (f : ∀ j, j ∈ lfJ → g' j = g j) : Piv cur pp g' :=
  ⟨h.1, by rw [f 26 (by simp), f 22 (by simp)]; exact h.2⟩

omit [Host] in
/-- `a < a + x` when `a + x` does not wrap: `x` is positive. -/
theorem ult_add_ofNat {a : BitVec 64} {x : Nat} (h : a.toNat + x < 2 ^ 64) :
    decide (a.toNat < (a + BitVec.ofNat 64 x).toNat) = decide (0 < x) := by
  rw [toNat_add_ofNat _ _ h]
  by_cases hx : 0 < x <;> simp [hx]

/-! ## The pivot's checks

At `pk`, `an1` and `eq0` the code checks the scratch's length, then `pp = n`, then whether a word
precedes the pivot (`pp > 0`), then whether four do (`pp ≥ 4`). -/

/-- **The pivot's environment**: `cur` at ghost 22 below `2^64`, its length (ghost 23) at most the
scratch's (ghost 2), the pivot `pp` (ghost 26) in it. -/
def PE [Kraken.Labels] (E : Env) (n pp : Nat) : Prop :=
  (E.vars 22).toNat + 8 * n < 2 ^ 64 ∧ pp < n ∧ ppS.eval E = BitVec.ofNat 64 pp ∧
    E.vars 23 = BitVec.ofNat 64 n ∧ n ≤ (E.vars 2).toNat

/-- The pivot's environment at a cut with the loop's facts. -/
theorem pe_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) B P g st (rtRel σ.own)) {ℓ pp : Nat} {A cur B' : List Nat}
    {d : MachineData} (hlf : LF L ℓ m0 sizes xs A cur B' e c g d) (hpv : Piv cur pp g) :
    PE (B.envAt k g st.data) cur.length pp := by
  obtain ⟨-, ⟨e22, e23, -, hperm, -⟩, -⟩ := hlf
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B').length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hend := v_end hpre
  have hpp := hpv.1
  have h22 : (g 22).toNat = (reg m0 .rdi).toNat + 8 * A.length := by
    rw [e22, toNat_add_ofNat _ _ (by omega)]
  refine ⟨by show (g 22).toNat + _ < _; omega, hpp, ev_ppS hpv.2 (by omega), e23, ?_⟩
  show cur.length ≤ (g 2).toNat
  rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
  omega

/-- A word precedes the pivot: `v + 8 pp` is not above `v`. -/
def posC : SBool := .not (.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64 ppS (.lit 8))))

/-- Four words precede the pivot: `v + 8 (pp - 3)`, saturating, is not above `v`. -/
def fourC : SBool := .not (.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64
  (Sym.ite (.not (.cmp .ult .W64 ppS (.lit 3))) (.bin .sub .W64 ppS (.lit 3)) (.lit 0)) (.lit 8))))

section
variable [Kraken.Labels] {E : Env} {n pp : Nat}

omit [Host] in
/-- The scratch's bounds check (`n > k`) fails. -/
theorem PE.short (h : PE E n pp) (c : (SBool.cmp .ult .W64 (.var 2) (.var 23)).eval E = true) :
    False := by
  obtain ⟨h22, hpp, -, h23, h2⟩ := h
  rw [ev_ult, show (Sym.var 23).eval E = E.vars 23 from rfl, h23, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at c
  exact absurd (of_decide_eq_true c) (by show ¬(E.vars 2).toNat < n; omega)

omit [Host] in
/-- `pp = n` fails. -/
theorem PE.ppn (h : PE E n pp) (c : (SBool.cmp .eq .W64 ppS (.var 23)).eval E = true) : False := by
  obtain ⟨h22, hpp, hppS, h23, -⟩ := h
  rw [ev_eq64, hppS, show (Sym.var 23).eval E = E.vars 23 from rfl, h23] at c
  have := congrArg BitVec.toNat (of_decide_eq_true c)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

omit [Host] in
/-- Whether a word precedes the pivot. -/
theorem PE.pos (h : PE E n pp) : posC.eval E = decide (pp = 0) := by
  obtain ⟨h22, hpp, hppS, -, -⟩ := h
  show (!(SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64 ppS (.lit 8)))).eval E) = _
  rw [ev_ult, ev_vAt hppS, show (Sym.var 22).eval E = E.vars 22 from rfl,
    ult_add_ofNat (by omega)]
  by_cases h0 : pp = 0 <;> simp [h0]; omega

omit [Host] in
/-- Whether four words precede the pivot. -/
theorem PE.four (h : PE E n pp) : fourC.eval E = decide (pp < 4) := by
  obtain ⟨h22, hpp, hppS, -, -⟩ := h
  show (!(SBool.cmp .ult .W64 (.var 22) (add64 (.var 22) (.bin .mul .W64
      (Sym.ite (.not (.cmp .ult .W64 ppS (.lit 3))) (.bin .sub .W64 ppS (.lit 3)) (.lit 0))
      (.lit 8)))).eval E) = _
  rw [ev_ult, ev_vAt (ev_sat3 hppS (by omega)), show (Sym.var 22).eval E = E.vars 22 from rfl,
    ult_add_ofNat (by omega)]
  by_cases h4 : pp < 4 <;> simp [h4] <;> omega

end

/-! ## The scan's start -/

/-- **The scan's ghosts at its start** (`σ'`'s, from the environment `E` at the ghosts `g`): the
pivot's word, `sizes`, RDX at `cur`'s word `0`, RCX past the scratch's `n` words, no left word, the
scan's end `pp`; the loop's ghosts kept. -/
def StartG [Kraken.Labels] (cur sizes : List Nat) (sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64)
    (E : Env) (g' : Nat → BitVec 64) : Prop :=
  g' 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g' 43 = sp ∧ g' 44 = BitVec.ofNat 64 sizes.length ∧
    g' 30 = E.vars 22 ∧ g' 31 = (add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))).eval E ∧
    g' 32 = 0#64 ∧ g' 34 = ppS.eval E ∧ ∀ j, j ∈ lfJ → g' j = g j

/-- **The scan's ghosts** from an edge that sets them as `pk`'s and `an1`'s edges do. -/
theorem startG_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[4]? = some (21, 16)) (hclo : Clo m0 e c g)
    (hk : Keeps σ S m0 d.dmem) {σ' : List (Nat × Sym)} {cur : List Nat} {pp : Nat}
    (hfix : ∀ j, j ∈ lfJ → gOf σ' (B.envAt k g d) j = g j)
    (h28 : gOf σ' (B.envAt k g d) 28 = BitVec.ofNat 64 (cur.getD pp 0))
    (h43 : sv σ' 43 = .load 4 0 8) (h44 : sv σ' 44 = .load 4 8 8) (h30 : sv σ' 30 = .var 22)
    (h31 : sv σ' 31 = add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8))) (h32 : sv σ' 32 = .lit 0)
    (h34 : sv σ' 34 = ppS) : StartG cur sizes sp pp g (B.envAt k g d) (gOf σ' (B.envAt k g d)) := by
  refine ⟨h28, ?_, ?_, ?_, ?_, ?_, ?_, hfix⟩ <;> unfold gOf
  · rw [h43]; exact load_sp hpre hr hclo.2.2.2.1 hk
  · rw [h44]; exact load_slen hpre hr hclo.2.2.2.1 hk
  · rw [h30]; rfl
  · rw [h31]
  · rw [h32]; rfl
  · rw [h34]

/-- **The scan's start**: its facts at `cur`'s word `0`, its end `pp`. -/
theorem scan_start (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own)) {ℓ pp : Nat}
    {A cur B : List Nat} {d : MachineData} (hlf : LF L ℓ m0 sizes xs A cur B e c g d) (hℓ0 : 1 ≤ ℓ)
    (hpv : Piv cur pp g) {g' : Nat → BitVec 64}
    (hg : StartG cur sizes sp pp g (A'.envAt k g st.data) g') {q : Nat → Bool} :
    ScanW q L ℓ m0 sizes xs A cur B e c sp pp 0 pp g' d := by
  obtain ⟨e28, e43, e44, e30, e31, e32, e34, hfix⟩ := hg
  have hpe := pe_of hpre hA hlf hpv
  refine ⟨hlf.ghosts hfix, hℓ0, hpv.ghosts hfix, e28, e43, e44,
    by rw [e30, hfix 22 (by simp)]; simp, ?_, by rw [e32]; simp, by rw [e34]; exact hpe.2.2.1,
    Nat.zero_le _, .inl rfl, parts_nil⟩
  rw [e31, ev_add, ev_mulLit (a := .var 23) hpe.2.2.2.1, Nat.sub_zero, Nat.mul_comm]
  exact congrArg (· + _) (hA.fixed.regs .rdx)

/-- **The scan's start at `pv`**: the pivot `cur`'s word `0`, its slot the scratch's word `n - 1`. -/
theorem start_pv (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hbA : BornVS m0 A' g) (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + pv.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' pv 5 Sy (writable A') = true) {ℓ : Nat} {A cur B : List Nat}
    (hlf : LF L ℓ m0 sizes xs A cur B e c g st'.data) (hℓ0 : 1 ≤ ℓ) (hpv : Piv cur 0 g)
    (hg : StartG cur sizes sp 0 g (A'.envAt k g st.data) (gOf σ' (A'.envAt k g st.data)))
    (e57 : gOf σ' (A'.envAt k g st.data) 57 = (add64 (add64 (add64 (.var 3)
      (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8)))
      (.lit 18446744073709551608)).eval (A'.envAt k g st.data)) :
    At2 k m0 128 (Out σ S m0) (Hv m0) pv (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp 0))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  set E := A'.envAt k g st.data
  have hpe := pe_of hpre hA hlf hpv
  refine to_pv hpre hS hA hcA hm hpc hok (keeps_leaf hpre hS hA hcA hbA hm (ww_of_edgeOkF hok).1)
    ⟨scan_start hpre hA hlf hℓ0 hpv hg, ?_⟩
  rw [e57, ev_add, ev_add, ev_add, ev_mulLit (a := .var 23) hpe.2.2.2.1,
    ev_mulLit (a := .lit 0) (y := 0) rfl,
    show (Sym.var 3).eval E = reg m0 .rdx from hA.fixed.regs .rdx, List.take_zero, List.filter_nil,
    List.length_nil, Nat.sub_zero, Nat.zero_mul, BitVec.add_zero,
    show cur.length * 8 = 8 * (cur.length - 1) + 8 by have := hpe.2.1; omega, BitVec.ofNat_add,
    BitVec.add_assoc, BitVec.add_assoc,
    show (Sym.lit 18446744073709551608).eval E = BitVec.ofNat 64 18446744073709551608 from rfl,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 by decide, BitVec.add_zero]

/-- **The scan's start at `b0`**: fewer than four words before the pivot, at least one. -/
theorem start_b0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hbA : BornVS m0 A' g) (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + b0.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' b0 5 Sy (writable A') = true) {ℓ pp : Nat} {A cur B : List Nat}
    (hlf : LF L ℓ m0 sizes xs A cur B e c g st'.data) (hℓ0 : 1 ≤ ℓ) (hpv : Piv cur pp g)
    (hg : StartG cur sizes sp pp g (A'.envAt k g st.data) (gOf σ' (A'.envAt k g st.data)))
    (e33 : gOf σ' (A'.envAt k g st.data) 33 =
      (add64 (.var 22) (.bin .mul .W64 ppS (.lit 8))).eval (A'.envAt k g st.data)) (h0 : 0 < pp) :
    At2 k m0 128 (Out σ S m0) (Hv m0) b0
      (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp 0 pp))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) :=
  to_b0 hpre hS hA hcA hm hpc hok (keeps_leaf hpre hS hA hcA hbA hm (ww_of_edgeOkF hok).1)
    ⟨scan_start hpre hA hlf hℓ0 hpv hg, by
      rw [e33, ev_vAt (pe_of hpre hA hlf hpv).2.2.1, hg.2.2.2.2.2.2.2 22 (by simp)]; rfl, h0⟩

/-- **The scan's start at `a0`**: at least four words before the pivot. -/
theorem start_a0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hbA : BornVS m0 A' g) (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + a0.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' a0 5 Sy (writable A') = true) {ℓ pp : Nat} {A cur B : List Nat}
    (hlf : LF L ℓ m0 sizes xs A cur B e c g st'.data) (hℓ0 : 1 ≤ ℓ) (hpv : Piv cur pp g)
    (hg : StartG cur sizes sp pp g (A'.envAt k g st.data) (gOf σ' (A'.envAt k g st.data)))
    (e33 : gOf σ' (A'.envAt k g st.data) 33 = (add64 (.var 22) (.bin .mul .W64
      (Sym.ite (.not (.cmp .ult .W64 ppS (.lit 3))) (.bin .sub .W64 ppS (.lit 3)) (.lit 0))
      (.lit 8))).eval (A'.envAt k g st.data)) (h4 : 4 ≤ pp) :
    At2 k m0 128 (Out σ S m0) (Hv m0) a0
      (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp 0 pp))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have hpe := pe_of hpre hA hlf hpv
  exact to_a0 hpre hS hA hcA hm hpc hok (keeps_leaf hpre hS hA hcA hbA hm (ww_of_edgeOkF hok).1)
    ⟨scan_start hpre hA hlf hℓ0 hpv hg, by
      rw [e33, ev_vAt (ev_sat3 hpe.2.2.1 (by have := hpe.1; have := hpe.2.1; omega)),
        hg.2.2.2.2.2.2.2 22 (by simp)]; rfl, h4⟩

/-- **The pivot's choice** (`pk`): with an ancestor pivot to its comparison (`an`); without, the
scan's start at the unrolled loop (`a0`, at least four words before the pivot), the single-word loop
(`b0`) or the pivot's turn (`pv`, the pivot `cur`'s word `0`). The scratch's bounds check, the
pivot's and the copy at `pp = n` refuted. -/
theorem pk_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) pk (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c))
      g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ pp g, At2 k m0 128 (Out σ S m0) (Hv m0) an
        (Pq rt σ S m0 an (PAN L ℓ m0 sizes xs A cur B e c pp)) g st (rtRel σ.own)) ∨
      (∃ pp t g, At2 k m0 128 (Out σ S m0) (Hv m0) a0
        (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp 0 t)) g st (rtRel σ.own)) ∨
      (∃ pp t g, At2 k m0 128 (Out σ S m0) (Hv m0) b0
        (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp 0 t)) g st (rtRel σ.own)) ∨
      (∃ pp g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
        (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, ⟨hlf, hℓ0, pp, hpv⟩⟩ := hA.p
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -, -, -, -, hanc⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_pk
  set E := pk.envAt k g st.data with hE
  have hpe : PE E cur.length pp := pe_of hpre hA hlf hpv
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD pp 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpv.1
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl hclo.2.2.2.1 hkeep
  have hw := cur_word hpre hperm (getD_mem hpv.1)
  have hpanic : (E.load 5 0 8).toNat < (E.load 4 8 8).toNat := by
    rw [L5, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  have hfr : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → LF L ℓ m0 sizes xs A cur B e c g st'.data :=
    fun hm hw => hlf.keep hpre fun a ha => frame_kept hpre hS hA frameCut_pk hm hw (a := a) ha
  have hg : ∀ {σ'}, (lfJ.all fun j => decide (sv σ' j = .var j)) = true →
      sv σ' 28 = .load 5 0 8 → sv σ' 43 = .load 4 0 8 → sv σ' 44 = .load 4 8 8 →
      sv σ' 30 = .var 22 → sv σ' 31 = add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)) →
      sv σ' 32 = .lit 0 → sv σ' 34 = ppS → StartG cur sizes sp pp g E (gOf σ' E) :=
    fun hf h28 => startG_of hpre rfl hclo hkeep (fix_of hf) (by unfold gOf; rw [h28]; exact L5)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPk
    ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (hpe.short hc.1).elim
  · exact (hpe.ppn hc.1).elim
  · -- the pivot `cur`'s word `0`: its turn (`pv`)
    have c : posC.eval E = true := hc.2.1
    rw [hpe.pos] at c
    obtain rfl : pp = 0 := of_decide_eq_true c
    exact .done _ (.inr (.inr (.inr (.inl ⟨0, _, start_pv hpre hS hA frameCut_pk hreg.bornVS hm hpc
      okPkPv (hfr hm wrPk.2.2.1) hℓ0 hpv (hg (by decide) rfl rfl rfl rfl rfl rfl rfl) rfl⟩))))
  · exact (panic_false hc.1 hpanic).elim
  · -- fewer than four words before the pivot: the single-word loop (`b0`)
    have c : posC.eval E = false := hc.2.1
    rw [hpe.pos] at c
    exact .done _ (.inr (.inr (.inl ⟨pp, pp, _, start_b0 hpre hS hA frameCut_pk hreg.bornVS hm hpc
      okPkB0 (hfr hm wrPk.2.2.2.2.1) hℓ0 hpv (hg (by decide) rfl rfl rfl rfl rfl rfl rfl) rfl
      (Nat.pos_of_ne_zero (of_decide_eq_false c))⟩)))
  · exact (panic_false hc.1 hpanic).elim
  · -- at least four words before the pivot: the unrolled loop (`a0`)
    have c : fourC.eval E = false := hc.2.1
    rw [hpe.four] at c
    exact .done _ (.inr (.inl ⟨pp, pp, _, start_a0 hpre hS hA frameCut_pk hreg.bornVS hm hpc
      okPkA0 (hfr hm wrPk.2.2.2.2.2.2.1) hℓ0 hpv (hg (by decide) rfl rfl rfl rfl rfl rfl rfl) rfl
      (Nat.le_of_not_lt (of_decide_eq_false c))⟩))
  · -- an ancestor pivot (`an`)
    have c := hc.1
    change (SBool.cmp .eq .W64 (.var 24) (.lit 0)).eval E = false at c
    rw [ev_eq64] at c
    have h24 : g 24 ≠ 0 := fun h => by
      simp only [decide_eq_false_iff_not] at c
      exact c (by rw [show (Sym.var 24).eval E = g 24 from rfl, h]; rfl)
    obtain ⟨e24, -⟩ := hanc.resolve_left h24
    have hk' := keeps_leaf hpre hS hA frameCut_pk hreg.bornVS hm (ww_of_edgeOkF okPkAn).1
    have f : ∀ j, j ∈ lfJ → gOf σPkAn E j = g j := fix_of (by decide)
    exact .done _ (.inl ⟨pp, _, to_an hpre hS hA frameCut_pk hm hpc okPkAn hk'
      ⟨(hfr hm wrPk.2.2.2.2.2.2.2).ghosts f, hℓ0, hpv.ghosts f, L5, e24, e24 ▸ h24⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
