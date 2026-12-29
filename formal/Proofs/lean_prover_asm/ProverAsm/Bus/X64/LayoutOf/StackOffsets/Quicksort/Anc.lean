module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.PkStep

/-!
# `quicksort`'s partition loop: the ancestor pivot

`an_step`: the ancestor's word `a` and the pivot are indices of `sizes` (their bounds checks' panics
refuted), to their comparison (`an1`). `an1_step`: when `is_less(a, pivot)` fails every word of `cur`
is at least the pivot, to the equal partition (`eq0`); otherwise the first partition's scan starts as
from `pk`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_an1 : FrameCut an1 := ⟨rfl, fun q hq => by simpa [an1] using hq⟩
theorem frameCut_eq0 : FrameCut eq0 := ⟨rfl, fun q hq => by simpa [eq0] using hq⟩

/-- At the comparison with the ancestor (`an1`): its word `a` (ghost 58), at most every word of
`cur`; `sizes` (ghosts 43, 44); `a`'s and the pivot's sizes' addresses (ghosts 59, 40). -/
def PAN1 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PAN L ℓ m0 sizes xs A cur B e c pp g d ∧ g 58 = BitVec.ofNat 64 a ∧ a < sizes.length ∧
    (∀ x ∈ cur, KeyLe sizes a x) ∧ g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length ∧
    g 59 = szA sp a ∧ g 40 = szA sp (cur.getD pp 0)

/-- At the equal partition (`eq0`): the pivot (its word at ghost 28) at most every word of `cur`;
`sizes` (ghosts 43, 44). -/
def PEQ0 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ (∀ x ∈ cur, KeyLe sizes (cur.getD pp 0) x) ∧
    g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length

/-- The comparison `!is_less(x, y)` of `x`, `y` with the sizes `sx` of `y` and `sy` of `x`. -/
def notLess (sx sy x y : Sym) : SBool := .not (.cmp .eq .W8 (Sort4.lessBit sx sy x y) (.lit 1))

theorem notLess_eval [Kraken.Labels] (E : Env) (sx sy x y : Sym) :
    (notLess sx sy x y).eval E = !Sort4.isLessV (sx.eval E) (sy.eval E) (x.eval E) (y.eval E) := by
  unfold notLess
  simp only [SBool.eval, Sort4.eval_lessBit, CmpOp.apply, low]
  cases Sort4.isLessV (sx.eval E) (sy.eval E) (x.eval E) (y.eval E) <;>
    simp only [show (Sym.lit 1).eval E = 1#64 from rfl] <;> decide

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`an1`'s regions**: the ancestor's word, `a`'s and the pivot's sizes' words, read only. -/
theorem an1_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (e24 : g 24 = reg m0 .r9)
    (h0 : reg m0 .r9 ≠ 0) {a x : Nat} (ha : a < sizes.length) (hx : x < sizes.length)
    (e59 : g 59 = szA sp a) (e40 : g 40 = szA sp x) : RegsOk σ S m0 an1 g ∧ BornApart an1 g := by
  obtain ⟨hall, -⟩ := rsAll_ok hpre
  have hnw := (hall (reg m0 .r9, 8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (by simp [ancRegion]; exact h0))))).1.1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => by cases hr)
  match r, hbr with
  | 5, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    show RegionOk σ S m0 an1 5 (g 24) 8
    rw [e24]
    exact .inr (.inl ⟨by decide, by decide, by decide, hnw, fun i hi => mine_anc hpre h0 hi⟩)
  | 6, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e59]; exact size_regionOk hpre (by decide) (by decide) ha
  | 7, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    rw [e40]; exact size_regionOk hpre (by decide) (by decide) hx
  | r + 8, hbr => cases hbr

/-- **The ancestor's word and the pivot's**: both indices of `sizes`, to their comparison (`an1`). -/
theorem an_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) an (Pq rt σ S m0 an (PAN L ℓ m0 sizes xs A cur B e c pp))
      g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ a g, At2 k m0 128 (Out σ S m0) (Hv m0) an1
        (Pq rt σ S m0 an1 (PAN1 L ℓ m0 sizes xs A cur B e c sp pp a)) g st (rtRel σ.own)) ∨ Stp st) st := by
  obtain ⟨-, -, hreg, -, ⟨hlf, hℓ0, hpv, e28, e24, h0⟩⟩ := hA.p
  obtain ⟨hclo, ⟨-, -, -, hperm, -⟩, -, -, -, -, hanc⟩ := _root_.id hlf
  obtain ⟨a, hua, hasl, hle⟩ : ∃ a, UsizeAt m0.dmem (reg m0 .r9) a ∧ a < sizes.length ∧
      ∀ x ∈ cur, KeyLe sizes a x := by
    rcases hanc with h | ⟨-, h⟩
    · exact absurd (h.symm.trans e24) (Ne.symm h0)
    · exact h
  have hkeep := keeps_at hpre hS hA frameCut_an
  have e17 := base17 hA
  set E := an.envAt k g st.data with hE
  have hslen := slen_lt hpre
  have hw := cur_word hpre hperm (getD_mem hpv.1)
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 a :=
    Coarsen.load_usize (show E.regions[5]? = some (g 24, 8) from rfl)
      (by rw [e24, BitVec.add_zero]; exact anc_of hpre h0 hkeep hua)
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl hclo.2.2.2.1 hkeep
  have Lsp : E.load 4 0 8 = sp := load_sp hpre rfl hclo.2.2.2.1 hkeep
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAn ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- the ancestor's bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (E.load 5 0 8).toNat < (E.load 4 8 8).toNat
    rw [L5, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hslen]
    exact hasl
  · -- the pivot's bounds check: refuted
    refine (panic_false hc.1 ?_).elim
    show (g 28).toNat < (E.load 4 8 8).toNat
    rw [e28, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw.2,
      Nat.mod_eq_of_lt hslen]
    exact hw.1
  · -- the comparison (`an1`)
    have hk' := keeps_leaf hpre hS hA frameCut_an hreg.bornVS hm (ww_of_edgeOkF okAnAn1).1
    set g' := gOf σAnAn1 E with hg'
    have f : ∀ j, j ∈ lfJ → g' j = g j := fix_of (by decide)
    have hlf' : LF L ℓ m0 sizes xs A cur B e c g' st'.data :=
      (hlf.keep hpre fun a ha => frame_kept hpre hS hA frameCut_an hm wrAn.2 (a := a) ha).ghosts f
    have e17' : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := e17_edge hA okAnAn1
    have e58 : g' 58 = BitVec.ofNat 64 a := L5
    have e59 : g' 59 = szA sp a := by
      show (add64 (.load 4 0 8) (.bin .mul .W64 (.load 5 0 8) (.lit 8))).eval E = _
      rw [ev_add, ev_mulLit (a := .load 5 0 8) L5, show (Sym.load 4 0 8).eval E = sp from Lsp,
        BitVec.ofNat_mul]
    have e40 : g' 40 = szA sp (cur.getD pp 0) := by
      show (add64 (.load 4 0 8) (.bin .mul .W64 (.var 28) (.lit 8))).eval E = _
      rw [ev_add, ev_mulLit (a := .var 28) (show (Sym.var 28).eval E = _ from e28),
        show (Sym.load 4 0 8).eval E = sp from Lsp,
        BitVec.ofNat_mul]
    obtain ⟨hreg', hba'⟩ := an1_regs hpre hlf'.1 e17' e24 h0 hasl hw.1 e59 e40
    refine .done _ (.inl ⟨a, g', next_at hpre hS hA frameCut_an frameCut_an1 (by decide) hm hpc okAnAn1
      hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨⟨hlf', hℓ0, hpv.ghosts f, e28, e24, h0⟩, e58, hasl, hle, Lsp, Lsl, e59, e40⟩⟩)
    set E' := an1.envAt k g' st'.data
    have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
    have Lsp' : (Sym.load 4 0 8).eval E' = sp := load_sp hpre (B := an1) (g := g') rfl hlf'.1.2.2.2.1 hk'
    change q ∈ clos2 ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := an1) rfl e17' hlf'.1 hk' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact al_var (B' := an1) (r := 5) 8 rfl
    · show (szL (.var 58)).eval E' = E'.base 6 + BitVec.ofInt 64 0
      rw [base_of (B := an1) (r := 6) (j := 59) (n := 8) rfl, z0, BitVec.add_zero, szL, ev_add, mul8,
        ev_mulLit (a := .var 58) (show (Sym.var 58).eval E' = _ from e58), Lsp', e59, BitVec.ofNat_mul]
    · show (szL (.var 28)).eval E' = E'.base 7 + BitVec.ofInt 64 0
      rw [base_of (B := an1) (r := 7) (j := 40) (n := 8) rfl, z0, BitVec.add_zero, szL, ev_add, mul8,
        ev_mulLit (a := .var 28) (show (Sym.var 28).eval E' = _ from e28), Lsp', e40, BitVec.ofNat_mul]

/-- **`eq0`'s regions**: the pivot's word. -/
theorem eq0_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {pp : Nat} (hpv : Piv cur pp g) :
    RegsOk σ S m0 eq0 g ∧ BornApart eq0 g := by
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 eq0 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by have := hpv.1; omega)
    | r + 6, hbr => cases hbr
  · simp only [eq0, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    omega

/-- **The comparison with the ancestor**: when `is_less(a, pivot)` fails, the equal partition
(`eq0`); otherwise the first partition's scan from `cur`'s word `0` (`a0`, `b0`, `pv`). The scratch's
bounds check, the pivot's and the copy at `pp = n` refuted. -/
theorem an1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp a : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) an1
      (Pq rt σ S m0 an1 (PAN1 L ℓ m0 sizes xs A cur B e c sp pp a)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) eq0
        (Pq rt σ S m0 eq0 (PEQ0 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      (∃ t g, At2 k m0 128 (Out σ S m0) (Hv m0) a0
        (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp 0 t)) g st (rtRel σ.own)) ∨
      (∃ t g, At2 k m0 128 (Out σ S m0) (Hv m0) b0
        (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp 0 t)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) pv
        (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, ⟨⟨hlf, hℓ0, hpv, e28, -, -⟩, e58, hasl, hle, e43, e44, e59, e40⟩⟩ := hA.p
  obtain ⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_an1
  set E := an1.envAt k g st.data with hE
  have hpe : PE E cur.length pp := pe_of hpre hA hlf hpv
  have hw := cur_word hpre hperm (getD_mem hpv.1)
  have Lsl : E.load 4 8 8 = BitVec.ofNat 64 sizes.length := load_slen hpre rfl hclo.2.2.2.1 hkeep
  have hpanic : (E.vars 28).toNat < (E.load 4 8 8).toNat := by
    rw [show E.vars 28 = g 28 from rfl, e28, Lsl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  have hfr : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → LF L ℓ m0 sizes xs A cur B e c g st'.data :=
    fun hm hw => hlf.keep hpre fun a ha => frame_kept hpre hS hA frameCut_an1 hm hw (a := a) ha
  have hg : ∀ {σ'}, (lfJ.all fun j => decide (sv σ' j = .var j)) = true →
      sv σ' 28 = .var 28 → sv σ' 43 = .load 4 0 8 → sv σ' 44 = .load 4 8 8 →
      sv σ' 30 = .var 22 → sv σ' 31 = add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)) →
      sv σ' 32 = .lit 0 → sv σ' 34 = ppS → StartG cur sizes sp pp g E (gOf σ' E) :=
    fun hf h28 => startG_of hpre rfl hclo hkeep (fix_of hf) (by unfold gOf; rw [h28]; exact e28)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAn1
    ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `!is_less(a, pivot)`: the equal partition (`eq0`)
    have c : (notLess (.load 7 0 8) (.load 6 0 8) (.var 58) (.var 28)).eval E = true := hc.1
    have hsa : a < 2 ^ 64 := by have := slen_lt hpre; omega
    have L6 : E.load 6 0 8 = BitVec.ofNat 64 (sizes.getD a 0) :=
      load_size' hpre (show E.regions[6]? = some (szA sp a, 8) by rw [← e59]; rfl) hkeep hasl
    have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
      load_size' hpre (show E.regions[7]? = some (szA sp (cur.getD pp 0), 8) by rw [← e40]; rfl)
        hkeep hw.1
    rw [notLess_eval, show (Sym.load 7 0 8).eval E = E.load 7 0 8 from rfl,
      show (Sym.load 6 0 8).eval E = E.load 6 0 8 from rfl, L6, L7,
      show (Sym.var 58).eval E = g 58 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e58, e28,
      isLessV_key sizes hsa hw.2 (size_lt hpre _) (size_lt hpre _)] at c
    have hpa : KeyLe sizes (cur.getD pp 0) a := keyLe_of_not_lt (by simpa using c)
    have hk' := keeps_leaf hpre hS hA frameCut_an1 hreg.bornVS hm (ww_of_edgeOkF okAn1Eq0).1
    have e17' := e17_edge hA okAn1Eq0
    obtain ⟨hreg', hba'⟩ := eq0_regs hpre (g := gOf [] E) hperm hclo e17' e22 hpv
    refine .done _ (.inl ⟨_, next_at hpre hS hA frameCut_an1 frameCut_eq0 (by decide) hm hpc okAn1Eq0
      hreg' hba' (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨hfr hm wrAn1.1, hℓ0, hpv, e28, fun x hx => keyLe_trans sizes hpa (hle x hx), e43, e44⟩⟩)
    change q ∈ clos2 ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := eq0) rfl e17' hclo hk' q hq
    simp only [pvAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact al_var (B' := eq0) (r := 5) 8 rfl
    · show (add64 (.var 22) pp8S).eval (eq0.envAt k (gOf [] E) st'.data) =
        (eq0.envAt k (gOf [] E) st'.data).base 5 + BitVec.ofInt 64 0
      rw [base_of (B := eq0) (r := 5) (j := 26) (n := 8) rfl, ev_add]
      show g 22 + (g 26 - g 22) = g 26 + 0#64
      rw [BitVec.add_zero, add_sub_cancel]
  · exact (hpe.short hc.1).elim
  · exact (hpe.ppn hc.1).elim
  · -- the pivot `cur`'s word `0`: its turn (`pv`)
    have c' : posC.eval E = true := hc.2.1
    rw [hpe.pos] at c'
    obtain rfl : pp = 0 := of_decide_eq_true c'
    exact .done _ (.inr (.inr (.inr (.inl ⟨_, start_pv hpre hS hA frameCut_an1 hreg.bornVS hm hpc
      okAn1Pv (hfr hm wrAn1.2.2.2.1) hℓ0 hpv (hg (by decide) rfl rfl rfl rfl rfl rfl rfl) rfl⟩))))
  · exact (panic_false hc.1 hpanic).elim
  · -- fewer than four words before the pivot: the single-word loop (`b0`)
    have c' : posC.eval E = false := hc.2.1
    rw [hpe.pos] at c'
    exact .done _ (.inr (.inr (.inl ⟨pp, _, start_b0 hpre hS hA frameCut_an1 hreg.bornVS hm hpc
      okAn1B0 (hfr hm wrAn1.2.2.2.2.2.1) hℓ0 hpv (hg (by decide) rfl rfl rfl rfl rfl rfl rfl) rfl
      (Nat.pos_of_ne_zero (of_decide_eq_false c'))⟩)))
  · exact (panic_false hc.1 hpanic).elim
  · -- at least four words before the pivot: the unrolled loop (`a0`)
    have c' : fourC.eval E = false := hc.2.1
    rw [hpe.four] at c'
    exact .done _ (.inr (.inl ⟨pp, _, start_a0 hpre hS hA frameCut_an1 hreg.bornVS hm hpc
      okAn1A0 (hfr hm wrAn1.2.2.2.2.2.2.2) hℓ0 hpv (hg (by decide) rfl rfl rfl rfl rfl rfl rfl) rfl
      (Nat.le_of_not_lt (of_decide_eq_false c'))⟩))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
