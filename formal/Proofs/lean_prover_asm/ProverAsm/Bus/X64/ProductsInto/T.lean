module

public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.ProductsInto.K2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.K2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: the tail's head

`t_step`: the return when the tail's row is the last, else the row's body (`b`); the bound check's
panic is unreachable.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Coarsen
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wT := run code (jumpTable code) cuts t.i t.S

/-- The edge to `b`: RDI four times the row, the row's tuple. -/
def σT2 : List (Nat × Sym) :=
  [(34, .bin .mul .W64 (.var 27) (.lit 4)), (35, elemAt (.bin .mul .W64 (.var 27) (.lit 4)))]

/-- The tail's test: the row is the last. -/
def lastRow : SBool := .cmp .eq .W64 (.var 28) (.var 29)

/-- The tail's bound check. -/
def rowIn : SBool := .not (.cmp .ult .W64 (.bin .mul .W64 (.var 27) (.lit 4)) (.var 4))

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData}

omit [Host] in
/-- Two offsets into a range that ends at most at `2 ^ 64` and starts above 0 or ends below it. -/
theorem add_ofNat_inj {a : BitVec 64} {i n : Nat} (hi : i ≤ n) (hn : a.toNat + n ≤ 2 ^ 64)
    (ha : 0 < a.toNat ∨ a.toNat + n < 2 ^ 64) (he : a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 n) :
    i = n := by
  have h := congrArg BitVec.toNat he
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  have hN : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [hN] at h hn ha
  have := a.isLt
  rw [hN] at this
  omega

/-- The tail's last-row test. -/
theorem out_end_beq (hpre : PIPre S cur m0) {i : Nat} (hi : i ≤ cur.length / 4) :
    (reg m0 .rdx + BitVec.ofNat 64 (24 * i) == reg m0 .rdx + BitVec.ofNat 64 (24 * (cur.length / 4))) =
      decide (i = cur.length / 4) := by
  obtain ⟨hnw, hap⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.1
  have hsf := stack_facts hpre
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub_toNat hpre le_rfl] at hap
  by_cases h : i = cur.length / 4
  · subst h; simp
  · rw [decide_eq_false h]
    exact beq_false_of_ne fun he => h (by
      have := add_ofNat_inj (by omega) hnw (by omega) he
      omega)

/-- **The tail's head**: the return, or the row's body. -/
theorem t_step (hp : Placed code k) (hpre : PIPre S cur m0) (hS : 3704 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) t (Pt S cur m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) b (Pb S cur m0) g' st' ∧ g' 27 = g 27) ∨
        Done S cur m0 st') st := by
  have hP := hA.p
  have hB := hP.toBase
  obtain ⟨h4, h2, h3r, h5r, hl24⟩ := lens_of hpre hA.fixed
  have h63 := len_bound hpre
  have hnwo := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  have hnwi := (pre_parts hpre).2.2.2.2.1.1
  unfold NoWrap at hnwo hnwi
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h18 := g18_of hA rfl rfl
  have h19 := g19_of hA rfl rfl
  have htal := (tbl_parts hpre).2.2.2
  have hrow := hP.row
  have hi64 : (g 27).toNat < 2 ^ 64 := (g 27).isLt
  have hlast : lastRow.eval (t.envAt k g st.data) = decide ((g 27).toNat = cur.length / 4) := by
    show CmpOp.apply .eq .W64 (g 28) (g 29) = _
    rw [beq64, hP.r9, hP.rbx]
    exact out_end_beq hpre hrow
  have hin : rowIn.eval (t.envAt k g st.data) = !decide (4 * (g 27).toNat < cur.length) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (g 27) (BitVec.ofNat 64 4)) (g 4)) = _
    rw [bult, bmul, h4, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show (g 27).toNat * 4 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show cur.length < 2 ^ 64 by omega), Nat.mul_comm]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return: every row written
    have c1 : lastRow.eval (t.envAt k g st.data) = true := hc.1
    rw [hlast] at c1
    simp only [decide_eq_true_eq] at c1
    have hM := mem_dirty hpre hS rfl hA hB hm (by decide +kernel)
    have hs := same_dirty hpre hS rfl hA hB hm (by decide +kernel)
    obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc (lim := dirtyB) (by decide +kernel)
    refine .done _ (.inr (.inl ⟨e1, e2, post_of hpre hM ((hm.df).trans hB.df) ?_ ?_
      (fun j hj _ => (hP.rows.frame hs (fun a h ho => out_not_scratch0 hpre ho h) hpre) j hj
        (.inl (by omega))) e3⟩))
    · rw [show reg st'.data .rax = _ from hm.regs .rax (.var 3) rfl]; exact h3r
    · rw [show reg st'.data .rdx = _ from hm.regs .rdx (.var 2) rfl]
      show (g 2).toNat = _
      rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · -- `panic_bounds_check`: impossible, the row is in bounds
    have c1 : rowIn.eval (t.envAt k g st.data) = true := hc.1
    have c2 : lastRow.eval (t.envAt k g st.data) = false := hc.2.1
    rw [hin] at c1
    rw [hlast] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1 c2
    omega
  · -- the row's body
    have c1 : rowIn.eval (t.envAt k g st.data) = false := hc.1
    have c2 : lastRow.eval (t.envAt k g st.data) = false := hc.2.1
    rw [hin] at c1
    rw [hlast] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at c1 c2
    have hi : (g 27).toNat < cur.length / 4 := by omega
    have hM := mem_dirty hpre hS rfl hA hB hm (by decide +kernel)
    have hs := same_dirty hpre hS rfl hA hB hm (by decide +kernel)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hd4 : 4 * (g 27).toNat + 4 ≤ cur.length := by omega
    have hrdi : BinOp.apply .mul .W64 (g 27) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (4 * (g 27).toNat) := by
      rw [bmul]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show (g 27).toNat * 4 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 4 * (g 27).toNat < 2 ^ 64 by omega), Nat.mul_comm]
    have g34 : gOf σT2 (t.envAt k g st.data) 34 = BitVec.ofNat 64 (4 * (g 27).toNat) := hrdi
    have g35 : gOf σT2 (t.envAt k g st.data) 35 = reg m0 .rdi + BitVec.ofNat 64 (96 * (g 27).toNat) := by
      show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (g 27) (BitVec.ofNat 64 4))
        (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 27) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 8)) = _
      rw [hrdi]
      simp only [badd, bmul]
      rw [m3x8 _ (by omega), h5r]; congr 2; omega
    have g28 : gOf σT2 (t.envAt k g st.data) 28 = reg m0 .rdx + BitVec.ofNat 64 (24 * (g 27).toNat) := hP.r9
    obtain ⟨hmpi, hnwi', hapi, hnoti⟩ := input_part hpre (by omega) (o := 96 * (g 27).toNat)
      (n := 96) (by decide) (by omega)
    obtain ⟨hmpo, hnwo', hapo, -, hnoto⟩ := output_part hpre (by omega)
      (o := 24 * (g 27).toNat) (n := 24) (by decide) (by omega)
    obtain ⟨hgn, -, hgi, hgo⟩ := got_facts hpre
    obtain ⟨htn, -, -, -⟩ := tbl_parts hpre
    have hti := tbl_apart_in hpre (by omega)
    have hto := tbl_apart_out hpre (by omega)
    have hio := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1
    unfold NoWrap at hgn htn hnwi' hnwo'
    unfold Apart at hgi hgo hti hto hio
    have hei := toNat_add_ofNat (reg m0 .rdi) (96 * (g 27).toNat) (by omega)
    have heo := toNat_add_ofNat (reg m0 .rdx) (24 * (g 27).toNat) (by omega)
    have hb5 : (b.regions (gOf σT2 (t.envAt k g st.data)))[5]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (96 * (g 27).toNat), 96) := by
      rw [← g35]; rfl
    have hb6 : (b.regions (gOf σT2 (t.envAt k g st.data)))[6]? =
        some (reg m0 .rdx + BitVec.ofNat 64 (24 * (g 27).toNat), 24) := by
      rw [← g28]; rfl
    have hlow := fun {bb : BitVec 64} {nn : Nat} (hst : Apart bb nn (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
        (hg : Apart bb nn (gotAddr "memcpy") 8) (ht : Apart bb nn tblAddr 32) {r2 : Nat} {b2 : BitVec 64}
        {n2 : Nat} (hr : r2 < 5) (h : (b.regions (gOf σT2 (t.envAt k g st.data)))[r2]? = some (b2, n2)) =>
      apart_low hpre hS (B := b) (g' := gOf σT2 (t.envAt k g st.data)) rfl h17 h18 h19 hB.loc hB.ret
        hst hg ht hr h
    refine .done _ (.inl ⟨_, hA.next (B := b) hm hpc (σ := σT2) (p := 5) (lim := dirtyB)
      (by decide +kernel) ?_ ?_ (alignB_ok (c := b) (g := gOf σT2 (t.envAt k g st.data)) rfl hB.loc h19
        htal _)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨hM, (hm.df).trans hB.df, hB.loc, hB.ret⟩, hi, hP.r9, hP.rbx, ?_, g34, g35,
        hP.rows.frame hs (fun a h ho => out_not_scratch0 hpre ho h) hpre⟩, rfl⟩)
    · -- the row's tuple and its output, new at the edge
      intro r hr bb n hb
      have hlt : ∀ r2 b2 n2, (b.regions (gOf σT2 (t.envAt k g st.data)))[r2]? = some (b2, n2) →
          r2 < 7 := fun r2 b2 n2 h => by
        have := regions_lt (B := b.toCut) h
        simpa [b, baseRs] using this
      have hr7 := hlt r bb n hb
      interval_cases r
      · rw [hb5] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun i hi => hk _ (hmpi i hi), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_,
          fun _ i hi => (hnoti i hi).2, fun h => absurd h (by decide)⟩
        have := hlt r2 b2 n2 hb2
        by_cases h6 : r2 = 6
        · subst h6
          rw [hb6] at hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          unfold Apart; omega
        · exact hlow hapi (by unfold Apart; omega) (by unfold Apart; omega) (by omega) hb2
      · rw [hb6] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun i hi => hk _ (hmpo i hi), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_,
          fun _ i hi => hnoto i hi, fun h => absurd h (by decide)⟩
        have := hlt r2 b2 n2 hb2
        by_cases h5' : r2 = 5
        · subst h5'
          rw [hb5] at hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          unfold Apart; omega
        · exact hlow hapo (by unfold Apart; omega) (by unfold Apart; omega) (by omega) hb2
    · -- the aliases
      have hb35 : (b.envAt k (gOf σT2 (t.envAt k g st.data)) st'.data).base 5 =
          reg m0 .rdi + BitVec.ofNat 64 (96 * (g 27).toNat) :=
        Env.base_eq (show (b.envAt k _ st'.data).regions[5]? = _ from hb5)
      have hel : ∀ j : Nat, j < 4 → (elemAt (.bin .add .W64 (.var 34) (.lit j))).eval
          (b.envAt k (gOf σT2 (t.envAt k g st.data)) st'.data) =
          reg m0 .rdi + BitVec.ofNat 64 (24 * (4 * (g 27).toNat + j)) := fun j hj => by
        show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
          (BinOp.apply .add .W64 (gOf σT2 (t.envAt k g st.data) 34) (BitVec.ofNat 64 j))
          (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σT2 (t.envAt k g st.data) 34)
            (BitVec.ofNat 64 j)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        simp only [badd, bmul]
        rw [g34, ← BitVec.ofNat_add, m3x8 _ (by omega), h5r]
      intro q hq
      simp only [b, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact alias_ret (k := k) (c := b) (g := gOf σT2 (t.envAt k g st.data)) rfl hB.ret st'.data
      · show (elemAt (.var 34)).eval _ = _ + BitVec.ofInt 64 0
        have := hel 0 (by decide)
        rw [show (elemAt (.bin .add .W64 (.var 34) (.lit 0))).eval
          (b.envAt k (gOf σT2 (t.envAt k g st.data)) st'.data) =
          (elemAt (.var 34)).eval (b.envAt k (gOf σT2 (t.envAt k g st.data)) st'.data) by
            show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
              (BinOp.apply .add .W64 (gOf σT2 (t.envAt k g st.data) 34) (BitVec.ofNat 64 0))
              (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σT2 (t.envAt k g st.data) 34)
                (BitVec.ofNat 64 0)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
            rw [badd (gOf σT2 (t.envAt k g st.data) 34), BitVec.add_zero]; rfl] at this
        rw [this, hb35, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        congr 2; omega
      · show _ = _ + BitVec.ofInt 64 48
        rw [hel 2 (by decide), hb35, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, addr_add]
        congr 2; omega
      · show _ = _ + BitVec.ofInt 64 72
        rw [hel 3 (by decide), hb35, show BitVec.ofInt 64 72 = BitVec.ofNat 64 72 from rfl, addr_add]
        congr 2; omega

    · intro i hi
      interval_cases i
      · exact hP.tbl 0 (by decide)
      · exact hP.tbl 1 (by decide)
      · exact hP.tbl 2 (by decide)
      · exact hP.tbl 3 (by decide)

end

end

end ProverAsm.Bus.X64.ProductsInto
