module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqStore4

/-!
# `quicksort`'s equal partition: the single-word loop's side

`f1_step`: the word's side `!is_less(cur[pp], cur[i])`, the store's base and slot (`f2`). As
`b1_step`, with the scan's regions one higher; the code branches on the side, one leaf each.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_f2 : FrameCut f2 := ⟨rfl, fun q hq => by simpa [f2, eCut] using hq⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`f2`'s regions**: the pivot's word, the scan's word apart from it, their sizes' words (read
only), the slot. -/
theorem f2_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i pp j : Nat} (hpv : Piv cur pp g)
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length) (hd : i ≠ pp)
    (e36 : g 36 = szA sp (cur.getD i 0)) (e40 : g 40 = szA sp (cur.getD pp 0))
    (e57 : g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hj : j < cur.length) :
    RegsOk σ S m0 f2 g ∧ BornApart f2 g := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  have hw : ∀ j < cur.length, cur.getD j 0 < sizes.length := fun j hj =>
    (cur_word hpre hperm (getD_mem hj)).1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f2 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f2 6 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e36]; exact size_regionOk hpre (by decide) (by decide) (hw _ hi)
    | 8, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e40]; exact size_regionOk hpre (by decide) (by decide) (hw _ hpp)
    | 9, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f2 9 (g 57) (8 * 1)
      rw [e57]
      exact s_born hpre (by decide) (by decide) (by decide) (by omega)
    | r + 10, hbr => cases hbr
  · simp only [f2, eCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    rcases (show r = 5 ∧ r2 = 6 ∨ r = 5 ∧ r2 = 9 ∨ r = 6 ∧ r2 = 9 by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    · show Apart (g 26) (8 * 1) (g 30) (8 * 1)
      rw [hpv.2, e30, e22, cur_addr, cur_addr]
      exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (by omega)
    · show Apart (g 26) (8 * 1) (g 57) (8 * 1)
      rw [hpv.2, e22, e57, cur_addr]
      exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)
    · show Apart (g 30) (8 * 1) (g 57) (8 * 1)
      rw [e30, e22, e57, cur_addr]
      exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)

/-- **A leaf of `f1` to `f2`**: the store's base `bse` (the scratch or RCX one word lower) as the
side says, its slot; the edge keeps the scan's other ghosts. -/
theorem f1_leaf (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} {σ' : List (Nat × Sym)} {bse : Sym}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) f1
      (Pq rt σ S m0 f1 (PB1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own))
    (hm : Match (f1.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + f2.i))
    (hok : edgeOkF 18 σ' f1 f2 9 Sy (writable f1) = true)
    (hww : writesWithin Sy [(0, 0, 128)] = true)
    (h55 : sv σ' 55 = leN (.load 7 0 8) (.load 8 0 8) (.var 28) (.var 35))
    (h31 : sv σ' 31 = add64 (.lit 18446744073709551608) (.var 31))
    (h54 : sv σ' 54 = bse) (h57 : sv σ' 57 = add64 bse (.bin .mul .W64 (.var 32) (.lit 8)))
    (hbse : bse.eval (f1.envAt k g st.data) = if qE sizes cur pp (cur.getD i 0) then reg m0 .rdx
      else BitVec.ofNat 64 18446744073709551608 + g 31)
    (hfix : (lfJ ++ [28, 30, 32, 33, 34, 35, 36, 40, 43, 44]).all
      (fun j => decide (sv σ' j = Sym.var j)) = true) :
    At2 k m0 128 (Out σ S m0) (Hv m0) f2
      (Pq rt σ S m0 f2 (PQ5W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t))
      (gOf σ' (f1.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨⟨hlf, hℓ0, hpv, e28, e43, e44, e30, e31, e32, e34, -, ht, hparts⟩, e33, hit⟩, e35, e36, e40⟩ :=
    _root_.id hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  have hip : i ≠ pp := by rcases ht with h | ⟨-, h⟩ <;> omega
  obtain ⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_f1
  set E := f1.envAt k g st.data with hE
  set q := qE sizes cur pp
  set x := cur.getD i 0
  have hwx := cur_word hpre hperm (getD_mem (show i < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD x 0) :=
    load_size' hpre (show E.regions[7]? = some (szA sp x, 8) by rw [← e36]; rfl) hkeep hwx.1
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    load_size' hpre (show E.regions[8]? = some (szA sp (cur.getD pp 0), 8) by rw [← e40]; rfl)
      hkeep hwp.1
  have hlr := List.length_eq_length_filter_add (l := cur.take i) q
  rw [List.length_take, Nat.min_eq_left (by omega)] at hlr
  have hk' := keeps_leaf hpre hS hA frameCut_f1 hreg.bornVS hm (ww_of_edgeOkF hok).1
  have e17' := e17_edge hA hok
  set g' := gOf σ' E with hg'
  have f : ∀ j, j ∈ lfJ ++ [28, 30, 32, 33, 34, 35, 36, 40, 43, 44] → g' j = g j := fix_of hfix
  have fl : ∀ j, j ∈ lfJ → g' j = g j := fun j hj => f j (List.mem_append_left _ hj)
  have e31' : g' 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (i + 1))) := by
    rw [hg', gOf_sv h31, ev_add]
    show BitVec.ofNat 64 18446744073709551608 + g 31 = _
    rw [e31, show cur.length - i = cur.length - (i + 1) + 1 by omega]
    exact sub8 _ _
  have e55' : g' 55 = Sort4.bitv (q x) := by
    rw [hg', gOf_sv h55, eval_leN, show (Sym.load 7 0 8).eval E = E.load 7 0 8 from rfl,
      show (Sym.load 8 0 8).eval E = E.load 8 0 8 from rfl, L7, L8,
      show (Sym.var 35).eval E = g 35 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e35, e28]
    exact le_key hpre hwx.2 hwp.2
  have e57' : g' 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * slot q cur.length (cur.take i) x) := by
    rw [hg', gOf_sv h57, ev_add, ev_mulLit (a := .var 32) (show (Sym.var 32).eval E = _ from e32),
      hbse, slot]
    by_cases hq : q x
    · simp only [hq, ↓reduceIte]; rw [Nat.mul_comm]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      rw [e31, show cur.length - i = cur.length - (i + 1) + 1 by omega, sub8, addr_add]
      congr 2
      omega
  have hP' : PQ5W q L ℓ m0 sizes xs A cur B e c sp pp i t g' st'.data := by
    have hfr : ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a := fun a ha =>
      frame_kept hpre hS hA frameCut_f1 hm hww (a := a) ha
    have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
    simp only [List.length_append] at hlen
    have := (pre_parts hpre).2.2.2.2.2.2.1
    refine ⟨(hlf.keep hpre hfr).ghosts fl, hℓ0, hpv.ghosts fl, ?_, ?_, ?_, ?_, e31', ?_, ?_,
      by omega, ht, hparts.keep hpre (by simp) (by omega) hfr, ?_, ?_, ?_, ?_, e55', e57'⟩ <;>
      rw [f _ (by decide)]
    exacts [e28, e43, e44, by rw [f 22 (by decide)]; exact e30, e32, e34,
      by rw [f 22 (by decide)]; exact e33, e35, e36, e40]
  have hslot : slot q cur.length (cur.take i) x < cur.length := by
    unfold slot; split <;> omega
  obtain ⟨hlf', -, hpv', e28', e43', -, e30', -, -, -, -, -, -, -, e35', e36', e40', -⟩ := _root_.id hP'
  obtain ⟨hreg', hba'⟩ := f2_regs hpre hperm hlf'.1 e17' hlf'.2.1.1 hpv' e30' (by omega) hip
    e36' e40' e57' hslot
  refine next_at hpre hS hA frameCut_f1 frameCut_f2 (by decide) hm hpc hok hreg' hba' (fun a ha => ?_)
    (fun q hq => by cases hq) hP'
  set E' := f2.envAt k g' st'.data
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have h43' : E'.vars 43 = sp := e43'
  change a ∈ clos2 ++ pvAl ++ _ at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact clos2_al hpre (B := f2) rfl e17' hlf'.1 hk' a ha
    · exact pvAl_al (B := f2) rfl a ha
  simp only [dAl, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact al_var (B' := f2) (r := 6) 8 rfl
  · rw [base_of (B := f2) (r := 7) (j := 36) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 35) h43' e35').trans e36'.symm
  · rw [base_of (B := f2) (r := 8) (j := 40) (n := 8) rfl, z0, BitVec.add_zero]
    exact (ev_sizeAt (x := .var 28) h43' e28').trans e40'.symm
  · rw [base_of (B := f2) (r := 9) (j := 57) (n := 8) rfl, z0, BitVec.add_zero]
    show (add64 (.var 54) (mul8 (.var 32))).eval E' = g' 57
    rw [ev_add, ev_mul8, ev_gvar (c := f2) (g := g') (d := st'.data) 54,
      ev_gvar (c := f2) (g := g') (d := st'.data) 32, hg', gOf_sv h54, gOf_sv h57, ev_add]
    exact congrArg (_ + ·) ((congrArg (· * _) (f 32 (by decide))).trans (ev_mul8 (E := E) (.var 32)).symm)

/-- **The equal partition's single-word loop's side**: `!is_less(cur[pp], word)`, the store's base
and slot (`f2`). -/
theorem f1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp i t : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) f1
      (Pq rt σ S m0 f1 (PB1W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) f2
        (Pq rt σ S m0 f2 (PQ5W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, -, -, hP⟩ := hA.p
  obtain ⟨⟨⟨hlf, -, hpv, e28, -, -, -, -, -, -, -, ht, -⟩, -, hit⟩, e35, e36, e40⟩ := _root_.id hP
  have htn : t ≤ cur.length := by have := hpv.1; rcases ht with h | ⟨h, -⟩ <;> omega
  obtain ⟨hclo, ⟨-, -, -, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_f1
  set E := f1.envAt k g st.data with hE
  have hwx := cur_word hpre hperm (getD_mem (show i < cur.length by omega))
  have hwp := cur_word hpre hperm (getD_mem hpv.1)
  have L7 : E.load 7 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD i 0) 0) :=
    load_size' hpre (show E.regions[7]? = some (szA sp (cur.getD i 0), 8) by rw [← e36]; rfl) hkeep
      hwx.1
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD (cur.getD pp 0) 0) :=
    load_size' hpre (show E.regions[8]? = some (szA sp (cur.getD pp 0), 8) by rw [← e40]; rfl)
      hkeep hwp.1
  have hbit : (leN (.load 7 0 8) (.load 8 0 8) (.var 28) (.var 35)).eval E =
      Sort4.bitv (qE sizes cur pp (cur.getD i 0)) := by
    rw [eval_leN, show (Sym.load 7 0 8).eval E = E.load 7 0 8 from rfl,
      show (Sym.load 8 0 8).eval E = E.load 8 0 8 from rfl, L7, L8,
      show (Sym.var 35).eval E = g 35 from rfl, show (Sym.var 28).eval E = g 28 from rfl, e35, e28]
    exact le_key hpre hwx.2 hwp.2
  have hside := eval_lessOf hbit
  have g3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the word to the left part: the scratch's next word
    have h1 : (lessOf (leN (.load 7 0 8) (.load 8 0 8) (.var 28) (.var 35))).eval E = true := hc.1
    rw [hside] at h1
    exact .done _ (.inl ⟨_, f1_leaf (σ' := σF1F20) (bse := .var 3) hS hpre hA hm hpc okF1F20 wrF1.1
      rfl rfl rfl rfl
      (by rw [g3, h1]; rfl) (by decide)⟩)
  · -- the word to the right part: RCX one word lower
    have h1 : (lessOf (leN (.load 7 0 8) (.load 8 0 8) (.var 28) (.var 35))).eval E = false := hc.1
    rw [hside] at h1
    exact .done _ (.inl ⟨_, f1_leaf (σ' := σF1F21) (bse := add64 (.lit 18446744073709551608) (.var 31))
      hS hpre hA hm hpc okF1F21 wrF1.2 rfl rfl rfl rfl
      (by rw [ev_add, h1]; rfl) (by decide)⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
