module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Reverse

/-!
# `drift::sort`: a run's creation, whole

`rn_step`: at the run's end, `L` words of the rest in one direction:
- shorter than the good run's length: lazy, an unsorted run of `min |R| mg` words; eager, `quicksort`
  of `min |R| 32` (`run_qs`);
- else non-descending: the sorted run of the `L` words;
- else strictly descending, reversed: by single swaps (`sw_run`) when `L / 2 < 8`, else eight at a
  time first (`rv_run`).

`run_made`: from `hd`, through `find_existing_run` (`f`, `f1`, the scans, `rn`) and the reverse, the
run's depth (`dp`) with the next run, or a stop inside eager `quicksort`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Model.Sort
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat)
open ScratchSort (Hv BornApart FrameByte RegionOk)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem m32_neg : BitVec.ofNat 64 18446744073709551584 = -BitVec.ofNat 64 32 := by decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From the run's end**: an unsorted or eager-sorted run when it is shorter than the good run's
length; else the sorted run, reversed first when strictly descending. -/
theorem rn_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq Lq : Nat} (hSq : Sq + 816 ≤ S) (hqs : QuicksortLeS Stp rt Sq Lq 32)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨ Stp st) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, -, -, -, h8, -, -, -, -, -⟩ := id hpre
  obtain ⟨-, -, -, -, W, R, rs, ds, L, dsc, hctx, hv, hL2, hLR, g35, g37, hadj⟩ := hA.p
  obtain ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26, h27, h2, h28⟩ := id hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k0, k1, k2, -, k4, k5, -, -, -, -, -⟩ := wRun_stack
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  set E := rn.envAt k g st.data with hE
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := rn) (r := 0) rfl
  have hv' : ∀ {s : MachineState} {Sy : SState} {σ' : List (Nat × Sym)} {B : Cut2} {p : Nat}, Match E Sy s.data →
      edgeOkF 18 σ' rn B p Sy (writable rn) = true → UsizesAt s.data.dmem (reg m0 .rdi) (W ++ R) :=
    fun hm hok => v_frame hS hpre hA frameCut_rn hm (ScratchSort.ww_of_edgeOkF hok).1 (by simp; omega) hv
  have e0 : ∀ {σ' : List (Nat × Sym)}, (∀ j < 33, σ'.lookup j = none) → ∀ j < 29, gOf σ' E j = g j :=
    fun h j hj => gOf_none (h j (by omega))
  have e24 : g 24 = BitVec.ofNat 64 R.length := ofNat_of_toNat h24
  have e27 : g 27 = BitVec.ofNat 64 (g 27).toNat := by simp
  have hmgk := hmg.2
  have hmg1 := hmg.1
  have c27 : CmpOp.apply .ult .W64 (g 35) (g 27) = decide (L < (g 27).toNat) := by
    rw [ult_toNat, g35, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have cD : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 37) (g 37)) (BitVec.ofNat 64 0) = !dsc := by
    rw [g37, andB_eq]
  have eH : BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (L / 2) := by
    rw [g35, shr_ofNat (by omega) (by decide)]; rfl
  have cH : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (L / 2 = 0) := by
    rw [eH, eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have c8 : CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8) =
      decide (L / 2 < 8) := by
    rw [eH, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  have hR := List.take_append_drop L R
  have hTl : (R.take L).length = L := List.length_take_of_le hLR
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRn
    ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σLazy E, ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf (σSorted (.var 35)) E, ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- shorter than the good run's length, lazy: an unsorted run of `min |R| mg` words
    have hz : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 (g 8)))
        (BitVec.ofNat 64 0) = true := hc.1
    rw [eagerB_eq, decide_eq_true_eq, show g 8 = reg m0 .r8 from hA.fixed.regs .r8] at hz
    have he : eager = false := by
      cases eager with
      | false => rfl
      | true => exact absurd hz (h8 rfl)
    subst he
    have hmin : minMg.eval E = BitVec.ofNat 64 (min R.length (g 27).toNat) :=
      min_eval (E := E) (a := .var 24) (b := .var 27) e24 e27 (by omega) (BitVec.isLt _)
    set m := min R.length (g 27).toNat with hm'
    have hml : (R.take m).length = m := List.length_take_of_le (by omega)
    refine run_dp hS hpre hA frameCut_rn hm hpc okRnDp (by decide) hclo hmg (N := R.take m) (R' := R.drop m)
      (by rw [List.take_append_drop]; exact hv' hm okRnDp) (by rw [List.take_append_drop]; exact hperm) hruns hbot
      (stackAt_leaf hm hr0 k0 hst hds) hds h23 h26 (by omega) ?_
    show RunOk sizes _ false (BinOp.apply .add .W64 (minMg.eval E) (minMg.eval E)).toNat _
    rw [hmin, add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← Nat.two_mul]
    have := runOk_unsorted (sizes := sizes) (k := (reg m0 .rcx).toNat) (a := R.take m) (by omega)
    rwa [hml] at this
  · -- shorter than the good run's length, eager: `quicksort` of the rest's first `min |R| 32` words
    obtain ⟨hslot, hrsp, hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ := wRn_call
    exact Eventually.mono (run_qs hp hS hpre hSq hqs hA frameCut_rn rfl rfl ⟨hv, hperm, hruns, hbot, hst, hds⟩
      h23 h24 (by omega) h26 hclo hmg hm hpc okRnQ k1 hrsp hslot
      (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact h28)
      hrsi
      (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ hrdx]; exact hA.fixed.regs .rdx)
      (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ hrcx]; exact hA.fixed.regs .rcx)
      (by show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ Lq; rw [hm.regs .r8 _ hr8]; exact Nat.zero_le _)
      (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ hr9]; rfl)) fun _ h => h
  · -- non-descending: the sorted run of the `L` words
    have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 37) (g 37)) (BitVec.ofNat 64 0) = true := hc.1
    rw [cD, Bool.not_eq_true'] at h1
    subst h1
    refine run_dp hS hpre hA frameCut_rn hm hpc okRnDp2 (by decide) hclo hmg (N := R.take L) (R' := R.drop L)
      (by rw [hR]; exact hv' hm okRnDp2) (by rw [hR]; exact hperm) hruns hbot
      (stackAt_leaf hm hr0 k2 hst hds) hds h23 h26 (by omega) ?_
    show RunOk _ _ _ ((sortedS (.var 35)).eval E).toNat _
    rw [sortedS_val (E := E) (a := .var 35) (L := L) g35 (by omega)]
    have := asc_runOk (sizes := sizes) (kk := (reg m0 .rcx).toNat) (eager := eager) (adj_take hadj hLR)
    rwa [hTl] at this
  · -- no swap to do: refuted, the run has two words or more
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true :=
      hc.1
    rw [cH, decide_eq_true_eq] at h1
    omega
  · -- strictly descending, `L / 2 < 8`: the single swaps
    have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 37) (g 37)) (BitVec.ofNat 64 0) = false := hc.2.2.1
    have h2 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false :=
      hc.2.1
    rw [cD, Bool.not_eq_false'] at h1
    subst h1
    rw [cH, decide_eq_false_iff_not] at h2
    refine Eventually.mono (sw_run hp hS hpre _ rfl (to_sw hS hpre hA frameCut_rn hm hpc okRnSw (e0 (by decide))
      hctx (stackAt_leaf hm hr0 k4 hst hds) (j := 0)
      (by rw [revK_zero, List.append_assoc, hR]; exact hv' hm okRnSw) hadj hL2 hLR (by omega) rfl ?_ g35 ?_ ?_))
      fun _ ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans (gOf_none (by decide))⟩
    · show BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1) = _; exact eH
    · show g 28 = _; rw [h28, Nat.add_zero]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
        (BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8))) = _
      rw [h28, g35, addr2, show W.length + L = W.length + (L - 1 - 0) + 1 by omega, dec8_addr]
  · -- strictly descending, `L / 2 ≥ 8`: eight swaps at a time first
    have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 37) (g 37)) (BitVec.ofNat 64 0) = false := hc.2.2.1
    have h3 : CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8) = false :=
      hc.1
    rw [cD, Bool.not_eq_false'] at h1
    subst h1
    rw [c8, decide_eq_false_iff_not] at h3
    have g5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    have e23 : g 23 = BitVec.ofNat 64 W.length := ofNat_of_toNat h23
    have ev8 : v8S.eval E = BitVec.ofNat 64 (8 * (L / 16)) := v8_eval g35 (by omega)
    have efront : frontS.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length) + BitVec.ofNat 64 32 := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 32))
        (BinOp.apply .mul .W64 (g 23) (BitVec.ofNat 64 8)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [g5, e23, Sort4.ofNat_mul8]; ring
    have eback : frontS.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length) + BitVec.ofNat 64 32 := efront
    have hback : (backS.eval E) + -BitVec.ofNat 64 32 =
        reg m0 .rdi + BitVec.ofNat 64 (8 * (W.length + (L - 8 - 8 * 0))) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 18446744073709551584))
        (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8))
          (BinOp.apply .mul .W64 (g 23) (BitVec.ofNat 64 8))) + -BitVec.ofNat 64 32 = _
      simp only [BinOp.apply, low_W64, ext_W64]
      have e : BitVec.ofNat 64 (8 * L) + BitVec.ofNat 64 (8 * W.length) =
          BitVec.ofNat 64 (8 * (W.length + (L - 8 - 8 * 0))) + BitVec.ofNat 64 32 + BitVec.ofNat 64 32 := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          show 8 * L + 8 * W.length = 8 * (W.length + (L - 8 - 8 * 0)) + 32 + 32 by omega]
      rw [g5, g35, e23, Sort4.ofNat_mul8, Sort4.ofNat_mul8, e, m32_neg]
      ring
    have hσ : ∀ j < 33, σRv.lookup j = none := by decide
    refine Eventually.mono (rv_run hp hS hpre _ rfl (to_rv hS hpre hA frameCut_rn hm hpc okRnRv (e0 hσ) hclo
      ⟨W, R, rs, ds, L, 0, RunCtx.next hctx (e0 hσ) (stackAt_leaf hm hr0 k5 hst hds),
        by rw [Nat.mul_zero, revK_zero, List.append_assoc, hR]; exact hv' hm okRnRv, hadj, hLR, by omega,
        g35, ?_, ev8, ?_, (by show BitVec.ofNat 64 0 = _; simp), ?_, ?_, ?_, ?_, ?_⟩))
      fun _ ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans (gOf_none (by decide))⟩
    · show BinOp.apply .shr .W64 (g 35) (BitVec.ofNat 64 1) = _; exact eH
    · show UnOp.apply .neg .W64 (v8S.eval E) = _
      rw [ev8]; simp only [UnOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (frontS.eval E) (BitVec.ofNat 64 18446744073709551584) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [efront, m32_neg, Nat.mul_zero, Nat.add_zero]; ring
    · show frontS.eval E = BinOp.apply .add .W64 (frontS.eval E) (BitVec.ofNat 64 18446744073709551584) +
        BitVec.ofNat 64 32
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [m32_neg]; ring
    · show BinOp.apply .add .W64 (backS.eval E) (BitVec.ofNat 64 18446744073709551584) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [m32_neg, hback]
    · show backS.eval E + BitVec.ofNat 64 0 * BitVec.ofNat 64 8 =
        BinOp.apply .add .W64 (backS.eval E) (BitVec.ofNat 64 18446744073709551584) + BitVec.ofNat 64 32
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [m32_neg, show BitVec.ofNat 64 0 * BitVec.ofNat 64 8 = 0 by decide]; ring
    · show BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (g 35) (BitVec.ofNat 64 8)) = _
      rw [h28, g35, addr2]

/-- **A run's creation**: from `hd`, the run's depth (`dp`) with the next run, or a stop inside eager
`quicksort`. -/
theorem run_made (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq Lq : Nat} (hSq : Sq + 816 ≤ S) (hqs : QuicksortLeS Stp rt Sq Lq 32)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨ Stp st) st := by
  refine Eventually.bind (hd_step hp hS hpre hSq hqs hA) fun s h => ?_
  have tr : ∀ {g1 : Nat → BitVec 64}, g1 23 = g 23 → ∀ {s : MachineState},
      ((∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' s (rtRel σ.own) ∧
        g' 23 = g1 23) ∨ Stp s) →
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' s (rtRel σ.own) ∧
        g' 23 = g 23) ∨ Stp s :=
    fun e1 _ h => h.imp (fun ⟨g', h, e⟩ => ⟨g', h, e.trans e1⟩) id
  rcases h with ⟨_, h, e1⟩ | h | h
  · refine Eventually.bind (f_step hp hS hpre h) fun s ⟨_, h, e2⟩ => ?_
    refine Eventually.bind (f1_step hp hS hpre h) fun s h => ?_
    rcases h with ⟨_, h, e3⟩ | ⟨_, h, e3⟩ | ⟨_, h, e3⟩ | ⟨_, h, e3⟩
    · exact .done _ (.inl ⟨_, h, e3.trans (e2.trans e1)⟩)
    · exact Eventually.bind (scan_run hp hS hpre (.inl ⟨rfl, rfl, rfl⟩) _ rfl h) fun s ⟨_, h, e4⟩ =>
        (rn_step hp hS hpre hSq hqs h).mono fun _ => tr (e4.trans (e3.trans (e2.trans e1)))
    · exact Eventually.bind (scan_run hp hS hpre (.inr ⟨rfl, rfl, rfl⟩) _ rfl h) fun s ⟨_, h, e4⟩ =>
        (rn_step hp hS hpre hSq hqs h).mono fun _ => tr (e4.trans (e3.trans (e2.trans e1)))
    · exact Eventually.mono (sw_run hp hS hpre _ rfl h) fun _ ⟨g', h, e⟩ =>
        .inl ⟨g', h, e.trans (e3.trans (e2.trans e1))⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
