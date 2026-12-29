module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Find

/-!
# `drift::sort`: `find_existing_run`'s scans

From a scan's head at the rest's word `i` (`a0` non-descending, `d0` strictly descending), the word
and its size's address (`a1`, `d1`; the panics' bounds checks refuted, `PScanC`), then
`is_less(R[i], R[i-1])` (`less_eval`): in the scan's direction, the next word, or the rest's end;
else the run's end (`rn`) at `i`. `scan_run`: by induction on the words left, every scan reaches the
run's end.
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

theorem frameCut_a1 : FrameCut a1 := ⟨rfl, fun q hq => by simpa [a1, scanC, mcut] using hq⟩
theorem frameCut_d1 : FrameCut d1 := ⟨rfl, fun q hq => by simpa [d1, scanC, mcut] using hq⟩

/-- **The facts after a scan's bounds checks** (`a1`, `d1`): the scan's head's, the word (39) at its
address (38), its size's address (40). -/
def PScanC [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c sp : BitVec 64)
    (dsc : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PScan m0 sizes xs eager c sp dsc g d ∧ UsizeAt d.dmem (g 38) (g 39).toNat ∧
    g 40 = g 66 + g 39 * BitVec.ofNat 64 8

/-- The words left to scan. -/
def scanLeft (g : Nat → BitVec 64) : Nat := (g 24).toNat - (g 35).toNat

theorem usizeAt_inj {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) :
    x = y := by
  have h := (ProverAsm.Bus.X64.word_of_usizeAt hx).symm.trans (ProverAsm.Bus.X64.word_of_usizeAt hy)
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at this

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From a scan's head**: the word `i`, an index of `sizes`, to the cut after the bounds checks. -/
theorem scanH_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {dsc : Bool} {A B : Cut2} (hA0 : A = a0 ∧ B = a1 ∨ A = d0 ∧ B = d1) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A (PScan m0 sizes xs eager c sp dsc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B (PScanC m0 sizes xs eager c sp dsc)) g' st
          (rtRel σ.own) ∧
        scanLeft g' = scanLeft g ∧ g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, W, R, rs, ds, i, hctx, hv, hi2, hiR, g35, g29, g36, g37, g38, g66, g67, hadj⟩ := hA.p
  obtain ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26, h27, h2, h28⟩ := id hctx
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  have hcA : FrameCut A := by rcases hA0 with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [frameCut_a0, frameCut_d0]
  have hcB : FrameCut B := by rcases hA0 with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [frameCut_a1, frameCut_d1]
  set E := A.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hA hcA
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have r4 : E.regions[4]? = some (g 38, 8) := by
    rcases hA0 with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact regions_of (B := a0) (r := 4) (j := 38) rfl
    · exact regions_of (B := d0) (r := 4) (j := 38) rfl
  have L4 : E.load 4 0 8 = BitVec.ofNat 64 (R.getD i 0) := by
    rw [load_word r4 (i := W.length + i) hv (by rw [g38, BitVec.add_zero]) (by simp; omega), getD_append_r]
  have hRi := idx_lt hpre hperm (i := W.length + i) (by simp; omega)
  have hRi1 := idx_lt hpre hperm (i := W.length + (i - 1)) (by simp; omega)
  rw [getD_append_r] at hRi hRi1
  have hlt : ∀ {u : Sym} {y : Nat}, u.eval E = BitVec.ofNat 64 y → y < sizes.length →
      (u.eval E).toNat < ((Sym.var 67).eval E).toNat := fun hx hy => by
    show (Sym.eval E _).toNat < (g 67).toNat
    rw [hx, g67, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hslen, Nat.mod_eq_of_lt (by omega)]
    exact hy
  have hσ : ∀ j < 39, σScanC.lookup j = none := by decide
  have e : ∀ j < 39, gOf σScanC E j = g j := fun j hj => gOf_none (hσ j hj)
  have e66 : gOf σScanC E 66 = g 66 := gOf_none (by decide)
  have e67 : gOf σScanC E 67 = g 67 := gOf_none (by decide)
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hA]; exact regions_of (B := A) (r := 0) (by rcases hA0 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
  have g39 : gOf σScanC E 39 = BitVec.ofNat 64 (R.getD i 0) := L4
  have g40 : gOf σScanC E 40 = sp + BitVec.ofNat 64 (R.getD i 0) * BitVec.ofNat 64 8 := by
    show BinOp.apply .add .W64 (g 66) (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8)) = _
    rw [g66, L4]; simp only [BinOp.apply, low_W64, ext_W64]
  have hsp : (sp, 8 * sizes.length) ∈ rsMine sizes sp (reg m0 .r9) c := by simp [rsMine]
  -- The leaf to the cut after the checks.
  have hnext : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → s.pc = Host.addrOf (k + B.i) →
      edgeOkF 18 σScanC A B 5 Sy (writable A) = true → StackKept Sy = true →
      writesWithin Sy [(0, 0, 816)] = true →
      At2 k m0 816 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B (PScanC m0 sizes xs eager c sp dsc)) (gOf σScanC E) s
          (rtRel σ.own) := by
    intro s Sy hm hpc hok hsk hww
    have hst' := stackAt_leaf hm hr0 hsk hst hds
    have hv' := v_frame hS hpre hA hcA hm hww (by simp; omega) hv
    have hctx' := RunCtx.next hctx (fun j hj => e j (by omega)) hst'
    have hw : UsizeAt s.data.dmem (gOf σScanC E 38) (gOf σScanC E 39).toNat := by
      rw [e 38 (by decide), g39, g38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := hv'.2 (W.length + i) (by simp; omega)
      rwa [List.getElem_eq_getD 0, getD_append_r] at this
    have hB : B.rs = rs0 ++ [(38, 8), (40, 8)] ∧ B.born = [4] ∧ B.ro = ro0 ++ [5] ∧
        B.aliases = clos ++ [(add64 (.var 28) (mul8 (.var 35)), 4, 0), (szG (.var 39), 5, 0)] ∧
        B.bounds = [] ∧ (0, 0, 816) ∈ B.dirty := by
      rcases hA0 with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩
    obtain ⟨hrs, hbn, hro, hal, hbd, hdB⟩ := hB
    refine run_next hS hpre hA hcA hcB hdB hm hpc hok hclo (fun j hj => e j (by omega)) (by rw [hrs]; rfl)
      (by rw [hro]; decide) (by rw [hbn]; decide) (fun r b n hr hbr => ?_)
      (fun r r2 _ _ _ _ hne hr hr2 => by
        rw [hbn, List.mem_singleton] at hr hr2; exact absurd (hr.trans hr2.symm) hne)
      hal (fun q hq => ?_) hbd
      ⟨⟨W, R, rs, ds, i, hctx', hv', hi2, hiR, (e 35 (by decide)).trans g35, (e 29 (by decide)).trans g29,
        (e 36 (by decide)).trans g36, (e 37 (by decide)).trans g37, (e 38 (by decide)).trans g38,
        (e66).trans g66, (e67).trans g67, hadj⟩, hw, by
        rw [g40, g39]; show _ = gOf σScanC E 66 + _; rw [e66, g66]⟩
    · have hbr' : (B.rs[r]?).map (fun p => (gOf σScanC E p.1, p.2)) = some (b, n) := by
        rw [← Cut.regions_get]; exact hbr
      rw [hrs] at hbr'
      rcases (by omega : r = 4 ∨ r = 5 ∨ 6 ≤ r) with rfl | rfl | h6
      · simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbr'
        obtain ⟨rfl, rfl⟩ := hbr'
        rw [e 38 (by decide), g38]
        exact ScratchSort.vwin_regionOk hb (by rw [hro]; decide) (by rw [hbn]; decide) (by decide) (by omega)
      · simp only [rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbr'
        obtain ⟨rfl, rfl⟩ := hbr'
        rw [g40]
        exact ScratchSort.size_regionOk hb hsp (by rw [hro]; decide) (by rw [hbn]; decide) hRi
      · rw [List.getElem?_eq_none (by simp [rs0]; omega)] at hbr'; cases hbr'
    · have z : BitVec.ofInt 64 0 = 0#64 := rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show BinOp.apply .add .W64 (gOf σScanC E 28) (BinOp.apply .mul .W64 (gOf σScanC E 35) (BitVec.ofNat 64 8)) = _
        rw [ScratchSort.base_of (B := B) (r := 4) (j := 38) (n := 8) (by rw [hrs]; rfl), z, BitVec.add_zero,
          e 28 (by decide), e 35 (by decide), e 38 (by decide), h28, g35, g38, addr2]
      · obtain ⟨-, hcsp, -, -⟩ := sizes_facts hpre (ScratchSort.keeps_leaf hb hS hA hcA
          (by obtain ⟨-, -, hr, -⟩ := hA.p; exact hr.bornVS) hm (ScratchSort.ww_of_edgeOkF hok).1)
        show BinOp.apply .add .W64 (gOf σScanC E 66) (BinOp.apply .mul .W64 (gOf σScanC E 39) (BitVec.ofNat 64 8)) = _
        rw [ScratchSort.base_of (B := B) (r := 5) (j := 40) (n := 8) (by rw [hrs]; rfl), z, BitVec.add_zero, g40,
          g39, e66, g66]
        simp only [BinOp.apply, low_W64, ext_W64]
  have hsl : scanLeft (gOf σScanC E) = scanLeft g := by
    unfold scanLeft; rw [e 24 (by decide), e 35 (by decide)]
  rcases hA0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA0 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt L4 hRi)).elim,
        fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt g29 hRi1)).elim,
        fun s ⟨hm, hc, hpc⟩ => .done _ ⟨_, hnext hm hpc okA0A1 wRun_stack.2.2.2.2.1 wRun_frame.2.2.2.2.1, hsl,
          gOf_none (by decide)⟩,
        trivial⟩
  · refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wDs0 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt L4 hRi)).elim,
        fun s ⟨_, hc, _⟩ => (Quicksort.panic_false hc.1 (hlt g29 hRi1)).elim,
        fun s ⟨hm, hc, hpc⟩ => .done _ ⟨_, hnext hm hpc okD0D1 wRun_stack.2.2.2.2.2.2.2.2.1
          wRun_frame.2.2.2.2.2.2.2.2.1, hsl, gOf_none (by decide)⟩, trivial⟩

/-- `is_less(R[i], R[i-1])` as the scan computes it, the sizes `g36` (of `R[i-1]`) and region 5's word
(of `R[i]`). -/
def scanLess : Sym :=
  .ite (.cmp .eq .W64 (.var 36) (.load 5 0 8)) (.un .trunc .W32 (.bin .merge .W8 (.lit 0)
    (.ite (.cmp .ult .W64 (.var 39) (.var 29)) (.lit 1) (.lit 0))))
    (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.var 36) (.load 5 0 8)) (.lit 1) (.lit 0))))

/-- **From after a scan's bounds checks**: in the scan's direction the next word, or the rest's end;
else the run's end at `i`. -/
theorem scanC_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {dsc : Bool} {A B : Cut2} (hA0 : A = a0 ∧ B = a1 ∧ dsc = false ∨ A = d0 ∧ B = d1 ∧ dsc = true)
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k m0 816 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B (PScanC m0 sizes xs eager c sp dsc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A (PScan m0 sizes xs eager c sp dsc)) g' st
          (rtRel σ.own) ∧
        scanLeft g' < scanLeft g ∧ g' 23 = g 23) ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, ⟨W, R, rs, ds, i, hctx, hv, hi2, hiR, g35, g29, g36, g37, g38, g66, g67, hadj⟩, hw39, g40⟩ :=
    hB.p
  obtain ⟨hclo, hmg, hperm, hruns, hbot, hst, hds, h23, h24, h26, h27, h2, h28⟩ := id hctx
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  have hend := hb.v_end
  rw [List.length_append] at hlen
  have hcB : FrameCut B := by rcases hA0 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩; exacts [frameCut_a1, frameCut_d1]
  set E := B.envAt k g st.data with hE
  have hk := ScratchSort.keeps_at hb hS hB hcB
  obtain ⟨hsz, -, -, hslen⟩ := sizes_facts hpre hk
  have hRi := idx_lt hpre hperm (i := W.length + i) (by simp; omega)
  have hRi1 := idx_lt hpre hperm (i := W.length + (i - 1)) (by simp; omega)
  rw [getD_append_r] at hRi hRi1
  have hvi : (W ++ R)[W.length + i]'(by simp; omega) = R.getD i 0 := by
    rw [List.getElem_eq_getD 0, getD_append_r]
  have g39 : g 39 = BitVec.ofNat 64 (R.getD i 0) := by
    have hx := hv.2 (W.length + i) (by simp; omega)
    rw [hvi] at hx
    have := usizeAt_inj hw39 (by rw [g38]; exact hx)
    rw [← this]; simp
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (sizes.getD (R.getD i 0) 0) := by
    refine Sort4.load_size ?_ hsz hRi
    have hr : B.rs[5]? = some (40, 8) := by rcases hA0 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl
    rw [regions_of hr, g40, g66, g39]
  have hless : scanLess.eval E = Sort4.bitv (decide (KeyLt sizes (R.getD i 0) (R.getD (i - 1) 0))) :=
    lessBit_key (a := .var 39) (b := .var 29) sizes (by omega) (by omega) (ScratchSort.size_lt hsz _)
      (ScratchSort.size_lt hsz _) g39 g29 L5 g36
  set q := decide (KeyLt sizes (R.getD i 0) (R.getD (i - 1) 0)) with hq
  have hlt : W.length + R.length < 2 ^ 64 := by omega
  have c24 : (SBool.cmp .eq .W64 (.var 24) inc35).eval E = decide (R.length = i + 1) := by
    show CmpOp.apply .eq .W64 (g 24) (BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1)) = _
    rw [eq_toNat, h24, g35, add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← ScratchSort.base17 hB]
    exact regions_of (B := B) (r := 0) (by rcases hA0 with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> rfl)
  have hgi : R[i - 1]? = some (R.getD (i - 1) 0) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hgi' : R[i]? = some (R.getD i 0) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  -- The run's end at `L`.
  have hrn : ∀ {s : MachineState} {Sy : SState} {σ' : List (Nat × Sym)} (L : Nat), Match E Sy s.data →
      s.pc = Host.addrOf (k + rn.i) → edgeOkF 18 σ' B rn 4 Sy (writable B) = true → StackKept Sy = true →
      writesWithin Sy [(0, 0, 816)] = true → (∀ j < 29, σ'.lookup j = none) → σ'.lookup 37 = none →
      gOf σ' E 35 = BitVec.ofNat 64 L → 2 ≤ L → L ≤ R.length → Adj (Dir sizes dsc) R L →
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 sizes xs eager c)) g' s
          (rtRel σ.own) ∧ g' 23 = g 23 :=
    fun L hm hpc hok hsk hww hσ h37 g35' hL2 hLR had =>
      ⟨_, to_rn hS hpre hB hcB hm hpc hok (fun j hj => gOf_none (hσ j hj)) hctx (stackAt_leaf hm hr0 hsk hst hds)
        (v_frame hS hpre hB hcB hm hww (by simp; omega) hv) hL2 hLR g35' ((gOf_none h37).trans g37) had,
        gOf_none (hσ 23 (by decide))⟩
  -- The next word.
  have hnx : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → s.pc = Host.addrOf (k + A.i) →
      edgeOkF 18 σScanN B A 4 Sy (writable B) = true → StackKept Sy = true →
      writesWithin Sy [(0, 0, 816)] = true → i + 1 < R.length → q = dsc →
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A (PScan m0 sizes xs eager c sp dsc)) g' s (rtRel σ.own) ∧
        scanLeft g' < scanLeft g ∧ g' 23 = g 23 := by
    intro s Sy hm hpc hok hsk hww hi1 hqd
    have e : ∀ j < 29, gOf σScanN E j = g j := fun j hj => gOf_none (by revert hj; revert j; decide)
    have g35' : gOf σScanN E 35 = BitVec.ofNat 64 (i + 1) := by
      show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _; rw [g35, add_ofNat]
    have hAc : FrameCut A ∧ (A.rs = rs0 ++ [(38, 8)] ∧ A.born = [4] ∧ A.ro = ro0 ∧
        A.aliases = clos ++ [(add64 (.var 28) (mul8 (.var 35)), 4, 0)] ∧ A.bounds = [] ∧ (0, 0, 816) ∈ A.dirty) := by
      rcases hA0 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      exacts [⟨frameCut_a0, rfl, rfl, rfl, rfl, rfl, by decide⟩, ⟨frameCut_d0, rfl, rfl, rfl, rfl, rfl, by decide⟩]
    refine ⟨_, to_scan hS hpre hB hcB hAc.1 hAc.2 hm hpc hok e hctx (stackAt_leaf hm hr0 hsk hst hds)
      (v_frame hS hpre hB hcB hm hww (by simp; omega) hv) (i := i + 1) (by omega) hi1 g35'
      (by show g 39 = _; rw [g39]; rfl) (by show E.load 5 0 8 = _; rw [L5]; rfl)
      ((gOf_none (by decide)).trans g37) ?_ ((gOf_none (by decide)).trans g66) ((gOf_none (by decide)).trans g67)
      (adj_succ hadj (by omega) hgi hgi' hqd), ?_, gOf_none (by decide)⟩
    · show BinOp.apply .add .W64 (g 28) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 8)) = _
      rw [h28, g35, add_ofNat, addr2]
    · have e24 : gOf σScanN E 24 = g 24 := gOf_none (by decide)
      unfold scanLeft
      rw [g35', e24, g35, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have : (g 24).toNat = R.length := h24
      omega
  rcases hA0 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) wA1 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
        fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
    · have h1 : (SBool.not (.cmp .eq .W8 (.bin .and .W8 scanLess scanLess) (.lit 0))).eval E = true := hc.1
      have h1' : q = true := by
        have : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (scanLess.eval E) (scanLess.eval E))
          (BitVec.ofNat 64 0))) = true := h1
        rwa [hless, andB_eq, Bool.not_not] at this
      exact hrn i hm hpc okA1Rn wRun_stack.2.2.2.2.2.1 wRun_frame.2.2.2.2.2.1 (by decide)
          (by decide) g35 hi2 hiR.le hadj
    · have h1 : (SBool.not (.cmp .eq .W64 (.var 24) inc35)).eval E = true := hc.1
      have h2' : (SBool.not (.cmp .eq .W8 (.bin .and .W8 scanLess scanLess) (.lit 0))).eval E = false := hc.2.1
      have h1' : ¬R.length = i + 1 := by
        have : (!(SBool.cmp .eq .W64 (.var 24) inc35).eval E) = true := h1
        rwa [c24, Bool.not_eq_true', decide_eq_false_iff_not] at this
      have h2'' : q = false := by
        have : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (scanLess.eval E) (scanLess.eval E))
          (BitVec.ofNat 64 0))) = false := h2'
        rwa [hless, andB_eq, Bool.not_not] at this
      exact hnx hm hpc okA1A0 wRun_stack.2.2.2.2.2.2.1 wRun_frame.2.2.2.2.2.2.1 (by omega) h2''
    · have h1 : (SBool.not (.cmp .eq .W64 (.var 24) inc35)).eval E = false := hc.1
      have h2' : (SBool.not (.cmp .eq .W8 (.bin .and .W8 scanLess scanLess) (.lit 0))).eval E = false := hc.2.1
      have h1' : R.length = i + 1 := by
        have : (!(SBool.cmp .eq .W64 (.var 24) inc35).eval E) = false := h1
        rwa [c24, Bool.not_eq_false', decide_eq_true_eq] at this
      have h2'' : q = false := by
        have : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (scanLess.eval E) (scanLess.eval E))
          (BitVec.ofNat 64 0))) = false := h2'
        rwa [hless, andB_eq, Bool.not_not] at this
      exact hrn R.length hm hpc okA1Rn2 wRun_stack.2.2.2.2.2.2.2.1 wRun_frame.2.2.2.2.2.2.2.1 (by decide) (by decide)
        (by show g 24 = _; rw [ofNat_of_toNat h24]) (by omega) le_rfl
        (h1' ▸ adj_succ hadj (by omega) hgi hgi' h2'')
  · refine At2.walk hp hB (cuts := cuts) (jt := jumpTable code) wDs1 ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
        fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
    · have h1 : (SBool.not (.cmp .eq .W8 scanLess (.lit 1))).eval E = true := hc.1
      exact hrn i hm hpc okD1Rn wRun_stack.2.2.2.2.2.2.2.2.2.1 wRun_frame.2.2.2.2.2.2.2.2.2.1 (by decide)
          (by decide) g35 hi2 hiR.le hadj
    · have h1 : (SBool.not (.cmp .eq .W64 (.var 24) inc35)).eval E = true := hc.1
      have h2' : (SBool.not (.cmp .eq .W8 scanLess (.lit 1))).eval E = false := hc.2.1
      have h1' : ¬R.length = i + 1 := by
        have : (!(SBool.cmp .eq .W64 (.var 24) inc35).eval E) = true := h1
        rwa [c24, Bool.not_eq_true', decide_eq_false_iff_not] at this
      have h2'' : q = true := by
        have : (!(CmpOp.apply .eq .W8 (scanLess.eval E) (BitVec.ofNat 64 1))) = false := h2'
        rwa [hless, eq1B, Bool.not_eq_false'] at this
      exact hnx hm hpc okD1D0 wRun_stack.2.2.2.2.2.2.2.2.2.2.1 wRun_frame.2.2.2.2.2.2.2.2.2.2.1 (by omega) h2''
    · have h1 : (SBool.not (.cmp .eq .W64 (.var 24) inc35)).eval E = false := hc.1
      have h2' : (SBool.not (.cmp .eq .W8 scanLess (.lit 1))).eval E = false := hc.2.1
      have h1' : R.length = i + 1 := by
        have : (!(SBool.cmp .eq .W64 (.var 24) inc35).eval E) = false := h1
        rwa [c24, Bool.not_eq_false', decide_eq_true_eq] at this
      have h2'' : q = true := by
        have : (!(CmpOp.apply .eq .W8 (scanLess.eval E) (BitVec.ofNat 64 1))) = false := h2'
        rwa [hless, eq1B, Bool.not_eq_false'] at this
      exact hrn R.length hm hpc okD1Rn2 wRun_stack.2.2.2.2.2.2.2.2.2.2.2.1 wRun_frame.2.2.2.2.2.2.2.2.2.2.2 (by decide)
          (by decide)
        (by show g 24 = _; rw [ofNat_of_toNat h24]) (by omega) le_rfl
        (h1' ▸ adj_succ hadj (by omega) hgi hgi' h2'')

/-- **A scan runs to the run's end**: by induction on the words left. -/
theorem scan_run (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {dsc : Bool} {A B : Cut2} (hA0 : A = a0 ∧ B = a1 ∧ dsc = false ∨ A = d0 ∧ B = d1 ∧ dsc = true) :
    ∀ n {g : Nat → BitVec 64} {st : MachineState}, scanLeft g = n →
      At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A (PScan m0 sizes xs eager c sp dsc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (fun st =>
        ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) rn (Pq rt σ S m0 rn (PRn m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
          g' 23 = g 23) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g st hn hA
    have hAB : A = a0 ∧ B = a1 ∨ A = d0 ∧ B = d1 := hA0.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩
    refine Eventually.bind (scanH_step hp hS hpre hAB hA) fun s ⟨g1, hB, hl, e1⟩ => ?_
    refine Eventually.bind (scanC_step hp hS hpre hA0 hB) fun s' h => ?_
    rcases h with ⟨g2, hA2, hl2, e2⟩ | ⟨g2, h, e2⟩
    · exact (ih _ (by omega) rfl hA2).mono fun _ ⟨g3, h3, e3⟩ => ⟨g3, h3, e3.trans (e2.trans e1)⟩
    · exact .done _ ⟨g2, h, e2.trans e1⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
