module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Depth
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.QsCall
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Kit

/-!
# `drift::sort`: a run's creation

`hd_step`: from `hd` (`create_run`), the rest `R` not empty:
- the rest shorter than the good run's length: in lazy mode (the eager byte, R8's low byte, zero) an
  unsorted run of all of `R`, which fits the scratch (`MgOk`); else `quicksort` of its first
  `min |R| 32` words (`qs_at`), then the sorted run of them (`q1r_step`);
- one word left: a sorted run of it;
- else `find_existing_run` from the rest's first two words (`f`, `PF`).
Each ends at the run's depth (`dp`) with the next run (`PDp`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat)
open ScratchSort (Hv BornApart FrameByte)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_f : FrameCut f := ⟨rfl, fun q hq => by simpa [f, mcut] using hq⟩
theorem frameCut_q1r : FrameCut q1r := ⟨rfl, fun q hq => by simpa [q1r, mcut] using hq⟩

/-- **The facts at `f`**, `find_existing_run` from the rest's first two words: the loop's state, the
rest at least two words and the good run's length, the run's start (ghost 28) at the rest. -/
def PF [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ ∃ W R rs ds, Loop m0 sizes xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ 2 ≤ R.length ∧ (g 27).toNat ≤ R.length ∧
    (g 26).toNat = rs.length ∧ g 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length)

/-- **The facts at `q1r`**, after the eager `quicksort` of the rest's first `|Z|` words (ghost 34). -/
def PQ1r [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ ∃ W Z R rs ds,
    Loop m0 sizes xs eager W (keySort sizes Z ++ R) rs ds (g 25).toNat d.dmem ∧
    (g 34).toNat = Z.length ∧ 0 < Z.length ∧ Z.length ≤ 32 ∧ (g 23).toNat = W.length ∧
    (g 26).toNat = rs.length

/-! ## The arithmetic -/

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; simp

theorem length_keySort (sizes xs : List Nat) : (keySort sizes xs).length = xs.length :=
  (keySort_perm sizes xs).length_eq

/-- A sorted run of at most `32` words, encoded from its length in 32 bits. -/
theorem sorted32 : ∀ n ≤ 32, (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32
    (BitVec.ofNat 64 n)) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1)).toNat = 2 * n + 1 := by
  decide +kernel

section
variable [Kraken.Labels] {E : Env}

/-- `min a b`, as the code computes it. -/
theorem min_eval {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (Sym.ite (.not (.cmp .ult .W64 a b)) b a).eval E = BitVec.ofNat 64 (min x y) := by
  show (if !(CmpOp.apply .ult .W64 (a.eval E) (b.eval E)) = true then b.eval E else a.eval E) = _
  rw [ha, hb, ult_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : x < y
  · simp [h, Nat.min_eq_left h.le]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_lt h)]

/-- `v + 8 i`, as the code computes it. -/
theorem addr_eval {a i : Sym} {b : BitVec 64} {n : Nat} (ha : a.eval E = b) (hi : i.eval E = BitVec.ofNat 64 n) :
    (add64 a (mul8 i)).eval E = b + BitVec.ofNat 64 (8 * n) := by
  show BinOp.apply .add .W64 (a.eval E) (BinOp.apply .mul .W64 (i.eval E) (BitVec.ofNat 64 8)) = _
  rw [ha, hi]
  simp only [BinOp.apply, low_W64, ext_W64, Sort4.ofNat_mul8]

omit [Kraken.Labels] in
/-- The eager byte, R8's low byte, is zero. -/
theorem eagerB_eq (x : BitVec 64) :
    CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 x)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 256 = 0) := by
  simp only [CmpOp.apply, UnOp.apply, Sym.bytesOf, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end

/-- **The stack after a call** that kept the frame's bytes. -/
theorem stackAt_frame {m0 : MachineData} {d d' : DataMem} {rs ds : List Nat}
    (h : StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds) (hds : DepthsOk ds) (h816 : 816 ≤ (rspOf m0).toNat)
    (he : ∀ a, FrameByte 816 m0 a → d'.get? a = d.get? a) :
    StackAt d' (rspOf m0 - BitVec.ofNat 64 816) rs ds :=
  stackAt_of_eq h (by rw [← h.1]; exact hds.length_le) fun o h1 h2 => he _ (by
    have hs := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 816) h816
    unfold FrameByte
    rw [toNat_add_ofNat _ _ (by rw [hs]; omega), hs]
    omega)

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `q1r`**: the sorted run of the words `quicksort` sorted. -/
theorem q1r_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) q1r (Pq rt σ S m0 q1r (PQ1r m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, W, Z, R, rs, ds, ⟨hv, hperm, hruns, hbot, hst, hds⟩, h34, hZ0, hZ32, h23,
    h26⟩ := hA.p
  have hlen : (W ++ (keySort sizes Z ++ R)).length = xs.length := hperm.length_eq
  have e17 := ScratchSort.base17 hA
  have hr0 : (q1r.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ1r ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ => .done _ ⟨gOf σQ1r (q1r.envAt k g st.data), ?_, gOf_none (by decide)⟩, trivial⟩
  obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okQ1rDp
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := dp) (g := gOf σQ1r (q1r.envAt k g st.data)) rfl (by decide) rfl
    e17 hclo
  have h33 : (gOf σQ1r (q1r.envAt k g st.data) 33).toNat = 2 * Z.length + 1 := by
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (g 34)) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 1)).toNat = _
    rw [ofNat_of_toNat h34]
    exact sorted32 _ hZ32
  refine ScratchSort.next_at hb hS hA frameCut_q1r frameCut_dp (by decide) hm hpc okQ1rDp hreg hba
    (by rw [show dp.aliases = clos from rfl]
        exact clos_al hpre rfl hclo (ScratchSort.keeps_leaf hb hS hA frameCut_q1r (fun r hr => by cases hr) hm
          hww) (hA.fixed.regs .r9))
    (fun q hq => by cases hq)
    ⟨hclo, hmg, W, keySort sizes Z, R, rs, ds,
      ⟨ScratchSort.v_leaf hb hS hA frameCut_q1r rfl hm hww hlen hv, hperm, hruns, hbot,
        stackAt_leaf hm hr0 wHd_stack.2.2.2.2 hst hds, hds⟩,
      ?_, fun h => absurd h (by rw [← List.length_eq_zero_iff, length_keySort]; omega), h23, h26,
      by show 0 < (keySort sizes Z).length; rw [length_keySort]; exact hZ0⟩
  rw [h33]
  have := runOk_sorted (sizes := sizes) (k := (reg m0 .rcx).toNat) (eager := eager) (keySort_sorted sizes Z)
  rwa [length_keySort] at this

/-- **Eager `quicksort` of the rest's first `min |R| 32` words**, from a cut of the run's creation
with the regions `rs0` and no born one, its call leaf's arguments given: to the sorted run of them
at `dp`. -/
theorem run_qs (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq L : Nat} (hSq : Sq + 816 ≤ S) (hqs : QuicksortLeS Stp rt Sq L 32)
    {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hrsA : A.rs = rs0) (hbn : A.born = [])
    {W R rs ds : List Nat} (hl : Loop m0 sizes xs eager W R rs ds (g 25).toNat st.data.dmem)
    (h23 : (g 23).toNat = W.length) (h24 : (g 24).toNat = R.length) (hR0 : 0 < R.length)
    (h26 : (g 26).toNat = rs.length) (hclo : Clo m0 c g) (hmg : MgOk m0 g) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k s (.call quicksortLabel q1r.i))
    (hok : callOk2 σQ1 [] [] A q1r 4 Sy (writable A) [] [] = true) (hs : StackKept Sy = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hslot : ∀ t < 8, findWrite 0 (8 + t) Sy.mem = some (.var 9, t))
    (hrdi : reg s.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length))
    (hsi : Sy.reg .rsi = some min32) (hrdx : reg s.data .rdx = reg m0 .rdx)
    (hrcx : reg s.data .rcx = reg m0 .rcx) (hr8 : (reg s.data .r8).toNat % 2 ^ 32 ≤ L)
    (hr9 : reg s.data .r9 = 0) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨ Stp st) s := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, -, -, h48, -, -, -, -, -, -⟩ := id hpre
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have e17 := ScratchSort.base17 hA
  have hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; show (A.regions g)[0]? = _; rw [Cut.regions_get, hrsA]; rfl
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  rw [List.length_append] at hlen
  set m := min R.length 32 with hmdef
  have hv' := ScratchSort.v_leaf hb hS hA hcA hbn hm (ScratchSort.ww_of_callOk2 hok).1
    (by simp; omega) hv
  rw [← List.take_append_drop m R, ← List.append_assoc] at hv'
  have hperm' : (W ++ R.take m ++ R.drop m).Perm xs := by rwa [List.append_assoc, List.take_append_drop]
  have hZ : (R.take m).length = m := List.length_take_of_le (by omega)
  have hrsp1 := ScratchSort.rsp_at hA hcA hm hrsp
  have he := Coarsen.usize_leaf (off := 8) hm hr0 (by decide) hslot
  rw [← hrsp1] at he
  have hst1 := stackAt_leaf hm hr0 hs hst hds
  have hmin : min32.eval (A.envAt k g st.data) = BitVec.ofNat 64 m :=
    min_eval (E := A.envAt k g st.data) (a := .var 24) (b := .lit 32) (ofNat_of_toNat h24) rfl
      (by omega) (by decide)
  have hrsi : reg s.data .rsi = BitVec.ofNat 64 (R.take m).length := by
    show s.data.regs.get64 .rsi = _; rw [hm.regs .rsi _ hsi, hZ]; exact hmin
  have e34 : (gOf σQ1 (A.envAt k g st.data) 34).toNat = m := by
    show (min32.eval _).toNat = _
    rw [hmin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Eventually.bind (qs_at (Q' := fun g' d => PQ1r m0 sizes xs eager c g' d ∧ g' 23 = g 23) hpre hS hSq hqs hA hcA
      frameCut_q1r (by decide)
    rfl hbn hm hrsp hpc rfl hok (P := W) (Z := R.take m) (R := R.drop m) hv' hperm' (by omega) hrdi
    hrsi hrdx hrcx hr8 hr9
    (by rw [show (reg m0 .r9) = g 9 from (hA.fixed.regs .r9).symm]; exact he) (by omega)
    (rs0_regsOk hpre (B := q1r) rfl (by decide) rfl e17 hclo).1
    (rs0_regsOk hpre (B := q1r) rfl (by decide) rfl e17 hclo).2
    (fun d2 hk2 => by
      rw [show q1r.aliases = clos from rfl]
      exact clos_al hpre rfl hclo hk2 (hA.fixed.regs .r9))
    fun d2 hv2 hfr _ => ⟨⟨hclo, hmg, W, R.take m, R.drop m, rs, ds,
      ⟨by rwa [List.append_assoc] at hv2,
        (((keySort_perm sizes _).append_right _).append_left W).trans (by rw [← List.append_assoc]; exact hperm'),
        hruns, hbot, stackAt_frame hst1 hds (by have := hb.stack.1; omega) hfr, hds⟩,
      by rw [e34, hZ], by omega, by omega, h23, h26⟩, gOf_none (by decide)⟩) fun s' h => ?_
  rcases h with ⟨g', h⟩ | h
  · obtain ⟨h, e⟩ := at2_and h
    exact Eventually.mono (q1r_step hp hS hpre h) fun _ ⟨g2, h2, e2⟩ => .inl ⟨g2, h2, e2.trans e⟩
  · exact .done _ (.inr h)

/-- **From `hd`**: the run's creation, to `find_existing_run` (`f`) or the run's depth (`dp`). -/
theorem hd_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq L : Nat} (hSq : Sq + 816 ≤ S) (hqs : QuicksortLeS Stp rt Sq L 32)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) f (Pq rt σ S m0 f (PF m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨
      Stp st) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, -, -, hk48, h48, h8, -, -, -, hend, hpos⟩ := id hpre
  obtain ⟨-, -, -, -, hclo, hmg, W, R, rs, ds, hl, h23, h24, hR0, h26⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen : (W ++ R).length = xs.length := hperm.length_eq
  rw [List.length_append] at hlen
  have hn61 : xs.length < 2 ^ 61 := by omega
  have e17 := ScratchSort.base17 hA
  have hr0 : (hd.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  have e24 : g 24 = BitVec.ofNat 64 R.length := ofNat_of_toNat h24
  have e27 : g 27 = BitVec.ofNat 64 (g 27).toNat := by simp
  have hmgk := hmg.2
  -- `24 < 27` and `24 < 2` as the code tests them.
  have c27 : CmpOp.apply .ult .W64 (g 24) (g 27) = decide (R.length < (g 27).toNat) := by
    rw [ult_toNat, h24]
  have c2 : CmpOp.apply .ult .W64 (g 24) (BitVec.ofNat 64 2) = decide (R.length < 2) := by
    rw [ult_toNat, h24]; rfl
  -- A leaf to `dp` keeping `v` and the stack, with the next run `N` of the rest `R = N ++ R'`.
  have hdp : ∀ {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)} (N R' : List Nat),
      (∀ j < 33, σ'.lookup j = none) → Match (hd.envAt k g st.data) Sy s.data → s.pc = Host.addrOf (k + dp.i) →
      edgeOkF 18 σ' hd dp 4 Sy (writable hd) = true → StackKept Sy = true → R = N ++ R' → 0 < N.length →
      RunOk sizes (reg m0 .rcx).toNat eager (gOf σ' (hd.envAt k g st.data) 33).toNat N →
      At2 k m0 816 (Out σ S m0) (Hv m0) dp (Pq rt σ S m0 dp (PDp m0 sizes xs eager c))
        (gOf σ' (hd.envAt k g st.data)) s (rtRel σ.own) := by
    intro Sy s σ' N R' hσ hm hpc hok hs hR hN hrun
    have e : ∀ j < 33, gOf σ' (hd.envAt k g st.data) j = g j := fun j hj => gOf_none (hσ j hj)
    have hclo' : Clo m0 c (gOf σ' (hd.envAt k g st.data)) :=
      ⟨(e 18 (by decide)).trans hclo.1, (e 19 (by decide)).trans hclo.2.1, (e 20 (by decide)).trans hclo.2.2⟩
    have hmg' : MgOk m0 (gOf σ' (hd.envAt k g st.data)) := by
      unfold MgOk; rw [e 27 (by decide)]; exact hmg
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := dp) (g := gOf σ' (hd.envAt k g st.data)) rfl (by decide) rfl
      ((e 17 (by decide)).trans e17) hclo'
    subst hR
    refine ScratchSort.next_at hb hS hA frameCut_hd frameCut_dp (by decide) hm hpc hok hreg hba
      (by rw [show dp.aliases = clos from rfl]
          exact clos_al hpre rfl hclo' (ScratchSort.keeps_leaf hb hS hA frameCut_hd (fun r hr => by cases hr) hm
            hww) ((e 9 (by decide)).trans (hA.fixed.regs .r9)))
      (fun q hq => by cases hq)
      ⟨hclo', hmg', W, N, R', rs, ds, ⟨ScratchSort.v_leaf hb hS hA frameCut_hd rfl hm hww
        (by simp only [List.length_append] at hlen ⊢; omega) hv, hperm, ?_, ?_,
        stackAt_leaf hm hr0 hs hst hds, hds⟩, hrun, fun h => absurd h (List.ne_nil_of_length_pos hN), ?_, ?_, hN⟩
    · rw [e 25 (by decide)]; exact hruns
    · rw [e 25 (by decide)]; exact hbot
    · rw [e 23 (by decide)]; exact h23
    · rw [e 26 (by decide)]; exact h26
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHd
    ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σF (hd.envAt k g st.data), ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf (σSorted (.var 24)) (hd.envAt k g st.data), ?_,
        gOf_none (by decide)⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf σLazy (hd.envAt k g st.data), ?_, gOf_none (by decide)⟩)),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- two words or more, at least the good run's length: `find_existing_run`
    have h2 : (!(CmpOp.apply .ult .W64 (g 24) (BitVec.ofNat 64 2))) = true := hc.1
    have h27 : (!(CmpOp.apply .ult .W64 (g 24) (g 27))) = true := hc.2.1
    rw [c2] at h2; rw [c27] at h27
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h2 h27
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF okHdF
    have e28 : gOf σF (hd.envAt k g st.data) 28 = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length) :=
      addr_eval (hA.fixed.regs .rdi) (ofNat_of_toNat h23)
    have hreg : RegsOk σ S m0 f (gOf σF (hd.envAt k g st.data)) := fun r b n hbr => by
      rcases Nat.lt_or_ge r 4 with hr | hr
      · exact rs0_ok hpre (B := f) (g := gOf σF (hd.envAt k g st.data)) (by decide) (by decide) (by decide)
          e17 hclo hr hbr
      · match r, hr, hbr with
        | 4, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          rw [e28]
          exact ScratchSort.vwin_regionOk hb (by decide) (by decide) (by decide) (by omega)
        | r + 5, _, hbr => cases hbr
    refine ScratchSort.next_at hb hS hA frameCut_hd frameCut_f (by decide) hm hpc okHdF hreg
      (fun r r2 _ _ _ _ hne hr hr2 => by
        simp only [f, mcut, List.mem_singleton] at hr hr2; exact absurd (hr.trans hr2.symm) hne)
      (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨hclo, hmg, W, R, rs, ds, ⟨ScratchSort.v_leaf hb hS hA frameCut_hd rfl hm hww (by simp; omega) hv, hperm,
        hruns, hbot, stackAt_leaf hm hr0 wHd_stack.1 hst hds, hds⟩, h23, h24, h2, h27, h26, e28⟩
    simp only [f, mcut, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact clos_al hpre (B := f) (k := k) (g := gOf σF (hd.envAt k g st.data)) (by decide) hclo
        (ScratchSort.keeps_leaf hb hS hA frameCut_hd (fun r hr => by cases hr) hm hww)
        (hA.fixed.regs .r9) q hq
    · show gOf σF (hd.envAt k g st.data) 28 = (f.envAt k _ s.data).base 4 + BitVec.ofInt 64 0
      rw [ScratchSort.base_of (B := f) (r := 4) (j := 28) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
  · -- one word: a sorted run of it
    have h2 : (!(CmpOp.apply .ult .W64 (g 24) (BitVec.ofNat 64 2))) = false := hc.1
    rw [c2] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    have h1 : R.length = 1 := by omega
    refine hdp R [] (by decide) hm hpc okHdDp1 wHd_stack.2.1 (List.append_nil _).symm (by omega) ?_
    show RunOk sizes _ eager (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 24) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 1)).toNat R
    rw [e24, h1]
    obtain ⟨a, rfl⟩ : ∃ a, R = [a] := List.length_eq_one_iff.mp h1
    exact runOk_sorted (List.pairwise_singleton _ _)
  · -- shorter than the good run's length, lazy: an unsorted run of the rest
    have hz : CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 (g 8)))
        (BitVec.ofNat 64 0) = true := hc.1
    have h27 : (!(CmpOp.apply .ult .W64 (g 24) (g 27))) = false := hc.2.1
    rw [eagerB_eq, decide_eq_true_eq, show g 8 = reg m0 .r8 from hA.fixed.regs .r8] at hz
    rw [c27] at h27
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h27
    have he : eager = false := by
      cases eager with
      | false => rfl
      | true => exact absurd hz (h8 rfl)
    subst he
    refine hdp R [] (by decide) hm hpc okHdDp2 wHd_stack.2.2.1 (List.append_nil _).symm (by omega) ?_
    show RunOk sizes _ false (BinOp.apply .add .W64 (minMg.eval _) (minMg.eval _)).toNat R
    have hmin : minMg.eval (hd.envAt k g st.data) = BitVec.ofNat 64 (min R.length (g 27).toNat) :=
      min_eval (E := hd.envAt k g st.data) (a := .var 24) (b := .var 27) (ofNat_of_toNat h24) e27 (by omega)
        (BitVec.isLt _)
    rw [hmin, Nat.min_eq_left h27.le, add_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← Nat.two_mul]
    exact runOk_unsorted (by omega)
  · -- shorter than the good run's length, eager: `quicksort` of the rest's first `min |R| 32` words
    obtain ⟨hslot, hrsp, hrdi, hrsi, hrdx, hrcx, hr8, hr9⟩ := wHd_call
    exact Eventually.mono (run_qs hp hS hpre hSq hqs hA frameCut_hd rfl rfl hl h23 h24 hR0 h26 hclo hmg
      hm hpc okHdQ wHd_stack.2.2.2.1 hrsp hslot
      (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]
          exact addr_eval (hA.fixed.regs .rdi) (ofNat_of_toNat h23))
      hrsi
      (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ hrdx]; exact hA.fixed.regs .rdx)
      (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ hrcx]; exact hA.fixed.regs .rcx)
      (by show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ L; rw [hm.regs .r8 _ hr8]; exact Nat.zero_le _)
      (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ hr9]; rfl)) fun _ h => .inr h

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
