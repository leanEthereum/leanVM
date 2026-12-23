module

public import ProverAsm.Layout.FillJob.Block.Set.Row
public import ProverAsm.Layout.FillJob.Block.Set.SiteKit

/-!
# `SET`'s block closure: the `Op`'s tag check

`op_step`: from the `Op`'s tag check (`opC`, `AtOp`) a panic for a tag not `SET`'s; else the `Op` is `SET o k`
(`OpAt.set_of_tag`), its offset and immediate's limbs in the ghosts, and site 1 (the row's `pc`) begins: `gpow[pc]`'s
load (`gC 1`, `pc` below `gpow`'s length), `TABLES` built (`cC 1`) or `OnceLock::initialize`'s call (to `iC 1`).
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec)
open ProverAsm.Bus.X64.Coarsen (add64)

@[expose] public section

theorem getD_pc {α : Type} [Inhabited α] {a : Array α} {i : Nat} (h : i < a.size) : a.getD i default = a[i] := by
  simp [Array.getD, h]

theorem ofInt_zero : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl

/-- `8 x`, as `x * 8`. -/
theorem mul8_eq (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]

section
variable [Host] {k : Nat} {B : Blk}

/-- **The `Op`'s tag check**: a stop, `gpow[pc]`'s load, `TABLES` built, or past `OnceLock::initialize`'s call. -/
theorem op_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) opC
      (AtOp B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC 1)
        (AtSite B 1 0) g' st' ∨
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC 1)
        (AtSite B 1 1) g' st' ∨
      At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC 1)
        (AtSite B 1 2) g' st') st := by
  obtain ⟨hgh, hcom, j, hrow, hra, e37, e38, -, hpcl, hop, -⟩ := hA.p
  have hc : SetCut opC = true := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOp ⟨trivial, rfl, trivial, trivial, trivial⟩ ?_
  obtain ⟨⟨e1, e2⟩, e3⟩ := by simpa only [Bool.and_eq_true] using wOp_edges
  obtain ⟨⟨⟨-, f1⟩, f2⟩, f3⟩ := by simpa only [Bool.and_eq_true] using wOp_frame
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  obtain ⟨h26, hjc, h27, h36, hbuf⟩ := hrow
  set E := opC.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have : B.cnt ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  have hopE : OpAt E.mem0 (E.base 7) B.ctx.prog[(B.row j).pc] := hop
  -- the tag `SET`'s: the `Op`, its offset and limbs
  have hset : ∀ {b : Bool}, (SBool.not (.cmp .eq .W8 (.load 7 0 1) (.lit 2))).eval E = false →
      ∃ o kk, B.ctx.prog[(B.row j).pc] = .set o kk := fun h => by
    refine Block.OpAt.set_of_tag hopE ?_
    simpa only [SBool.eval, Sym.eval, Bool.not_eq_false'] using h
  -- `ctx`'s `gpow`
  obtain ⟨gb, hgbR, hlenR, hks, hksR⟩ := gpow_reads hpre
  have hgbE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 40) gb.toNat := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hgbR
  have hlenE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 48) B.a.gpow.size := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hlenR
  have hl40 : E.load 3 40 8 = gb := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hgbE, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hl48 : E.load 3 48 8 = BitVec.ofNat 64 B.a.gpow.size :=
    ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hlenE
  have hpc64 : (B.row j).pc < 2 ^ 64 := by
    rw [← hra.1.1.2]; exact ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (by decide)
  have hlen : (SBool.or (.cmp .ult .W64 (.load 3 48 8) (.var 38)) (.cmp .eq .W64 (.load 3 48 8) (.var 38))).eval E =
      decide (B.a.gpow.size ≤ (B.row j).pc) :=
    Block.leCond_eval hl48 e38 hlenR.1 hpc64
  -- `TABLES`' `Once` word
  obtain ⟨σ, hrt⟩ := hcom.2.1
  obtain ⟨v, hw, hv⟩ := once_word hrt
  have hw' : WordAt E.mem0 (E.base 5 + BitVec.ofNat 64 48) 4 v := by
    show WordAt st.data.dmem (g 22 + _) 4 v
    rw [g22]; exact hw
  have hon := once_eval hw' hv
  -- the site's facts, at a state whose row's bytes are the cut's
  have site : ∀ {o kk} (g' : Nat → BitVec 64) (d : MachineData), B.ctx.prog[(B.row j).pc] = .set o kk →
      (∀ i, B.a.reads i → d.dmem.get? i = st.data.dmem.get? i) → g' 37 = g 37 → g' 23 = g 23 →
      g' 28 = E.load 7 4 4 → g' 29 = E.load 7 8 8 → g' 30 = E.load 7 16 8 → g' 31 = E.load 7 24 8 →
      g' 38 = g 38 → SiteF B j 1 g' d := by
    intro o kk g' d hok hrd a37 a23 a28 a29 a30 a31 a38
    have hop' : OpAt E.mem0 (E.base 7) (.set o kk) := hok ▸ hopE
    refine ⟨o, kk, by rw [← hok]; exact getD_pc hpcl, by rw [a37, a23, e37], ?_,
      a28.trans (Block.OpAt.load_set_o hop'), a29.trans (Block.OpAt.load_set_limb hop' 0),
      a30.trans (Block.OpAt.load_set_limb hop' 1), a31.trans (Block.OpAt.load_set_limb hop' 2),
      fun s' h1 h2 => absurd h1 (by omega), fun _ => a38.trans e38⟩
    rw [a23]
    exact ⟨srowAt_agree hra.1 fun i hi => hrd _ (hra.2.2 i hi), hra.2.1, hra.2.2⟩
  have hprog : ∀ {o kk}, B.ctx.prog[(B.row j).pc] = .set o kk → B.ctx.prog.getD (B.row j).pc default = .set o kk :=
    fun hok => by rw [← hok]; exact getD_pc hpcl
  refine ⟨fun st' h => (stop_leaf hp hc hA h.1 wOp_stops (by decide) h.2.2).mono fun _ h => .inl (.inr h),
    fun st1 ⟨hm, ⟨c1, c2, c3, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, c2, c3, _⟩, hpc⟩ => ?_,
    fun st' ⟨hm, ⟨c2, c3, _⟩, hpc⟩ => ?_, trivial⟩
  · -- `OnceLock::initialize`'s call
    obtain ⟨o, kk, hok⟩ := hset (b := true) c3
    have hle : B.a.gpow.size ≤ (B.row j).pc := of_decide_eq_true (hlen.symm.trans c2)
    have hv0 : v ≠ 0 := by
      have c1' : (SBool.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0)).eval E = false := by
        simpa only [SBool.eval, Bool.not_eq_true'] using c1
      exact of_decide_eq_false (hon.symm.trans c1')
    have hun : Block.Unbuilt st1.data.dmem := by
      have := (wordAt_agree hw fun i hi => t56_leaf hpre hS8 hc hA hm f1 (by
        rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i =
          addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
        exact inRange_off _ (by omega))).2
      unfold Block.Unbuilt
      rw [this]; exact hv0
    refine (init_set hgi hSc hpre hS8 hc (by decide) rfl hA hcom hm hpc f1 wOp_rsp rfl e1 (by decide)
      (fun _ => rfl) (fun _ => rfl) hun hbuf (fun st2 q hq => ?_) (fun st2 q hq => ?_)
      (fun st2 hcom2 hb2 hbuf2 hrd2 => ⟨⟨g18, g19, g20, g21, g22⟩, hcom2, j, ⟨h26, hjc, h27, h36, hbuf2⟩,
        site _ _ hok hrd2 rfl rfl rfl rfl rfl rfl rfl, o, kk, hprog hok, hle, hb2⟩)).mono
      fun st2 h => h.elim (fun h => .inr ⟨_, .inr (.inr h)⟩) fun h => .inl (.inr h)
    · simp only [iC, rowAl, List.mem_singleton] at hq
      subst hq
      show g 37 = g 23 + BitVec.ofInt 64 0
      rw [ofInt_zero, BitVec.add_zero, e37]
    · simp only [iC, jB, List.mem_singleton] at hq
      subst hq
      exact hj32
  · -- `TABLES` built
    obtain ⟨o, kk, hok⟩ := hset (b := true) c3
    have hle : B.a.gpow.size ≤ (B.row j).pc := of_decide_eq_true (hlen.symm.trans c2)
    have hv0 : v = 0 := by
      have c1' : (SBool.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0)).eval E = true := by
        simpa only [SBool.eval, Bool.not_eq_false'] using c1
      exact of_decide_eq_true (hon.symm.trans c1')
    subst hv0
    have hag := fun {p : BitVec 64} (hp : T56 p) => t56_leaf hpre hS8 hc hA hm f2 hp
    have hb' : Built st'.data.dmem := built_agree hw fun p hp => hag hp
    obtain ⟨b0, hu0, -⟩ := tables_buf hpre hS8 hrt hw (k := 0) (by decide)
    obtain ⟨b1, hu1, -⟩ := tables_buf hpre hS8 hrt hw (k := 1) (by decide)
    have hu0' := t56_usize_agree (by decide) hu0 fun p hp => hag hp
    have hu1' := t56_usize_agree (by decide) hu1 fun p hp => hag hp
    set g' := gOf σOp_2 E with hg'
    have a40 : g' 40 = b0 := by
      show E.load 5 8 8 = b0
      rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 22) (n := 56) rfl (by rw [g22]; exact hu0),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have a41 : g' 41 = b1 := by
      show E.load 5 32 8 = b1
      rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 22) (n := 56) rfl (by rw [g22]; exact hu1),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hc' : SetCut (cC 1) = true := by decide
    have hcom' := com_leaf hpre hS8 hc hA hcom hm f2
    refine .done _ (.inr ⟨g', .inr (.inl (hA.next (B := cC 1) hm hpc (σ := σOp_2) (p := 7) (lim := dirtyAll) e2
      (fresh_tables hpre hS8 hcom'.2.1 hb' hfb g22 (by rw [← a40] at hu0'; exact hu0') (by rw [← a41] at hu1'; exact hu1'))
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, hcom', j, ⟨h26, hjc, h27, h36, buf_leaf hpre hc hA hbuf hm f2⟩,
        site g' st'.data hok (fun _ h => reads_move hpre hS8 hc hA hm f2 h) rfl rfl rfl rfl rfl rfl rfl,
        o, kk, hprog hok, hle, hb'⟩))⟩)
    · simp only [cC, tablesC, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
        List.nil_append] at hq
      rcases hq with rfl | rfl | rfl
      · show g 37 = g 23 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, e37]
      · show Env.load ((cC 1).envAt k g' st'.data) 5 8 8 = g' 40 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, a40, ProverAsm.Bus.X64.Coarsen.load_usize (b := g 22) (n := 56) rfl
          (by rw [g22]; exact hu0'), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show Env.load ((cC 1).envAt k g' st'.data) 5 32 8 = g' 41 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, a41, ProverAsm.Bus.X64.Coarsen.load_usize (b := g 22) (n := 56) rfl
          (by rw [g22]; exact hu1'), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [cC, tablesC, List.mem_append] at hq
      rcases hq with hq | hq
      · simp only [jB, List.mem_singleton] at hq
        subst hq
        exact hj32
      · exact bdOf_lt _ 1 q hq
  · -- `gpow[pc]`'s load
    obtain ⟨o, kk, hok⟩ := hset (b := true) c3
    have hlt : (B.row j).pc < B.a.gpow.size := by
      exact Nat.lt_of_not_le (of_decide_eq_false (hlen.symm.trans c2))
    set g' := gOf σOp_3 E with hg'
    have a39 : g' 39 = off gb (8 * (B.row j).pc) := by
      show BinOp.apply .add .W64 (E.load 3 40 8) (BinOp.apply .mul .W64 (g 38) (BitVec.ofNat 64 8)) = _
      rw [add64, mul64, hl40, e38, mul8_eq]
    have hsz : 8 * B.a.gpow.toList.length = 8 * B.a.gpow.size := by simp
    have hnw : NoWrap (off gb (8 * (B.row j).pc)) 8 := by
      have h1 := hks.1
      rw [hsz] at h1
      unfold NoWrap at h1 ⊢
      rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hrd8 : ∀ i < 8, B.a.reads (off gb (8 * (B.row j).pc) + BitVec.ofNat 64 i) := fun i hi => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hksR _ (by omega)
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have h0' : ((gC 1).regions g')[0]? = some (Fragment.fragBase B.m0, 2336) := by
      show some (g 17, 2336) = _
      rw [hfb]
    have h5' : ((gC 1).regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
      show some (g 22, 56) = _
      rw [g22]
    have hrd : ∀ b n, ((gC 1).regions g')[7]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
        ∀ i < n, InRegions (fillEnvRegions .set B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
          B.a.reads (b + BitVec.ofNat 64 i) := by
      intro b n hb
      have hb' : (some (g' 39, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [a39]
      exact ⟨by decide, hnw, fun i hi => .inr (hrd8 i hi)⟩
    have hc' : SetCut (gC 1) = true := by decide
    refine .done _ (.inr ⟨g', .inl (hA.next (B := gC 1) hm hpc (σ := σOp_3) (p := 7) (lim := dirtyAll) e3
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5' hrd)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f3, j,
        ⟨h26, hjc, h27, h36, buf_leaf hpre hc hA hbuf hm f3⟩,
        site g' st'.data hok (fun _ h => reads_move hpre hS8 hc hA hm f3 h) rfl rfl rfl rfl rfl rfl rfl,
        o, kk, hprog hok, hlt, by show (E.load 3 48 8).toNat = _; rw [hl48, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlenR.1]; rfl,
        by show KsAt _ (E.load 3 40 8) _; rw [hl40]
           exact ksAt_agree hks fun i hi => leaf_reads hpre hS8 hc hA hm f3 (hksR i (by have h := hi; simp only [Array.length_toList] at h; exact h))⟩)⟩)
    · simp only [gC, rowAl, idxOf, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
        List.nil_append] at hq
      rcases hq with rfl | rfl
      · show g 37 = g 23 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, e37]
      · show BinOp.apply .add .W64 (g' 42) (BinOp.apply .mul .W64 (g' 38) (BitVec.ofNat 64 8)) =
          g' 39 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero]
        rfl
    · simp only [gC, jB, List.mem_singleton] at hq
      subst hq
      exact hj32

end

end

end ProverAsm.Layout.FillJob.Block.Set
