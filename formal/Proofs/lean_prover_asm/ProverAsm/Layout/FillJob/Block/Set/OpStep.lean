module

public import ProverAsm.Layout.FillJob.Block.Set.Row
public import ProverAsm.Layout.FillJob.Block.Set.Enter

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

section
variable [Host] {k : Nat} {B : Blk}

/-- **At site `s`'s start**: `gpow[x]`'s load, `TABLES` built, or past `OnceLock::initialize`'s call, row `j` the
one at `g` (ghost 26). -/
def SiteIn (B : Blk) (k s : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  ∃ g', (At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC s)
      (AtSite B s 0) g' st ∨
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (cC s)
      (AtSite B s 1) g' st ∨
    At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (iC s)
      (AtSite B s 2) g' st) ∧ g' 26 = g 26

/-- **The `Op`'s tag check**: a stop, `gpow[pc]`'s load, `TABLES` built, or past `OnceLock::initialize`'s call. -/
theorem op_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {Sc : Nat} (hgi : GPowInitSpec B.rt Sc)
    (hSc : Sc + 8 ≤ B.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) opC
      (AtOp B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨ SiteIn B k 1 g st') st := by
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
      a28.trans (Block.OpAt.load_set_o hop'), Block.wordAt4_lt hop'.2.2.2.1,
      a29.trans (Block.OpAt.load_set_limb hop' 0),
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
    exact (enter_i (s := 1) hpre hS8 hgi hSc hc rfl hA hcom hm hpc f1 wOp_rsp e1 hw hv0 hbuf (fun _ => rfl)
      (fun _ => rfl) (fun _ => e37) (fun _ => hj32)
      (fun st2 hcom2 hb2 hbuf2 hrd2 => ⟨⟨g18, g19, g20, g21, g22⟩, hcom2, j, ⟨h26, hjc, h27, h36, hbuf2⟩,
        site _ _ hok hrd2 rfl rfl rfl rfl rfl rfl rfl, o, kk, hprog hok, hle, hb2⟩)).mono
      fun st2 h => h.elim (fun h => .inr ⟨_, .inr (.inr h), rfl⟩) fun h => .inl (.inr h)
  · -- `TABLES` built
    obtain ⟨o, kk, hok⟩ := hset (b := true) c3
    have hle : B.a.gpow.size ≤ (B.row j).pc := of_decide_eq_true (hlen.symm.trans c2)
    have hv0 : v = 0 := by
      have c1' : (SBool.cmp .eq .W32 (.bin .and .W32 (.load 5 48 4) (.load 5 48 4)) (.lit 0)).eval E = true := by
        simpa only [SBool.eval, Bool.not_eq_false'] using c1
      exact of_decide_eq_true (hon.symm.trans c1')
    subst hv0
    exact .done _ (.inr ⟨_, .inr (.inl (enter_c (s := 1) hpre hS8 hc hA hcom hm hpc e2 le_rfl f2 g22 hw rfl rfl rfl rfl e37
      hj32 fun hb' => ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f2, j,
        ⟨h26, hjc, h27, h36, buf_leaf hpre hc hA hbuf hm f2⟩,
        site _ st'.data hok (fun _ h => reads_move hpre hS8 hc hA hm f2 h) rfl rfl rfl rfl rfl rfl rfl,
        o, kk, hprog hok, hle, hb'⟩)), rfl⟩)
  · -- `gpow[pc]`'s load
    obtain ⟨o, kk, hok⟩ := hset (b := true) c3
    have hlt : (B.row j).pc < B.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false (hlen.symm.trans c2))
    have hnwG : NoWrap gb (8 * B.a.gpow.size) := by have h1 := hks.1; simpa using h1
    have h43 : (gOf σOp_3 E 43).toNat = B.ctx.gpow.size := by
      show (E.load 3 48 8).toNat = _
      rw [hl48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenR.1]
      rfl
    exact .done _ (.inr ⟨_, .inl (enter_g (s := 1) (x := (B.row j).pc) hpre hS8 hc hA hm hpc e3 g22 rfl rfl e37 hj32
      e38 hl40 (by show BinOp.apply .add .W64 (E.load 3 40 8) (BinOp.apply .mul .W64 (g 38) (BitVec.ofNat 64 8)) = _
                   rw [add64, mul64, hl40, e38]) hlt hnwG hksR
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f3, j,
        ⟨h26, hjc, h27, h36, buf_leaf hpre hc hA hbuf hm f3⟩,
        site _ st'.data hok (fun _ h => reads_move hpre hS8 hc hA hm f3 h) rfl rfl rfl rfl rfl rfl rfl,
        o, kk, hprog hok, hlt, fun _ => h43,
        by show KsAt _ (E.load 3 40 8) _; rw [hl40]
           exact ksAt_agree hks fun i hi => leaf_reads hpre hS8 hc hA hm f3
             (hksR i (by have h := hi; simp only [Array.length_toList] at h; exact h))⟩), rfl⟩)

end

end

end ProverAsm.Layout.FillJob.Block.Set
