module

public import ProverAsm.Transcript.X64Tier.Grind.Scan
public import ProverAsm.Transcript.X64Tier.Grind.Search
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s window loop: the join

At the join (`joinW`, 259) the walk clears `IN_TASK` and reads `best`: `usize::MAX` (no batch of
the window hit) to the next window's head (`win`, 90), or after the last window the return with
`1`; else `first_nonce` on the window's first hitting batch (`afterBatch`, 275), which finds its
nonce, to the hit (`hit`, 391).
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateGrind (code)
open ProverAsm.Commit.X64 (InRange.exists)

set_option Elab.async false

sym_walk wJoinW := run code (jumpTable code) cuts joinW.i joinW.S

@[expose] public section

/-- **The return leaf after the last window**: the walk writes only `IN_TASK` (cleared), sets AL to
`1`, and returns. -/
theorem ret_leafS : exitOk 672 joinW.toCut wJoinW.S0 (.var 16) [(3, 0, 1)] = true ∧
    writesWithin wJoinW.S0 [(3, 0, 1)] = true ∧ findWrite 3 0 wJoinW.S0.mem = some (.lit 0, 0) ∧
    (match wJoinW.S0.reg .rax with | some (.bin .merge .W8 _ (.lit 1)) => true | _ => false) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

omit he in
/-- `best` at the join is `usize::MAX` exactly when no task of the window hit. -/
theorem best_none {n : Nat} (h : ((List.range 512).find? (winPred c n)).getD usizeMax = usizeMax) :
    ∀ j < 512, winPred c n j = false := by
  cases hf : (List.range 512).find? (winPred c n) with
  | none =>
    intro j hj
    simpa using List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
  | some i =>
    rw [hf, Option.getD_some] at h
    have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    unfold usizeMax at h
    omega

omit he in
/-- **The next window's facts**: window `n`'s, its batches missing, the ghosts of the windows left
and the first batch moved on. -/
theorem Pl.next {n : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h : Pl c n g d)
    (hg : ∀ j, j ≠ 32 → j ≠ 33 → g' j = g j) (hn : n + 1 < 1024)
    (h32 : g' 32 = BitVec.ofNat 64 (1024 - (n + 1))) (h33 : g' 33 = BitVec.ofNat 64 (512 * (n + 1)))
    (hmiss : ∀ b < 512 * (n + 1), batchHits (tmplOf c.sponge) (posOf c.sponge)
      (grindMask Whir.queryGrindingBits) b = false) : Pl c (n + 1) g' d := by
  obtain ⟨hfs, hdf, htm, hpos, h34, -, -, -, -, hold, hrt⟩ := h
  exact ⟨by rw [hg 5 (by decide) (by decide)]; exact hfs, hdf,
    by rw [hg 17 (by decide) (by decide)]; exact htm, by rw [hg 30 (by decide) (by decide)]; exact hpos,
    by rw [hg 34 (by decide) (by decide)]; exact h34, hn, h32, h33, hmiss, hold, hrt⟩

/-- The next window's ghosts: one window less, the next window's first batch. -/
abbrev σW : List (Nat × Sym) :=
  [(32, .bin .sub .W64 (.var 32) (.lit 1)), (33, .bin .add .W64 (.lit 512) (.var 33))]

/-- **The join**: no task of window `n` hit, to the next window's head (`kW`), or after the last
the return (`kRet`, with every batch missing); else `first_nonce` on the window's first hitting
batch (`kC`). -/
theorem join_spec (hp : Placed code k) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0)) {R : MachineState → Prop}
    (kW : ∀ g st, At2 k c.m0 672 (Out c) NoH win (Pw c (n + 1)) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st)
    (kRet : (∀ b < 512 * 1024, batchHits (tmplOf c.sponge) (posOf c.sponge)
        (grindMask Whir.queryGrindingBits) b = false) →
      ∀ st', Leaf.Holds (joinW.envAt k g st.data) k
        ⟨[(.cmp .eq .W64 (.bin .sub .W64 (.var 32) (.lit 1)) (.lit 0), true),
          (.cmp .eq .W64 (.load 0 88 8) (.lit 18446744073709551615), true)], wJoinW.S0,
          .ret (.var 16)⟩ st' → Eventually (step1 Host.exe) R st')
    (kC : ∀ i, (List.range 512).find? (winPred c n) = some i →
      ∀ st', Leaf.Holds (joinW.envAt k g st.data) k
        ⟨[(.cmp .eq .W64 (.load 0 88 8) (.lit 18446744073709551615), false)], wJoinW.S2,
          .call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" 275⟩ st' →
        Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hP, hbest⟩ := hA.p
  have hP' := hP
  obtain ⟨hfs, hdf, htm, hpos, h34, hn, h32, h33, hno, -⟩ := hP'
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hl88 : (joinW.envAt k g st.data).load 0 88 8 =
      BitVec.ofNat 64 (((List.range 512).find? (winPred c n)).getD usizeMax) :=
    load_of_wordAt hbest
  have hmiss : (joinW.envAt k g st.data).load 0 88 8 = BitVec.ofNat 64 18446744073709551615 →
      ∀ b < 512 * (n + 1), batchHits (tmplOf c.sponge) (posOf c.sponge)
        (grindMask Whir.queryGrindingBits) b = false := fun h b hb => by
    rw [hl88] at h
    have hw : ((List.range 512).find? (winPred c n)).getD usizeMax = usizeMax := by
      have hlt : ((List.range 512).find? (winPred c n)).getD usizeMax < 2 ^ 64 := by
        cases hf : (List.range 512).find? (winPred c n) with
        | none => decide
        | some i =>
          have := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          rw [Option.getD_some]; omega
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      rw [this]; rfl
    by_cases hlt : b < 512 * n
    · exact hno b hlt
    · have := best_none hw (b - 512 * n) (by omega)
      unfold winPred windowPred at this
      rwa [show 512 * n + (b - 512 * n) = b by omega] at this
  refine At2.walk hp hA wJoinW (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' hl => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' hl => ?_, trivial⟩
  · -- After the last window: every batch missed; the return.
    have hc := hl.2.1
    refine kRet (fun b hb => ?_) st' hl
    have h1023 : n = 1023 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
      change BinOp.apply .sub .W64 (g 32) (BitVec.ofNat 64 1) = BitVec.ofNat 64 0 at this
      rw [h32] at this
      simp only [BinOp.apply, low_W64, ext_W64] at this
      have := congrArg BitVec.toNat this
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl] at this
      omega
    subst h1023
    exact hmiss (by
      have := hc.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
      exact this) b hb
  · -- No hit: the next window.
    have hn1 : n + 1 < 1024 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne] at this
      change BinOp.apply .sub .W64 (g 32) (BitVec.ofNat 64 1) ≠ BitVec.ofNat 64 0 at this
      rw [h32] at this
      by_contra hge
      exact this (by
        obtain rfl : n = 1023 := by omega
        decide)
    have hs := hm.sameOutside_within hA.wf (lim := [(3, 0, 1)]) (by decide +kernel)
    have hg' : ∀ j, j ≠ 32 → j ≠ 33 → gOf σW (joinW.envAt k g st.data) j = g j := fun j h32 h33 => by
      simp [gOf, sv, List.lookup, show (j == 32) = false from by simpa using h32,
        show (j == 33) = false from by simpa using h33]; rfl
    refine kW _ _ (hA.next (B := win) hm hpc (σ := σW) (p := 4) (lim := [(3, 0, 1)])
      (by decide +kernel) (fresh2_none (by decide : win.rs.length ≤ 4)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim))) ⟨Pl.next (pl_frame he hP (hA.fixed.regs .rdi) hg17 (hm.kept_ro hA.wf)
          hm.df hs (fun q h => .inr ?_) (g' := g) fun _ _ => rfl) hg' hn1 ?_ ?_
          (hmiss (by
            have := hc.2.1
            simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
            exact this)), ?_⟩)
    · have hb3 : (joinW.envAt k g st.data).regions[3]? = some (g 34, 1) := rfl
      have h' := inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
        unfold NoWrap; have := (g 34).isLt; omega) h
      obtain ⟨j, hj, rfl⟩ := InRange.exists h'
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero, h34]
    · show BinOp.apply .sub .W64 (g 32) (BitVec.ofNat 64 1) = _
      rw [h32]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (g 33) = _
      rw [h33]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      omega
    · -- `IN_TASK` cleared.
      have hfw : findWrite 3 0 wJoinW.S1.mem = some (.lit 0, 0) := by decide +kernel
      refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
      obtain rfl : i = 0 := by omega
      have e : (joinW.envAt k g st.data).base 3 = c.it := h34
      rw [← e]
      have := hm.mem 3 (g 34) 1 rfl 0 (by decide)
      rw [show g 34 = (joinW.envAt k g st.data).base 3 from rfl] at this
      rw [this]
      unfold memByte
      rw [hfw]
      rfl
  · -- The window's first hit: `first_nonce` on its batch.
    have hne := hl.2.1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne] at hne
    cases hf : (List.range 512).find? (winPred c n) with
    | none =>
      exfalso
      refine hne ?_
      change (joinW.envAt k g st.data).load 0 88 8 = _
      rw [hl88, hf]; rfl
    | some i => exact kC i hf st' hl

/-- **After the hit batch's `first_nonce`** (`afterBatch`): window `n`'s facts, its first hitting
task `i`, that batch's first passing nonce `x`, in RDX (ghost 38), the tag `1` (ghost 37). -/
def Pb [Kraken.Labels] (c : Call) (n i : Nat) (x : UInt64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pl c n g d ∧ (List.range 512).find? (winPred c n) = some i ∧
    firstPassing (tmplOf c.sponge) (posOf c.sponge) ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩
      ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩ (grindMask Whir.queryGrindingBits) = some x ∧
    g 37 = 1#64 ∧ g 38 = x.toBitVec

/-- **The join's `first_nonce`** on the window's first hitting batch: `afterBatch`, with its nonce. -/
theorem join_call (hFN : FirstNonceSpec) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0)) {i : Nat}
    (hf : (List.range 512).find? (winPred c n) = some i) {st1 : MachineState}
    (hl : Leaf.Holds (joinW.envAt k g st.data) k
      ⟨[(.cmp .eq .W64 (.load 0 88 8) (.lit 18446744073709551615), false)], wJoinW.S2,
        .call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" 275⟩ st1) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g' x, At2 k c.m0 672 (Out c) NoH afterBatch (Pb c n i x) g' st2 (rtRel c.R0)) st1 := by
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hP, hbest⟩ := hA.p
  have h33 := hP.2.2.2.2.2.2.2.1
  have hi := List.mem_range.mp (List.mem_of_find?_eq_some hf)
  have hl88 : (joinW.envAt k g st.data).load 0 88 8 = BitVec.ofNat 64 i := by
    have : (joinW.envAt k g st.data).load 0 88 8 =
        BitVec.ofNat 64 (((List.range 512).find? (winPred c n)).getD usizeMax) := load_of_wordAt hbest
    rwa [hf, Option.getD_some] at this
  have hval : BinOp.apply .add .W64 (BitVec.ofNat 64 (512 * n)) (BitVec.ofNat 64 i) =
      BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 (512 * n)) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_comm]
  have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  have hb0 : (joinW.envAt k g st.data).regions[0]? = some (g 17, 680) := rfl
  have hb3 : (joinW.envAt k g st.data).regions[3]? = some (g 34, 1) := rfl
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have h34 := hP.2.2.2.2.1
  refine (fn_call he hFN (A := joinW) (B := afterBatch) rfl rfl rfl hA hP hm hpc rfl
    (res := [(.rax, 37), (.rdx, 38)]) (lim := [(0, 0, 8), (3, 0, 1)]) (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by simp) (by decide +kernel) (fun a h => ?_) rfl rfl rfl rfl
    (t := i) ?_ ?_).mono fun st2 ⟨g', hA'⟩ => ?_
  · rcases inLim_cons h with h | h
    · exact .inl (inLim_single (r := 0) (lo := 0) (hi := 8) hb0
        (by rw [hg17]; unfold NoWrap; omega) h)
    · have h' := inLim_single (r := 3) (lo := 0) (hi := 1) hb3 (by
        unfold NoWrap; have := (g 34).isLt; omega) h
      obtain ⟨j, hj, rfl⟩ := InRange.exists h'
      obtain rfl : j = 0 := by omega
      exact .inr (by rw [BitVec.add_zero, h34])
  · show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ rfl]
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 33) ((joinW.envAt k g st.data).load 0 88 8))
      (BitVec.ofNat 64 6) = _
    rw [hl88, h33, hval, GrindClaim.rdx_val, hiN]
  · show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ rfl]
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 33)
      ((joinW.envAt k g st.data).load 0 88 8)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 64) = _
    rw [hl88, h33, hval, GrindClaim.rcx_val, hiN]
  obtain ⟨hPl, -, hgc, hout⟩ := hA'.p
  have h37 : g' 37 = reg st2.data .rax := by rw [hgc]; simp [gC]
  have h38 : g' 38 = reg st2.data .rdx := by rw [hgc]; simp [gC]
  have hhit : winPred c n i = true := List.find?_some hf
  unfold FnOut at hout
  have e : winPred c n i = (firstPassing (tmplOf c.sponge) (posOf c.sponge)
      ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩ ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩
      (grindMask Whir.queryGrindingBits)).isSome := rfl
  rw [e] at hhit
  revert hout hhit
  cases hx : firstPassing (tmplOf c.sponge) (posOf c.sponge) ⟨BitVec.ofNat 64 ((512 * n + i) * 64)⟩
    ⟨BitVec.ofNat 64 ((512 * n + i) * 64 + 64)⟩ (grindMask Whir.queryGrindingBits) with
  | none => intro _ h; exact absurd h (by decide)
  | some x =>
    intro hout _
    exact ⟨g', x, { hA' with p := ⟨hPl, hf, hx, h37.trans hout.1, h38.trans hout.2⟩ }⟩

/-- **The window loop**: from window `n`'s head, each window scanned (one thread) or dispatched
(`kD`, `DispatchSpec`'s block) to its join, which goes on to the next window's head or leaves the
loop (`kJ`, `join_spec`). -/
theorem loop_spec (hp : Placed code k) (hFN : FirstNonceSpec) {R : MachineState → Prop}
    (kD : ∀ n g st, At2 k c.m0 672 (Out c) NoH disp (fun g d => Pl c n g d ∧ 2 ≤ c.T) g st (rtRel c.R0) →
      (∀ g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) →
      Eventually (step1 Host.exe) R st)
    (kJ : ∀ n g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0) →
      (∀ g st, At2 k c.m0 672 (Out c) NoH win (Pw c (n + 1)) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) →
      Eventually (step1 Host.exe) R st) :
    ∀ n g st, At2 k c.m0 672 (Out c) NoH win (Pw c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st := by
  suffices h : ∀ m n g st, 1024 - n = m → At2 k c.m0 672 (Out c) NoH win (Pw c n) g st (rtRel c.R0) →
      Eventually (step1 Host.exe) R st from fun n g st => h _ n g st rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro n g st hm hA
  have hn := hA.p.1.2.2.2.2.2.1
  have kN : ∀ g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st :=
    fun g st hJ => kJ n g st hJ fun g' st' hW => IH _ (by have := hW.p.1.2.2.2.2.2.1; omega) _ g' st' rfl hW
  exact win_spec he hp hA (fun g st hS => scan_window he hp hFN kN hS) fun g st hD => kD n g st hD kN

end

end

end ProverAsm.Transcript.X64Tier.Grind
