module

public import ProverAsm.Transcript.X64Tier.Grind.Window
public import ProverAsm.Transcript.X64Tier.Grind.DispatchIface
public import ProverAsm.Transcript.X64Tier.GrindClaim
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s window on one thread: the scan

With fewer than two threads the window head goes to the scan (`scan`, 117), which runs
`find_first`'s closure inline over the window's `512` tasks: task `i` (ghost 36) past the window
joins (`joinW`, 259); else `first_nonce` on batch `512 n + i` (`afterScan`, 140), a miss to task
`i + 1`, a hit takes `i` into `best` (`best` is `usize::MAX` until then, so the `lock cmpxchg`
stores `i`) and joins. At the join `best` holds the window's first hit, or `usize::MAX` (`Pj`).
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

sym_walk wScan := run code (jumpTable code) cuts scan.i scan.S
sym_walk wAfterScan := run code (jumpTable code) cuts afterScan.i afterScan.S

@[expose] public section

/-- At most four scalars wait, so the nonce's lane is below `25`. -/
theorem posOf_lt {s : Sponge} (h : s.pending.length ≤ 4) : posOf s < 25 := by
  unfold posOf
  by_cases h4 : s.pending.length = 4
  · simp [nonced, absorb, h4, rateScalars, duplex]
  · rw [nonced_length (by omega)]; omega

/-- Task `i` of window `n` hits. -/
def winPred [Kraken.Labels] (c : Call) (n : Nat) : Nat → Bool :=
  windowPred (tmplOf c.sponge) (posOf c.sponge) LeanVM.Parameters.Whir.queryGrindingBits (512 * n)

/-- At the scan's head (`scan`), task `i` (ghost 36) of window `n`: `Pl`, no task before it hit. -/
def Ps [Kraken.Labels] (c : Call) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pl c n g d ∧ (g 36).toNat ≤ 512 ∧ ∀ j < (g 36).toNat, winPred c n j = false

/-- After the scan's `first_nonce` (`afterScan`) on task `i < 512` (ghost 36): `Pl`, no task before
it hit, the tag (ghost 37) `1` exactly when it hits. -/
def Pa [Kraken.Labels] (c : Call) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pl c n g d ∧ (g 36).toNat < 512 ∧ (∀ j < (g 36).toNat, winPred c n j = false) ∧
    (g 37 = 1#64 ↔ winPred c n (g 36).toNat = true)

/-- **At the window's join** (`joinW`): `Pl`, `best` (the frame's offset 88) the window's first
hit, `usize::MAX` for none. -/
def Pj [Kraken.Labels] (c : Call) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pl c n g d ∧
    WordAt d.dmem (g 17 + BitVec.ofNat 64 88) 8 (((List.range 512).find? (winPred c n)).getD usizeMax)

/-- The first of `m` numbers that passes `p` is `i`, when none before it does and `i` does. -/
theorem find_range {p : Nat → Bool} {i m : Nat} (hi : i < m) (hb : ∀ j < i, p j = false)
    (hp : p i = true) : (List.range m).find? p = some i := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨hp, List.range i, List.range' (i + 1) (m - i - 1), ?_, fun a ha => ?_⟩
  · rw [List.range_eq_range', List.range_eq_range', show m = i + (m - i) by omega, ← List.range'_append_1,
      Nat.zero_add, show m - i = (m - i - 1) + 1 by omega, List.range'_succ]
    congr 3
    omega
  · simp [hb a (List.mem_range.mp ha)]

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- `first_nonce`'s result on batch `b` in RAX and RDX (`FirstNoncePost`'s). -/
def FnOut [Kraken.Labels] (c : Call) (b : Nat) (d : MachineData) : Prop :=
  match firstPassing (tmplOf c.sponge) (posOf c.sponge) ⟨BitVec.ofNat 64 (b * 64)⟩
      ⟨BitVec.ofNat 64 (b * 64 + 64)⟩ (grindMask Whir.queryGrindingBits) with
  | none => reg d .rax = 0
  | some x => reg d .rax = 1 ∧ reg d .rdx = x.toBitVec

/-- **A call of `first_nonce` from a window cut** (`A`, the window's regions, its frame and
`IN_TASK` dirty) on batch `512 n + t`, the template at the frame's offset 424, the lane ghost 30,
writing only the return address: `B` (the window's regions) with the window's facts, the result
ghosts `res` the registers, the others kept, and the batch's result (`FnOut`). -/
theorem fn_call (hFN : FirstNonceSpec) {A B : Cut2} (hArs : A.rs = rsW)
    (hAd : A.dirty = [(0, 0, 672), (3, 0, 1)]) (hAborn : A.born = []) {P : (Nat → BitVec 64) → MachineData → Prop}
    {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH A P g st (rtRel c.R0)) (hP : Pl c n g st.data) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" i))
    (hi : B.i = i) {res : List (Reg64 × Nat)}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 [] res [] A B 4 S lim [] [] = true)
    (hcov : (A.dirty ++ lim ++ []).all (covered [] (exOf res []) A B) = true)
    (hBrs : B.rs = rsW) (hBal : B.aliases = []) (hBbd : B.bounds = []) (hres : ∀ q ∈ res, 36 ≤ q.2)
    (hlim : writesWithin S lim = true)
    (hlimW : ∀ a, InLim (A.envAt k g st.data) lim a → InRange (g 17) 8 a ∨ a = c.it)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 424))
    (hrsi : S.reg .rsi = some (.var 30)) (hr8 : S.reg .r8 = some (.lit 131071)) {t : Nat}
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 ((512 * n + t) * 64))
    (hrcx : reg st1.data .rcx = BitVec.ofNat 64 ((512 * n + t) * 64 + 64)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k c.m0 672 (Out c) NoH B
      (fun g' d => Pl c n g' d ∧ (∀ j, j < 36 → g' j = g j) ∧
        g' = gC [] res [] (A.envAt k g st.data) d ∧ FnOut c (512 * n + t) d) g' st2 (rtRel c.R0)) st1 := by
  have hP' := hP
  obtain ⟨hfs, hdf, htm, hpos, h34, hn, h32, h33, -⟩ := hP'
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hs := stk_toNat he
  have hFS : firstNonceStack = 2680 := rfl
  have hnF : 672 + 2680 ≤ c.n := by
    show _ ≤ grindStack c.S
    unfold grindStack
    have := Nat.le_max_right duplexStack firstNonceStack
    have := Nat.le_max_left (max duplexStack firstNonceStack) (c.S + drainFrame)
    omega
  have hk1 : KeptRel (rtRel c.R0) c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hs1 := hm.sameOutside_within hA.wf hlim
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 680) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hArs]; rfl
  have hrsp : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) hrsp).trans
      (eval_ptr (sz := 680) hb0 0)]
    exact BitVec.add_zero _
  have hG : (g 17).toNat = (rspOf c.m0).toNat - 672 := by rw [hg17]; exact hB
  have hSo : (stackOf st1.data firstNonceStack).toNat = (rspOf c.m0).toNat - 672 - 2680 := by
    unfold stackOf
    rw [hrsp, hFS, BitVec.toNat_sub, BitVec.toNat_ofNat, hG]
    omega
  have t424 : (g 17 + BitVec.ofNat 64 424).toNat = (rspOf c.m0).toNat - 672 + 424 := by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hito := it_off he
  -- `first_nonce`'s tables are as at the entry.
  have htab : ∀ q, InRegions (tableRegions firstNonceTables) q →
      st1.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => by
    have ho := he.tables_off hq
    exact (hs1 q fun h => (hlimW q h).elim (fun h => ho.2.1 (frame_in he (by
      rw [← hg17]; exact InRange.mono h (by decide))).1) fun e => ho.2.2.1 (by
        rw [e]; show (_ - _ : BitVec 64).toNat < 1; rw [BitVec.sub_self]; decide)).trans
      (tables_keep he hA (fun a h => dirtyW he hArs hAd hg17 h34 h) hq)
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 424 :=
    (hm.regs .rdi (.ptr 0 424) hrdi).trans (eval_ptr (sz := 680) hb0 424)
  have hrsi : reg st1.data .rsi = g 30 := hm.regs .rsi (.var 30) hrsi
  have hr8 : UInt64.ofBitVec (reg st1.data .r8) = grindMask Whir.queryGrindingBits := by
    show UInt64.ofBitVec (st1.data.regs.get64 .r8) = _
    rw [hm.regs .r8 _ hr8]
    rfl
  have hpos25 : posOf c.sponge < 25 := posOf_lt (FsAt.count_le he.fs)
  have hpre : FirstNoncePre st1.data := by
    refine ⟨hm.df.trans hdf, ⟨by rw [hrsp, hG, hFS]; omega, by rw [hrsp, hG]; omega, fun i hi => ?_⟩,
      fun t ht => ?_, ?_, by rw [hrsi, hpos]; exact hpos25⟩
    · have := he.stack.2.2 (c.n - 672 - 2680 + i) (by rw [hFS] at hi; omega)
      have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 672 - 2680 + i) =
          rspOf st1.data - BitVec.ofNat 64 firstNonceStack + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
        have hSo' := hSo
        unfold stackOf at hSo'
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [hSo']; omega), hs', hSo']
        omega
      have hin : InRange c.stk.1 c.stk.2
          (rspOf st1.data - BitVec.ofNat 64 firstNonceStack + BitVec.ofNat 64 i) := by
        rw [← e]
        exact inRange_add c.stk.1 (n := c.stk.2) (show c.n - 672 - 2680 + i < c.stk.2 by
          have hh : c.stk.2 = c.n + 8 := rfl
          rw [hh]; rw [hFS] at hi; omega)
      exact stk_kept he hk1 hin
    · obtain ⟨⟨hb, hal⟩, hmap, hnwt, hap⟩ := he.tables t ht
      have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions firstNonceTables :=
        List.mem_map.mpr ⟨t, ht, rfl⟩
      refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => Call.kept_at hk1 (fun h => (he.tables_off ⟨_, hr, inRange_add _ hi⟩).2.2.2 (Call.R0_out h))
        (hmap i hi), hnwt, ?_⟩
      · rw [htab _ ⟨_, hr, inRange_add _ hi⟩]
        exact hb i hi
      · have hs0 : (stackOf c.m0 c.n).toNat = (rspOf c.m0).toNat - c.n := hs
        unfold Apart at hap ⊢
        rw [hs0] at hap
        rw [hSo, hFS]
        omega
    · rw [hrdi]
      refine ⟨fun i hi => ?_, by unfold NoWrap; rw [t424]; omega, ?_⟩
      · have hm0 := frame_mapped he (424 + i) (by omega)
        rw [← hg17, ← addr_add] at hm0
        refine frame_kept he hk1 (q := g 17 + BitVec.ofNat 64 424 + BitVec.ofNat 64 i) ?_ hm0
        rw [hg17, addr_add]
        exact inRange_add _ (by omega)
      · unfold Apart
        rw [t424, hSo, hFS]
        omega
  -- The template at `st1`, for the tag.
  have hl200 : (lanesBytes (tmplOf c.sponge)).length = 200 := by
    have := length_lanesBytes (tmplOf c.sponge); unfold lanesSize at this; exact this
  have notT : ∀ {a : BitVec 64} {m j : Nat}, a.toNat + m ≤ (g 17 + BitVec.ofNat 64 424).toNat →
      a.toNat + m < 2 ^ 64 → j < m → ¬InRange (g 17 + BitVec.ofNat 64 424) 200 (a + BitVec.ofNat 64 j) :=
    fun h1 h2 hj => not_inRange_of_apart (by unfold Apart; omega) (by unfold NoWrap; omega)
      (by unfold NoWrap; rw [t424]; omega) hj
  have htm1 : BytesAt st1.data.dmem (g 17 + BitVec.ofNat 64 424) (lanesBytes (tmplOf c.sponge)) :=
    BytesAt.keep htm hs1 fun i hi h => by
      rcases hlimW _ h with h | e
      · obtain ⟨j, hj, e⟩ := InRange.exists h
        exact notT (a := g 17) (m := 8) (by rw [t424, hG]; omega) (by rw [hG]; omega) hj
          (e ▸ inRange_add _ (by omega))
      · refine hito.1 ?_
        rw [← e]
        have h' : InRange (g 17) 680 (g 17 + BitVec.ofNat 64 424 + BitVec.ofNat 64 i) := by
          rw [addr_add]; exact inRange_add _ (by omega)
        rw [hg17] at h' ⊢
        exact (frame_in he h').1
  have hF0 : (stackOf st1.data firstNonceStack).toNat + 2680 = (g 17).toNat := by rw [hSo, hG]; omega
  have hout : ∀ a, (False ∨ InRange (stackOf st1.data firstNonceStack) firstNonceStack a) → Out c a :=
    fun a h => by
      rcases h with h | h
      · exact h.elim
      · refine .inl (inRange_sub h ?_ ?_) <;> rw [hSo, hs] <;> (try rw [hFS]) <;> omega
  refine Eventually.mono (At2.call hA hm hpc hFN hpre hi (σ := []) (res := res)
    (resM := []) (p := 4) (lim := lim) (clim := []) (cp := []) (Rc := Out c) (H' := NoH)
    hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨htag, ⟨hso2, hsv⟩, hdf2⟩
  have hg' : ∀ j, j < 36 → gC [] res [] (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => (gC_gok [] res [] _ _ j (by
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro hmem
      simp only [exOf, List.map_nil, List.append_nil, List.mem_map] at hmem
      obtain ⟨q, hq, rfl⟩ := hmem
      have := hres q hq
      omega)).trans rfl
  rw [hrdi, hrsi, hrdx, hrcx, show (⟨reg st1.data .r8⟩ : UInt64) = grindMask Whir.queryGrindingBits from hr8,
    ← hl200, NativeRustcX64.Hasher.bytesOf_of_bytesAt htm1, GrindClaim.lanesOf_lanesBytes, hpos] at htag
  refine ⟨⟨hso2.mono fun a h => .inr (.inl (hout a h)), fun a h => .inl h,
    fun r b n hr i hi h => hA.outer r b n hr (by rw [hAborn]; exact List.not_mem_nil) i hi h, Kept.toRel hsv.2,
      hsv.1⟩,
    (fun q hq => by cases hq), fresh2_none (by show B.rs.length ≤ 4; rw [hBrs]; decide),
    (fun q hq => by rw [hBal] at hq; cases hq), (fun q hq => by rw [hBbd] at hq; cases hq),
    fun a h => .inl (covered_all (ex := exOf res []) (gC_gok _ _ _ _ _) hcov
      (h.elim id False.elim)), ?_, fun j hj => hg' j hj, rfl, htag⟩
  · refine pl_frame he hP (hA.fixed.regs .rdi) hg17 (fun q h => hsv.2 q (hm.kept_ro hA.wf q h))
      (hdf2.trans hdf.symm) (hs1.trans hso2) (fun q h => ?_) hg'
    rcases h with h | h | h
    · rcases hlimW q h with h' | e
      swap
      · exact .inr e
      refine .inl ?_
      obtain ⟨j, hj, rfl⟩ := InRange.exists h'
      refine ⟨(frame_in he (by rw [← hg17]; exact InRange.mono h' (by decide))).1, ?_⟩
      exact notT (a := g 17) (m := 8) (by rw [t424, hG]; omega) (by rw [hG]; omega) hj
    · exact h.elim
    · have hst : c.stk.2 = c.n + 8 := rfl
      refine .inl ⟨inRange_sub h (by rw [hSo, hs]; omega) (by rw [hSo, hs, hst, hFS]; omega), ?_⟩
      obtain ⟨j, hj, rfl⟩ := InRange.exists h
      exact notT (a := stackOf st1.data firstNonceStack) (m := 2680) (by rw [t424]; omega)
        (by omega) (by rw [hFS] at hj; exact hj)

/-- **The scan's call of `first_nonce`** on task `i`: `afterScan`, the tag `1` exactly when the
task hits. -/
theorem scan_call (hFN : FirstNonceSpec) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH scan (Ps c n) g st (rtRel c.R0)) {st1 : MachineState}
    (hm : Match (scan.envAt k g st.data) wScan.S2 st1.data) (hlt : (g 36).toNat < 512)
    (hpc : Stop.Ok (scan.envAt k g st.data) k st1
      (.call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" 140)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k c.m0 672 (Out c) NoH afterScan (Pa c n) g' st2 (rtRel c.R0) ∧ g' 36 = g 36) st1 := by
  obtain ⟨hP, -, hno⟩ := hA.p
  have h33 := hP.2.2.2.2.2.2.2.1
  have hb0 : (scan.envAt k g st.data).regions[0]? = some (g 17, 680) := rfl
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  refine (fn_call he hFN (A := scan) (B := afterScan) rfl rfl rfl hA hP hm hpc rfl
    (res := [(.rax, 37)]) (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) rfl rfl rfl
    (by simp) (by decide +kernel) (fun a h => .inl (inLim_single (r := 0) (lo := 0) (hi := 8) hb0
      (by rw [hg17]; unfold NoWrap; omega) h)) rfl rfl rfl rfl (t := (g 36).toNat) ?_ ?_).mono
    fun st2 ⟨g', hA'⟩ => ?_
  · show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ rfl, ← GrindClaim.rdx_val (g 36) (512 * n), ← h33]
    rfl
  · show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ rfl, ← GrindClaim.rcx_val (g 36) (512 * n), ← h33]
    rfl
  obtain ⟨hPl, -, hgc, hout⟩ := hA'.p
  have h36 : g' 36 = g 36 := by rw [hgc]; simp [gC]; rfl
  have h37 : g' 37 = reg st2.data .rax := by rw [hgc]; simp [gC]
  refine ⟨g', { hA' with p := ⟨hPl, by rw [h36]; exact hlt, by rw [h36]; exact hno, ?_⟩ }, h36⟩
  rw [h37, h36]
  have e : winPred c n (g 36).toNat = (firstPassing (tmplOf c.sponge) (posOf c.sponge)
      ⟨BitVec.ofNat 64 ((512 * n + (g 36).toNat) * 64)⟩
      ⟨BitVec.ofNat 64 ((512 * n + (g 36).toNat) * 64 + 64)⟩
      (grindMask Whir.queryGrindingBits)).isSome := rfl
  rw [e]
  revert hout
  unfold FnOut
  cases firstPassing (tmplOf c.sponge) (posOf c.sponge)
    ⟨BitVec.ofNat 64 ((512 * n + (g 36).toNat) * 64)⟩
    ⟨BitVec.ofNat 64 ((512 * n + (g 36).toNat) * 64 + 64)⟩ (grindMask Whir.queryGrindingBits) with
  | none => intro h; simp [h]
  | some x => intro h; simp [h.1]

/-- The scan's next task: `i + 1`. -/
abbrev σNext : List (Nat × Sym) := [(36, .bin .add .W64 (.var 36) (.lit 1))]

/-- **After the scan's `first_nonce`**: a miss to the next task (`kS`); a hit takes the task into
`best` and joins (`kJ`). -/
theorem after_scan (hp : Placed code k) {n : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH afterScan (Pa c n) g st (rtRel c.R0)) {R : MachineState → Prop}
    (kS : ∀ g' st', (g' 36).toNat = (g 36).toNat + 1 →
      At2 k c.m0 672 (Out c) NoH scan (Ps c n) g' st' (rtRel c.R0) → Eventually (step1 Host.exe) R st')
    (kJ : ∀ g' st', At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g' st' (rtRel c.R0) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hP, hlt, hno, htag⟩ := hA.p
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hb0 : (afterScan.envAt k g st.data).regions[0]? = some (g 17, 680) := rfl
  have hnw0 : NoWrap (g 17) 680 := by rw [hg17]; unfold NoWrap; omega
  have hG : (g 17).toNat = (rspOf c.m0).toNat - 672 := by rw [hg17]; exact hB
  refine At2.walk hp hA wAfterScan (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- A miss: the next task.
    have hmiss : winPred c n (g 36).toNat = false := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at this
      cases h : winPred c n (g 36).toNat
      · rfl
      · change (!(g 37 == 1#64)) = true at this
        simp [htag.mpr h] at this
    have hg' : ∀ j, j ≠ 36 → gOf σNext (afterScan.envAt k g st.data) j = g j := fun j hj => by
      simp [gOf, sv, List.lookup, show (j == 36) = false from by simpa using hj]; rfl
    have h36 : (gOf σNext (afterScan.envAt k g st.data) 36).toNat = (g 36).toNat + 1 := by
      show (BinOp.apply .add .W64 (g 36) (BitVec.ofNat 64 1)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine kS _ _ h36 (hA.next (B := scan) hm hpc (σ := σNext) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide : scan.rs.length ≤ 4)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim))) ⟨?_, by rw [h36]; omega, fun j hj => ?_⟩)
    · exact pl_frame he hP (hA.fixed.regs .rdi) hg17 (hm.kept_ro hA.wf) hm.df
        (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel))
        (fun q h => absurd h not_inLim_nil) fun j hj => hg' j (by omega)
    · rw [h36] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hno j hj
      · exact hmiss
  · -- A hit: `best` takes the task; the join.
    have hhit : winPred c n (g 36).toNat = true := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      exact htag.mp this
    have hfw : ∀ j < 8, findWrite 0 (88 + j) wAfterScan.S1.mem =
        some (.ite (.or (.cmp .ult .W64 (.lit 18446744073709551615) (.var 36))
          (.cmp .eq .W64 (.lit 18446744073709551615) (.var 36))) (.lit 18446744073709551615)
          (.var 36), j) := by
      decide +kernel
    have hv : (Sym.ite (.or (.cmp .ult .W64 (.lit 18446744073709551615) (.var 36))
        (.cmp .eq .W64 (.lit 18446744073709551615) (.var 36))) (.lit 18446744073709551615)
        (.var 36)).eval (afterScan.envAt k g st.data) = g 36 := by
      have h36 : (g 36).toNat < 512 := hlt
      have hne : BitVec.ofNat 64 18446744073709551615 ≠ g 36 := fun h => by
        rw [← h] at h36; exact absurd h36 (by decide)
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
      rw [show (decide ((BitVec.ofNat 64 18446744073709551615).toNat <
          ((afterScan.envAt k g st.data).vars 36).toNat) ||
          (BitVec.ofNat 64 18446744073709551615 == (afterScan.envAt k g st.data).vars 36)) = false from ?_]
      · rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      refine ⟨?_, hne⟩
      change ¬(BitVec.ofNat 64 18446744073709551615).toNat < (g 36).toNat
      have e : (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 := rfl
      exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt h36) (by rw [e]; decide))
    refine kJ _ _ (hA.next (B := joinW) hm hpc (σ := []) (p := 4) (lim := [(0, 88, 96)])
      (by decide +kernel) (fresh2_none (by decide : joinW.rs.length ≤ 4)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim))) ⟨?_, ?_⟩)
    · refine pl_frame he hP (hA.fixed.regs .rdi) hg17 (hm.kept_ro hA.wf) hm.df
        (hm.sameOutside_within hA.wf (lim := [(0, 88, 96)]) (by decide +kernel))
        (fun q h => .inl ?_) fun j _ => rfl
      have h' := inLim_single (r := 0) (lo := 88) (hi := 96) hb0
        (by unfold NoWrap at hnw0 ⊢; omega) h
      refine ⟨(frame_in he (by rw [← hg17]; exact InRange.mono h' (by decide))).1, ?_⟩
      obtain ⟨j, hj, rfl⟩ := InRange.exists h'
      exact not_inRange_of_apart (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by unfold NoWrap; omega) (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hj
    · show WordAt st'.data.dmem (g 17 + BitVec.ofNat 64 88) 8 _
      rw [find_range hlt hno hhit, Option.getD_some]
      refine wordAt_of_bytes fun j hj => ?_
      rw [addr_add, hm.mem 0 (g 17) 680 rfl (88 + j) (by omega)]
      unfold memByte
      rw [hfw j hj]
      dsimp only
      rw [hv]

/-- **The scan**: from task `i` (ghost 36) to the join, by induction on the tasks left. -/
theorem scan_spec (hp : Placed code k) (hFN : FirstNonceSpec) {n : Nat} {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) :
    ∀ (m : Nat) (g : Nat → BitVec 64) (st : MachineState), 512 - (g 36).toNat = m →
      At2 k c.m0 672 (Out c) NoH scan (Ps c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro g st hm0 hA
  obtain ⟨hP, hle, hno⟩ := hA.p
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  refine At2.walk hp hA wScan (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- Past the window: no task hit; the join with `best` `usize::MAX`.
    have h512 : (g 36).toNat = 512 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
      change g 36 = BitVec.ofNat 64 512 at this
      rw [this]; rfl
    have hs := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
    refine kJ _ _ (hA.next (B := joinW) hm hpc (σ := []) (p := 4) (lim := [])
      (by decide +kernel) (fresh2_none (by decide : joinW.rs.length ≤ 4)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim))) ⟨pl_frame he hP (hA.fixed.regs .rdi) hg17 (hm.kept_ro hA.wf) hm.df hs
          (fun q h => absurd h not_inLim_nil) fun j _ => rfl, ?_⟩)
    show WordAt st'.data.dmem (g 17 + BitVec.ofNat 64 88) 8 _
    rw [List.find?_eq_none.mpr fun j hj => by
      simp [hno j (by rw [h512]; exact List.mem_range.mp hj)], Option.getD_none]
    have hw : (⟨0, 88, 8, .lit 18446744073709551615⟩ : Write) ∈ scan.words := by decide
    refine wordAt_of_bytes (w := BitVec.ofNat 64 18446744073709551615) fun j hj => ?_
    rw [addr_add, hs _ not_inLim_nil]
    exact hA.m.known _ hw j hj
  · -- At `best` (`usize::MAX`): infeasible.
    exfalso
    have := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult] at this
    change (!decide ((g 36).toNat < (BitVec.ofNat 64 18446744073709551615).toNat)) = true at this
    have e : (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 := rfl
    rw [e] at this
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this (Nat.lt_of_le_of_lt hle (by decide))
  · -- A task: `first_nonce`, then `after_scan`.
    have hlt : (g 36).toNat < 512 := by
      have := hc.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne] at this
      have hne : (g 36).toNat ≠ 512 := fun h => this (by
        change g 36 = BitVec.ofNat 64 512
        exact BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    refine Eventually.bind (scan_call he hFN hA hm hlt hpc) fun st2 ⟨g', hA', h36⟩ => ?_
    exact after_scan he hp hA' (fun g'' st'' h36' hA'' => IH _ (by rw [h36] at h36'; omega) g'' st''
      rfl hA'') kJ

/-- **The window on one thread**: from the scan's first task to the join. -/
theorem scan_window (hp : Placed code k) (hFN : FirstNonceSpec) {n : Nat} {R : MachineState → Prop}
    (kJ : ∀ g st, At2 k c.m0 672 (Out c) NoH joinW (Pj c n) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH scan (fun g d => Pl c n g d ∧ g 36 = 0#64) g st (rtRel c.R0)) :
    Eventually (step1 Host.exe) R st := by
  have h0 : (g 36).toNat = 0 := by rw [hA.p.2]; rfl
  exact scan_spec he hp hFN kJ _ g st rfl
    { hA with p := ⟨hA.p.1, by omega, fun j hj => absurd hj (by omega)⟩ }

end

end

end ProverAsm.Transcript.X64Tier.Grind
