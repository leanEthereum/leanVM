module

public import ProverAsm.Transcript.X64Tier.AddRoot.Second
public meta import Elf.X64.Sym.Cfg.At
public meta import ProverAsm.Transcript.X64Tier.AddRoot.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `ProverState::add_root` of the x86v3clmul tier

**`add_root_spec`**: `add_root(ps, &root)`, placed, meets `AddRootSpec` given `DuplexSpec` and
`ReserveSpec`, on an entry with RSP 8 below a multiple of 16 (`RspAligned`, the reviewed
`PsCallPre`'s alignment clause) whose return address is not the runtime's (`RetFree`).

The function, by its cuts (`AddRoot/Cuts.lean`): the root's halves observed in turn, as
`observe` does (`entry` to `obs1` here, `obs1` to `obs2` in `AddRoot/Second.lean`), then its 32
bytes appended to the proof (`obs2` to the return, `AddRoot/Grow.lean` and `AddRoot/Tail.lean`).
Here:

- `entry`: the tag of `ground` zero (else `panic_fmt`, unreachable), the root's lanes loaded
  (ghosts 19 to 22), the second half spilled at 320; with four scalars waiting the first half
  spilled at 304 and the call of `duplex` (`afterDuplex1`), else `join1`, XMM1 the first half;
- `afterDuplex1`: the first half and the count reloaded, `join1`;
- `join1`: the bound check (`slice_index_fail`, unreachable) and the first half's store at lane
  `4 c`, per `c` (`wStore10` to `wStore13`), to `obs1`.
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateAddRoot (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDuplex1 := run code (jumpTable code) cuts afterDuplex1.i afterDuplex1.S
sym_walk wJoin1 := run code (jumpTable code) cuts join1.i join1.S
sym_walk wStore10 := run code (jumpTable code) cuts 24 (store1S 0)
sym_walk wStore11 := run code (jumpTable code) cuts 24 (store1S 1)
sym_walk wStore12 := run code (jumpTable code) cuts 24 (store1S 2)
sym_walk wStore13 := run code (jumpTable code) cuts 24 (store1S 3)

@[expose] public section

section
variable [Host] {k : Nat}

omit [Host] in
/-- The first half's limbs, from the lanes (ghosts 19 and 20). -/
theorem half1_limbs {c : Call} {g : Nat → BitVec 64} (hl : Lanes c.bs g) :
    (∀ t < 8, byteOf (g 19) t = c.h1.toBytes.getD t 0) ∧
      (∀ t < 8, byteOf (g 20) t = c.h1.toBytes.getD (8 + t) 0) ∧
      ∀ t < 8, c.h1.toBytes.getD (16 + t) 0 = 0 :=
  ⟨fun t ht => (hl t ht).1.trans (half1_getD c.root ht).1.symm,
    fun t ht => (hl t ht).2.1.trans (half1_getD c.root ht).2.1.symm,
    fun _ ht => (half1_getD c.root ht).2.2⟩

/-- The count after a store, as the store's edge gives it. -/
abbrev σCount : List (Nat × Sym) := [(18, .bin .add .W64 (.load 1 232 8) (.lit 1))]

/-- **The first half's store** at lane `4 c`, from `join1`, to `obs1`. -/
theorem store1_leaf (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize join1 (X c) (Pj c c.sponge c.h1) g st) {cc : Nat}
    (hcc : (g 18).toNat = cc) {S : SState} {st' : MachineState}
    (hm : Match (join1.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + obs1.i))
    (hok : edgeOk σCount join1 obs1 3 S lim0 = true)
    (hfw : ∀ j < 240, findWrite 1 j S.mem =
      NativeRustcProverX64.Transcript.Observe.stored (.bin .add .W64 (.load 1 232 8) (.lit 1))
        (.var 19) (.var 20) (.lit 0) cc j) :
    Eventually (step1 Host.exe) (Done c) st' := by
  have hlim : writesWithin S lim0 = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨⟨s, hfs0, hlen0, -⟩, hc4, hl, -⟩ := hA.p
  obtain ⟨h0, h1, hz⟩ := half1_limbs hl
  obtain ⟨hfs, hlen, hfine⟩ := store_facts rfl hA hcc hm hlim hfw h0 h1 hz
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hcount : (join1.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 cc := by
    rw [load_count (s := s) (by rw [show (join1.envAt k g st.data).base 1 = g 5 from rfl, h5]; exact hfs0),
      hlen0, hcc]
  have h18 : (gOf σCount (join1.envAt k g st.data) 18).toNat = cc + 1 := by
    show (BinOp.apply .add .W64 ((join1.envAt k g st.data).load 1 232 8) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hcount, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  exact obs1_spec hp he hD hR (hA.next (B := obs1) hm hpc (σ := σCount) (p := 3) (lim := lim0) hok
    (fresh_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim id fun h => lim0_X he rfl hA h) ⟨hfs, by rw [h18]; exact hlen, hl, hfine⟩)

/-- **From `join1`**: the bound check passes, the first half is stored at lane `4 c`, `obs1`. -/
theorem join1_spec (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize join1 (X c) (Pj c c.sponge c.h1) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  have hc4 := hA.p.2.1
  have hsh := shl_two hc4
  refine At.walk hp hA wJoin1 (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The bound check fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    rw [show (join1.envAt k g st.data).vars 18 = g 18 from rfl, hsh.2] at hc
    generalize (g 18).toNat = n at hc hc4
    interval_cases n <;> exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin1.S0 = stuck1 := by
      unfold stuck1
      rw [wJoin1]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 18).toNat)).eval (join1.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 18) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join1.envAt k g st.data) (store1S (g 18).toNat) st'.data := by
      rw [store1S, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 18).toNat = cc at hm' hc4
    match cc, hc4 with
    | 0, _ =>
      exact walk_then hp wStore10 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store1_leaf hp he hD hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 1, _ =>
      exact walk_then hp wStore11 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store1_leaf hp he hD hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 2, _ =>
      exact walk_then hp wStore12 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store1_leaf hp he hD hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 3, _ =>
      exact walk_then hp wStore13 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store1_leaf hp he hD hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩

/-- **After the first `duplex`**: the first half and the count, zero, reloaded, then `join1`. -/
theorem afterDuplex1_spec (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize afterDuplex1 (X c) (Pd c c.sponge) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hfs, h4, hl, hfine⟩ := hA.p
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  refine At.walk hp hA wDuplex1 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := (hA.leaf hm (lim := []) (by decide +kernel)).2
  have hcount : (afterDuplex1.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 0 :=
    load_count (s := duplexed c.sponge)
      (by rw [show (afterDuplex1.envAt k g st.data).base 1 = g 5 from rfl, h5]; exact hfs)
  refine join1_spec hp he hD hR (hA.next (B := join1) hm hpc (σ := [(18, .load 1 232 8)]) (p := 3)
    (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
    ⟨⟨duplexed c.sponge, ?_, ?_, observed_duplexed h4 c.h1⟩, ?_, hl, ?_⟩)
  · exact FsAt.keep hfs hsame fun _ _ => not_inLim_nil
  · show 0 = ((afterDuplex1.envAt k g st.data).load 1 232 8).toNat
    rw [hcount]
    rfl
  · show ((afterDuplex1.envAt k g st.data).load 1 232 8).toNat < 4
    rw [hcount]
    decide
  · exact (hfine.trans hsame).mono fun a h => h.elim id fun h => (not_inLim_nil h).elim

/-- The ghosts at `join1` and `afterDuplex1` from the entry: the count, the root's lanes. -/
abbrev σJ : List (Nat × Sym) :=
  [(18, .load 1 232 8), (19, .load 2 0 8), (20, .load 2 8 8), (21, .load 2 16 8),
    (22, .load 2 24 8)]

/-- The entry's cut without the bound on the frame's alignment, as `At.entry` has it. -/
abbrev entry0 : Cut :=
  Cut.entry frameSize [(Reg64.rdi.idx, psSize), (Reg64.rsi.idx, digestSize)] 18

/-- **From the entry**: the tag of `ground` is zero, then with four scalars waiting the call of
`duplex` (`afterDuplex1`), else `join1`. -/
theorem entry_spec (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) : Eventually (step1 Host.exe) (Done c) ⟨c.m0, Host.addrOf k⟩ := by
  let g := fixedG c.m0 frameSize
  have hfix : Fixed c.m0 frameSize g := ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩
  have h5 : g 5 = c.ps := fixedG_reg _ _ .rdi
  have h4 : g 4 = c.ra := fixedG_reg _ _ .rsi
  have h17 : g 17 = c.base := rfl
  have hF : frameSize = 376 := rfl
  obtain ⟨nS, nX, nP, aSR, aSX, aSP, aRP, aXP, nR, aRX, -⟩ := he.geo
  have ⟨fs1, fs2⟩ := he.frame_stk hfix
  have nwF : NoWrap (g 17) (frameSize + 8) := by unfold NoWrap at nS ⊢; omega
  have aFP : Apart (g 17) (frameSize + 8) c.ps psSize := Apart.sub aSP fs1 fs2
  have aFX : Apart (g 17) (frameSize + 8) c.ra digestSize := Apart.sub aSX fs1 fs2
  have hfs : FsAt c.m0.dmem (g 5) c.sponge := h5 ▸ he.ps.1
  have hx : BytesAt c.m0.dmem (g 4) c.bs := h4 ▸ he.root
  have hwf : (entry.envAt k g c.m0).WF := by
    refine Env.wf_of ?_ ?_
    · show AllOf _ [(g 17, frameSize + 8), (g 5, psSize), (g 4, digestSize)]
      refine ⟨⟨fun i hi => he.stk_mapped (he.frame_in hfix (le_refl _) (inRange_add _ hi)), nwF⟩,
        ⟨h5 ▸ he.psMap, h5 ▸ nP⟩, ⟨by have := BytesAt.mapped hx; rwa [length_digestBytes] at this, h4 ▸ nX⟩, trivial⟩
    · show List.Pairwise _ [(g 17, frameSize + 8), (g 5, psSize), (g 4, digestSize)]
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      rw [h5, h4]
      exact ⟨⟨aFP, aFX⟩, Apart.symm aXP⟩
  replace hwf := hwf.toWFRo
  have hA0 : At k c.m0 frameSize entry0 (X c) (fun _ _ => True) g ⟨c.m0, Host.addrOf k⟩ :=
    At.entry hwf trivial
  have hA : At k c.m0 frameSize entry (X c) (fun _ _ => True) g ⟨c.m0, Host.addrOf k⟩ :=
    { hA0 with
      m := by
        show Match (entry.envAt k g c.m0)
          (entry0.S.withBound (alignFact 0 16).1 (alignFact 0 16).2) c.m0
        exact hA0.m.withBound (aligned_bound (n := frameSize + 8) rfl he.base_aligned _
          (List.mem_singleton_self _)) }
  have hfsE : FsAt (entry.envAt k g c.m0).mem0 ((entry.envAt k g c.m0).base 1) c.sponge := hfs
  have hxE : BytesAt (entry.envAt k g c.m0).mem0 ((entry.envAt k g c.m0).base 2) c.bs := hx
  have htag := load_tag hfsE he.ground
  have hcount := load_count hfsE
  have hc4 := FsAt.count_le hfs
  have hcN : (BitVec.ofNat 64 c.sponge.pending.length).toNat = c.sponge.pending.length := by
    rw [BitVec.toNat_ofNat]
    omega
  have hfine0 : Fine c c.m0 := SameOutside.refl _ _
  have hlanes : ∀ {g' : Nat → BitVec 64}, (∀ j, 19 ≤ j → j ≤ 22 → g' j = (sv σJ j).eval
      (entry.envAt k g c.m0)) → Lanes c.bs g' := fun h =>
    lanes_of (length_digestBytes c.root) hxE (h 19 (by decide) (by decide))
      (h 20 (by decide) (by decide)) (h 21 (by decide) (by decide)) (h 22 (by decide) (by decide))
  refine At.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- A grind's challenge waits: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join1`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have hne : c.sponge.pending.length ≠ 4 := fun h => by
      rw [h] at hc
      exact absurd hc.1 (by decide)
    obtain ⟨-, hsame⟩ := hA.leaf hm (lim := [(0, 0, frameSize)]) (by decide +kernel)
    have hr0 : (entry.envAt k g c.m0).regions[0]? = some (c.base, frameSize + 8) := rfl
    have hr1 : (entry.envAt k g c.m0).regions[1]? = some (c.ps, psSize) := by
      show some (g 5, psSize) = _
      rw [h5]
    refine join1_spec hp he hD hR (hA.next (B := join1) hm hpc (σ := σJ) (p := 3)
      (lim := [(0, 0, frameSize)]) (by decide +kernel) (fresh_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => lim0_X he rfl hA (inLim_of_mem (q := (0, 0, frameSize))
        (by simp) h))
      ⟨⟨c.sponge, ?_, ?_, rfl⟩, ?_, hlanes fun _ _ _ => rfl,
        Fine.step hfine0 hr0 hr1 hwf (hsame.mono fun _ h =>
          inLim_of_mem (q := (0, 0, frameSize)) (by simp) h)⟩)
    · have aFP' : Apart c.base (frameSize + 8) c.ps psSize := aFP
      have nwF' : NoWrap c.base (frameSize + 8) := nwF
      exact FsAt.keep he.ps.1 hsame fun i hi h => not_inRange_of_apart (Apart.symm aFP') nP nwF'
        (by simp only [stateSize, psSize] at hi ⊢; omega)
        (InRange.mono (inLim_single hr0 (by unfold NoWrap at nwF' ⊢; omega) h) (by omega))
    · show _ = ((entry.envAt k g c.m0).load 1 232 8).toNat
      rw [hcount, hcN]
    · show ((entry.envAt k g c.m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]
      omega
  · -- Four scalars wait: `duplex`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have h4 : c.sponge.pending.length = 4 := by
      have := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [hcN] at this
      exact this
    exact Eventually.bind (duplex_call (B := afterDuplex1) he hD rfl rfl hA hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) he.ps.1
      hfine0 h4 (σ := σJ) (by decide +kernel) rfl (fun q hq => hq)
      fun _ => hlanes fun _ _ _ => rfl)
      fun st2 hA2 => afterDuplex1_spec hp he hD hR hA2

end

/-- **`add_root` meets its contract** given `duplex`'s and `do_reserve_and_handle`'s, on an entry
with RSP 8 below a multiple of 16 (`RspAligned`) whose return address is not the runtime's
(`RetFree`). -/
theorem add_root_spec [Host] {k : Nat} (hp : Placed code k) (rt : Runtime) (S : Nat)
    (hD : DuplexSpec) (hR : ReserveSpec rt S) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (root : Digest256) :
    SpecOrStop (Kraken.label! addRootSym)
      (fun m => AddRootPre rt S σ sponge proof openings h root m ∧ RspAligned m ∧ RetFree σ m)
      (AddRootPost rt S σ sponge proof openings h root) := by
  intro m0 ⟨hpre, hal, hret⟩
  have hl : Kraken.label! addRootSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  exact entry_spec hp (c := ⟨⟨rt, S, σ, sponge, proof, openings, h, m0⟩, root⟩)
    (Entry.of hpre hal hret) hD hR

end

end ProverAsm.Transcript.X64Tier.AddRoot
