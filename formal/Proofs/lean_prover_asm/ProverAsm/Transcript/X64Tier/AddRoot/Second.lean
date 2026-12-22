module

public import ProverAsm.Transcript.X64Tier.AddRoot.Grow
public import ProverAsm.Transcript.X64Tier.AddRoot.Store
public meta import Elf.X64.Sym.Cfg.At
public meta import ProverAsm.Transcript.X64Tier.AddRoot.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts

/-!
# `add_root`: the second half observed

From `obs1`, the first half observed: the tag of `ground` zero (else `panic_fmt`, unreachable), then
with four scalars waiting the call of `duplex` (`afterDuplex2`), else `join2`; from `join2` the
bound check (`slice_index_fail`, unreachable) and the second half's store at lane `4 c`, per `c`
(`wStore20` to `wStore23`), to `obs2`.
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open ProverX64V3Clmul.Transcript.ProverStateAddRoot (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wObs1 := run code (jumpTable code) cuts obs1.i obs1.S
sym_walk wDuplex2 := run code (jumpTable code) cuts afterDuplex2.i afterDuplex2.S
sym_walk wJoin2 := run code (jumpTable code) cuts join2.i join2.S
sym_walk wStore20 := run code (jumpTable code) cuts 43 (store2S 0)
sym_walk wStore21 := run code (jumpTable code) cuts 43 (store2S 1)
sym_walk wStore22 := run code (jumpTable code) cuts 43 (store2S 2)
sym_walk wStore23 := run code (jumpTable code) cuts 43 (store2S 3)

@[expose] public section

variable [Host] {k : Nat}

omit [Host] in
/-- The second half's limbs, from the lanes (ghosts 21 and 22). -/
theorem half2_limbs {c : Call} {g : Nat → BitVec 64} (hl : Lanes c.bs g) :
    (∀ t < 8, byteOf (g 21) t = c.h2.toBytes.getD t 0) ∧
      (∀ t < 8, byteOf (g 22) t = c.h2.toBytes.getD (8 + t) 0) ∧
      ∀ t < 8, c.h2.toBytes.getD (16 + t) 0 = 0 :=
  ⟨fun t ht => (hl t ht).2.2.1.trans (half2_getD c.root ht).1.symm,
    fun t ht => (hl t ht).2.2.2.trans (half2_getD c.root ht).2.1.symm,
    fun _ ht => (half2_getD c.root ht).2.2⟩

/-- **The second half's store** at lane `4 c`, from `join2`, to `obs2`. -/
theorem store2_leaf (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize join2 (X c) (Pj c c.s1 c.h2) g st) {cc : Nat}
    (hcc : (g 18).toNat = cc) {S : SState} {st' : MachineState}
    (hm : Match (join2.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + obs2.i))
    (hok : edgeOk [] join2 obs2 3 S lim0 = true)
    (hfw : ∀ j < 240, findWrite 1 j S.mem =
      NativeRustcProverX64.Transcript.Observe.stored (.bin .add .W64 (.load 1 232 8) (.lit 1))
        (.var 21) (.var 22) (.lit 0) cc j) :
    Eventually (step1 Host.exe) (Done c) st' := by
  have hlim : writesWithin S lim0 = true := by
    simp only [edgeOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨h0, h1, hz⟩ := half2_limbs hA.p.2.2.1
  obtain ⟨hfs, -, hfine⟩ := store_facts rfl hA hcc hm hlim hfw h0 h1 hz
  exact obs2_spec hp he hR (hA.next (B := obs2) hm hpc (σ := []) (p := 3) (lim := lim0) hok
    (fresh_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim id fun h => lim0_X he rfl hA h) ⟨hfs, hfine, hm.df.trans hA.p.2.2.2.2⟩)

/-- **From `join2`**: the bound check passes, the second half is stored at lane `4 c`, `obs2`. -/
theorem join2_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize join2 (X c) (Pj c c.s1 c.h2) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  have hc4 := hA.p.2.1
  have hsh := shl_two hc4
  refine At.walk hp hA wJoin2 (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The bound check fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    rw [show (join2.envAt k g st.data).vars 18 = g 18 from rfl, hsh.2] at hc
    generalize (g 18).toNat = n at hc hc4
    interval_cases n <;> exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin2.S1 = stuck2 := by
      unfold stuck2
      rw [wJoin2]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 18).toNat)).eval (join2.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 18) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join2.envAt k g st.data) (store2S (g 18).toNat) st'.data := by
      rw [store2S, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 18).toNat = cc at hm' hc4
    match cc, hc4 with
    | 0, _ =>
      exact walk_then hp wStore20 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store2_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 1, _ =>
      exact walk_then hp wStore21 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store2_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 2, _ =>
      exact walk_then hp wStore22 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store2_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩
    | 3, _ =>
      exact walk_then hp wStore23 hA.wf (by simp [AllOf, Stop.RetOk]) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => store2_leaf hp he hR hA hc hm1 hpc1 (by decide +kernel)
          (by decide +kernel), trivial⟩

/-- **After the second `duplex`**: the count, zero, reloaded, then `join2`. -/
theorem afterDuplex2_spec (hp : Placed code k) {c : Call} (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize afterDuplex2 (X c) (Pd c c.s1) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hfs, h4, hl, hfine, hdf⟩ := hA.p
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  refine At.walk hp hA wDuplex2 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := (hA.leaf hm (lim := []) (by decide +kernel)).2
  have hcount : (afterDuplex2.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 0 :=
    load_count (s := duplexed c.s1) (by rw [show (afterDuplex2.envAt k g st.data).base 1 = g 5 from rfl, h5]; exact hfs)
  refine join2_spec hp he hR (hA.next (B := join2) hm hpc (σ := [(18, .load 1 232 8)]) (p := 3)
    (lim := []) (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => ?_) (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
    ⟨⟨duplexed c.s1, ?_, ?_, observed_duplexed h4 c.h2⟩, ?_, hl, ?_, hm.df.trans hdf⟩)
  · exact aligned_bound (n := frameSize + 8) (by
      rw [show (join2.envAt k _ st'.data).regions = join2.regions _ from rfl, Cut.regions_get]
      simp [join2, rs, gOf_17 (σ := [(18, .load 1 232 8)]) rfl, ← hA.fixed.base_eq]; rfl)
      he.base_aligned q hq
  · exact FsAt.keep hfs hsame fun _ _ => not_inLim_nil
  · show 0 = ((afterDuplex2.envAt k g st.data).load 1 232 8).toNat
    rw [hcount]
    rfl
  · show ((afterDuplex2.envAt k g st.data).load 1 232 8).toNat < 4
    rw [hcount]
    decide
  · exact (hfine.trans hsame).mono fun a h => h.elim id fun h => (not_inLim_nil h).elim

/-- **From `obs1`**: the tag of `ground` is zero, then with four scalars waiting the call of
`duplex`, else `join2`. -/
theorem obs1_spec (hp : Placed code k) {c : Call} (he : Entry c) (hD : DuplexSpec)
    (hR : ReserveSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize obs1 (X c) (Po c) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hfs, hlen, hl, hfine, hdf⟩ := hA.p
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hfsE : FsAt (obs1.envAt k g st.data).mem0 ((obs1.envAt k g st.data).base 1) c.s1 := by
    rw [show (obs1.envAt k g st.data).base 1 = g 5 from rfl, h5]
    exact hfs
  have hg : c.s1.ground = none := (observed_ground _ _).trans he.ground
  have htag := load_tag_byte hfsE hg
  have hc4 := FsAt.count_le hfs
  refine At.walk hp hA wObs1 (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- A grind's challenge waits: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join2`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc
    have hne : (g 18).toNat ≠ 4 := fun h => by
      have : g 18 = 4#64 := BitVec.eq_of_toNat_eq (by rw [h]; rfl)
      have h1 : (!(g 18 == 4#64)) = true := hc.1
      rw [this] at h1
      exact absurd h1 (by decide)
    have hsame := (hA.leaf hm (lim := []) (by decide +kernel)).2
    exact join2_spec hp he hR (hA.next (B := join2) hm hpc (σ := []) (p := 3) (lim := [])
      (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => aligned_bound (n := frameSize + 8) (by
        rw [show (join2.envAt k _ st'.data).regions = join2.regions _ from rfl, Cut.regions_get]
        simp [join2, rs, gOf_17 (σ := []) rfl, ← hA.fixed.base_eq]; rfl) he.base_aligned q hq)
      (fun a h => h.elim id fun h => (not_inLim_nil h).elim)
      ⟨⟨c.s1, FsAt.keep hfs hsame fun _ _ => not_inLim_nil, hlen, rfl⟩,
        show (g 18).toNat < 4 by omega, hl,
        (hfine.trans hsame).mono fun a h => h.elim id fun h => (not_inLim_nil h).elim,
        hm.df.trans hdf⟩)
  · -- Four scalars wait: `duplex`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc
    have h4 : c.s1.pending.length = 4 := by
      have := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at this
      rw [hlen, show g 18 = 4#64 from this]
      rfl
    exact Eventually.bind (duplex_call (B := afterDuplex2) he hD rfl rfl hA hm hpc (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hfs
      hfine hdf h4 (σ := []) (by decide +kernel) rfl (fun q hq => by cases hq) fun _ => hl)
      fun st2 hA2 => afterDuplex2_spec hp he hR hA2

end

end ProverAsm.Transcript.X64Tier.AddRoot
