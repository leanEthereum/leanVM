module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Elf.X64.Sym.Cfg.At
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.Common
public meta import Elf.X64.Sym.Cfg.At
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateObserve
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public meta import NativeRustcProverX64.Transcript.Proof.ObserveExec

/-!
# `FiatShamirState::observe` of the x86v3clmul tier

**`observe_correct`**: the ingested `observe(fs, &x)`, placed, meets `ObserveSpec` given
`DuplexSpec` (`ObserveCorrect`).

The function, by its cuts (`Elf.X64.Sym.Cfg`), its frame the 352 bytes from `observeStack` below
the entry's RSP (region 0: the scratch stack, then the two pushed registers at 328 and 336 and the
return address at 344), the state at RDI (region 1) and the scalar at RSI (region 2):

- `entry`: the tag of `ground` is zero (else `panic_fmt`, the label `.LBB155_5`, unreachable), then
  with four scalars waiting the call of `duplex` (`afterDuplex`, its output in the frame at 304),
  else `join`;
- `afterDuplex`: the count reloaded, `join`;
- `join`: the count `c` below four (ghost 18): the bound check (`slice_index_fail`, unreachable),
  then the walk stops at the store at lane `4 c`, which the executor cannot place; for each `c` the
  walk goes on from there with RDI the literal lane index (`wStore0` to `wStore3`), stores the
  scalar and its tag, increments the count and returns.

The state the store leaves is `observed` (`Common.stateBytes_stored`).
-/

namespace ProverAsm.Transcript.X64Tier.Observe

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored getD_memByte)
open ProverX64V3Clmul.Transcript.FiatShamirStateObserve (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The frame's words: the pushed RBX and R14, the return address. -/
def words : List Write :=
  [⟨0, 328, 8, .var Reg64.rbx.idx⟩, ⟨0, 336, 8, .var Reg64.r14.idx⟩, ⟨0, 344, 8, .var 16⟩]

/-- The entry: the frame, the state at RDI, the scalar at RSI; the call of `duplex` returns to
directive 14. -/
def entry : Cut :=
  Cut.entry observeStack [(Reg64.rdi.idx, stateSize), (Reg64.rsi.idx, scalarSize)] 14

/-- After `duplex`: RBX the state, R14 the scalar, RSP at 304. -/
def afterDuplex : Cut where
  i := 14
  rs := [(17, observeStack + 8), (Reg64.rdi.idx, stateSize), (Reg64.rsi.idx, scalarSize)]
  regs := [(.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.rsp, .ptr 0 304), (.rbp, .var Reg64.rbp.idx),
    (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx), (.r15, .var Reg64.r15.idx)]
  words := words

/-- `.LBB155_3`: RDI the count (ghost 18). -/
def join : Cut := { afterDuplex with i := 15, regs := (.rdi, .var 18) :: afterDuplex.regs }

/-- The cuts of the walks: `join`, and the labels of the two panics. -/
def cuts : List Nat := [15, 29, 34]

/-- The state where the walk from `join` stops, at the store. -/
def stuck : SState :=
  match (run code (jumpTable code) cuts join.i join.S).bind (·.getLast?) with
  | some lf => lf.S
  | none => init []

/-- At the store with `c` scalars waiting: RDI the lane index `4 c`. -/
def storeS (c : Nat) : SState := stuck.setReg .rdi (some (.lit (4 * c)))

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDuplex := run code (jumpTable code) cuts afterDuplex.i afterDuplex.S
sym_walk wJoin := run code (jumpTable code) cuts join.i join.S
sym_walk wStore0 := run code (jumpTable code) [] 21 (storeS 0)
sym_walk wStore1 := run code (jumpTable code) [] 21 (storeS 1)
sym_walk wStore2 := run code (jumpTable code) [] 21 (storeS 2)
sym_walk wStore3 := run code (jumpTable code) [] 21 (storeS 3)

public section

variable [Host] {k : Nat}

/-! ## The facts at each cut -/

/-- What a run writes: the state (ghost 5, RDI at the entry) and the scratch stack, the frame's
first `observeStack` bytes (ghost 17 its base). -/
def X (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (g 5) stateSize a ∨ InRange (g 17) observeStack a

/-- After `duplex`: the state of the `duplexed` sponge, the scalar. -/
def Pd (sponge : Sponge) (x : E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) (duplexed sponge) ∧ BytesAt d.dmem (g 4) x.toBytes

/-- At `join`: the state of a sponge whose `observe` is `sponge`'s, with `c < 4` scalars waiting
(ghost 18), and the scalar. -/
def Pj (sponge : Sponge) (x : E) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ s, FsAt d.dmem (g 5) s ∧ s.pending.length = (g 18).toNat ∧ observed s x = observed sponge x) ∧
    (g 18).toNat < 4 ∧ BytesAt d.dmem (g 4) x.toBytes

/-- `observe` returned from the entry `m0`, as `ObserveSpec` says. -/
def Done (sponge : Sponge) (x : E) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ObservePost sponge x m0 st.data

/-! ## The return -/

/-- **The store**: from the walk's stop at the store with `c` scalars waiting, the `ret` leaf
returns with the state `observed`. -/
theorem done_of_store {sponge : Sponge} {x : E} {m0 : MachineData} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At k m0 observeStack join X (Pj sponge x) g st) {c : Nat}
    (hc : (g 18).toNat = c) {S : SState} (hm : Match (join.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (join.envAt k g st.data)))
    (hok : exitOk observeStack join S (.var 16) [(1, 0, stateSize)] = true)
    (hfw : ∀ j < 240, findWrite 1 j S.mem =
      stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) (.load 2 0 8) (.load 2 8 8) (.load 2 16 8)
        c j) :
    Done sponge x m0 st' := by
  obtain ⟨hpc', hrsp, hsaved, hsame⟩ := hA.exit hm hpc hok
  obtain ⟨⟨s, hfs, hlen, hobs⟩, hc4, hx⟩ := hA.p
  rw [hc] at hlen hc4
  have hwf := hA.wf
  have hfs5 : (g 5) = reg m0 .rdi := hA.fixed.regs .rdi
  have hb17 : g 17 = rspOf m0 - BitVec.ofNat 64 observeStack := hA.fixed.base_eq
  have hnw1 : NoWrap (g 5) stateSize := hwf.noWrap 1 (g 5) stateSize rfl
  have hnw17 : NoWrap (g 17) (observeStack + 8) := hwf.noWrap 0 (g 17) _ rfl
  obtain ⟨B, hB, hat⟩ := hfs
  have henv1 : FsAt (join.envAt k g st.data).mem0 ((join.envAt k g st.data).base 1) s :=
    ⟨B, hB, hat⟩
  have hxl : x.toBytes.length = 24 := length_toBytes x
  refine ⟨hpc', hrsp, ⟨bytesOf st'.data.dmem (g 5) 240, ?_, ?_⟩, ?_, hsaved⟩
  · rw [← hobs]
    refine stateBytes_stored (env := join.envAt k g st.data)
      (count := .bin .add .W64 (.load 1 232 8) (.lit 1)) (x0 := .load 2 0 8) (x1 := .load 2 8 8)
      (x2 := .load 2 16 8) hB hlen hc4 (fun j hj => ?_) ?_
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · rw [hm.mem 1 (g 5) 240 rfl j hj, getD_memByte, hfw j hj]
      refine congrArg _ ?_
      show (st.data.dmem.get? (g 5 + BitVec.ofNat 64 j)).getD 0 = _
      rw [hat j (by rw [length_stateBytes hB]; exact hj), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_stateBytes hB]; exact hj)]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [load_count henv1, hlen]
      show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1)
      rw [BitVec.ofNat_add]
    · show byteOf ((join.envAt k g st.data).load 2 0 8) t = _
      rw [byteOf_load ht (by omega)]
      show (st.data.dmem.get? (g 4 + BitVec.ofNat 64 (0 + t))).getD 0 = _
      rw [hx (0 + t) (by rw [hxl]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hxl]; omega)]
      simp only [Nat.zero_add]
    · show byteOf ((join.envAt k g st.data).load 2 8 8) t = _
      rw [byteOf_load ht (by omega)]
      show (st.data.dmem.get? (g 4 + BitVec.ofNat 64 (8 + t))).getD 0 = _
      rw [hx (8 + t) (by rw [hxl]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hxl]; omega)]
    · show byteOf ((join.envAt k g st.data).load 2 16 8) t = _
      rw [byteOf_load ht (by omega)]
      show (st.data.dmem.get? (g 4 + BitVec.ofNat 64 (16 + t))).getD 0 = _
      rw [hx (16 + t) (by rw [hxl]; omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hxl]; omega)]
  · rw [← hfs5]
    exact bytesAt_bytesOf fun i hi => hm.kept hwf _ (hwf.mapped 1 (g 5) 240 rfl i hi)
  · refine hsame.mono fun a h => ?_
    rw [← hfs5]
    rcases h with (h | h) | h
    · exact .inl h
    · refine .inr ?_
      unfold scratch
      rw [← hb17]
      exact h
    · exact .inl (inLim_single rfl hnw1 h)


omit [Host] in
/-- A count below four, times four, is a lane index below 22. -/
theorem shl_two {v : BitVec 64} (hv : v.toNat < 4) :
    (v <<< 2).ult (BitVec.ofNat 64 22) = true ∧ v <<< 2 = BitVec.ofNat 64 (4 * v.toNat) := by
  rcases (by bv_omega : v = 0#64 ∨ v = 1#64 ∨ v = 2#64 ∨ v = 3#64) with rfl | rfl | rfl | rfl <;>
    decide

/-- **From `join`**: the bound check passes, the scalar is stored at lane `4 c` and the function
returns. -/
theorem join_spec (hp : Placed code k) {sponge : Sponge} {x : E} {m0 : MachineData}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m0 observeStack join X (Pj sponge x) g st) :
    Eventually (step1 Host.exe) (Done sponge x m0) st := by
  have hc4 := hA.p.2.1
  have hsh := shl_two hc4
  refine At.walk hp hA wJoin (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The bound check fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    change (!((g 18 <<< 2).ult (BitVec.ofNat 64 22))) = true ∧ True at hc
    rw [hsh.1] at hc
    exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin.S1 = stuck := by
      unfold stuck
      rw [wJoin]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 18).toNat)).eval (join.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 18) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join.envAt k g st.data) (storeS (g 18).toNat) st'.data := by
      rw [storeS, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 18).toNat = c at hm' hc4
    have hret : ∀ {S : SState}, AllOf (fun lf : Leaf => lf.stop.RetOk (join.envAt k g st.data) k)
        [⟨[], S, .ret (.var 16)⟩] := by simp [AllOf, Stop.RetOk]
    match c, hc4 with
    | 0, _ => exact walk_then hp wStore0 hA.wf hret hpc hm' ⟨fun st'' ⟨hm'', _, hpc''⟩ =>
        .done _ (done_of_store hA hc hm'' hpc'' (by decide +kernel) (by decide +kernel)), trivial⟩
    | 1, _ => exact walk_then hp wStore1 hA.wf hret hpc hm' ⟨fun st'' ⟨hm'', _, hpc''⟩ =>
        .done _ (done_of_store hA hc hm'' hpc'' (by decide +kernel) (by decide +kernel)), trivial⟩
    | 2, _ => exact walk_then hp wStore2 hA.wf hret hpc hm' ⟨fun st'' ⟨hm'', _, hpc''⟩ =>
        .done _ (done_of_store hA hc hm'' hpc'' (by decide +kernel) (by decide +kernel)), trivial⟩
    | 3, _ => exact walk_then hp wStore3 hA.wf hret hpc hm' ⟨fun st'' ⟨hm'', _, hpc''⟩ =>
        .done _ (done_of_store hA hc hm'' hpc'' (by decide +kernel) (by decide +kernel)), trivial⟩


/-- **After `duplex`**: the count, zero, reloaded, then `join` on the `duplexed` sponge. -/
theorem afterDuplex_spec (hp : Placed code k) {sponge : Sponge} {x : E} {m0 : MachineData}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k m0 observeStack afterDuplex X (Pd sponge x) g st) (h4 : sponge.pending.length = 4) :
    Eventually (step1 Host.exe) (Done sponge x m0) st := by
  obtain ⟨hfs, hx⟩ := hA.p
  refine At.walk hp hA wDuplex (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := (hA.leaf hm (lim := []) (by decide +kernel)).2
  have hcount : (afterDuplex.envAt k g st.data).load 1 232 8 = BitVec.ofNat 64 0 :=
    load_count (s := duplexed sponge) hfs
  refine join_spec hp (hA.next (B := join) hm hpc (σ := [(18, .load 1 232 8)]) (p := 3) (lim := [])
    (by decide +kernel) (fresh_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim id fun h => (not_inLim_nil h).elim) ⟨⟨duplexed sponge, ?_, ?_,
      observed_duplexed h4 x⟩, ?_, ?_⟩)
  · exact FsAt.keep hfs hsame fun _ _ => not_inLim_nil
  · show 0 = ((afterDuplex.envAt k g st.data).load 1 232 8).toNat
    rw [hcount]
    rfl
  · show ((afterDuplex.envAt k g st.data).load 1 232 8).toNat < 4
    rw [hcount]
    decide
  · exact BytesAt.keep hx hsame fun _ _ => not_inLim_nil

omit [Host] in
/-- The frame's `n` bytes from offset `o`, mapped. -/
theorem frame_mapped {m0 : MachineData} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (hwf : (entry.env g m0 ret).WF) (hk : Kept m0.dmem d.dmem) {o n : Nat}
    (h : o + n ≤ observeStack + 8) : Mapped d.dmem (g 17 + BitVec.ofNat 64 o) n := fun i hi => by
  rw [addr_add]
  exact hk _ (hwf.mapped 0 (g 17) _ rfl (o + i) (by omega))

/-- **`observe` meets its contract** given `duplex`'s. -/
theorem observe_spec (hp : Placed code k) (hD : DuplexSpec) : ObserveSpec := by
  intro sponge x m0 hpre
  obtain ⟨hstack, hrc, hfs, hg, hx, hdisj⟩ := hpre
  have hl : Kraken.label! observeSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  let g := fixedG m0 observeStack
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 observeStack := rfl
  have h5 : g 5 = reg m0 .rdi := fixedG_reg m0 _ .rdi
  have h4 : g 4 = reg m0 .rsi := fixedG_reg m0 _ .rsi
  have hxl : x.toBytes.length = scalarSize := length_toBytes x
  have hOS : observeStack = 344 := rfl
  have hDS : duplexStack = 296 := rfl
  have hSS : stateSize = 240 := rfl
  have hXS : scalarSize = 24 := rfl
  have hRS : rcSize = 192 := rfl
  obtain ⟨⟨nwS, nwR, nwF, nwX⟩, aSR, aSF, aSX, aRF, aRX, aFX⟩ :=
    disjoint4_iff.mp (show ProverAsm.Statement.TranscriptTier.Disjoint
      [(rspOf m0 - BitVec.ofNat 64 observeStack, observeStack + 8),
        (Statement.TranscriptTier.rcAddr, rcSize), (reg m0 .rdi, stateSize),
        (reg m0 .rsi, scalarSize)] from hdisj)
  rw [← h17] at nwS aSR aSF aSX
  rw [← h5] at nwF aSF aRF aFX hfs
  rw [← h4] at nwX aSX aRX aFX hx
  have hwf : (entry.envAt k g m0).WF := by
    refine Env.wf_of ?_ ?_
    · show AllOf _ [(g 17, observeStack + 8), (g 5, stateSize), (g 4, scalarSize)]
      refine ⟨⟨?_, nwS⟩, ⟨FsAt.mapped hfs, nwF⟩, ⟨hxl ▸ BytesAt.mapped hx, nwX⟩, trivial⟩
      rw [h17]
      exact hstack.2.2
    · show List.Pairwise _ [(g 17, observeStack + 8), (g 5, stateSize), (g 4, scalarSize)]
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨aSF, aSX⟩, aFX⟩
  have hA : At k m0 observeStack entry X (fun _ _ => True) g ⟨m0, Host.addrOf k⟩ :=
    At.entry hwf trivial
  have hfsE : FsAt (entry.envAt k g m0).mem0 ((entry.envAt k g m0).base 1) sponge := hfs
  have htag := load_tag hfsE hg
  have hcount := load_count hfsE
  have hc4 := FsAt.count_le hfs
  have hcN : (BitVec.ofNat 64 sponge.pending.length).toNat = sponge.pending.length :=
    by rw [BitVec.toNat_ofNat]; omega
  -- Writes in the frame keep the state and the scalar (regions 1 and 2).
  have keepFs : ∀ {d d' : DataMem}, FsAt d (g 5) sponge →
      SameOutside d d' (InLim (entry.envAt k g m0) [(0, 0, observeStack)]) → FsAt d' (g 5) sponge :=
    fun h hs => FsAt.keep h hs fun i hi =>
      not_inLim hwf (r' := 1) rfl (le_refl _) (by decide +kernel) (Nat.zero_le _) hi
  have keepX : ∀ {d d' : DataMem} {lim : List (Nat × Nat × Nat)},
      avoid entry 2 0 scalarSize lim = true → BytesAt d (g 4) x.toBytes →
      SameOutside d d' (InLim (entry.envAt k g m0) lim) → BytesAt d' (g 4) x.toBytes :=
    fun hav h hs => BytesAt.keep h hs fun i hi =>
      not_inLim hwf (r' := 2) rfl (le_refl _) hav (Nat.zero_le _) (by rw [hxl] at hi; exact hi)
  -- Within the frame (region 0), the state (region 1).
  have lim0 : ∀ {a : BitVec 64} {hi : Nat}, hi ≤ observeStack →
      InLim (entry.envAt k g m0) [(0, 0, hi)] a → InRange (g 17) observeStack a :=
    fun hhi h => InRange.mono (inLim_single rfl (by unfold NoWrap at *; omega) h) hhi
  have lim1 : ∀ {a : BitVec 64}, InLim (entry.envAt k g m0) [(1, 0, stateSize)] a →
      InRange (g 5) stateSize a := fun h => inLim_single rfl nwF h
  refine At.walk hp hA wEntry (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- A grind's challenge waits: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, htag] at hc
    exact absurd hc.1 (by decide)
  · -- Fewer than four scalars wait: `join`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have hne : sponge.pending.length ≠ 4 := fun h => by
      rw [h] at hc
      exact absurd hc.1 (by decide)
    have hsame := (hA.leaf hm (lim := [(0, 0, observeStack)]) (by decide +kernel)).2
    refine join_spec hp (hA.next (B := join) hm hpc (σ := [(18, .load 1 232 8)]) (p := 3)
      (lim := [(0, 0, observeStack)]) (by decide +kernel) (fresh_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim id fun h => .inr (lim0 (le_refl _) h))
      ⟨⟨sponge, keepFs hfs hsame, ?_, rfl⟩, ?_, keepX (by decide +kernel) hx hsame⟩)
    · show _ = ((entry.envAt k g m0).load 1 232 8).toNat
      rw [hcount, hcN]
    · show ((entry.envAt k g m0).load 1 232 8).toNat < 4
      rw [hcount, hcN]
      omega
  · -- Four scalars wait: `duplex`, its output in the frame at 304.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcount] at hc
    have h4 : sponge.pending.length = 4 := by
      have := hc.1
      simp only [Bool.not_eq_false', beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [hcN] at this
      exact this
    have ⟨hk1, hs1⟩ := hA.leaf hm (lim := [(0, 0, observeStack)]) (by decide +kernel)
    have hrsp1 : rspOf st1.data = g 17 + BitVec.ofNat 64 296 :=
      (hm.regs .rsp (.ptr 0 296) rfl).trans (eval_ptr (sz := observeStack + 8) rfl 296)
    have hrdi1 : reg st1.data .rdi = g 17 + BitVec.ofNat 64 304 :=
      (hm.regs .rdi (.ptr 0 304) rfl).trans (eval_ptr (sz := observeStack + 8) rfl 304)
    have hrsi1 : reg st1.data .rsi = g 5 :=
      (hm.regs .rsi (.ptr 1 0) rfl).trans
        ((eval_ptr (sz := stateSize) rfl 0).trans (BitVec.add_zero _))
    have hbase1 : rspOf st1.data - BitVec.ofNat 64 duplexStack = g 17 := by
      rw [hrsp1, BitVec.add_sub_cancel]
    have hS : (g 17).toNat + (observeStack + 8) ≤ 2 ^ 64 := nwS
    have hQ : ∀ d2, DuplexPost sponge st1.data d2 →
        SameOutside st1.data.dmem d2.dmem
          (InLim (entry.envAt k g m0) [(0, 0, 328), (1, 0, stateSize)]) ∧ Saved st1.data d2 := by
      intro d2 ⟨_, _, hso, hsv⟩
      refine ⟨hso.mono fun a h => ?_, hsv⟩
      rw [hrsi1, hrdi1] at h
      rcases h with h | h | h
      · exact inLim_of_mem (q := (1, 0, stateSize)) (by simp) (inLim_of_inRange rfl nwF h)
      · exact inLim_of_mem (q := (0, 0, 328)) (by simp)
          (inLim_of_inRange_off rfl (by unfold NoWrap; omega) (by decide) h)
      · unfold scratch at h
        rw [hbase1] at h
        exact inLim_of_mem (q := (0, 0, 328)) (by simp)
          (inLim_of_inRange rfl (by unfold NoWrap; omega) (InRange.mono h (by decide)))
    refine Eventually.bind (At.call (B := afterDuplex) (X' := X) (P' := Pd sponge x) hA hm hpc
      (hD sponge) ?pre hQ rfl (σ := []) (res := []) (p := 3) (lim := [(0, 0, observeStack)])
      (by decide +kernel) fun st2 hq => ⟨fresh_none (by decide), (fun q hq => by cases hq),
        (fun q hq => by cases hq), fun a h => ?_, ?_⟩) fun st2 hA2 => afterDuplex_spec hp hA2 h4
    case pre =>
      have hfs1 := keepFs hfs hs1
      refine ⟨⟨?_, ?_, ?_⟩, ?_, hrsi1 ▸ hfs1, hrdi1 ▸ frame_mapped hwf hk1 (by decide), ?_⟩
      · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [hbase1]
        exact (BitVec.add_zero (g 17)).symm ▸ frame_mapped (o := 0) hwf hk1 (by decide)
      · exact BytesAt.keep hrc hs1 fun i hi =>
          not_inLim_of_apart (hi := observeStack) rfl (by omega) nwS
            (by unfold Apart at *; omega) nwR hi
      · have hoN : (g 17 + BitVec.ofNat 64 304).toNat = (g 17).toNat + 304 :=
          toNat_add_ofNat _ _ (by omega)
        have hsr : stackRegion st1.data duplexStack = (g 17, 304) := by
          unfold stackRegion
          rw [hbase1]
        rw [hrsi1, hrdi1, hsr]
        generalize g 17 + BitVec.ofNat 64 304 = out at hoN ⊢
        refine disjoint4_iff.mpr ⟨⟨?_, nwR, nwF, ?_⟩, ?_, ?_, ?_, aRF, ?_, ?_⟩ <;>
          unfold NoWrap Apart at * <;> omega
    · rcases h with h | h | h
      · exact h
      · exact .inr (lim0 (le_refl _) h)
      · rcases inLim_cons h with h | h
        · exact .inr (lim0 (by decide) h)
        · exact .inl (lim1 h)
    · obtain ⟨_, hfs2, hso, _⟩ := hq
      exact ⟨show FsAt st2.data.dmem (g 5) (duplexed sponge) from hrsi1 ▸ hfs2,
        keepX (lim := [(0, 0, 328), (1, 0, stateSize)]) (by decide +kernel)
        (keepX (by decide +kernel) hx hs1) (hQ _ ⟨‹_›, hfs2, hso, ‹_›⟩).1⟩

omit [Host] in
/-- **`observe`'s ingested code, placed, meets its contract given `duplex`'s.** -/
theorem observe_correct : ObserveCorrect := fun hp hD => observe_spec hp hD

end

end ProverAsm.Transcript.X64Tier.Observe
