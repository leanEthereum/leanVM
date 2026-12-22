module

public import ProverAsm.Transcript.X64Tier.AddRoot.Entry

/-!
# `add_root`: a half's store

What the two observes of the root's halves share: the sponge after `observe` (its ground, its
count), the root's lanes as the entry loads them (`lanes_of`), and the state after a half's store at
lane `4 c` (`store_facts`), and the call of `duplex` with four scalars waiting
(`duplex_call`).
-/

namespace ProverAsm.Transcript.X64Tier.AddRoot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (Apart.symm Apart.sub)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustcX64.Hasher NativeProver.Transcript
open NativeRustcProverX64.Transcript.Observe (stored)

@[expose] public section

/-! ## The sponge -/

/-- `observe` keeps the ground. -/
theorem observed_ground (s : Sponge) (x : E) : (observed s x).ground = s.ground := by
  simp only [observed, absorb, Id.run]
  by_cases h : s.pending.length = rateScalars <;> simp [h, duplex] <;> rfl

/-- `observe` with `c < 4` scalars waiting leaves `c + 1`. -/
theorem observed_length {s : Sponge} (h : s.pending.length < 4) (x : E) :
    (observed s x).pending.length = s.pending.length + 1 := by
  simp [observed, absorb, rateScalars, Nat.ne_of_lt h]


/-- The tag's byte of a state with no challenge waiting, as the environment loads it: zero. -/
theorem load_tag_byte [Kraken.Labels] {env : Env} {r : Nat} {s : Sponge}
    (h : FsAt env.mem0 (env.base r) s) (hg : s.ground = none) : env.load r 0 1 = 0 := by
  obtain ⟨B, hB, hat⟩ := h
  have hl : 0 < B.length := by rw [length_stateBytes hB]; decide
  have e : (B.take 8)[0]? = (KeccakHash.wordBytes 0)[0]? := by rw [take_tag hB hg]
  rw [wordBytes_zero] at e
  simp only [List.getElem?_take, show 0 < 8 from by decide, ite_true, List.getElem?_replicate]
    at e
  have h0 : B[0] = 0 := by
    rw [List.getElem?_eq_getElem hl] at e
    simpa using e
  rw [Env.load_of_bytesAt (n := 1) (bs := [0]) rfl fun i hi => by
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    rw [show env.base r + 0#64 + 0#64 = env.base r + BitVec.ofNat 64 0 by
      rw [BitVec.add_zero], hat 0 hl, h0]
    rfl]
  rfl

/-- The fixed ghosts after an edge whose substitution leaves them. -/
theorem gOf_17 [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : σ.all (fun q => decide (18 ≤ q.1)) = true)
    (env : Env) : gOf σ env 17 = env.vars 17 := by
  simp only [gOf, fixed_sv hσ (show 17 < 18 by decide)]
  rfl

/-! ## The lanes -/

/-- The root's lanes, loaded from its bytes (region 2). -/
theorem lanes_of [Kraken.Labels] {env : Env} {bs : List UInt8} (hl : bs.length = 32)
    (hx : BytesAt env.mem0 (env.base 2) bs) {g' : Nat → BitVec 64}
    (h19 : g' 19 = env.load 2 0 8) (h20 : g' 20 = env.load 2 8 8) (h21 : g' 21 = env.load 2 16 8)
    (h22 : g' 22 = env.load 2 24 8) : Lanes bs g' := by
  intro t ht
  rw [h19, h20, h21, h22]
  exact ⟨(byteOf_load_bytes (o := 0) hx ht (by omega)).trans (by rw [Nat.zero_add]),
    byteOf_load_bytes (o := 8) hx ht (by omega), byteOf_load_bytes (o := 16) hx ht (by omega),
    byteOf_load_bytes (o := 24) hx ht (by omega)⟩

/-! ## The store -/

section
variable [Host] {k : Nat}

/-- The first two regions of a cut over `rs`: the frame and the `ProverState`. -/
theorem regions01 {c : Call} {A : Cut} (hrs : A.rs = rs) {X : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At k c.m0 frameSize A X P g st) :
    (A.envAt k g st.data).regions[0]? = some (c.base, frameSize + 8) ∧
      (A.envAt k g st.data).regions[1]? = some (c.ps, psSize) ∧
      (A.envAt k g st.data).regions[2]? = some (c.ra, digestSize) := by
  have h17 : g 17 = c.base := hA.fixed.base_eq
  have h5 : g Reg64.rdi.idx = c.ps := hA.fixed.regs .rdi
  have h4 : g Reg64.rsi.idx = c.ra := hA.fixed.regs .rsi
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs] <;>
    simp [rs, h17, h5, h4]

/-- **A half's store**: from a join with `c` scalars waiting, the store of the half `x` (its limbs
`x0`, `x1` and a zero limb) at lane `4 c` leaves the state of the sponge with `x` observed, `c + 1`
scalars waiting, and memory as at the entry but in the frame and the state. -/
theorem store_facts {c : Call} {A : Cut} (hrs : A.rs = rs) {s0 : Sponge} {x : E}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize A (X c) (Pj c s0 x) g st)
    {cc : Nat} (hcc : (g 18).toNat = cc) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hlim : writesWithin S [(0, 0, frameSize), (1, 0, stateSize)] = true) {x0 x1 : Sym}
    (hfw : ∀ j < 240, findWrite 1 j S.mem =
      stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) x0 x1 (.lit 0) cc j)
    (h0 : ∀ t < 8, byteOf (x0.eval (A.envAt k g st.data)) t = x.toBytes.getD t 0)
    (h1 : ∀ t < 8, byteOf (x1.eval (A.envAt k g st.data)) t = x.toBytes.getD (8 + t) 0)
    (hz : ∀ t < 8, x.toBytes.getD (16 + t) 0 = 0) :
    FsAt st'.data.dmem c.ps (observed s0 x) ∧ (observed s0 x).pending.length = cc + 1 ∧
      Fine c st'.data := by
  obtain ⟨⟨s, hfs, hlen, hobs⟩, hc4, -, hfine, -⟩ := hA.p
  rw [hcc] at hlen hc4
  obtain ⟨hr0, hr1, -⟩ := regions01 hrs hA
  obtain ⟨-, hs⟩ := hA.leaf hm hlim
  refine ⟨hobs ▸ fsAt_stored hm hA.wf hr1 (by decide) hfs hlen hc4 hfw h0 h1 fun t ht => ?_,
    by rw [← hobs, observed_length (by omega), hlen], Fine.step hfine hr0 hr1 hA.wf hs⟩
  rw [hz t ht]
  simp [Sym.eval, byteOf]


/-- The ranges the walks before the proof's growth write: the frame's scratch stack, the state. -/
abbrev lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, stateSize)]

/-- The ranges `duplex` writes: its stack below the call, its output at 336, the state. -/
abbrev climD : List (Nat × Nat × Nat) := [(0, 0, 296), (0, 336, 360), (1, 0, stateSize)]

omit [Host] in
/-- A byte of `climD`'s ranges is one of `lim0`'s. -/
theorem climD_lim0 [Kraken.Labels] {env : Env} {a : BitVec 64} (h : InLim env climD a) :
    InLim env lim0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hF : frameSize = 376 := rfl
  simp only [climD, List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨(0, 0, frameSize), by simp, b, sz, hb, by dsimp only at h1 ⊢; omega,
      by dsimp only at h2 ⊢; omega⟩
  · exact ⟨(0, 0, frameSize), by simp, b, sz, hb, by dsimp only at h1 ⊢; omega,
      by dsimp only at h2 ⊢; omega⟩
  · exact ⟨(1, 0, stateSize), by simp, b, sz, hb, h1, h2⟩

/-- A byte of `lim0`'s ranges, at a cut over `rs`, is one the run may write. -/
theorem lim0_X {c : Call} (he : Entry c) {A : Cut} (hrs : A.rs = rs)
    {X' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At k c.m0 frameSize A X' P g st)
    {g' : Nat → BitVec 64} {a : BitVec 64} (h : InLim (A.envAt k g st.data) lim0 a) : X c g' a := by
  obtain ⟨hr0, hr1, -⟩ := regions01 hrs hA
  have n0 := hA.wf.noWrap 0 _ _ hr0
  have n1 := hA.wf.noWrap 1 _ _ hr1
  refine he.fine_X hA.fixed ?_
  rcases inLim_cons h with h | h
  · exact .inl (inLim_single hr0 (by unfold NoWrap; omega) h)
  · exact .inr (inLim_single hr1 (by unfold NoWrap; simp only [stateSize, psSize] at *; omega) h)


omit [Host] in
/-- The bound `aligned` holds of an environment whose region 0 is 16-byte aligned. -/
theorem aligned_bound [Kraken.Labels] {env : Env} {b : BitVec 64} {n : Nat}
    (h0 : env.regions[0]? = some (b, n)) (hb : b.toNat % 16 = 0) :
    ∀ q ∈ aligned, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [aligned, alignFact, List.mem_singleton] at hq
  subst hq
  show ((Sym.bin .and .W64 (.ptr 0 (0 : Nat)) (.lit (16 - 1))).eval env).toNat < 1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [Env.base_eq h0, show BitVec.ofInt 64 ((0 : Nat) : Int) = 0#64 from rfl, BitVec.add_zero,
    BitVec.toNat_and, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- **The call of `duplex`** with four scalars waiting, from a cut over `rs`: RSP at 296, its
output at 336, the state at RSI; the call returns to `B` with the state `duplexed`. -/
theorem duplex_call {c : Call} (he : Entry c) (hD : DuplexSpec) {A B : Cut} (hrs : A.rs = rs)
    (hBrs : B.rs = rs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At k c.m0 frameSize A (X c) P g st) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call duplexSym B.i))
    (hlim : writesWithin S [(0, 0, frameSize)] = true) (hrsp : S.reg .rsp = some (.ptr 0 296))
    (hrdi : S.reg .rdi = some (.ptr 0 336)) (hrsi : S.reg .rsi = some (.ptr 1 0)) {s0 : Sponge}
    (hfs : FsAt st.data.dmem c.ps s0) (hfine : Fine c st.data) (hdf : st.data.df = false)
    (h4 : s0.pending.length = 4)
    {σ : List (Nat × Sym)} (hok : callOk σ [] A B 3 S [(0, 0, frameSize)] climD = true)
    (hal : B.aliases = []) (hbd : ∀ q ∈ B.bounds, q ∈ aligned)
    (hl : ∀ d, Lanes c.bs (gCall σ [] (A.envAt k g st.data) d)) :
    Eventually (step1 Host.exe)
      (fun st2 => At k c.m0 frameSize B (X c) (Pd c s0) (gCall σ [] (A.envAt k g st.data) st2.data)
        st2) st1 := by
  obtain ⟨hr0, hr1, -⟩ := regions01 hrs hA
  have hwf := hA.wf
  have h17 : g 17 = c.base := hA.fixed.base_eq
  have hF : frameSize = 376 := rfl
  have hDS : duplexStack = 296 := rfl
  have hSS : stateSize = 240 := rfl
  have hRS : rcSize = 192 := rfl
  have hPS : psSize = 288 := rfl
  have hXS : scalarSize = 24 := rfl
  have nwF : NoWrap c.base (frameSize + 8) := hwf.noWrap 0 _ _ hr0
  obtain ⟨nS, -, nP, aSR, -, aSP, aRP, -, nR, -, -⟩ := he.geo
  obtain ⟨fs1, fs2⟩ := he.frame_stk hA.fixed
  rw [h17] at fs1 fs2
  have aFP : Apart c.base (frameSize + 8) c.ps psSize := Apart.sub aSP fs1 fs2
  have aFR : Apart c.base (frameSize + 8) Statement.TranscriptTier.rcAddr rcSize :=
    Apart.sub aSR fs1 fs2
  obtain ⟨hk1, hs1⟩ := hA.leaf hm hlim
  have hfine1 : Fine c st1.data :=
    Fine.step hfine hr0 hr1 hwf (hs1.mono fun _ h => inLim_of_mem (q := (0, 0, frameSize)) (by simp) h)
  have hfs1 : FsAt st1.data.dmem c.ps s0 := FsAt.keep hfs hs1 fun i hi h =>
    not_inRange_of_apart (Apart.symm aFP) nP nwF (by omega)
      (InRange.mono (inLim_single hr0 (by unfold NoWrap at nwF ⊢; omega) h) (by omega))
  have hrsp1 : rspOf st1.data = c.base + BitVec.ofNat 64 296 :=
    (hm.regs .rsp _ hrsp).trans (eval_ptr hr0 296)
  have hrdi1 : reg st1.data .rdi = c.base + BitVec.ofNat 64 336 :=
    (hm.regs .rdi _ hrdi).trans (eval_ptr hr0 336)
  have hrsi1 : reg st1.data .rsi = c.ps :=
    (hm.regs .rsi _ hrsi).trans ((eval_ptr hr1 0).trans (BitVec.add_zero _))
  have hbase1 : rspOf st1.data - BitVec.ofNat 64 duplexStack = c.base := by
    rw [hrsp1, BitVec.add_sub_cancel]
  have hS : c.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := nwF
  have hQ : ∀ d2, DuplexPost s0 st1.data d2 →
      SameOutside st1.data.dmem d2.dmem (InLim (A.envAt k g st.data) climD) ∧
        Saved st1.data d2 := by
    intro d2 ⟨_, _, hso, hsv, _⟩
    refine ⟨hso.mono fun a h => ?_, hsv⟩
    rw [hrsi1, hrdi1] at h
    rcases h with h | h | h
    · exact inLim_of_mem (q := (1, 0, stateSize)) (by simp)
        (inLim_of_inRange hr1 (by unfold NoWrap at nP ⊢; omega) h)
    · unfold InRange at h
      rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)] at h
      refine ⟨(0, 336, 360), by simp, c.base, _, hr0, ?_, ?_⟩ <;> simp only <;> omega
    · unfold scratch at h
      rw [hbase1] at h
      exact inLim_of_mem (q := (0, 0, 296)) (by simp)
        (inLim_of_inRange hr0 (by unfold NoWrap; omega) h)
  refine At.call (B := B) (X' := X c) (P' := Pd c s0) hA hm hpc (hD s0) ?pre hQ rfl
    (res := []) (p := 3) hok fun st2 hq => ⟨fresh_none (by rw [hBrs]; decide),
      (fun q hq => ?al), (fun q hq => ?bd), fun a h => ?X, ?P⟩
  case pre =>
    refine ⟨hm.df.trans hdf, ⟨?_, ?_, ?_⟩, ?_, hrsi1 ▸ hfs1, ?_, ?_⟩
    · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hrsp1, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hbase1]
      exact fun i hi => hm.kept_ro hwf _ (hwf.mapped 0 _ _ hr0 i (by omega))
    · exact BytesAt.keep he.rc hfine1 fun i hi h => by
        rcases h with h | h
        · exact not_inRange_of_apart (Apart.symm aFR) nR nwF hi (InRange.mono h (by omega))
        · exact not_inRange_of_apart aRP nR nP hi (InRange.mono h (by omega))
    · show Mapped _ (reg st1.data .rdi) _
      rw [hrdi1]
      intro i hi
      rw [addr_add]
      exact hm.kept_ro hwf _ (hwf.mapped 0 _ _ hr0 (336 + i) (by omega))
    · have hoN : (c.base + BitVec.ofNat 64 336).toNat = c.base.toNat + 336 :=
        toNat_add_ofNat _ _ (by omega)
      have hsr : stackRegion st1.data duplexStack = (c.base, 304) := by
        unfold stackRegion
        rw [hbase1]
      rw [hrsi1, hrdi1, hsr]
      generalize c.base + BitVec.ofNat 64 336 = out at hoN ⊢
      refine disjoint4_iff.mpr ⟨⟨?_, nR, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        unfold NoWrap Apart at * <;> omega
  case al =>
    rw [hal] at hq
    cases hq
  case bd =>
    have hfx : σ.all (fun q => decide (18 ≤ q.1)) = true := by
      simp only [callOk, Bool.and_eq_true] at hok
      exact hok.1.1.1.1.1.1.1
    have h17' : gCall σ [] (A.envAt k g st.data) st2.data 17 = c.base := by
      show (sv σ 17).eval _ = _
      rw [fixed_sv hfx (by decide)]
      exact h17
    refine aligned_bound (n := frameSize + 8) ?_ he.base_aligned q (hbd q hq)
    rw [show (B.envAt k _ st2.data).regions = B.regions _ from rfl, Cut.regions_get, hBrs]
    simp [rs, h17']
  case X =>
    rcases h with h | h | h
    · exact h
    · exact lim0_X he hrs hA (inLim_of_mem (q := (0, 0, frameSize)) (by simp) h)
    · exact lim0_X he hrs hA (climD_lim0 h)
  case P =>
    obtain ⟨hc2, hfs2, hso, hsv2, hdf2⟩ := hq
    exact ⟨hrsi1 ▸ hfs2, h4, hl _, Fine.step hfine1 hr0 hr1 hwf
      ((hQ _ ⟨hc2, hfs2, hso, hsv2, hdf2⟩).1.mono fun _ h => climD_lim0 h), hdf2⟩

end

end

end ProverAsm.Transcript.X64Tier.AddRoot
