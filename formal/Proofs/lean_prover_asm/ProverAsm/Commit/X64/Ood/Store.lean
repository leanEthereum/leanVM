module

public import ProverAsm.Commit.X64.Ood.Join
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample`'s store: from the join (`cJ`) to `do_reserve_and_handle`'s call or the append (`cW`)

From `cJ` the walk `wJ` stops at `slice_index_fail` (a lane past the state, `stop_leaf`) or at the store, whose lane
`4 c` the executor does not follow (`stuck`). There RDI is `4 c` for the count `c < 4` (ghost 23), so the state is
`storeS c` (`Match.withReg`), and `wJ0` to `wJ3` go on from it: the value stored at lane `4 c` and the count
incremented (`StoredAt`, `fsAt_stored_at`): the sponge's state is `observe`'s of the value (`store_mid`). Then
with fewer than 24 bytes free the call of `do_reserve_and_handle` (a continuation, `Ood.Grow`), else the append
`cW` (`room_step`), whose facts are `PW`: the runtime as after code that dispatches and may free the proof's old
block, the `ProverState` holding the sponge that observed the value and its proof in a block with room for the
value (`Regrown` from the old), the challenges in the point's `Vec`, the ghosts of the append.
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt FsAt VecHdr)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The challenges `z` in the point's `Vec` at `320(%rsp)` of `d`, of capacity `zcap` and pointer `zp`, as in a
memory `dz` that agrees with `d` on the `Vec`'s 24 bytes and its block. -/
def PointAt (m0 : MachineData) (z : List E) (zcap zp : Nat) (d : MachineData) : Prop :=
  ∃ dz : DataMem, ProverAsm.Statement.VecEAt (fun _ ↦ True) dz (frameAt m0 320) z ∧
    WordAt dz (frameAt m0 320) 8 zcap ∧ WordAt dz (frameAt m0 320 + 8#64) 8 zp ∧
    ∀ q, InRange (frameAt m0 320) 24 q ∨ InRange (BitVec.ofNat 64 zp) (24 * zcap) q → d.dmem.get? q = dz.get? q

/-- **A byte a call may make a block of**, from the start: the runtime's then, not data memory then, or a byte of the
proof's old block. -/
def ByteOk (σ0 : RtState) (buf : BitVec 64) (cap0 : Nat) (m0 : MachineData) (q : BitVec 64) : Prop :=
  σ0.own q ∨ (m0.dmem.get? q).isNone ∨ InRange buf cap0 q

/-- **The proof's block `b` at the append**: each byte apart from the point's block (`zcap`, `zp`) and one a call
may make a block of (`ByteOk`). -/
def BlockOk (σ0 : RtState) (buf : BitVec 64) (cap0 : Nat) (m0 : MachineData) (zcap zp : Nat)
    (b : BitVec 64 × Nat) : Prop :=
  ∀ q, InRange b.1 b.2 q → ¬ InRange (BitVec.ofNat 64 zp) (24 * zcap) q ∧ ByteOk σ0 buf cap0 m0 q

/-- **The proof with room for the value**, at the runtime state `σ` (the scratches' lines `lines`), the openings'
pointer `p`, the point's `Vec` of capacity `zcap` and pointer `zp`, the proof's `Vec` `pv`: the runtime as after
code that dispatches from the start and may free the proof's old block; the `ProverState` holding the sponge that
observed the value, its proof in `pv`'s block with room for the value, the old block or one grown from it
(`Regrown`, `BlockOk`), none of its bytes one the pool read at the start, the rest of its heap as at the start;
the challenges in the point's `Vec` (`PointAt`), its block handed out since the start. -/
def Room (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K) (m0 : MachineData)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (p zcap zp : Nat) (pv : VecHdr) (d : MachineData) : Prop :=
  DispatchRt rt σ0 σ pool wp cell T sc [(buf, cap0)] lines m0 d ∧
    ProverStateAt σ d.dmem (proveOodLoc.ps m0)
      (ProverAsm.Statement.Transcript.observed (zOf sponge m0).2 (valOf sponge stack m0)) proof []
      { heap0 buf cap0 p with proof := pv } ∧
    proof.length + 24 ≤ pv.cap.toNat ∧ Regrown S σ0 σ T sc.lines m0 d (buf, cap0) (pv.ptr, pv.cap.toNat) ∧
    BlockOk (rtL σ0 T sc) buf cap0 m0 zcap zp (pv.ptr, pv.cap.toNat) ∧
    (∀ q, InRange pv.ptr pv.cap.toNat q → ¬ (PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∨
      2 ≤ T ∧ LateMem σ0 T sc.tbs q)) ∧
    PointAt m0 (zOf sponge m0).1 zcap zp d ∧ Fresh S σ0 σ m0 d (BitVec.ofNat 64 zp) (24 * zcap)

/-- **The facts at `cR`**, after `do_reserve_and_handle`: `Room`, the value's limbs, the direction flag clear. -/
def PR (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ lines p zcap zp pv, Room rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 σ lines p zcap zp pv d ∧
    Limbs (valOf sponge stack m0) g ∧ d.df = false

/-- **The facts at `cW`**, the append: `Room`; the proof's length (ghost 24), RBP and R13 the words at
`1696(%rsp)` and `136(%rsp)` (ghosts 25, 26), region 1 (ghost 27) the 24 bytes after the proof's; the value's
limbs; the direction flag clear. -/
def PW (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (sponge : Sponge) (proof : List UInt8) (buf : BitVec 64) (cap0 : Nat) (stack : List K) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ lines p zcap zp, ∃ pv : VecHdr,
    Room rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0 σ lines p zcap zp pv d ∧
    g 24 = BitVec.ofNat 64 proof.length ∧ g 27 = pv.ptr + BitVec.ofNat 64 proof.length ∧
    g 25 = BitVec.ofNat 64 (frameWord m0 1696) ∧ g 26 = BitVec.ofNat 64 (frameWord m0 136) ∧
    Limbs (valOf sponge stack m0) g ∧ d.df = false

omit [Kraken.Labels] in
/-- A byte of the range `(0, o + 8, o + 8 + n)` of the frame region is one of the frame slot `(o, n)`. -/
theorem slot_of_inLim {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888)
    {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {o n : Nat} (hon : o + n ≤ 2888)
    {a : BitVec 64} (h : InLim env [(0, o + 8, o + 8 + n)] a) : InRange (frameAt m0 o) n a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hfb := Fragment.fragBase_toNat h8
  unfold NoWrap at hnw
  have h1' : (Fragment.fragBase m0).toNat + (o + 8) ≤ a.toNat := h1
  have h2' : a.toNat < (Fragment.fragBase m0).toNat + (o + 8 + n) := h2
  rw [hfb] at h1' h2'
  have hfa : (frameAt m0 o).toNat = (rspOf m0).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [hfa]; omega), hfa]
  omega

omit [Kraken.Labels] in
/-- The callees' return slot is in the start's stack and return address. -/
theorem retSlot_scratchRet {m0 : MachineData} {S : Nat} (hstk : StackOk m0 S) (hS8 : 8 ≤ S) (h8 : 8 ≤ (rspOf m0).toNat)
    {a : BitVec 64} (ha : InRange (Fragment.fragBase m0) 8 a) : scratchRet m0 S a := by
  have hsub := Fragment.sub_toNat hstk.1
  have hfb := Fragment.fragBase_toNat h8
  have hl := (rspOf m0).isLt
  have := hstk.1
  have := hstk.2.1
  unfold scratchRet
  rw [inRange_iff (by rw [hfb]; omega), hfb] at ha
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}
  {m0 : MachineData}

/-- **The store**: at a leaf `S'` of the walk from the join that stored the value at lane `4 c` of the state for the
count `c` (`StoredAt`) and wrote only `limSt`, `Mid` holds at the sponge that observed the value. -/
theorem store_mid (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl0 σ0 T sc))
    {S' : SState} {d : MachineData} (hm : Match (cJ.envAt k g st.data) S' d) (hw : writesWithin S' limSt = true)
    (hst : StoredAt S' (g 23).toNat) :
    Mid rt S σ0 T pool wp cell sc sponge proof buf cap0 m0
      (ProverAsm.Statement.Transcript.observed (zOf sponge m0).2 (valOf sponge stack m0)) d := by
  obtain ⟨s, hMid, hc, hc4, hobs, hlimbs, -⟩ := hA.p
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have h0 : (cJ.envAt k g st.data).regions[0]? = some (Fragment.fragBase m0, 2896) :=
    Fragment.region0 hA (size := 2888) rfl st.data
  obtain ⟨_, _, _, _, _, -, -, hps, -⟩ := id hMid
  have hfs := ProverAsm.Transcript.X64Tier.fsAt_stored_at (o := 968) (x := valOf sponge stack m0) hm hA.wf h0
    (by decide) (by rw [Fragment.fragBase_add m0 (j := 968) (by omega)]; exact hps.1) hc hc4 hst
    (fun t ht => (hlimbs t ht).1) (fun t ht => (hlimbs t ht).2.1) (fun t ht => (hlimbs t ht).2.2)
  rw [Fragment.fragBase_add m0 (j := 968) (by omega), hobs] at hfs
  refine Mid.keep h hS8 hMid hfs (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun q hq => ?_
  rcases ProverAsm.Transcript.X64Tier.inLim_cons hq with hq | hq
  · exact .inl (retSlot_scratchRet hstk hS8 hF.1 (retSlot_of_inLim hF.1 hF.2.1 h0 hq))
  · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      slot_of_inLim (o := 960) (n := 240) hF.1 hF.2.1 h0 (by decide) hq⟩


omit [Host] in
/-- The `ProverState`'s byte `o` is region 0's byte `968 + o` (`fsz = 8`). -/
theorem ps_add (m0 : MachineData) (o : Nat) :
    proveOodLoc.ps m0 + BitVec.ofNat 64 o = Fragment.fragBase m0 + BitVec.ofNat 64 (968 + o) := by
  rw [Fragment.fragBase_add m0 (j := 968 + o) (by omega), show 968 + o - 8 = 960 + o by omega]
  exact off_add _ _ _

/-- The proof's capacity, pointer and length as an environment over the frame (region 0) loads them. -/
theorem vec_loads {env : Env} (hb0 : env.base 0 = Fragment.fragBase m0) {hv : VecHdr} {len : Nat}
    (h : ProverAsm.Statement.TranscriptTier.VecHdrAt env.mem0
      (proveOodLoc.ps m0 + BitVec.ofNat 64 ProverAsm.Statement.TranscriptTier.proofOff) hv len) :
    env.load 0 1208 8 = hv.cap ∧ env.load 0 1216 8 = hv.ptr ∧ env.load 0 1224 8 = BitVec.ofNat 64 len := by
  obtain ⟨h0, h8, h16, -⟩ := h
  rw [ps_add, ← hb0] at h0
  rw [ps_add, ← hb0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at h8
  rw [ps_add, ← hb0, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at h16
  replace h0 : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 1208) 8 hv.cap.toNat := h0
  replace h8 : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 1216) 8 hv.ptr.toNat := h8
  replace h16 : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 1224) 8 len := h16
  refine ⟨?_, ?_, ProverAsm.Transcript.X64Tier.load_of_wordAt h16⟩
  · rw [ProverAsm.Transcript.X64Tier.load_of_wordAt h0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [ProverAsm.Transcript.X64Tier.load_of_wordAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The proof's free bytes, its capacity less its length (the words at `1200(%rsp)` and `1216(%rsp)`). -/
abbrev freeS : Sym := .bin .sub .W64 (.load 0 1208 8) (.load 0 1224 8)

/-- **Fewer than 24 bytes free** (`cmpq $23, %rax; jbe`): the condition of the call of `do_reserve_and_handle`. -/
abbrev fullC : SBool := (SBool.cmp .ult .W64 freeS (.lit 23)).or (SBool.cmp .eq .W64 freeS (.lit 23))

/-- The ghosts of the append from a store: RBP and R13 as at the start. -/
abbrev σJ : List (Nat × Sym) := σW (.var Reg64.rbp.idx) (.var Reg64.r13.idx)

/-- **With room**: from a store's leaf at the append, with 24 bytes free, the cut `cW` with `PW`, the proof's old
block (region 1 in it). -/
theorem room_step (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl0 σ0 T sc))
    {S' : SState} {st' : MachineState} (hm : Match (cJ.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Host.addrOf (k + cW.i)) (hw : writesWithin S' limSt = true) (hst : StoredAt S' (g 23).toNat)
    (hok : edgeOk2 σJ cJ cW 1 S' limJ = true) (hcond : fullC.eval (cJ.envAt k g st.data) = false) :
    At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) (gOf σJ (cJ.envAt k g st.data)) st' (rl1 σ0 T sc buf cap0) := by
  obtain ⟨-, -, hF, hRt, -, hliveIn, -, -, -, -, -, -, -, -, -, -, hlive0, -⟩ := id h
  obtain ⟨_, hMid0, -, -, -, hlimbs, hdf⟩ := hA.p
  obtain ⟨_, _, p0, _, _, -, -, hps0, -⟩ := id hMid0
  have hMid := store_mid h hS8 hA hm hw hst
  obtain ⟨σ, lines, p, zcap, zp, -, hD, hps, -, hz, hfr⟩ := hMid
  have hc63 : cap0 < 2 ^ 63 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨cap, hcap, -, -, -, hc63, -⟩, hcap0, -⟩ := id h
    have hcc : cap = cap0 :=
      (Bus.X64.wordAt_of_usizeAt hcap).2.symm.trans (Bus.X64.wordAt_of_usizeAt hcap0).2
    exact hcc ▸ hc63
  have hcapN : (BitVec.ofNat 64 cap0).toNat = cap0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hb0 : (cJ.envAt k g st.data).base 0 = Fragment.fragBase m0 :=
    Env.base_eq (Fragment.region0 hA (size := 2888) rfl st.data)
  obtain ⟨hcap, hptr, hlen⟩ := vec_loads hb0 hps0.2.1.1
  replace hcap : _ = BitVec.ofNat 64 cap0 := hcap
  replace hptr : _ = buf := hptr
  have hle : proof.length ≤ cap0 := by
    have := hps0.2.1.1.2.2.2
    rwa [show (heap0 buf cap0 p0).proof.cap = BitVec.ofNat 64 cap0 from rfl, hcapN] at this
  have hlenN : (BitVec.ofNat 64 proof.length).toNat = proof.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hroom : proof.length + 24 ≤ cap0 := by
    by_contra hlt
    have : fullC.eval (cJ.envAt k g st.data) = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hcap, hlen]
      have hd : (BitVec.ofNat 64 cap0 - BitVec.ofNat 64 proof.length).toNat = cap0 - proof.length := by
        rw [BitVec.toNat_sub, hlenN, hcapN]
        omega
      rcases Nat.lt_or_ge (BitVec.ofNat 64 cap0 - BitVec.ofNat 64 proof.length).toNat 23 with h | h
      · rw [Bool.or_eq_true]
        exact .inl (decide_eq_true h)
      · have : BitVec.ofNat 64 cap0 - BitVec.ofNat 64 proof.length = 23#64 :=
          BitVec.eq_of_toNat_eq (by rw [hd]; simp only [BitVec.toNat_ofNat]; omega)
        simp [this]
    rw [hcond] at this
    exact absurd this (by decide)
  -- the proof's block: live, mapped, off the frame
  have hbl := hps.2.1.2.1 (buf, 1 * cap0) (by
    show _ ∈ VecHdr.block ⟨BitVec.ofNat 64 cap0, buf⟩ 1
    have hne : BitVec.ofNat 64 cap0 ≠ 0 := fun h0 => by
      have := congrArg BitVec.toNat h0
      rw [hcapN] at this
      simp at this
      omega
    simp only [VecHdr.block, hne, ↓reduceIte, hcapN, List.mem_singleton])
  rw [Nat.one_mul] at hbl
  have hnwB : NoWrap buf cap0 := hbl.2.2
  have hapB : Apart buf cap0 (Fragment.fragBase m0) 2896 := hF.stackOffLive _ hlive0
  have hslotN : (buf + BitVec.ofNat 64 proof.length).toNat = buf.toNat + proof.length :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwB; omega)
  have hapS : Apart (buf + BitVec.ofNat 64 proof.length) 24 (Fragment.fragBase m0) 2896 :=
    ProverAsm.Commit.X64.Apart.sub hapB (by omega) (by omega)
  have h27 : gOf σJ (cJ.envAt k g st.data) 27 = buf + BitVec.ofNat 64 proof.length := by
    show BinOp.apply .add .W64 ((cJ.envAt k g st.data).load 0 1216 8) ((cJ.envAt k g st.data).load 0 1224 8) = _
    rw [hptr, hlen]
    rfl
  have h24 : gOf σJ (cJ.envAt k g st.data) 24 = BitVec.ofNat 64 proof.length := hlen
  have h17 : gOf σJ (cJ.envAt k g st.data) 17 = Fragment.fragBase m0 := by
    show g 17 = _
    exact Fragment.base17 hA
  have hfr1 : Fresh2 m0 st'.data (OutO S σ0 pool wp T sc buf cap0 m0) cW (gOf σJ (cJ.envAt k g st.data)) 1 := by
    intro r hr b n hb
    have hr1 : r = 1 := by
      by_contra hne
      rw [Cut.regions_get, List.getElem?_eq_none (by simp [cW, rsF]; omega)] at hb
      cases hb
    subst hr1
    have hb' : some (gOf σJ (cJ.envAt k g st.data) 27, 24) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h27]
    refine ⟨fun i hi => ?_, by unfold NoWrap at hnwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_,
      fun hn => absurd (by decide) hn, fun _ i hi => .inl ⟨.inr ?_, ?_⟩⟩
    · rw [addr_add]
      exact hbl.2.1 _ (by omega)
    · have hr2 : r2 = 0 := by
        by_contra hne2
        rw [Cut.regions_get, List.getElem?_eq_none (by simp [cW, rsF]; omega)] at hb2
        cases hb2
      subst hr2
      have hb2' : some (gOf σJ (cJ.envAt k g st.data) 17, 2896) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      rw [h17]
      exact hapS
    · rw [addr_add]
      exact ProverAsm.Transcript.X64Tier.inRange_add _ (by omega)
    · rintro ⟨r, hr, hin⟩
      rw [oodRegions, List.mem_singleton] at hr
      subst hr
      exact ProverAsm.Transcript.X64Tier.not_inRange_of_apart hapS (by unfold NoWrap at hnwB ⊢; omega)
        (hF.noWrap) hi hin
  have hb0' : (cW.envAt k (gOf σJ (cJ.envAt k g st.data)) st'.data).base 0 = Fragment.fragBase m0 := h17
  obtain ⟨-, hptr', -⟩ := vec_loads hb0' hps.2.1.1
  refine (cut_relax hA fun _ h0 => .inl h0).next (B := cW) hm hpc (σ := σJ) (p := 1) (lim := limJ) hok hfr1 (fun q hq => ?_)
    (fun q hq => absurd hq List.not_mem_nil)
    (fun a h => .inl (covered_all (fun _ _ => rfl)
      (by decide +kernel : (cJ.dirty ++ limJ).all (covered σJ [] cJ cW) = true) (h.resolve_right id)))
    ⟨σ, lines, p, zcap, zp, ⟨BitVec.ofNat 64 cap0, buf⟩, ⟨hD.freed_mono fun _ h => absurd h List.not_mem_nil, hps,
      by rw [hcapN]; exact hroom, ⟨.inl (by rw [hcapN]), fun hne => absurd (by rw [hcapN]) hne⟩, ?_,
      fun q hq hr => (reads_late_off h hr).2.2
        ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))),
          by rwa [hcapN] at hq⟩, hz, hfr⟩, h24, h27,
      ?_, ?_, hlimbs, hm.df.trans hdf⟩
  · simp only [cW, List.mem_singleton] at hq
    subst hq
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hptr']
    show buf + gOf σJ (cJ.envAt k g st.data) 24 = gOf σJ (cJ.envAt k g st.data) 27 + BitVec.ofInt 64 0
    rw [h24, h27, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- the proof's block: apart from the point's, a byte of the old block
    have hzl := hfr.2.1
    have hzne : (BitVec.ofNat 64 zp, 24 * zcap) ≠ (buf, cap0) := fun he => hfr.2.2 (he ▸ hlive0)
    have hap : Apart (BitVec.ofNat 64 zp) (24 * zcap) buf cap0 :=
      @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hD.1.2.1.2.1 _ hzl _ hbl.1 hzne
    rw [hcapN]
    exact fun q hq => ⟨fun hz' => Fragment.not_apart (hD.1.2.1.2.2 _ hzl).2.1 hnwB hz' hq hap, .inr (.inr hq)⟩
  · show g Reg64.rbp.idx = _
    rw [hA.fixed.regs .rbp]
    exact hliveIn.1
  · show g Reg64.r13.idx = _
    rw [hA.fixed.regs .r13]
    exact hliveIn.2


/-- **The facts of `do_reserve_and_handle`'s call leaf** `S'` of a store: the value stored for the count (ghost
23), the writes, the call's edge check, the arguments (the proof's `RawVecInner`, its length, `24`), the condition
(fewer than 24 bytes free). -/
def ResLeaf (env : Env) (c : Nat) (S' : SState) : Prop :=
  StoredAt S' c ∧ writesWithin S' limSt = true ∧ callOk2 [] [] [] cJ cR 1 S' limJ [(0, 1208, 1224)] [] = true ∧
    writesWithin S' limJ = true ∧ S'.reg .rdi = some (.ptr 0 1208) ∧ S'.reg .rsi = some (.load 0 1224 8) ∧
    S'.reg .rdx = some (.lit 24) ∧ S'.reg .rsp = some (.ptr 0 0) ∧ fullC.eval env = true

/-- **From the join to `do_reserve_and_handle`'s call or the append**: with a lane past the state the run stops
(`slice_index_fail`); else the value is stored at lane `4 c` for the count `c < 4`, then with fewer than 24 bytes
free the call of `do_reserve_and_handle` (`hRes`, at a leaf with `ResLeaf`), else the append (`room_step`). -/
theorem cJ_step (hp : Placed code k)
    (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cJ
      (PJ rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g st (rl0 σ0 T sc))
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (hRes : ∀ (S' : SState) (st1 : MachineState), ResLeaf (cJ.envAt k g st.data) (g 23).toNat S' →
      Match (cJ.envAt k g st.data) S' st1.data →
      st1.pc = Kraken.Labels.label! ProverAsm.Statement.TranscriptTier.reserveSym →
      retOf st1.data = Host.addrOf (k + 7231) → Eventually (step1 Host.exe) R st1)
    (hW : ∀ g' st', At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) cW
      (PW rt S σ0 T pool wp cell sc sponge proof buf cap0 stack m0) g' st' (rl1 σ0 T sc buf cap0) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hrs : cJ.rs[0]? = some (17, 2896) := rfl
  obtain ⟨_, -, -, hc4, -, -, -⟩ := hA.p
  have hsh := ProverAsm.Transcript.X64Tier.shl_two hc4
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wJ ⟨trivial, trivial, trivial⟩
    ⟨fun s hl => (stop_leaf hp hA hrs hl.1 wJ_regs.1 (by decide) hl.2.2).mono fun _ h => hR _ h,
      fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrdi : s.data.regs.get64 .rdi = (Sym.lit (4 * (g 23).toNat)).eval (cJ.envAt k g st.data) := by
    rw [hm.regs .rdi _ wJ_regs.2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
    exact hsh.2
  have hm' : Match (cJ.envAt k g st.data) (storeS (g 23).toNat) s.data := hm.withReg hrdi
  obtain ⟨⟨s00, s01⟩, ⟨s10, s11⟩, ⟨s20, s21⟩, ⟨s30, s31⟩⟩ := wJ_stored
  obtain ⟨⟨w00, w01⟩, ⟨w10, w11⟩, ⟨w20, w21⟩, ⟨w30, w31⟩⟩ := wJ_writes
  obtain ⟨⟨r0, l0⟩, ⟨r1, l1⟩, ⟨r2, l2⟩, ⟨r3, l3⟩, -⟩ := wJ_res_ok
  obtain ⟨⟨a0, b0, c0', d0⟩, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩⟩ := wJ_res_regs
  obtain ⟨e0, e1, e2, e3, -⟩ := wJ_app_ok
  generalize hc : (g 23).toNat = cc at hm' hc4 hRes
  match cc, hc4 with
  | 0, _ =>
    exact walk_then hp wJ0 hA.wf ⟨rfl, trivial, trivial⟩ hpc hm'
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => hRes _ st1 ⟨s00, w00, r0, l0, a0, b0, c0', d0, hc1.1⟩ hm1 hpc1.1 hpc1.2,
        fun st1 ⟨hm1, hc1, hpc1⟩ => hW _ _ (room_step h hS8 hA hm1 hpc1 w01 (hc ▸ s01) e0 hc1.1), trivial⟩
  | 1, _ =>
    exact walk_then hp wJ1 hA.wf ⟨rfl, trivial, trivial⟩ hpc hm'
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => hRes _ st1 ⟨s10, w10, r1, l1, a1, b1, c1, d1, hc1.1⟩ hm1 hpc1.1 hpc1.2,
        fun st1 ⟨hm1, hc1, hpc1⟩ => hW _ _ (room_step h hS8 hA hm1 hpc1 w11 (hc ▸ s11) e1 hc1.1), trivial⟩
  | 2, _ =>
    exact walk_then hp wJ2 hA.wf ⟨rfl, trivial, trivial⟩ hpc hm'
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => hRes _ st1 ⟨s20, w20, r2, l2, a2, b2, c2, d2, hc1.1⟩ hm1 hpc1.1 hpc1.2,
        fun st1 ⟨hm1, hc1, hpc1⟩ => hW _ _ (room_step h hS8 hA hm1 hpc1 w21 (hc ▸ s21) e2 hc1.1), trivial⟩
  | 3, _ =>
    exact walk_then hp wJ3 hA.wf ⟨rfl, trivial, trivial⟩ hpc hm'
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => hRes _ st1 ⟨s30, w30, r3, l3, a3, b3, c3, d3, hc1.1⟩ hm1 hpc1.1 hpc1.2,
        fun st1 ⟨hm1, hc1, hpc1⟩ => hW _ _ (room_step h hS8 hA hm1 hpc1 w31 (hc ▸ s31) e3 hc1.1), trivial⟩

end

end

end ProverAsm.Commit.X64.Ood
