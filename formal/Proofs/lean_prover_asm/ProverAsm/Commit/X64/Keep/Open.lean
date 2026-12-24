module

public import ProverAsm.Commit.X64.Keep.Run
public import ProverAsm.Commit.X64.Keep.Closure
public import ProverAsm.Commit.X64.Keep.Rows
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Commit.X64.Keep.MerkleModel

/-!
# The Merkle sink's calls match their steps (`KeepOpen`'s `ClosureMatchesSteps`)

`keepClosure_matches`: every call of `commit_keeping`'s sink closure from the sink's precondition for the Merkle
job at the pins `pin` (`keepJob`, its bytes `keepJ`, its heap `merkleHeap`) runs to its postcondition of the
one-block claim's steps, or stops (`closure_run`, one segment a call: `closureMatches_of_run`). The facts
`closure_run` takes beyond the sink's precondition come from the pins' entry and the Merkle context:

- the closure's environment word, the builder's address, mapped and not wrapping: a table of the job's
  invariant (`envTab`, `keepTabs`);
- `absorb`'s precondition at the tail jump (`apreW_of_call`): the invariant with `absorb`'s tables, the
  `call_mut` slot's bytes the start's (`CommitPre`'s `ClaimOnceVtableAt`), the builder's leaf hasher `new`'s
  (`leafOk_builder0`), the block's rows within `2^63` bytes (`keepLog_le_18`);
- the builder's layout and regions (`layout_of_pin`), the model's flags in the gap (`flags_of_pin`), the
  block's rows the model's (`rowsOf_blockRows_commit`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A cache budget fits two rows or more. -/
theorem planFit_pos (w r : Nat) : 1 ≤ planFit w r := by
  unfold planFit
  exact le_log2_of_pow_le (Nat.le_max_right _ _)

/-- **The block log is at most `18`** from `2^12` rows on: the deep pass starts strictly inside the layers, and the
block log is at most a cache budget's rows (`planFit 2^18`, `planFit 2^17`). -/
theorem chosenLog_le {T N r ρ : Nat} (hN : 12 ≤ N) (hρ1 : 1 ≤ ρ) (hρ : ρ < N) : chosenLog T N r ρ ≤ 18 := by
  have h17 := planFit_lt (w := 2 ^ 17) (rw := r) (by omega)
  have h18 := planFit_lt (w := 2 ^ 18) (rw := r) (le_refl _)
  have p17 := planFit_pos (2 ^ 17) r
  have p18 := planFit_pos (2 ^ 18) r
  have hpar : planParLog T N ≤ N - 8 := by
    unfold planParLog; simp only [hN, ↓reduceIte]; exact Nat.min_le_right _ _
  unfold chosenLog planDeepStart
  dsimp only
  generalize planFit (2 ^ 17) r = f17 at *
  generalize planFit (2 ^ 18) r = f18 at *
  generalize planParLog T N = pl at *
  have hdeep : (if N - ρ ≤ f18 then f18 else f17) ≤ 18 ∧ 1 ≤ (if N - ρ ≤ f18 then f18 else f17) := by
    split <;> omega
  generalize (if N - ρ ≤ f18 then f18 else f17) = dp at *
  have hc : 0 < max (max (N - dp) pl) ρ ∧ max (max (N - dp) pl) ρ < N := by omega
  simp only [hc, and_self, ↓reduceIte]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat}

/-- **The block log is at most `18`** at `commit_keeping`'s start: `chosenLog_le` from `2^12` rows on, the rows' log
below. -/
theorem keepLog_le_18 (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : keepLog T m0 ≤ 18 := by
  obtain ⟨hLρ, -, hρ1, -, -, -, -⟩ := plan_vals h
  have h6 : 6 < proveCommitLoc.logN m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlr : logRowsOf m0 = proveCommitLoc.logN m0 - 6 := rfl
  rcases Nat.lt_or_ge (codeLogOf m0) 12 with h12 | h12
  · exact Nat.le_trans keepLog_le (by omega)
  · exact chosenLog_le h12 hρ1 (by omega)

/-- The lanes `new` takes are the message's: `nLanesOf` is `msg`'s length over `2^(logN - 6)`. -/
theorem nLanes_eq (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    nLanesOf m0 = msg.toArray.size >>> (proveCommitLoc.logN m0 - 6) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlen, -⟩ := h
  rw [nLanesOf, hlen, List.size_toArray, Nat.shiftRight_eq_div_pow]

/-- **`new`'s leaf hasher is one `absorb` takes** (`LeafOk`): rows of `8 · rwOf m0` bytes, `8 ≤ rwOf m0 ≤ 64`, an
image of at most `512` bytes, not empty. -/
theorem leafOk_builder0 (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    LeafOk (builder0 lanes m0).leaves := by
  obtain ⟨-, -, -, h8, h64, -, -⟩ := plan_vals h
  refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · show 0 < 8 * rwOf m0
    omega
  · show 0 < 8 * 64 - (8 * 64 - 8 * nLanesOf m0) / LeanVM.Protocol.KeccakHash.rate * LeanVM.Protocol.KeccakHash.rate
    rw [show LeanVM.Protocol.KeccakHash.rate = 136 from rfl]
    generalize 8 * nLanesOf m0 = y
    omega
  · show 8 * 64 - (8 * 64 - 8 * nLanesOf m0) / LeanVM.Protocol.KeccakHash.rate * LeanVM.Protocol.KeccakHash.rate ≤
      ProverAsm.Statement.Keccak.stageTileBytes
    exact Nat.le_trans (Nat.sub_le _ _) (by decide)
  · show ProverAsm.Statement.Keccak.stageTileBytes * (8 * rwOf m0) < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 h64)) (by decide)

/-- A byte of the builder's own memory or of its regions with `absorb`'s tables is the Merkle job's (`keepJ`). -/
theorem keepJ_of {pin : JPins} {q : BitVec 64}
    (h : InRange (frameAt m0 1344) mbBytes q ∨ MerkleOwn (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0)
      (2 ^ codeLogOf m0) (builder0 lanes m0).cut (absorbTabs (slotBytes m0.dmem)) q) :
    keepJ m0 lanes pin q := by
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := OnceInit.off_of_inRange h
    exact merkleJ_hdr ⟨i, hi, rfl⟩
  · rcases h with h | h | h | h | ⟨t, ht, hq⟩
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr ⟨t, List.mem_append_left _ ht, hq⟩))))

/-- **A call of the Merkle sink runs to its return** in the sink's postcondition of its one-block claim's steps,
or stops: `closure_run` at the pins `pin` (the builder at `1344(%rsp)`, the model's flags at a gap `a`), its facts
from `commit_keeping`'s start `h`, the pins' entry `hps`, the Merkle context `hcx` and the call's precondition:
the return address mapped (`StackOk`), the environment word the builder's address (`envTab`, a table of the
invariant), `absorb`'s precondition at the tail jump (`apreW_of_call`), the block's rows the model's
(`rowsOf_blockRows_commit`), aligned (`MerkleFits`). `OnceLock::initialize`'s contract comes from its code and its
closure's (`once_init_spec`), `Once::call`'s contract and `calloc`'s. -/
theorem keepCall_run (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {pin : JPins} {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} (hg : FlagsGap cx.G0 d.dmem a)
    {kc ka ki kq : Nat} (hpc : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kq)
    {Ss So Sl Sh Sm Sc : Nat} (hcall : OnceCallSpec rt (So + Once.closureFrame)) (hcal : CallocSpec rt So)
    (hSo : OnceInit.initStack So + Absorb.fsz ≤ Ss) (hleaf : LeafHashSpec Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hhm : HashManySpec Sh) (hSh : hashManyStack Sh + Absorb.fsz ≤ Ss)
    (hmc : MemcpySpec Sm) (hSm : Sm + Absorb.fsz ≤ Ss) (hcomp : CompleteSpec Sc lanes)
    (hSc : Sc + Absorb.fsz ≤ Ss) {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Sink.SinkCallPost rt Ss σ (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
        (merkleHeap (frameAt m0 1344))
        (runSteps (Ctx.mStepsL (MerkleInst.cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0)
          (2 ^ codeLogOf m0) (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) fun _ => a) 0
          (blockClaim (first / 2 ^ cx.sh.b))) (m.dmem, MerkleInst.l0 (blockClaim (first / 2 ^ cx.sh.b)))).1
        m st.data) ⟨m, (keepSink m0).entry⟩ := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, hPre, -, hfit, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH,
    -, hHS⟩ := id hpre
  have hc : SinkCallAt rt Ss (keepSink m0) (keepJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) σ first xs m :=
    ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩
  have hL := layout_of_pin h hS hps
  have hups := ups_of_pin hps
  -- the return address
  have hrm : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ by
    have h1 := hrt.1.2.2 (Ss + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at h1
  -- the environment word: a table of the invariant, the builder's address
  have hrdi' : reg m .rdi = (envTab m0).1 := hrdi
  have henv : BytesAt m.dmem (envTab m0).1 (envTab m0).2 :=
    hInv.2.2.2.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hdm : Mapped m.dmem (reg m .rdi) 8 := fun i hi ↦ by
    rw [hrdi', henv i (by rw [envTab_length]; exact hi)]; rfl
  have hdnw : NoWrap (reg m .rdi) 8 := by
    have := hInv.2.2.2.2.1 ((envTab m0).1, (envTab m0).2.length) (by
      rw [merkleRegions_append]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))
    rwa [envTab_length, ← hrdi'] at this
  have hw : word m.dmem (reg m .rdi) = frameAt m0 1344 := by
    rw [hrdi']
    refine word_of_bytes fun i hi ↦ ?_
    rw [henv i (by rw [envTab_length]; exact hi)]
    simp [envTab]
  -- the block's rows: `2^b` rows of `rwOf m0` words, aligned
  obtain ⟨-, h57, hρ1, h8, h64, -, -⟩ := plan_vals h
  have hb18 := keepLog_le_18 h
  have hxs : xs = keepBlk T m0 msg first := hPre.1
  have hlenx : xs.length = 2 ^ keepLog T m0 * rwOf m0 := by rw [hxs]; simp [keepBlk, blockRows]
  have hrowsW : mbRows (frameAt m0 1344) m.dmem = 8 * rwOf m0 := Absorb.usizeAt_wordOf hInv.2.1.leaves.1
  have hkb : k = keepLog T m0 := by
    have e := hfit.1
    rw [hlenx, hrowsW] at e
    have hp : 2 ^ keepLog T m0 = 2 ^ k := Nat.eq_of_mul_eq_mul_right (show 0 < 8 * rwOf m0 by omega) (by
      rw [← e, Nat.mul_left_comm])
    exact (Nat.pow_right_injective (le_refl 2) hp).symm
  subst hkb
  have hdvd : 2 ^ cx.sh.b ∣ first := hcx.hb ▸ hfit.2.1
  have hfirstN : first + 2 ^ keepLog T m0 ≤ 2 ^ codeLogOf m0 := by
    have := hfit.2.2.1; rwa [Absorb.MerkleInv.leaves hInv] at this
  have hxs63 : 8 * xs.length < 2 ^ 63 := by
    rw [hlenx]
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb18) h64))
      (by decide)
  have hxs0 : 0 < xs.length := by rw [hlenx]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  -- the nodes' buffer below `2^63` bytes
  have hNB : 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut - 1) < 2 ^ 63 := by
    have h1 : (2 * 2 ^ codeLogOf m0) >>> (builder0 lanes m0).cut ≤ 2 ^ 58 :=
      Nat.le_trans (Nat.shiftRight_le _ _) (by
        rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 (Nat.sub_le_sub_right h1 1)) (by decide)
  -- the tables' alignment and the `call_mut` slot, from the start
  obtain ⟨-, -, -, -, -, -, hT, -, hvt0, -⟩ := id h
  have halign : ∀ t ∈ absorbTables,
      (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0 := fun t ht ↦ by
    rcases absorb_rc_or ht with rfl | hc
    · rw [show ProverAsm.Statement.tableAlign ProverAsm.Statement.Keccak.rcLabel = 1 by decide, Nat.mod_one]
    · exact (hT t hc).1.2
  have hvt : BytesAt m.dmem claimOnceSlot.1 (slotBytes m0.dmem) → ClaimOnceVtableAt m.dmem := fun hb ↦
    ⟨hvt0.1.of_agree fun i hi ↦ by
      have e := hb i (by rw [slotBytes_length]; exact hi)
      simp only [slotBytes, List.getElem_map, List.getElem_range] at e
      have hs : (m0.dmem.get? (claimOnceSlot.1 + BitVec.ofNat 64 i)).isSome := hvt0.1.1 i hi
      cases hx : m0.dmem.get? (claimOnceSlot.1 + BitVec.ofNat 64 i) with
      | none => rw [hx] at hs; cases hs
      | some v => rw [hx] at e; exact e.trans hx.symm, hvt0.2⟩
  have hInvA := MerkleInv.of_sublist (tabs := keepTabs m0)
    (List.sublist_append_left (absorbTabs (slotBytes m0.dmem)) [envTab m0]) hInv
  refine closure_run hpc hkc hpa rfl ((Nat.le_add_left _ _).trans hSo)
    (OnceInit.once_init_spec hpi hcall (Once.closure_spec hpq hcal)) hSo hleaf hSl hhm hSh hmc hSm
    (hcx.hl ▸ hcomp) hSc hcx.hπ hpre hrm hrt.1.2.1 hdm hdnw hw (ups := pin.ups) fun d0 x hR hβ ↦ ?_
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hxl : x.1.leaves = (builder0 lanes m0).leaves := hrun.inv.leaves.trans hcx.hlh
  have hcut : x.1.cut = (builder0 lanes m0).cut := hrun.inv.cut.trans hcx.hc
  refine ⟨fun m1 ht ↦ ⟨?_, ?_⟩, hL, flags_of_pin hps hg, ?_, hdvd, ?_, hups.2,
    hrun.inv.cut ▸ cx.sh.c_le_b, hrun.inv.cut ▸ cx.sh.c_le⟩
  · exact apreW_of_call hc ht (ht.2.2.1.trans hw) hL hInvA hR hcx.hlh (leafOk_builder0 h) (slotBytes_length _)
      hvt halign hups.1 hups.2 (fun j u _ ↦ units_lt_of_run hrun j u) (fun q hq ↦ keepJ_of hq) hNB
      (fun ho ↦ mem_merkleHeap ho) (Nat.le_trans (Nat.le_add_right _ _) hfirstN) hxs0 hxs63
  · have hp1 : reg m1 .rdi = frameAt m0 1344 := ht.2.2.1.trans hw
    rintro q (hq | hq | ⟨r, hr, hin⟩)
    · exact keepJ_of (.inl hq)
    · exact merkleJ_builder hq
    · rw [hp1, builderRegions_eq hR.1.numLeaves_eq hR.1.cut_eq hups.1 hups.2] at hr
      have hr' : r ∈ merkleRegions (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 lanes m0).cut [] := by
        simpa using List.mem_of_mem_tail hr
      rcases merkleRegions_own hr' hin with h1 | h1
      · exact keepJ_of (.inl h1)
      · rcases h1 with h1 | h1 | h1 | h1 | ⟨t, ht, -⟩
        · exact keepJ_of (.inr (.inl h1))
        · exact keepJ_of (.inr (.inr (.inl h1)))
        · exact keepJ_of (.inr (.inr (.inr (.inl h1))))
        · exact keepJ_of (.inr (.inr (.inr (.inr (.inl h1)))))
        · exact absurd ht List.not_mem_nil
  · rintro q (hq | hq)
    · exact (hInv.1 q hq).2.2.2
    · obtain ⟨i, hi, rfl⟩ := hdr_of_hdrW' hq
      exact MerkleInv.mapped_hdr hInv i hi
  · -- the rows: `transform`'s block is the model's
    obtain ⟨β, hβf⟩ := hdvd
    have hb : cx.sh.b = keepLog T m0 := hcx.hb
    rw [hcx.hrows, hxl, hxs, hβf, hb, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    rw [hb] at hβf
    have hκ : codeLogOf m0 = (proveCommitLoc.logN m0 - 6) + proveCommitLoc.rate m0 := rfl
    have hβ1 : (β + 1) * 2 ^ keepLog T m0 ≤ 2 ^ codeLogOf m0 := by
      rw [Nat.succ_mul, Nat.mul_comm]; rw [hβf] at hfirstN; exact hfirstN
    show keepRows msg m0 (keepLog T m0) β = rowsOf (8 * rwOf m0) (blockRows (codeLogOf m0) (proveCommitLoc.rate m0)
      (rwOf m0) (keepLog T m0) (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)))
      (2 ^ keepLog T m0 * β))
    rw [Nat.mul_comm (2 ^ keepLog T m0) β, hκ, Nat.add_sub_cancel]
    rw [hκ] at hβ1
    have hrw0 : 0 < ProverAsm.Model.Merkle.rowWordsOf (msg.toArray.size >>> (proveCommitLoc.logN m0 - 6)) := by
      rw [← nLanes_eq h]; exact Nat.lt_of_lt_of_le (by decide) h8
    unfold keepRows
    rw [rwOf, nLanes_eq h]
    exact (rowsOf_blockRows_commit msg _ _ _ _ _ β (by omega) hrw0 hβ1).symm

/-- **What `commit_keeping`'s proof leaves open, but a gap for the flags and the windows' realization**
(`KeepOpen`): the Merkle sink's calls match their steps (`keepCall_run`, one segment a call), given the code
placed, the callees' contracts each with its stack below `absorb`'s frame, a gap of unmapped bytes for the
model's flags at each pins' entry (`hgap`, user decision 11) and the sink's code realizing its claims' steps on
each window (`hreal`, decision 10's `SinkStepsRealized`). -/
theorem keepOpen_of (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {kc ka ki kq : Nat} (hpc : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpq : Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kq)
    {Ss So Sl Sh Sm Sc : Nat} (hcall : OnceCallSpec rt (So + Once.closureFrame)) (hcal : CallocSpec rt So)
    (hSo : OnceInit.initStack So + Absorb.fsz ≤ Ss) (hleaf : LeafHashSpec Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hhm : HashManySpec Sh) (hSh : hashManyStack Sh + Absorb.fsz ≤ Ss)
    (hmc : MemcpySpec Sm) (hSm : Sm + Absorb.fsz ≤ Ss) (hcomp : CompleteSpec Sc lanes)
    (hSc : Sc + Absorb.fsz ≤ Ss)
    (hgap : ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
      ∃ a, FlagsGap cx.G0 d.dmem a)
    (hreal : ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
      ∀ a, FlagsGap cx.G0 d.dmem a → ∀ w, 0 < w → w ≤ 2 ^ pin.b →
        WinRealized rt Ss T sc m0 msg cx pin (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
          (merkleHeap (frameAt m0 1344)) (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
          (keepArena σ0 T sc lanes m0 pin) a w) :
    KeepOpen rt Ss lanes σ0 T pool wp cell sc msg m0 :=
  fun pin σ d hps cx hcx ↦ ⟨hgap pin σ d hps cx hcx, fun a hg ↦
    ⟨closureMatches_of_run fun _ _ _ _ _ hp _ ↦ keepCall_run h hS hps hcx hg hpc hkc hpa hpi hpq hcall hcal hSo
      hleaf hSl hhm hSh hmc hSm hcomp hSc hp, hreal pin σ d hps cx hcx a hg⟩⟩

end

end

#guard_axioms keepLog_le_18
#guard_axioms leafOk_builder0
#guard_axioms keepCall_run
#guard_axioms keepOpen_of

end ProverAsm.Commit.X64.Keep
