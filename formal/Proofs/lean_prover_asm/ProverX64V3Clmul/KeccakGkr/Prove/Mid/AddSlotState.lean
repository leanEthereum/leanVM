module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddSlotPre
public import NativeRustcProverX64.Transcript.Proof.ObserveInv
public import ProverAsm.Commit.X64.StandardWords

/-!
# `add_scalar`'s slot: the sponge after the store (x86-64)

From `.LBB220_291` at the count `n` (`c1610k n`), the walks store the reduced scalar (`cA 0`,
`cA 1`, `c2A`) and its tag at lane `4 n` of the sponge's state and increment its count
(`stored`), and `c_0`, `c_1` at code `416`:

- `cvM_eq`: the scalar is the model's committed value (`reduce_accM`);
- `fsAt_storedR`: the state after the store is the sponge that `observe`d it;
- `observed_preAbs`: `observe` of `preAbs`'s sponge is `observe` of the sponge;
- `slot_state`: the accumulators' facts (`PAcc`) on the observed sponge after the walk.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (observed StateBytes stateSize)
open NativeRustcProverX64.Transcript.Observe (stored stored_bytes absorbBytes_room stateBytes_absorb
  getD_memByte)
open NativeProver.Transcript (length_stateBytes length_toBytes)

/-! ## The model -/

public section

/-- `preAbs` of `preAbs`'s sponge is `preAbs`'s: nothing waits after `duplex`. -/
theorem preAbs_preAbs (sp : Sponge) : preAbs (preAbs sp) = preAbs sp := by
  unfold preAbs
  by_cases h : sp.pending.length = 4
  · simp [h, duplexed_pending]
  · simp only [h, ↓reduceIte]

/-- **`observe` of `preAbs`'s sponge** is `observe` of the sponge. -/
theorem observed_preAbs (sp : Sponge) (x : LeanVM.Parameters.E) :
    observed (preAbs sp) x = observed sp x := by
  rw [observed_eq, observed_eq, preAbs_preAbs]

/-- An element's bytes: its limbs', `y^0` first. -/
theorem toE_bytes (f : F192) {t : Nat} (ht : t < 8) :
    f.toE.toBytes.getD t 0 = Sym.byteOf f.c0 t ∧ f.toE.toBytes.getD (8 + t) 0 = Sym.byteOf f.c1 t ∧
      f.toE.toBytes.getD (16 + t) 0 = Sym.byteOf f.c2 t := by
  have e : f.toE.toBytes = (List.range 8).map (Sym.byteOf f.c0) ++ (List.range 8).map (Sym.byteOf f.c1) ++
      (List.range 8).map (Sym.byteOf f.c2) := by
    show LeanVM.Parameters.K.toBytes (kOf f.c0) ++ LeanVM.Parameters.K.toBytes (kOf f.c1) ++
      LeanVM.Parameters.K.toBytes (kOf f.c2) = _
    rw [ProverAsm.Commit.X64.Standard.toBytes_kOf, ProverAsm.Commit.X64.Standard.toBytes_kOf,
      ProverAsm.Commit.X64.Standard.toBytes_kOf]
  rw [e]
  interval_cases t <;> exact ⟨rfl, rfl, rfl⟩

end

/-! ## The scalar -/

public section

variable [Kraken.Labels]

/-- **The reduced scalar is the committed value**: with the accumulators' XOR `accM c` in the
ghosts `116` to `121` and `sums`' `2 n` entries. -/
theorem cvM_eq {c : Call} {env : Env} (hacc : accOf env.vars = accM c)
    (hs : (atM c).sums.size = 2 * nM c) :
    cvM c = (⟨(cA 0).eval env, (cA 1).eval env, c2A.eval env⟩ : F192).toE := by
  rw [← reduce_accM c hs, ← hacc, reduce_accOf, eval_cA env (by decide), eval_cA env (by decide),
    eval_c2A]

/-- **The state after the scalar's store**: the walk stored the limbs `x0`, `x1`, `x2` and the tag
at lane `4 n` of the state at region `r` and incremented its count (`stored`): the sponge that
`observe`d the scalar. -/
theorem fsAt_storedR {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hsz : stateSize ≤ sz) {s : Sponge} {x : LeanVM.Parameters.E} {n : Nat}
    (hfs : FsAt env.mem0 b s) (hc : s.pending.length = n) (hc4 : n < 4) {x0 x1 x2 : Sym}
    (hfw : ∀ j < 240, findWrite r j S.mem =
      stored (.bin .add .W64 (.load r 232 8) (.lit 1)) x0 x1 x2 n j)
    (h0 : ∀ t < 8, Sym.byteOf (x0.eval env) t = x.toBytes.getD t 0)
    (h1 : ∀ t < 8, Sym.byteOf (x1.eval env) t = x.toBytes.getD (8 + t) 0)
    (h2 : ∀ t < 8, Sym.byteOf (x2.eval env) t = x.toBytes.getD (16 + t) 0) :
    FsAt m.dmem b (observed s x) := by
  have hSS : stateSize = 240 := rfl
  obtain ⟨B, hB, hat⟩ := hfs
  have hbase : env.base r = b := Env.base_eq hb
  have hBl := length_stateBytes hB
  have hmem : ∀ j < 240, (m.dmem.get? (b + BitVec.ofNat 64 j)).getD 0 =
      ((stored (.bin .add .W64 (.load r 232 8) (.lit 1)) x0 x1 x2 n j).map
        fun vt => Sym.byteOf (vt.1.eval env) vt.2).getD (B.getD j 0) := fun j hj ↦ by
    rw [hm.mem r b sz hb j (by omega), getD_memByte, hfw j hj, hat j (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  have hcount : (Sym.bin .add .W64 (.load r 232 8) (.lit 1)).eval env =
      (n + 1).toUInt64.toBitVec := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [load_count (s := s) (by rw [hbase]; exact ⟨B, hB, hat⟩), hc]
    show BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1)
    rw [BitVec.ofNat_add]
  refine ⟨bytesOf m.dmem b 240, ?_,
    NativeRustcX64.Hasher.bytesAt_bytesOf fun i hi =>
      hm.kept_ro hwf _ (hwf.mapped r b sz hb i (by omega))⟩
  rw [stored_bytes hBl (length_toBytes x) hc4 hmem hcount h0 h1 h2,
    ← absorbBytes_room _ _ (by omega), ← hc]
  exact stateBytes_absorb hB x dsObserve

end

/-! ## After the store -/

public section

variable [Host] {k : Nat} {c : Call}

/-- The walks' writes from `.LBB220_291`: the frame below the first claim's `mu`, the state. -/
@[expose] def limSlot : List (Nat × Nat × Nat) := [(0, 8, 1576), (3, 0, 240)]

/-- **After the store**: from `c1610k n` (the count `n`), a leaf whose writes stay in `limSlot`
and store the reduced scalar (`stored`): the accumulators' facts on the observed sponge. -/
theorem slot_state (he : Entry c) {n : Nat} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH (c1610k n) (P1610 c) g st)
    (hn : (preAbs (sp1 c)).pending.length = n) {S : SState}
    (hm : Match ((c1610k n).envAt k g st.data) S st1.data)
    (hfw : ∀ j < 240, findWrite 3 j S.mem = stored cntA (cA 0) (cA 1) c2A n j)
    (hW : writesWithin S limSlot = true) :
    PAcc c (observed (sp1 c) (cvM c)) g st1.data := by
  have hA' := at2_ofT hA rfl
  have hP := hA.p
  let env := (c1610k n).envAt k g st.data
  have hb0 := region0 hA' rfl
  have h3 := base3 hA' tabRs_pre rfl
  obtain ⟨h1, h2, h3', h4, hn', hS⟩ := he.rsp_toNat
  have hnw3 := he.apart3.2.1
  unfold NoWrap at hnw3
  have hcv := cvM_eq (env := env) hP.pa.acc hP.pa.ai.sumsLen.1
  have hfs1 : FsAt st1.data.dmem (reg c.m0 .rdx) (observed (sp1 c) (cvM c)) := by
    rw [← observed_preAbs]
    refine fsAt_storedR hm hA.wf h3 (by decide) hP.pa.fsAt
      hn (by have := hP.lt; omega) hfw (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [hcv]; exact (toE_bytes (⟨(cA 0).eval env, (cA 1).eval env, c2A.eval env⟩ : F192) ht).1.symm
    · rw [hcv]; exact (toE_bytes (⟨(cA 0).eval env, (cA 1).eval env, c2A.eval env⟩ : F192) ht).2.1.symm
    · rw [hcv]; exact (toE_bytes (⟨(cA 0).eval env, (cA 1).eval env, c2A.eval env⟩ : F192) ht).2.2.symm
  have hs := hm.sameOutside_within hA.wf hW
  -- the writes: the frame, the state
  have hWin : ∀ p, InLim env limSlot p →
      scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) stateSize p := by
    rintro p ⟨q, hq, b, sz, hb, hlo, hhi⟩
    simp only [limSlot, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at hlo hhi
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl (by rw [he.stack_iff]; omega)
    · rw [h3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr ?_
      rw [inRange_iff (by simp only [psSize] at hnw3; simp only [stateSize]; omega)]
      simp only [stateSize]
      omega
  have hmu : AgreeOn st.data.dmem st1.data.dmem (BitVec.ofNat 64 (fr c 1560)) 384 :=
    agree_mu hs fun i hi ⟨q, hq, b, sz, hb, hlo, hhi⟩ ↦ by
      simp only [limSlot, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at hlo hhi
      · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [toNat_add_ofNat _ _ (by omega)] at hhi
        omega
      · rw [h3, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine (he.psBytes_off (.inl ?_)).1 (he.frame_stack (i := 1576 + i) (by omega))
        rw [inRange_iff (by simp only [psSize] at hnw3 ⊢; omega)]
        simp only [psSize]
        omega
  exact hP.pa.state he (hm.kept_ro hA.wf) hs hWin hfs1 hmu (hm.df.trans hP.pa.k.df)

end

end ProverX64V3Clmul.KeccakGkr.Prove
