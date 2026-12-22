module

public import ProverX64V3Clmul.KeccakGkr.Prove.Point
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Eq

/-!
# `Witness::prove`'s copies (x86-64)

`memcpy` and the elements it copies.

- `f192At_byte`, `sliceE_byte`: an element's bytes, a slice's bytes, are data memory in `R`;
- `eAt_of_f192At`: the statement's `F192At` is the runtime's `EAt`;
- `memcpy_post`: `memcpy`'s postcondition with its scratch stack: memory changed only in the
  destination and the stack, a destination byte off the stack the source's;
- `natAt_copy`, `f192At_copy`, `elemsE_copy`: a value read where its bytes were copied;
- `elemsAt_append`, `elemsAt_drop`: elements in turn, and a suffix;
- `memcpy_step`: a call of `memcpy` from a cut of `prove` into the frame or a block of the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

public section

theorem natAt_byte {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v) {i : Nat} (hi : i < n) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome ∧ R (a + BitVec.ofNat 64 i) := by
  have hl : i < (ProverAsm.Statement.leBytes n v).length := by
    simpa [ProverAsm.Statement.leBytes] using hi
  exact ⟨by rw [h.2.1 i hl]; rfl, h.2.2 i hl⟩

/-- **An element's bytes** are data memory in `R`. -/
theorem f192At_byte {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ProverAsm.Statement.F192At R d a x) {r : Nat} (hr : r < 24) :
    (d.get? (a + BitVec.ofNat 64 r)).isSome ∧ R (a + BitVec.ofNat 64 r) := by
  obtain ⟨h0, h1, h2⟩ := h
  by_cases r8 : r < 8
  · exact natAt_byte h0 r8
  by_cases r16 : r < 16
  · have := natAt_byte h1 (i := r - 8) (by omega)
    rwa [ProverAsm.Statement.at', add_add_ofNat, show 8 + (r - 8) = r by omega] at this
  · have := natAt_byte h2 (i := r - 16) (by omega)
    rwa [ProverAsm.Statement.at', add_add_ofNat, show 16 + (r - 16) = r by omega] at this

/-- **A slice's bytes** are data memory in `R`. -/
theorem sliceE_byte {R : BitVec 64 → Prop} {d : DataMem} {ptr : Nat} {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d ptr xs) {i : Nat}
    (hi : i < 24 * xs.length) :
    (d.get? (BitVec.ofNat 64 ptr + BitVec.ofNat 64 i)).isSome ∧
      R (BitVec.ofNat 64 ptr + BitVec.ofNat 64 i) := by
  have hq : i / 24 < xs.length := by omega
  have := f192At_byte (h.2.2.2 (i / 24) hq) (r := i % 24) (Nat.mod_lt _ (by decide))
  rwa [BitVec.ofNat_add, add_add_ofNat, show 24 * (i / 24) + i % 24 = i by omega] at this

theorem eAt_of_f192At {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ProverAsm.Statement.F192At R d a x) : EAt d a x :=
  ⟨wordAt_of_natAt h.1, wordAt_of_natAt h.2.1, wordAt_of_natAt h.2.2⟩

/-- **`memcpy`'s effect**, with its scratch stack: memory changed only in the destination and the
stack, a destination byte off the stack holding the source's, the callee-saved registers kept. -/
theorem memcpy_post {S : Nat} {m m' : MachineData} (h : UpToScratch S MemcpyPost m m') :
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) ∧
      (∀ i < (reg m .rdx).toNat, ¬scratch m S (reg m .rdi + BitVec.ofNat 64 i) →
        (m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)).isSome →
        m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i)) ∧
      (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem := by
  obtain ⟨⟨dd, ⟨-, hb, hs, hsv⟩, hs2⟩, hk⟩ := h
  refine ⟨fun p hp ↦ (hs2 p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h)),
    fun i hi hns hsm ↦ ?_, hsv.1, hk⟩
  rw [hs2 _ hns, hb i (by simp [NativeRustcX64.bytesOf]; exact hi)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  cases hx : m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) with
  | none => rw [hx] at hsm; cases hsm
  | some v => rfl


/-- **Bytes copied**: a number read at `b` in `d'` whose bytes are those at `a` in `d`. -/
theorem natAt_copy {R : BitVec 64 → Prop} {d d' : DataMem} {a b : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v)
    (hag : ∀ i < n, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d' b n v :=
  ⟨h.1, fun i hi ↦ (hag i (by simpa [ProverAsm.Statement.leBytes] using hi)).trans (h.2.1 i hi),
    fun _ _ ↦ trivial⟩

/-- **An element copied.** -/
theorem f192At_copy {R : BitVec 64 → Prop} {d d' : DataMem} {a b : BitVec 64}
    {x : LeanVM.Parameters.E} (h : ProverAsm.Statement.F192At R d a x)
    (hag : ∀ i < 24, d'.get? (b + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.F192At (fun _ ↦ True) d' b x :=
  ⟨natAt_copy h.1 fun i hi ↦ hag i (by omega),
    natAt_copy h.2.1 fun i hi ↦ by
      rw [ProverAsm.Statement.at', ProverAsm.Statement.at', add_add_ofNat, add_add_ofNat]
      exact hag _ (by omega),
    natAt_copy h.2.2 fun i hi ↦ by
      rw [ProverAsm.Statement.at', ProverAsm.Statement.at', add_add_ofNat, add_add_ofNat]
      exact hag _ (by omega)⟩

/-- **Elements copied**: `xs` at `dst` in `d'`, whose bytes are those of `xs` at `src` in `d`. -/
theorem elemsE_copy {R : BitVec 64 → Prop} {d d' : DataMem} {src dst : Nat}
    {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.ElemsAt 24 (ProverAsm.Statement.F192At R) d src xs)
    (hdst : dst + 24 * xs.length ≤ 2 ^ 64)
    (hag : ∀ i < 24 * xs.length, d'.get? (BitVec.ofNat 64 dst + BitVec.ofNat 64 i) =
      d.get? (BitVec.ofNat 64 src + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.ElemsAt 24 (ProverAsm.Statement.F192At fun _ ↦ True) d' dst xs :=
  ⟨hdst, fun i hi ↦ f192At_copy (h.2 i hi) fun j hj ↦ by
    rw [BitVec.ofNat_add, BitVec.ofNat_add, add_add_ofNat, add_add_ofNat]
    exact hag _ (by omega)⟩

/-- **Elements in turn**: `xs`, then `ys` right after. -/
theorem elemsAt_append {α : Type} {size : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {d : DataMem} {ptr : Nat} {xs ys : List α}
    (hx : ProverAsm.Statement.ElemsAt size elem d ptr xs)
    (hy : ProverAsm.Statement.ElemsAt size elem d (ptr + size * xs.length) ys) :
    ProverAsm.Statement.ElemsAt size elem d ptr (xs ++ ys) := by
  refine ⟨by rw [List.length_append, Nat.mul_add, ← Nat.add_assoc]; exact hy.1, fun i hi ↦ ?_⟩
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx.2 i h
  · rw [List.getElem_append_right (by omega)]
    have := hy.2 (i - xs.length) (by omega)
    rwa [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at this

/-- **A suffix**: the elements past the `k` first. -/
theorem elemsAt_drop {α : Type} {size : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {d : DataMem} {ptr : Nat} {xs : List α}
    (h : ProverAsm.Statement.ElemsAt size elem d ptr xs) {k : Nat} (hk : k ≤ xs.length) :
    ProverAsm.Statement.ElemsAt size elem d (ptr + size * k) (xs.drop k) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [List.length_drop, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' hk]
    exact h.1
  · rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have := h.2 (k + i) (by omega)
    rwa [Nat.mul_add, ← Nat.add_assoc] at this

end


/-! ## A call of `memcpy` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A call of `memcpy`** from a leaf `st1` of a cut `A` over the entry's regions (RSP `2000`
below the entry's, the walk's writes in the frame), with `PK` at `A`: the destination's bytes in the
frame above the callee's stack and in the ranges `clim`, or in a block of the run off the segment's;
to `B`, the cut of `memcpy`'s return, with `PB`, given `PK` after the call and the copy. -/
theorem memcpy_step (he : Entry c) (hmc : MemcpySpec c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st) (hA0 : A.rs[0]? = some (17, 2016))
    (hE : OnEntry A) {bl : List Region} (hP : PK c bl g st.data) (hsg : ∀ b ∈ segBl c g, b ∈ bl)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim)
    (hok : callOk2 [] [] [] A B 8 S lim0 clim [] = true)
    (hcv : (A.dirty ++ lim0 ++ clim).all (covered [] (exOf [] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (hpre : MemcpyPre st1.data)
    (hD : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      (InLim (A.envAt k g st.data) clim p ∧ InRange (c.base + BitVec.ofNat 64 16) 2000 p) ∨
      ((∃ b ∈ bl, InRange b.1 b.2 p) ∧ ∀ b ∈ segBl c g, ¬InRange b.1 b.2 p))
    (hPB : ∀ d : MachineData, PK c bl g d →
      (∀ i < (reg st1.data .rdx).toNat, d.dmem.get? (reg st1.data .rdi + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (reg st1.data .rsi + BitVec.ofNat 64 i)) →
      SameOutside st1.data.dmem d.dmem
        (fun p ↦ InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p ∨ scratch st1.data c.S p) →
      PB g d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB g st2) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hP1 : PK c bl g st1.data :=
    hP.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hW)
      (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hP1.run
  have hg : ∀ d2, gC [] [] [] env d2 = g := fun _ ↦ funext fun _ ↦ rfl
  have hrs1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  have hb16 : (c.base + BitVec.ofNat 64 16).toNat = c.base.toNat + 16 :=
    toNat_add_ofNat _ _ (by omega)
  -- The destination: on the call's stack above the callee's, or in a block of the run.
  have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      (scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) ∧
        (∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) ∧ ¬scratch st1.data c.S p := fun p hp ↦ by
    rcases hD p hp with ⟨-, hf⟩ | ⟨⟨b, hb, hin⟩, hseg⟩
    · rw [inRange_iff (by rw [hb16]; omega), hb16] at hf
      have hst : scratchRet c.m0 c.n p := by rw [he.stack_iff]; omega
      refine ⟨.inl hst, fun b hb hin ↦ he.block_not_stack hrun1 (hsg b hb) hin hst, fun hs ↦ ?_⟩
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hs
      omega
    · exact ⟨.inr ⟨b, hb, hin⟩, hseg, fun hs ↦
        he.block_not_stack hrun1 hb hin (he.scratch_call hr1 hs)⟩
  refine (At2.call hA hm hpc hmc ⟨hpre, (hrun1.rtPre he hr1).1, hP1.df⟩ rfl (σ := [])
    (res := []) (resM := []) (p := 8) (lim := lim0) (clim := clim) (cp := []) (Rc := RcOf c env)
    hok fun st2 hq ↦ ?_).mono fun st2 h ↦ by rwa [hg] at h
  obtain ⟨hpost, hdf2⟩ := hq
  obtain ⟨hsame, hcopy, hsv, hk⟩ := memcpy_post hpost
  refine ⟨callEff_rt he hA hA0 (fun p hp ↦ regByte he hA hE hp) hk01 hrun1 hr1 hcl
      (Wx := InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat) (fun p hp ↦ ?_) hk
      (hsame.mono fun p hp ↦ hp.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)) hsv _ _,
    fun q hq ↦ (by cases hq), fresh2_none hBlen, fun q hq ↦ (by rw [hBal] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcv
      (H' := NoH (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ?_⟩
  · rcases hD p hp with h | h
    · exact .inl h.1
    · exact .inr (.inl h.1)
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gC [] [] [] env st2.data))[0]? = _
    rw [hg, Cut.regions_get, hB0]
    simp only [Option.map_some, hA.fixed.base_eq]
  · rw [hg]
    refine hPB st2.data (hP1.writeB he hk hsame (fun p hp ↦ ?_) (fun p hp b hb hin ↦ ?_)
      (hdf2.trans hP1.df.symm)) (fun i hi ↦ hcopy i hi (hdst _ (inRange_of_lt _ hi)).2.2
        (hpre.2.2.1 i hi)) hsame
    · rcases hp with hp | hp
      · exact (hdst p hp).1
      · exact .inl (he.scratch_call hr1 hp)
    · rcases hp with hp | hp
      · exact (hdst p hp).2.1 b hb hin
      · exact he.block_not_stack hrun1 (hsg b hb) hin (he.scratch_call hr1 hp)

end

end ProverX64V3Clmul.KeccakGkr.Prove
