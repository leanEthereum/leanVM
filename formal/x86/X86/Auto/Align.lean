module

public import X86.Auto.Leaf
public import X86.Auto.Outer
public import X86.Auto.Kit
public import X86.Pilot.Amb

/-!
# Aligned frames, the FS base through walks, calls at any RSP of the frame

- `At2H.walkA`: a walk from a cut whose frame base is a multiple of `2 ^ a` (`alS a`, the skeleton's `align`):
  aligned vector moves at frame offsets run. `a = 0` is the plain walk. `At2H.walkAFs`: the same, each leaf also
  with the FS base of the cut (a call of `dispatch` asks the thread's `IN_TASK` byte, at the FS base).
- `At2H.callN`: a callee that allocates nothing and writes only the ranges `clim` of the cut's regions and the outer
  ranges, called at any RSP inside the frame (an aligned frame's calls are 8 bytes above its base, so
  `At2H.callFresh`, which wants the call at the frame's base, does not apply).
- `At2H.callL`: `callN` with the leaf's footprint `LeafFoot` (dirty caller regions included) in place of `Foot`: a
  callee that does not allocate and writes a caller's block, called from a frame whose return slot is at offset 8.
- `At2H.base0`, `At2H.rsp_at`: the frame region's base, RSP at a frame offset.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg

@[expose] public section

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

theorem At2H.base0 (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) :
    (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hr0, ← hA.fixed.base_eq]
  rfl

theorem At2H.match_alS (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) {a : Nat}
    (hal : (rspOf m0 - BitVec.ofNat 64 fsz).toNat % 2 ^ a = 0) :
    Match (A.envAt k g st.data) (alS a A.toCut2.S) st.data := by
  unfold alS
  split
  · exact hA.m
  · exact hA.m.withAlign (by rw [Env.base_eq (At2H.base0 hA hr0)]; exact hal)

/-- **A walk from a cut whose frame base is a multiple of `2 ^ a`** (`a = 0`: any frame). -/
theorem At2H.walkA {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) {a : Nat}
    (hal : (rspOf m0 - BitVec.ofNat 64 fsz).toNat % 2 ^ a = 0) {lv : List Leaf}
    (hw : run code jt cuts A.i (alS a A.toCut2.S) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  walk_then hp hw hA.wf hret hA.pc (At2H.match_alS hA hr0 hal) cont

/-- `At2H.walkA` with the alignment `withAlign 0 a` itself (`PackFold::rows`' form). -/
theorem At2H.walkAl {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) {a : Nat}
    (hal : (rspOf m0 - BitVec.ofNat 64 fsz).toNat % 2 ^ a = 0) {lv : List Leaf}
    (hw : run code jt cuts A.i (A.toCut2.S.withAlign 0 a) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  walk_then hp hw hA.wf hret hA.pc (hA.m.withAlign (by rw [Env.base_eq (At2H.base0 hA hr0)]; exact hal)) cont

/-- **`At2H.walkA` with the FS base**: each leaf with the cut's FS base. -/
theorem At2H.walkAFs (hx : ExtFs) {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    (hp : Placed code k) (hA : At2H k m0 fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8)) {a : Nat}
    (hal : (rspOf m0 - BitVec.ofNat 64 fsz).toNat % 2 ^ a = 0) {lv : List Leaf}
    (hw : run code jt cuts A.i (alS a A.toCut2.S) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      st'.data.regs.fsBase = st.data.regs.fsBase → Eventually (stepX) R st') lv) :
    Eventually (stepX) R st :=
  X86.Pilot.walkThenFs hx hp hw hA.wf hret hA.pc (At2H.match_alS hA hr0 hal) cont

/-- RSP at a leaf whose RSP is at offset `o` of the frame. -/
theorem At2H.rsp_at (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr0 : A.rs[0]? = some (17, fsz + 8)) {o : Nat} (h : S.reg .rsp = some (.ptr 0 (o : Int))) :
    rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ h, eval_ptr (At2H.base0 hA hr0)]

omit [XHostV] in
theorem and_low {b : BitVec 64} {n k : Nat} (hk : k = 4 ∨ k = 5 ∨ k = 6) (hb : b.toNat % 2 ^ k = 0)
    {M : Nat} (hM : maskK M = some k) :
    (b + BitVec.ofNat 64 n) &&& BitVec.ofNat 64 M = b + BitVec.ofNat 64 (n - n % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  rcases hk with rfl | rfl | rfl
  all_goals unfold maskK at hM; split at hM <;> simp only [Option.some.injEq, reduceCtorEq] at hM
  all_goals first | omega | skip
  · rw [and_m16, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.reducePow] at hb ⊢
    omega
  · rw [and_m32, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.reducePow] at hb ⊢
    omega
  · rw [and_m64, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.reducePow] at hb ⊢
    omega

omit [XHostV] in
theorem maskK_some {M k : Nat} (h : maskK M = some k) : k = 4 ∨ k = 5 ∨ k = 6 := by
  unfold maskK at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

/-- **`alPtr` is sound**: the term's value is the region's base plus the offset, the bases' alignments given. -/
theorem alPtr_eval {env : Env} {al : List (Nat × Nat)}
    (hal : ∀ r k, (r, k) ∈ al → (env.base r).toNat % 2 ^ k = 0) :
    ∀ (t : Sym) {r n : Nat}, alPtr al t = some (r, n) → t.eval env = env.base r + BitVec.ofNat 64 n
  | .ptr r' o', r, n, h => by
    unfold alPtr at h
    split at h
    · rename_i ho
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      show env.base r' + BitVec.ofInt 64 o' = _
      rw [← Int.toNat_of_nonneg ho, BitVec.ofInt_natCast, Int.toNat_of_nonneg ho]
    · cases h
  | .bin op w a b, r, n, h => by
    unfold alPtr at h
    split at h
    · rename_i hw
      subst hw
      split at h
      · rename_i r' o' M
        split at h
        · rename_i k hk
          split at h
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨ho, hany⟩ := hc
            obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpe
            obtain ⟨hpr, hkp⟩ := hpe
            have hb := hal p.1 p.2 hp
            rw [hpr] at hb
            have hbk : (env.base r').toNat % 2 ^ k = 0 :=
              Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hkp) (Nat.dvd_of_mod_eq_zero hb))
            show BinOp.apply .and .W64 (env.base r' + BitVec.ofInt 64 o') (BitVec.ofNat 64 M) = _
            simp only [BinOp.apply, low_W64, ext_W64]
            rw [← Int.toNat_of_nonneg ho, BitVec.ofInt_natCast, Int.toNat_of_nonneg ho]
            exact and_low (maskK_some hk) hbk hk
          · cases h
        · cases h
      · rename_i c
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨r1, n1⟩, h1, h2⟩ := h
        split at h2
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          show BinOp.apply .sub .W64 (a.eval env) (BitVec.ofNat 64 c) = _
          simp only [BinOp.apply, low_W64, ext_W64]
          rw [alPtr_eval hal a h1]
          apply BitVec.eq_of_toNat_eq
          have := (env.base r1).isLt
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
          omega
        · cases h2
      · cases h
    · cases h
  | .lit _, _, _, h | .reg _, _, _, h | .var _, _, _, h | .label _, _, _, h | .gotSlot _, _, _, h
  | .load _ _ _, _, _, h | .loadx _ _ _ _, _, _, h | .retAddr, _, _, h | .un _ _ _, _, _, h
  | .tern _ _ _ _ _, _, _, h | .ite _ _ _, _, _, h | .vlane _ _, _, _, h => by simp [alPtr] at h

omit [XHostV] in
theorem alStep_aligns (S : SState) (r : Reg64) : (alStep S r).aligns = S.aligns := by
  unfold alStep
  split
  · split
    · split
      · rfl
      · rfl
    · rfl
  · rfl

theorem alStep_match {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (r : Reg64) :
    Match env (alStep S r) m := by
  unfold alStep
  split
  · rename_i v hv
    split
    · split
      · rename_i q o hq
        refine hm.withReg ((hm.regs r v hv).trans ?_)
        rw [alPtr_eval (fun r k h => hm.aligned r k h) v hq]
        show _ = env.base q + BitVec.ofInt 64 (o : Int)
        rw [BitVec.ofInt_natCast]
      · exact hm
    · exact hm
  · exact hm

/-- **`alFold` keeps `Match`.** -/
theorem alFold_match {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) : Match env (alFold S) m := by
  unfold alFold
  generalize allRegs = rs
  induction rs generalizing S with
  | nil => exact hm
  | cons r rs ih => exact ih (alStep_match hm r)

/-- **A leaf with its frame pointers aligned down** (`alFold`): the edge checks then see `ptr r o'`. -/
theorem leafAl {env : Env} {cs : List (SBool × Bool)} {S : SState} {s : Stop} {Q : MachineState → Prop}
    (h : ∀ st', Leaf.Holds env k ⟨cs, alFold S, s⟩ st' → Eventually (stepX) Q st') :
    ∀ st', Leaf.Holds env k ⟨cs, S, s⟩ st' → Eventually (stepX) Q st' :=
  fun st' hl => h st' (And.intro (alFold_match (S := S) hl.1 : Match env (alFold S) st'.data) hl.2)

/-- A call leaf of a callee writing only `clim` and the outer ranges: the edge, the frame's writes in the footprint,
no new heap range or alias. -/
def callOkN (fsz : Nat) (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2H [] [] [] A B (relinE [] A.toCut B.toCut S) (limOf S) clim && A.rs[0]? == some (17, fsz + 8) &&
    decide (B.heap.length ≤ A.heap.length) && B.aliases.isEmpty && footIn A fsz A.dirty && footIn A fsz (limOf S)

/-- **A call of a callee writing only `clim` and the outer ranges** (no allocation), at any RSP of the frame: its
precondition from the caller's footprint; back at `B` with `P'` given the callee's effect. -/
theorem At2H.callN (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) {clim : List (Nat × Nat × Nat)}
    {i : Nat} {cs : List (SBool × Bool)} (hok : callOkN fsz A B S clim = true) (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz O (A.H k g st.data)) → st1.data.df = m0.df → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (Foot m0 fsz O (A.H k g st.data)) → Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨ InOuter O a) ∧
      Saved st1.data st2.data ∧
      P' (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨hcall, hr0⟩, hhl⟩, hal⟩, hfd⟩, hfl⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.footLeaf hA hr0 hfd hm (writesWithin_limOf S) hfl
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hpc hspec
    (hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df)) hi hcall fun st2 hq => ?_
  obtain ⟨hf, hs, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, fun q hq' => (by rw [hal] at hq'; cases hq'), hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  exact CallEffH.nil hf hs

end

end

@[expose] public section

/-- A call leaf of a callee writing only `clim` and the outer ranges: the edge, no new heap range, aliases by base
ghosts. -/
def callOkL (fsz : Nat) (A B : Cut2H) (S : SState) (clim : List (Nat × Nat × Nat)) : Bool :=
  callOk2H [] [] [] A B (relinE [] A.toCut B.toCut S) (limOf S) clim && A.rs[0]? == some (17, fsz + 8) &&
    decide (B.heap.length ≤ A.heap.length) && aliasVarOk B

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call of a callee writing only `clim` and the outer ranges** (no allocation), at any RSP of the frame: its
precondition and effect see the caller's frame as `LeafFoot`. -/
theorem At2H.callL (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) {clim : List (Nat × Nat × Nat)}
    {i : Nat} {cs : List (SBool × Bool)} (hok : callOkL fsz A B S clim = true) (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → st1.data.df = m0.df → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) clim a ∨ InOuter O a) ∧
      Saved st1.data st2.data ∧
      P' (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH [] [] [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkL, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcall, hr0⟩, hhl⟩, hal⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hk1 := hm.kept hA.wf
  have hfoot := At2H.leafFoot hA hm
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hpc hspec
    (hPc st1 hm (hA.kept.trans hk1) hfoot (hm.df.trans hA.df)) hi hcall fun st2 hq => ?_
  obtain ⟨hf, hs, hP⟩ := hB st1 st2 hm hfoot hq
  refine ⟨?_, aliases_var hal _ _ _, hP⟩
  rw [List.drop_eq_nil_of_le hhl]
  exact CallEffH.nil hf hs

end

end

end X86.Auto
