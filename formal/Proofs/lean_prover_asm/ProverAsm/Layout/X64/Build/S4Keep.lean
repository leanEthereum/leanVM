module

public import ProverAsm.Layout.X64.Build.Link4

/-!
# What S4's steps keep for `X4`

`X4` reads the ghosts below 215 and the bytes of three blocks (`z4`): `g_powers`' buffer (ghosts 22 and 26) and the
output and input words' `Vec`s (ghosts 98 and 99). `Keep4 g d g' d'`: a step from ghosts `g` in `d` to `g'` in `d'`
keeps those ghosts and those bytes, so it keeps `X4` (`X4.keep`). No edge of S4 sets a ghost below 215. A step of
the tables' loop also keeps the ghosts below 222 (`Keep4L`): the program's instructions' buffer (ghost 221) stays.

Each of the three blocks is live, mapped, and of the sources (`z4_byte`: S2's blocks `Blocks3` and `g_powers'`
buffer handed out along the fragment, `PR`'s). So none of its bytes is

- a byte an S4 walk writes (`lim4`: the frame, `IN_TASK`), which are fixed (`z4_walk`);
- a byte a call into the runtime writes but its gift: its own memory (`LiveApart`), its stack (fixed), unmapped
  memory (`z4_call`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)

set_option Elab.async false

@[expose] public section

/-- **The blocks `X4` reads**: `g_powers`' buffer (ghost 22, ghost 26 its length), the output words' `Vec`s (ghost
98, 36 of 24 bytes) and the input words' (ghost 99, 27 of 24 bytes). -/
def z4 (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [(g 22, 8 * (g 26).toNat), (g 98, 864), (g 99, 648)]

/-- **A step of S4 keeps what `X4` reads**: from ghosts `g` in `d` to `g'` in `d'`, the ghosts below 215 and the
bytes of `z4`. -/
def Keep4 (g : Nat → BitVec 64) (d : MachineData) (g' : Nat → BitVec 64) (d' : MachineData) : Prop :=
  (∀ j < 215, g' j = g j) ∧ ∀ q, InRegions (z4 g) q → d'.dmem.get? q = d.dmem.get? q

section
variable {g g' g'' : Nat → BitVec 64} {d d' d'' : MachineData}

/-- `z4` reads ghosts below 215. -/
theorem z4_congr (he : ∀ j < 215, g' j = g j) : z4 g' = z4 g := by
  unfold z4
  rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega)]

theorem Keep4.refl : Keep4 g d g d := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Keep4.trans (h1 : Keep4 g d g' d') (h2 : Keep4 g' d' g'' d'') : Keep4 g d g'' d'' :=
  ⟨fun j hj => (h2.1 j hj).trans (h1.1 j hj),
    fun q hq => (h2.2 q (by rw [z4_congr h1.1]; exact hq)).trans (h1.2 q hq)⟩

/-- **`X4` stays** across a step that keeps what it reads. -/
theorem X4.keep {a : BuildArgs} {M : Model4} (hX : X4 a M g d) (hk : Keep4 g d g' d') : X4 a M g' d' := by
  obtain ⟨he, hs⟩ := hk
  obtain ⟨⟨h26, hks⟩, ⟨h67, h68, hw, hi⟩, h69, h214, hwh, hkin⟩ := hX
  have hb : ∀ {base : BitVec 64} {n : Nat}, (base, n) ∈ z4 g → ∀ i < n,
      d'.dmem.get? (base + BitVec.ofNat 64 i) = d.dmem.get? (base + BitVec.ofNat 64 i) :=
    fun hx i hi => hs _ ⟨_, hx, inR _ hi⟩
  -- a `Vec`'s 24 bytes, the `w`th of a block of `z4`
  have vec : ∀ {base : BitVec 64} {n w : Nat} {p : BitVec 64} {len : Nat}, (base, 24 * n) ∈ z4 g → w < n →
      VecAt d.dmem (off base (24 * w)) p len → VecAt d'.dmem (off base (24 * w)) p len := by
    intro base n w p len hz hw hv
    have ag : ∀ o i, o + i < 24 →
        d'.dmem.get? (base + BitVec.ofNat 64 (24 * w) + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
          d.dmem.get? (base + BitVec.ofNat 64 (24 * w) + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i hoi => by
      rw [add_ofNat_add, add_ofNat_add]
      exact hb hz _ (by omega)
    obtain ⟨cap, h0, h8, h16, h1, h2, h3, h4⟩ := hv
    refine ⟨cap, usizeAt_agree h0 fun i hi => ?_, usizeAt_agree h8 fun i hi => ag 8 i (by omega),
      usizeAt_agree h16 fun i hi => ag 16 i (by omega), h1, h2, h3, h4⟩
    have := ag 0 i (by omega)
    rwa [add_ofNat_add base (24 * w) 0, Nat.add_zero] at this
  refine ⟨⟨by rw [he 26 (by omega)]; exact h26, ?_⟩, ⟨by rw [he 67 (by omega)]; exact h67,
    by rw [he 68 (by omega)]; exact h68, fun w hw' => ?_, fun v hv => ?_⟩, by rw [he 69 (by omega)]; exact h69,
    by rw [he 214 (by omega)]; exact h214, hwh, hkin.congr he⟩
  · rw [he 22 (by omega)]
    exact ksAt_agree hks fun i hi => hb List.mem_cons_self i
      (by simpa [ProverAsm.Model.Witness.Columns.gPowers, h26] using hi)
  · rw [he 98 (by omega)]
    exact vec (n := 36) (by simp [z4]) (by rw [← ProverAsm.Model.Witness.Columns.keccakOutputWords_eq]; exact hw')
      (hw w hw')
  · rw [he 99 (by omega)]
    exact vec (n := 27) (by simp [z4]) (by rw [← ProverAsm.Model.Witness.Columns.keccakInputWords_eq]; exact hv)
      (hi v hv)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Host] in
/-- **A byte of `z4`**, S2's `Vec`s' blocks and `g_powers`' buffer handed out along the fragment at `σ` in `d`: of a
block of `z4` live at `σ`, mapped, a byte of the sources. -/
theorem z4_byte {tk : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData}
    (hO : FreshB σs T sc tk σ m0 (g 98, 864) d) (hI : FreshB σs T sc tk σ m0 (g 99, 648) d)
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) {q : BitVec 64} (hq : InRegions (z4 g) q) :
    ∃ x ∈ z4 g, x ∈ σ.live ∧ ∃ j < x.2, q = x.1 + BitVec.ofNat 64 j ∧ (d.dmem.get? q).isSome ∧
      Src σs T sc m0 tk q := by
  obtain ⟨x, hx, hin⟩ := hq
  obtain ⟨j, hj, rfl⟩ := inRange_eq hin
  have hx' := hx
  simp only [z4, List.mem_cons, List.not_mem_nil, or_false] at hx'
  rcases hx' with rfl | rfl | rfl
  · rcases hbuf with h0 | hK
    · simp [h0] at hj
    · exact ⟨_, hx, hK.1, j, hj, rfl, hK.2.2.1 j hj, (hK.2.2.2.2 j hj).elim .inl fun hu => .inr (.inl hu)⟩
  · exact ⟨_, hx, hO.1.1, j, hj, rfl, hO.1.2.2.1 j hj, src_fresh hO (inR _ hj)⟩
  · exact ⟨_, hx, hI.1.1, j, hj, rfl, hI.1.2.2.1 j hj, src_fresh hI (inR _ hj)⟩

/-- **A walk of S4** (its writes in `lim4`, the frame and `IN_TASK`, fixed bytes) keeps the bytes of `z4`. -/
theorem z4_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {σ : RtState}
    (hO : FreshB σs T sc tk σ m0 (g 98, 864) st.data) (hI : FreshB σs T sc tk σ m0 (g 99, 648) st.data)
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) {d' : MachineData}
    (hso : SameOutside st.data.dmem d'.dmem (InLim (A.envAt k g st.data) lim4)) :
    ∀ q, InRegions (z4 g) q → d'.dmem.get? q = st.data.dmem.get? q := fun q hq => hso q fun hw => by
  obtain ⟨-, -, -, -, -, -, -, hs⟩ := z4_byte hO hI hbuf hq
  rcases lim4_byte h hA hAr hg56 hw with hf | hf
  · exact (fixed_frag h hS8 hf).not_src htk hs
  · exact (fixed_it h hS8 hf).not_src htk hs

/-- **A call into the runtime** from the frame's base keeps the bytes of `z4` where its gift `G` misses them: they
are none of its memory, of its stack or of unmapped memory. -/
theorem z4_call (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {Sc : Nat} (hSc : Sc + 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {g : Nat → BitVec 64} {σ : RtState}
    {d d' : MachineData} (hrsp : rspOf d = Fragment.fragBase m0) (hla : LiveApart σ d.dmem)
    (hO : FreshB σs T sc tk σ m0 (g 98, 864) d) (hI : FreshB σs T sc tk σ m0 (g 99, 648) d)
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) {G : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem (fun p => σ.own p ∨ scratch d Sc p ∨ G p ∨ (d.dmem.get? p).isNone))
    (hG : ∀ x ∈ z4 g, x ∈ σ.live → ∀ q, InRange x.1 x.2 q → Src σs T sc m0 tk q → ¬ G q) :
    ∀ q, InRegions (z4 g) q → d'.dmem.get? q = d.dmem.get? q := fun q hq => hso q fun hw => by
  obtain ⟨x, hx, hl, j, hj, rfl, hm, hs⟩ := z4_byte hO hI hbuf hq
  rcases hw with ho | hsc | hg | hn
  · exact hla.1 x hl j hj ho
  · exact (fixed_stack h (Fragment.callee_scratchRet h.rtPre.1 hSc hrsp (scratchRet_of_scratch hsc))).not_src htk hs
  · exact hG x hx hl _ (inR _ hj) hs hg
  · rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm

omit [Host] in
/-- **A block `y` live at `σ`** and none of `z4`'s blocks (`g_powers`' buffer when nonempty) is apart from them. -/
theorem z4_apart {tk : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {σ : RtState} {d : DataMem}
    (hla : LiveApart σ d) {y : BitVec 64 × Nat} (hy : y ∈ σ.live) (h22 : g 26 ≠ 0 → (g 22, 8 * (g 26).toNat) ≠ y)
    (h98 : (g 98, 864) ≠ y) (h99 : (g 99, 648) ≠ y) :
    ∀ x ∈ z4 g, x ∈ σ.live → ∀ q, InRange x.1 x.2 q → Src σs T sc m0 tk q → ¬ InRange y.1 y.2 q := by
  intro x hx hl q hq _ hyq
  simp only [z4, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · by_cases h0 : g 26 = 0
    · simp [InRange, h0] at hq
    · exact live_apart hla hl hy (h22 h0) hq hyq
  · exact live_apart hla hl hy h98 hq hyq
  · exact live_apart hla hl hy h99 hq hyq

/-- **An S4 walk from a cut of S3's regions** to ghosts `g'` that keep those below 215 keeps what `X4` reads. -/
theorem keep4_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {R : RtState → MachineData → Prop}
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hp : P4X R X σs T sc pool wp k tb m0 M t g st.data) (hAr : A.rs = rs3)
    {S' : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S' st1.data)
    (hw : writesWithin S' lim4 = true) {g' : Nat → BitVec 64} (he : ∀ j < 215, g' j = g j) :
    Keep4 g st.data g' st1.data := by
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, hbuf⟩, -⟩, -⟩ := hp.1
  exact ⟨he, z4_walk h hS8 hA hAr hB.2.2.2.1 (fun _ h => absurd h List.not_mem_nil) hb3.1 hb3.2.1 hbuf
    (hm.sameOutside_within hA.wf hw)⟩

end

/-- **A step of S4's loop** (from `cH 0` on) keeps what `X4` reads and the ghosts below 222: the loop's edges set
ghosts from 222 on, so the program's instructions' buffer (ghost 221, set on the way into `cH 0`) stays. -/
def Keep4L (g : Nat → BitVec 64) (d : MachineData) (g' : Nat → BitVec 64) (d' : MachineData) : Prop :=
  Keep4 g d g' d' ∧ ∀ j < 222, g' j = g j

theorem Keep4L.trans {g g' g'' : Nat → BitVec 64} {d d' d'' : MachineData} (h1 : Keep4L g d g' d')
    (h2 : Keep4L g' d' g'' d'') : Keep4L g d g'' d'' :=
  ⟨h1.1.trans h2.1, fun j hj => (h2.2 j hj).trans (h1.2 j hj)⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **An S4 walk from a cut of S3's regions** to ghosts `g'` that keep those below 222 is a step of `Keep4L`. -/
theorem keep4L_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {R : RtState → MachineData → Prop}
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st) (hp : P4X R X σs T sc pool wp k tb m0 M t g st.data) (hAr : A.rs = rs3)
    {S' : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S' st1.data)
    (hw : writesWithin S' lim4 = true) {g' : Nat → BitVec 64} (he : ∀ j < 222, g' j = g j) :
    Keep4L g st.data g' st1.data :=
  ⟨keep4_walk h hS8 hA hp hAr hm hw fun j hj => he j (by omega), he⟩

end

end

end ProverAsm.Layout.X64.Build
