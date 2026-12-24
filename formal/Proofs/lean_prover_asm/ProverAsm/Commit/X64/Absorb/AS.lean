module

public import ProverAsm.Commit.X64.Absorb.AX
public import ProverAsm.Commit.X64.Absorb.AKit
public import ProverAsm.Commit.X64.Absorb.CX

/-!
# `MerkleBuilder::absorb`: the swap of the block's flag

From `cX` to `cS` (`cX_step`): `xchgb` writes `1` to the block's flag (region 3, which `cXs` drops: a byte of
the outer memory or of none at the entry, `At2.nextFO`) and reads the old flag, in one machine step to `cXs`
(`cX_xchg`, the boundary after the claim's atomic access); from there a panic if the flag was set, else `cS`
(`cXs_step`). A block not done (`MerkleDone`, `absorb`'s contract) has its flag clear (`done_of_fits`), so the
panic is unreachable. At `cXs` and `cS` the flags are `done` with the block's added (`PXs`, `PS`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Bus.X64 (word_of_usizeAt)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- At `cS`: the block's flag (block `first >> log2 n`) was clear, the entry's flags (if any) are the blocks'
count, and the flags are `done` with it set. -/
def PS [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  done (first >>> (g 25).toNat) = false ∧ (∀ f, fp = some f → f.2 = (g 24).toNat) ∧
    PO rt S σ0 m0 X Y st fp (fun i => done i || i == first >>> (g 25).toNat) first xs g d

/-- `PS` sees the ghosts up to `25`. -/
theorem PS.of_eq [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {X Y : BitVec 64 → Prop}
    {st : Builder} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PS rt S σ0 m0 X Y st fp done first xs g d)
    (he : ∀ j, j ≤ 25 → g' j = g j) : PS rt S σ0 m0 X Y st fp done first xs g' d := by
  obtain ⟨hd, h24, hdf, hsh, hbl, ⟨σ, fp', a, b, c, e, f, hn, i⟩, hkx⟩ := h
  refine ⟨by rw [he 25 le_rfl]; exact hd, fun f0 hf0 => by rw [he 24 (by omega)]; exact h24 f0 hf0, hdf,
    hsh.of_eq fun j _ hj => he j (by omega),
    hbl.of_eq (he 20 (by omega)) (he 24 (by omega)) (he 25 le_rfl), ⟨σ, fp', a, b, c, e, ?_, fun h0 => ?_, i⟩, hkx⟩
  · rw [he 25 le_rfl]; exact f
  · rw [he 24 (by omega)]; exact hn h0

/-- At `cXs`, right after the swap: CL the old flag (ghost 48), the block's index, and, the old flag clear,
`PS`. -/
def PXs [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop)
    (st : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  low .W8 (g 48) = low .W8 (BitVec.ofNat 64 (if done (g 27).toNat then (1 : UInt8) else 0).toNat) ∧
    (g 27).toNat = first >>> (g 25).toNat ∧
    (done (first >>> (g 25).toNat) = false → PS rt S σ0 m0 X Y st fp done first xs g d)

theorem usizeAt_unique {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) :
    x = y := by
  have := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at this

/-- A byte is the word of one byte. -/
theorem wordAt_byte {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) : WordAt d a 1 b.toNat := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [show i = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h]; rfl
  · simp only [wordOf, List.range_one, List.map_singleton, List.sum_singleton,
      BitVec.add_zero, h, Option.getD_some, Nat.pow_zero, Nat.mul_one]

theorem low_ext8 (z : BitVec 8) : low .W8 (ext .W8 z) = z := by
  show BitVec.setWidth 8 (BitVec.setWidth 64 z) = z
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

/-- `test cl, cl` reads CL. -/
theorem flag_test (y : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 y y) (BitVec.ofNat 64 0) = (low .W8 y == low .W8 (BitVec.ofNat 64 0)) := by
  show (low .W8 (ext .W8 (low .W8 y &&& low .W8 y)) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [BitVec.and_self, low_ext8]

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The swap of the block's flag**: one machine step from `cX` to `cXs`, the flag set, CL the old flag, the
block's size (ghost `25`) kept. -/
theorem cX_xchg (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
      (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    step1 Host.exe s0 (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s ∧ g' 25 = g 25) := by
  have hrt := apre_rt h
  obtain ⟨⟨hdf, hsh, hbl, hon, hkx⟩, h27, hlt, hu288, hu296, hlow⟩ := hA.p
  obtain ⟨σ, ⟨f, nf⟩, hσ, hkl, hol, hnw, hfl, hnone, hsome, hhk⟩ := hon
  obtain ⟨-, hu0, hu8, -⟩ := id hol
  have hf : f = g 26 := BitVec.eq_of_toNat_eq (usizeAt_unique hu0 hu288)
  have hnf : nf = (g 24).toNat := by
    refine usizeAt_unique ?_ hu296
    have := hu8; simp only [off] at this ⊢; rw [addr_add] at this; exact this
  have hidx : (g 27).toNat < nf := by rw [hnf]; exact hlt
  have hb3 : (cX.envAt k g s0.data).regions[3]? = some (g 29, 1) := rfl
  have hbase : g 29 = off f (g 27).toNat := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
    rw [Env.base_eq hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal, hf]
    show BinOp.apply .add .W64 (g 26) (g 27) = _
    simp only [BinOp.apply, low_W64, ext_W64, off, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hown, hno, hstk, hval⟩ := hfl _ hidx
  have hl3 : (cX.envAt k g s0.data).load 3 0 1 =
      BitVec.ofNat 64 (if done (g 27).toNat then (1 : UInt8) else 0).toNat := by
    apply load_of_wordAt
    rw [Env.base_eq hb3, hbase, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordAt_byte hval
  -- a byte the function only reads is not the flag
  have hne : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → a ≠ off f (g 27).toNat := by
    rintro a ha rfl
    rcases hown with h0 | h0 | h0
    · exact ha.2.1 h0
    · exact ha.not_unm h0
    · exact ha.2.2.2 h0
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp sXs_some
  have hok := sXs_ok
  rw [hS'] at hok
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hedge, hww⟩, hmem⟩ := hok
  refine step1_mono (hA.step1_at hp hS') fun s ⟨hm, hpc⟩ => ?_
  -- the step's writes: the frame and the flag
  -- the leaf's writes: the frame and the flag
  have hR3 : ∀ a, InLim (cX.envAt k g s0.data) [(3, 0, 1)] a → a = off f (g 27).toNat := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb3))
    rw [← hbase]
    apply BitVec.eq_of_toNat_eq
    simp only at h1 h2
    omega
  have hR : ∀ a, InLim (cX.envAt k g s0.data) limX a → scratchRet m0 S a ∨ a = off f (g 27).toNat := by
    intro a ha
    rcases inLim_append.mp ha with h1 | h1
    · exact .inl (scratchRet_of_scratch (inLim_scratch hrt hS hA rfl (l := limF) (by decide) h1))
    · exact .inr (hR3 a h1)
  have hso : SameOutside s0.data.dmem s.data.dmem (InLim (cX.envAt k g s0.data) limX) :=
    hm.sameOutside_within hA.wf hww
  have hk : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hkeep : ∀ a, ¬scratchRet m0 S a → a ≠ off f (g 27).toNat → s.data.dmem.get? a = s0.data.dmem.get? a :=
    fun a h1 h2 => hso a fun hl => (hR a hl).elim h1 h2
  have hflag : s.data.dmem.get? (off f (g 27).toNat) = some 1 := by
    have h3 := hm.mem 3 (g 29) 1 hb3 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hbase] at h3
    rw [h3]
    unfold memByte
    rw [show findWrite 3 0 S'.mem = some (.var 28, 0) by rw [hmem]; rfl]
    show some (byteOf (g 28) 0) = some 1
    have h8 : (g 28).toNat % 256 = 1 := by
      have := congrArg BitVec.toNat hlow
      simpa [low, Width.bits, BitVec.toNat_setWidth] using this
    congr 1
    simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    apply UInt8.toNat.inj
    rw [UInt8.toNat_ofNat]
    simpa using h8
  -- the flag is none of the nodes and the counters
  have hxf : ∀ a, Xn m0 st np up ups a → (m0.dmem.get? a).isSome → a ≠ off f (g 27).toNat :=
    fun a ha hm0 => xn_not_flag h (fl := (f, nf)) (fun h0 => (hnone h0).2) hsome ha hm0 hidx
  -- the flags at `cS`
  have hon' : OnceAt rt S σ0 m0 (Xa m0 st np up ups fp) fp
      (fun i => done i || i == first >>> (g 25).toNat) g s.data := by
    refine ⟨σ, (f, nf), hσ.frame hso hk (fun a ha => ?_) (fun l hl i hi hx =>
        (hR _ hx).elim (hrt.2.2.2.2.2 l hl i hi) (hne _ (got_mine h hl hi))),
      hkl.of_agree (fun i hi => hkeep _ (once_off h i hi) (hne _ ?_)),
      onceLockAt_of_agree hol (fun i hi => hkeep _ (once_off h i hi) (hne _ ?_)) hk, hnw,
      fun i hi => ?_, fun h0 => ?_, hsome, hhk.trans (holeKept_of_match hm hA.wf rfl)⟩
    · rcases hR a ha with h1 | rfl
      · exact hσ.not_stack hrt (fun _ h => h.elim) h1
      · exact hno
    · simp only [off]; rw [addr_add]; exact p_mine h (show 288 + i < 328 by omega)
    · simp only [off]; rw [addr_add]; exact p_mine h (show 288 + i < 328 by omega)
    · obtain ⟨h1, h2, h3, h4⟩ := hfl i hi
      refine ⟨h1, h2, h3, ?_⟩
      by_cases hii : i = (g 27).toNat
      · subst hii
        rw [hflag, ← h27]
        simp
      · have hne' : off f i ≠ off f (g 27).toNat := fun he => hii (by
          have := congrArg BitVec.toNat he
          simp only [off] at this
          unfold NoWrap at hnw
          dsimp only at hnw hi hidx
          rwa [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), Nat.add_left_cancel_iff] at this)
        rw [hkeep _ h3 hne', h4, ← h27]
        simp [hii]
    · obtain ⟨hc, hfr⟩ := hnone h0
      exact ⟨hc, ⟨fun j hj => hk _ (hfr.1.1 j hj), hfr.1.2.1, hfr.1.2.2⟩, hfr.2⟩
  -- the ghosts: CL after the swap (48), the rest kept
  have hg : ∀ j, j ≠ 48 → gOf σXs (cX.envAt k g s0.data) j = g j := fun j hj => by
    unfold gOf sv
    rw [show σXs.lookup j = none by simp only [σXs, List.lookup]; rw [show (j == 48) = false by simpa using hj]]
    rfl
  have h48 : gOf σXs (cX.envAt k g s0.data) 48 =
      BinOp.apply .merge .W8 (g 28) ((cX.envAt k g s0.data).load 3 0 1) := rfl
  refine ⟨_, hA.nextFO (B := cXs) hm (by rw [hpc]; rfl) (k0 := 18) (σ := σXs) (p := 3) (lim := limX) hedge
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq) (fun a ha => ?_)
    ⟨by rw [h48, low8_merge, hl3, hg 27 (by decide)], by rw [hg 27 (by decide), hg 25 (by decide)]; exact h27,
      fun hd => PS.of_eq (g := g) ⟨hd, fun f0 hf0 => by rw [← hsome f0 hf0]; exact hnf, (df_leaf hm).trans hdf,
        hsh, hbl, hon', fun a ha hm0 => (hkeep a (xa_off h (xn_xa ha)) (hxf a ha hm0)).trans (hkx a ha hm0)⟩
        fun j hj => hg j (by omega)⟩, hg 25 (by decide)⟩
  rcases ha with ha | ha
  · rcases inLim_append.mp ha with h1 | h1
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) eXs_cov (inLim_append.mpr (.inl h1)))
    · rcases inLim_append.mp h1 with h2 | h2
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) eXs_cov (inLim_append.mpr (.inr h2)))
      · obtain rfl := hR3 a h2
        rcases hown with h0 | h0 | h0
        · exact .inr (.inr (.inl (.inl h0)))
        · exact .inr (.inr (.inr h0))
        · exact .inr (.inr (.inl (.inr (.inr h0))))
  · exact ha.elim

omit [Host] in
/-- The flag's test at `cXs` (`test cl, cl`): CL the old flag, `done` at the block's index. -/
theorem cXs_test {g : Nat → BitVec 64}
    (hlow : low .W8 (g 48) = low .W8 (BitVec.ofNat 64 (if done (g 27).toNat then (1 : UInt8) else 0).toNat))
    (h27 : (g 27).toNat = first >>> (g 25).toNat) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 48) (g 48)) (BitVec.ofNat 64 0) =
      !done (first >>> (g 25).toNat) := by
  rw [flag_test, hlow, ← h27]
  cases done (g 27).toNat <;> decide

/-- **After the swap**: from `cXs`, the block's flag clear at the entry (`hnd`), to `cS`; under any step relation
that takes the steps within `absorb`'s accesses. The panic of a set flag (`wXsP303`) is unreachable: CL holds
the old flag, `done` at the block. -/
theorem cXs_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    (hnd : done (first >>> (g 25).toNat) = false) :
    Eventually tr (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
        (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 := by
  have hrt := apre_rt h
  obtain ⟨hlow, h27, hPS⟩ := hA.p
  have ht := cXs_test hlow h27
  rw [hnd] at ht
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wXs ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨_, hc, _⟩ => absurd hc.1 fun hc1 => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the set flag's panic
    simp only [SBool.eval, Sym.eval, Bool.not_eq_true'] at hc1
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 48) (g 48)) (BitVec.ofNat 64 0) = false at hc1
    rw [ht] at hc1
    exact absurd hc1 (by decide)
  obtain ⟨hd', h24f, hdf, hsh, hbl, hon, hkx⟩ := hPS hnd
  have hso : SameOutside s0.data.dmem s.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eS_ww
  have hk : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  refine .done _ ⟨_, hA.nextF (B := cS) hm hpc (k0 := 18) (σ := []) (p := 3) (lim := limF) eS_ok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eS_cov h)) .inr) ?_⟩
  rw [show gOf [] (cXs.envAt k g s0.data) = g from funext fun _ => rfl]
  exact ⟨hd', h24f, (df_leaf hm).trans hdf, hsh, hbl, hon.of_same hrt hso hk (once_off h) rfl,
    fun a ha hm0 => (hso a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)⟩

/-- **After the swap** (`cXs_stepR`). -/
theorem cXs_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    (hnd : done (first >>> (g 25).toNat) = false) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
        (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 :=
  cXs_stepR lift_step1 hp h hS hA hnd

/-- **The swap of the block's flag** to `cS`, for a block that fits and is not done (`MerkleFits`, `MerkleDone`):
its flag clear at the entry (`done_of_fits`). -/
theorem cX_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
      (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem)
    (hnd : ¬ MerkleDone (reg m0 .rdi) m0.dmem first) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
        (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 := by
  obtain ⟨⟨-, hsh, hbl, -⟩, -⟩ := hA.p
  have hd : done (first >>> (g 25).toNat) = false := by
    rw [Nat.pow_right_injective (le_refl 2) (hbl.1.symm.trans (hsh.2.2.1.trans (fits_rows h hfit)))]
    exact done_of_fits h hfit hnd
  exact .step _ _ (cX_xchg hp h hS hA) fun _ ⟨_, hA', h25⟩ => cXs_step hp h hS hA' (by rw [h25]; exact hd)

end

end

end ProverAsm.Commit.X64.Absorb
