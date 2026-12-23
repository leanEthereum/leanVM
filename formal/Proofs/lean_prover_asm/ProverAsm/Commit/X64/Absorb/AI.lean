module

public import ProverAsm.Commit.X64.Absorb.AH

/-!
# `MerkleBuilder::absorb`: a chunk's climb to the cut

Chunk `k`'s `c` leaves climb level by level between the scratch's two halves (`Bufs`): at `cI` level `t`'s
`c >> t` nodes are at ghost 38 (`PI`), and `hash_many_from_state_uninit` writes their parents at ghost 39
(`PK`, at `cK`). The model's climb of height `t` holds them (`Builder.climb`, `climb_succ`).

- `cI0_step`: from `cL` to the climb's first level (a cut tree);
- `cK_step`: from `cI`, a level's `hash_many_from_state_uninit`, to `cK`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (BufAt stackOf TableAt tableRegions)
open ProverAsm.Statement.Keccak (HashManyPre HashManyPost HashManySpec hashManyStack hashManyTables lanesOf)
open ProverAsm.Keccak.X64 (hashManyRd hashManyWr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

set_option Elab.async false

@[expose] public section

/-- The scratch's two halves, `x` and `y`, one each. -/
def Bufs (m0 : MachineData) (x y : BitVec 64) : Prop :=
  (x = frameAt m0 96 ∧ y = frameAt m0 8288) ∨ (x = frameAt m0 8288 ∧ y = frameAt m0 96)

theorem Bufs.swap {m0 : MachineData} {x y : BitVec 64} (h : Bufs m0 x y) : Bufs m0 y x := by
  rcases h with h | h
  exacts [.inr ⟨h.2, h.1⟩, .inl ⟨h.2, h.1⟩]

/-- The climb's level facts: chunk `k`'s climb of height `t`, its level `t`'s nodes at `X`. -/
abbrev ClimbAt (st : Builder) (first : Nat) (xs : List K) (c k t : Nat) (d : DataMem) (X : BitVec 64) : Prop :=
  LevelAt d ((cutSt st first xs c k).climb keccakF1600 0 (first + k * c) c t) t ((first + k * c) >>> t)
    (c >>> t) X

/-- At `cI`, chunk `k`'s level `t` below the cut next: its nodes at ghost 38, the other half at 39, their
count (42), the levels left (43). -/
def PI [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g d ∧ t < st.cut ∧ (g 43).toNat = st.cut - t ∧
    (g 42).toNat = (g 23).toNat >>> t ∧ Bufs m0 (g 38) (g 39) ∧
    ClimbAt st first xs (g 23).toNat k t d.dmem (g 38)

/-- At `cK`, after chunk `k`'s level `t`: level `t + 1`'s nodes at ghost 39, their count (42) and bytes (44). -/
def PK [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g d ∧ t < st.cut ∧ (g 43).toNat = st.cut - t ∧
    (g 42).toNat = (g 23).toNat >>> (t + 1) ∧ (g 44).toNat = 32 * ((g 23).toNat >>> (t + 1)) ∧
    Bufs m0 (g 38) (g 39) ∧ ClimbAt st first xs (g 23).toNat k (t + 1) d.dmem (g 39)

/-- `PH` sees the ghosts up to `37`. -/
theorem PH.of_eq [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {m0 : MachineData} {X Y : BitVec 64 → Prop}
    {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)}
    {done : Nat → Bool} {first : Nat} {xs : List K} {k : Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g d) (he : ∀ j, j ≤ 37 → g' j = g j) :
    PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g' d := by
  obtain ⟨hP, ⟨h33, h34, h35⟩, hkn⟩ := h
  refine ⟨by rw [he 23 (by omega)]; exact hP.of_eq fun j hj => he j (by omega), ⟨by rw [he 33 (by omega)]; exact h33,
    by rw [he 34 (by omega), he 31 (by omega)]; exact h34, by rw [he 35 (by omega), he 31 (by omega)]; exact h35⟩,
    by rw [he 20 (by omega), he 23 (by omega)]; exact hkn⟩

/-- A level's facts across a change of memory that keeps its bytes. -/
theorem LevelAt.of_agree {d d' : DataMem} {s : Builder} {j f m : Nat} {X : BitVec 64} (h : LevelAt d s j f m X)
    (he : ∀ i < m, ∀ t < 32, d'.get? (X + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 t) =
      d.get? (X + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 t)) : LevelAt d' s j f m X := by
  intro i hi
  obtain ⟨v, hv, hb⟩ := h i hi
  refine ⟨v, hv, fun t ht => ?_⟩
  rw [length_digestBytes] at ht
  rw [← hb t (by rw [length_digestBytes]; exact ht)]
  exact he i hi t ht

/-- **The chunk's sizes**: `c = 2^q` leaves, `cut ≤ q ≤ 8`, its first leaf a multiple of `c`. -/
theorem chunk_shape {st : Builder} {first : Nat} {xs : List K} {g : Nat → BitVec 64} (hsh : Shape st xs g)
    (hbl : Block st first g) (hc0 : st.cut ≠ 0) (hc8 : st.cut ≤ 8) (k : Nat) :
    ∃ q, (g 23).toNat = 2 ^ q ∧ st.cut ≤ q ∧ q ≤ 8 ∧ (first + k * (g 23).toNat) % (g 23).toNat = 0 := by
  obtain ⟨-, -, -, h23, -, hcs⟩ := hsh
  obtain ⟨hpow, -, hal, -⟩ := hbl
  obtain ⟨hpos, -⟩ := hcs hc0
  generalize (g 25).toNat = b at hpow
  rw [hpow, Nat.shiftRight_eq_div_pow] at hpos
  have hcb : st.cut ≤ b := by
    by_contra hlt
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hpos
    omega
  refine ⟨min b 8, ?_, by omega, by omega, ?_⟩
  · rw [h23, hpow]
    rcases Nat.le_total b 8 with h8 | h8
    · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h8), Nat.min_eq_left h8]
    · rw [Nat.min_eq_right (show 256 ≤ 2 ^ b from Nat.pow_le_pow_right (by decide) h8 |>.trans_eq' rfl),
        Nat.min_eq_right h8]; rfl
  · have hd : (g 23).toNat ∣ (g 20).toNat := by
      rw [h23, hpow]
      rcases Nat.le_total b 8 with h8 | h8
      · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h8)]
      · rw [Nat.min_eq_right (show 256 ≤ 2 ^ b from Nat.pow_le_pow_right (by decide) h8 |>.trans_eq' rfl)]
        exact Nat.pow_dvd_pow 2 h8
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal))

/-- Below the cut, a level's count and first index are even. -/
theorem level_even {c f q cut t : Nat} (hc : c = 2 ^ q) (hcq : cut ≤ q) (hf : f % c = 0) (ht : t < cut) :
    (c >>> t) % 2 = 0 ∧ (f >>> t) % 2 = 0 ∧ 2 ≤ c >>> t := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  obtain ⟨r, rfl⟩ : 2 ^ q ∣ f := Nat.dvd_of_mod_eq_zero (hc ▸ hf)
  have h1 : 2 ^ q / 2 ^ t = 2 ^ (q - t) := Nat.pow_div (by omega) (by decide)
  have h2 : 2 ^ q * r / 2 ^ t = 2 ^ (q - t) * r := by
    rw [Nat.mul_comm, Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega)), h1, Nat.mul_comm]
  have h3 : 2 ^ (q - t) = 2 * 2 ^ (q - t - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [hc, h1, h2, h3]
  refine ⟨by simp, by rw [Nat.mul_assoc]; simp, by have := Nat.two_pow_pos (q - t - 1); omega⟩

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- The scratch's halves' bytes, by address: from offset `96` to `16480` of the frame. -/
theorem bufs_range (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {x y : BitVec 64} (hb : Bufs m0 x y) {n : Nat}
    (hn8 : n ≤ 8192) {a : BitVec 64} (ha : InRange x n a) :
    (rspOf m0).toNat - fsz + 96 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz + 16480 := by
  have f96 := frameAt_toNat hrt hS (o := 96) (by decide)
  have f82 := frameAt_toNat hrt hS (o := 8288) (by decide)
  have := (stack_facts hrt).2
  have h88 : (rspOf m0).toNat - fsz ≤ (rspOf m0).toNat - 16528 := Nat.sub_le_sub_left (by decide) _
  rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [inRange_iff (by rw [f96]; omega), f96] at ha; omega
  · rw [inRange_iff (by rw [f82]; omega), f82] at ha; omega

/-- **The scratch's halves**: buffers of a callee, `8192` bytes each, apart. -/
theorem bufs_facts (hrt : RtPre rt S σ0 m0) {Sc : Nat} (hSc : Sc + fsz ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {x y : BitVec 64}
    (hb : Bufs m0 x y) {n n' : Nat} (hn : 0 < n) (hn8 : n ≤ 8192) (hn' : 0 < n') (hn8' : n' ≤ 8192) :
    BufAt d Sc x n ∧ Apart x n y n' ∧
      (∀ {b : BitVec 64} {m : Nat}, OffStack m0 S b m → Apart x n b m) ∧
      ∀ a, InRange x n a → (rspOf m0).toNat - fsz + 96 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - fsz + 16480 := by
  have hS : fsz ≤ S := by omega
  have f96 := frameAt_toNat hrt hS (o := 96) (by decide)
  have f82 := frameAt_toNat hrt hS (o := 8288) (by decide)
  have h96 : 96 + n ≤ fsz + 8 := by
    have : 96 + 8192 ≤ fsz + 8 := by decide
    omega
  have h82 : 8288 + n ≤ fsz + 8 := by
    have : 8288 + 8192 ≤ fsz + 8 := by decide
    omega
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨frame_buf hrt hSc hk hrsp (by decide) h96 hn, ?_, fun ho => frame_apart hrt hS h96 hn ho,
      fun a ha => ?_⟩
    · unfold Apart; rw [f96, f82]; omega
    · rw [inRange_iff (by rw [f96]; have := (stack_facts hrt).2; omega), f96] at ha; omega
  · refine ⟨frame_buf hrt hSc hk hrsp (by decide) h82 hn, ?_, fun ho => frame_apart hrt hS h82 hn ho,
      fun a ha => ?_⟩
    · unfold Apart; rw [f96, f82]; omega
    · rw [inRange_iff (by rw [f82]; have := (stack_facts hrt).2; omega), f82] at ha; omega

/-- **`hash_many_from_state_uninit`'s entry state** on a level of the scratch: `m` nodes at `x`, `64` bytes
per input, `ZERO_STATE`, the parents' slots at `y`. -/
theorem hashManyPre_at (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sh : Nat}
    (hSh : hashManyStack Sh + fsz ≤ S) {d1 : MachineData} (hdf : d1.df = false) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d1.dmem.get? a = m0.dmem.get? a)
    {x y : BitVec 64} (hb : Bufs m0 x y) {m : Nat} (hm2 : m % 2 = 0) (hm0 : 2 ≤ m) (hm : m ≤ 256)
    (hrdi : reg d1 .rdi = x) (hrsi : (reg d1 .rsi).toNat = 32 * m) (hrdx : (reg d1 .rdx).toNat = 64)
    (hrcx : reg d1 .rcx = (Kraken.label! zeroStateTable.1).toBitVec) (hr8 : reg d1 .r8 = y)
    (hr9 : (reg d1 .r9).toNat = 32 * (m / 2)) :
    HashManyPre Sh d1 := by
  have hrt := apre_rt h
  have hS : fsz ≤ S := by omega
  have hBT : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht => by
    unfold absorbTables; exact List.mem_cons_of_mem _ ht
  have hZ : zeroStateTable ∈ absorbTables := List.mem_cons_self
  obtain ⟨hbx, -, -, -⟩ := bufs_facts hrt hSh hk hrsp hb (n := 32 * m) (n' := 32 * (m / 2)) (by omega) (by omega)
    (by omega) (by omega)
  obtain ⟨hby, hyx, hyoff, -⟩ := bufs_facts hrt hSh hk hrsp hb.swap (n := 32 * (m / 2)) (n' := 32 * m) (by omega)
    (by omega) (by omega) (by omega)
  have hZt := tableAt_callee h hSh hk hrsp hmine hZ
  refine ⟨hdf, stackOk_callee hrt hSh hk hrsp, fun t ht => tableAt_callee h hSh hk hrsp hmine (hBT t ht),
    by rw [hr9]; omega, by rw [hr9]; omega, by rw [hrsi, hr9, hrdx]; omega, by rw [hrdi, hrsi]; exact hbx,
    by rw [hrcx]; exact hZt.2, by rw [hr8, hr9]; exact hby, by rw [hr8, hr9, hrdi, hrsi]; exact hyx,
    by rw [hr8, hr9, hrcx]; exact hyoff (apre_tables h _ hZ).2.2,
    fun t ht => by rw [hr8, hr9]; exact hyoff (apre_tables h t (hBT t ht)).2.2, ?_⟩
  rw [hr8, hr9]
  refine gotAt_callee h hSh hrsp hmine (by simp [absorbGot]) (List.pairwise_singleton _ _) fun l hl a ha => ?_
  obtain rfl := List.mem_singleton.mp ha
  obtain ⟨-, hnw, hap, -⟩ := (apre_got h).1.1 l (by simp at hl; subst hl; simp [absorbGot])
  exact apart_symm (hyoff ⟨hnw, hap⟩)

/-- `ZERO_STATE`'s lanes, as at the entry: the zero state. -/
theorem zero_lanes (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {d : DataMem}
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d.get? a = m0.dmem.get? a) :
    lanesOf (NativeRustcX64.bytesOf d (Kraken.label! zeroStateTable.1).toBitVec 200) = Vector.replicate 25 0 := by
  have hZ : zeroStateTable ∈ absorbTables := List.mem_cons_self
  have hPmem : (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups fp xs := by simp [aRs, builderRegions]
  have hBR : ((Kraken.label! zeroStateTable.1).toBitVec, zeroStateTable.2.length) ∈ tableRegions absorbTables :=
    List.mem_map.mpr ⟨_, hZ, rfl⟩
  obtain ⟨⟨hb, -⟩, hm, hnw, -⟩ := apre_tables h _ hZ
  have hr : ((Kraken.label! zeroStateTable.1).toBitVec, zeroStateTable.2.length) ∈
      aRs m0 st np up ups fp xs ++ tableRegions absorbTables := List.mem_append_right _ hBR
  have hapB : ∀ x ∈ aRs m0 st np up ups fp xs,
      Apart x.1 x.2 (Kraken.label! zeroStateTable.1).toBitVec zeroStateTable.2.length :=
    fun x hx => (List.pairwise_append.mp (apre_regions h).2).2.2 x hx _ hBR
  have hb' : BytesAt d (Kraken.label! zeroStateTable.1).toBitVec zeroStateTable.2 := fun i hi => by
    rw [hmine _ (rmine h hr hm (fun x hx => apart_symm (hapB x (mem_aRs_of_tail hx))) hi)
      (not_once h hnw (apart_symm (hapB _ hPmem)) hi)]
    exact hb i hi
  have e := bytesOf_of_bytesAt hb'
  rw [show zeroStateTable.2.length = 200 from rfl] at e
  rw [e]
  exact lanesOf_zero

end

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **From `cL` to the climb's first level**: a cut tree climbs; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cI0_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {kc : Nat} {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cL
      (PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g s0) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc 0) g' s)
      s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hPH, hlev⟩ := hA.p
  have hc0 := hPH.1.2.2.2.2.2.1.1
  have hc23 := hPH.1.2.2.2.2.2.1
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cL.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cL.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cL = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, u320, -⟩ := apre_b h
  have l320 := load_mineB hrt hS hA hDB hb1 hnwP (o := 320) (by omega) (.inr (by omega)) u320
    (p_mine8 h (by omega))
  have hcut8 : st.cut ≤ 8 := (apre_flags h).1
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wL ⟨rfl, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => absurd hc.1 ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an uncut tree does not climb
    simp only [SBool.eval, Sym.eval]
    rw [l320, and_self_apply, eq_apply, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [decide_eq_true_eq]
    omega
  have hso := (hm.sameOutside_within hA.wf eI0_ww)
  have hfr0 : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hσ : ∀ j, j ≤ 37 → gOf σI0 (cL.envAt k g s0.data) j = g j := fun j hj => by
    unfold gOf sv
    rw [show σI0.lookup j = none by
      simp only [σI0, List.lookup]
      repeat' (rw [show (j == _) = false by simp; omega])]
    rfl
  refine .done _ ⟨_, hA.nextF (B := cI) hm hpc (k0 := 18) (σ := σI0) (p := 3) (lim := limF) eI0_ok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eI0_cov h)) .inr) ?_⟩
  have hk1 : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  refine ⟨?_, hc0.bot_lt, ?_, ?_, ?_, ?_⟩
  · have hP := hPH.of_eq hσ
    refine ⟨PB.of_same h (by simp) (by simp) hP.1 (hso.mono fun a ha => ?_) hk1
      ((df_leaf hm).trans hPH.1.2.2.1) fun _ _ => rfl, hP.2⟩
    have := inLim_frame (n := 96) hrt hS hb0' ha
    have h88 : (rspOf m0).toNat - fsz ≤ (rspOf m0).toNat - 88 := Nat.sub_le_sub_left (by decide) _
    have hS88 : 88 ≤ S := Nat.le_trans (by decide) hS
    exact frame_scratch_of hrt hS this.1 (by have := this.2; omega)
  · show ((cL.envAt k g s0.data).load 1 320 8).toNat = st.cut - 0
    rw [l320, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.sub_zero]
  · show (g 23).toNat = _
    rw [hσ 23 (by omega), Nat.shiftRight_zero]
  · left
    exact ⟨eval_ptr hb0' 96, eval_ptr hb0' 8288⟩
  · show LevelAt _ _ 0 ((first + kc * (gOf σI0 (cL.envAt k g s0.data) 23).toNat) >>> 0) _ _
    rw [hσ 23 (by omega), Nat.shiftRight_zero, Nat.shiftRight_zero]
    rw [show gOf σI0 (cL.envAt k g s0.data) 38 = frameAt m0 96 from eval_ptr hb0' 96]
    refine hlev.of_agree fun i hi t ht => hso _ ?_
    intro ha
    have := inLim_frame (n := 96) hrt hS hb0' ha
    have h256 : (g 23).toNat ≤ 256 := by rw [hPH.1.2.2.2.1.2.2.2.1]; exact Nat.min_le_right _ _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, frameAt_add_toNat hrt hS (by show _ < 16528 + 8; omega)] at this
    omega

/-- **From `cL` to the climb's first level** (`cI0_stepR`). -/
theorem cI0_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {kc : Nat} {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cL
      (PL rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g s0) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc 0) g' s)
      s0 :=
  cI0_stepR lift_step1 hp h hS hA

/-- **A level of chunk `k`'s climb**: from `cI`, `hash_many_from_state_uninit` of level `t`'s nodes into
the other half of the scratch, to `cK` with level `t + 1`; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cK_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sh : Nat} (hSh : hashManyStack Sh + fsz ≤ S) (hspec : HashManyR σ0 S m0 st np first xs tr Sh) {kc t : Nat}
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g' s)
      s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hPH, htc, h43, h42, hbufs, hclimb⟩ := hA.p
  obtain ⟨hPB, -, -⟩ := id hPH
  obtain ⟨-, -, hdf, hsh, hbl, ⟨hc0, -⟩, -⟩ := id hPB
  obtain ⟨q, hcq, hcutq, hq8, hfq⟩ := chunk_shape hsh hbl hc0 (apre_flags h).1 kc
  obtain ⟨hme, hfe, hm2⟩ := level_even hcq hcutq hfq htc
  have hm256 : (g 23).toNat >>> t ≤ 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.div_le_self _ _) (hcq ▸ Nat.pow_le_pow_right (by decide) hq8)
  generalize hmdef : (g 23).toNat >>> t = m at hme hm2 hm256 h42
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cI.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cI = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  refine At2.walkR hlift hp hA (cut_in h hS hA rfl rfl rfl) (cuts := cuts) (jt := jumpTable code) wI ⟨rfl, trivial⟩
    ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eK_ww
  have hso := hm.sameOutside_within hA.wf eK_ww96
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno =>
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb => hno (once_of_lt hnwP hb))
  -- the call's arguments
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wI_call_regs.2.2.2.2.2.2]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrdi : reg s1.data .rdi = g 38 := hm.regs .rdi _ wI_call_regs.1
  have hrsi : (reg s1.data .rsi).toNat = 32 * m := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wI_call_regs.2.1]
    show (BinOp.apply .shl .W64 (g 42) (BitVec.ofNat 64 5)).toNat = _
    rw [shl5_toNat _ (by omega), h42]
  have hrdx : (reg s1.data .rdx).toNat = 64 := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wI_call_regs.2.2.1]; rfl
  have hrcx : reg s1.data .rcx = (Kraken.label! zeroStateTable.1).toBitVec :=
    hm.regs .rcx _ wI_call_regs.2.2.2.1
  have hr8 : reg s1.data .r8 = g 39 := hm.regs .r8 _ wI_call_regs.2.2.2.2.1
  have hhalf : (BinOp.apply .shr .W64 (g 42) (BitVec.ofNat 64 1)).toNat = m / 2 := by
    rw [shr_apply_toNat _ (by decide), h42, Nat.shiftRight_one]
  have hr9 : (reg s1.data .r9).toNat = 32 * (m / 2) := by
    rw [show reg s1.data .r9 = _ from hm.regs .r9 _ wI_call_regs.2.2.2.2.2.1]
    show (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (g 42) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 5)).toNat = _
    rw [shl5_toNat _ (by rw [hhalf]; omega), hhalf]
  have hPc : HashManyPre Sh s1.data :=
    hashManyPre_at h hSh ((df_leaf hm).trans hdf) hk0 hrsp hmine (x := g 38) (y := g 39) hbufs hme hm2 hm256 hrdi hrsi hrdx
      hrcx hr8 hr9
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cI.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  obtain ⟨σ, fpp, hσ, -⟩ := id hPB.2.2.2.2.2.2.1
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eK_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho => (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  obtain ⟨-, -, -, hY⟩ := bufs_facts hrt hSh hk0 hrsp hbufs.swap (n := 32 * (m / 2)) (n' := 32 * m) (by omega)
    (by omega) (by omega) (by omega)
  have hfr0 : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  -- the call's accesses, within `absorb`'s
  have h16 : 16480 ≤ fsz + 8 := Nat.le_of_ble_eq_true rfl
  have hwr : ∀ q, hashManyWr Sh s1.data q → absorbWr σ0 S m0 st np first xs q := by
    intro q hq
    rcases hq with hq | hq
    · exact .inl (callee_stack hrt hSh hrsp hq).1
    · rw [hr8, hr9] at hq
      exact .inl (frame_scratch_of hrt hS (by have := (hY q hq).1; omega) (by have := (hY q hq).2; omega))
  have hrd : ∀ q, hashManyRd Sh s1.data q → absorbRd σ0 S m0 st np first xs q := by
    intro q hq
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (hwr q hq)
    · rw [hrdi, hrsi] at hq
      have hX38 := (bufs_facts hrt hSh hk0 hrsp hbufs (n := 32 * m) (n' := 32 * (m / 2)) (by omega) (by omega)
        (by omega) (by omega)).2.2.2 q hq
      exact .inl (.inl (frame_scratch_of hrt hS (by omega) (by omega)))
    · rw [hrcx] at hq
      exact .inr (.inr (.inr (.inl ⟨_, List.mem_map.mpr ⟨zeroStateTable, List.mem_cons_self, rfl⟩, hq⟩)))
    · obtain ⟨t, ht, hq⟩ := hq
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      exact .inr (.inr (.inr (.inl ⟨_, List.mem_map.mpr ⟨t', List.mem_cons_of_mem _ ht', rfl⟩, hq⟩)))
    · exact .inr (.inr (.inr (.inr (.inr ⟨"memcpy", by decide, hq⟩))))
  refine Eventually.monoR (At2.callR hA hm hpc hspec ⟨hPc, hrd, hwr⟩ rfl (B := cK) (σ := σK) (res := []) (resM := []) (p := 3)
    (lim := limF) (clim := climS) (cp := []) (H' := fun _ _ => False)
    (P' := PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t)
    (Rc := fun a => scratch s1.data (hashManyStack Sh) a) eK_ok ?_)
    fun s hs => ⟨_, hs⟩
  intro st2 hpost
  obtain ⟨hout, ⟨hfr, hsv⟩, hdf2⟩ := hpost
  rw [hrdi, hrsi, hrdx, hrcx, hr8, hr9, zero_lanes h hmine] at hout
  rw [hr8, hr9] at hfr
  have hscr : ∀ a, InRange (g 39) (32 * (m / 2)) a → InLim (cI.envAt k g s0.data) climS a := fun a ha => by
    have := hY a ha
    exact ⟨_, List.mem_singleton_self _, _, _, hb0', by rw [hfr0]; dsimp only; omega, by rw [hfr0]; dsimp only; omega⟩
  refine ⟨⟨hfr.mono fun a ha => ha.elim (fun ho => .inl (hscr a ho)) (fun hs => .inr (.inl hs)),
      fun a hs => .inl (callee_out hrt hSh hrsp hs).1,
      fun r b n hr i hi hrc => (hregOk r b n hr).call_apart hrt hSh hX hσ1 hrsp (G := fun _ => False)
        (fun a h => h.elim) hi (.inr (.inl hrc)), hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eK_cov h))
      (fun h => .inr (.inl h)), ?_⟩
  -- at `cK`
  have hgC : ∀ j, j ≠ 42 → j ≠ 44 → gC σK [] [] (cI.envAt k g s0.data) st2.data j = g j := fun j h1 h2 => by
    show (sv σK j).eval _ = _
    unfold sv
    rw [show σK.lookup j = none by
      simp only [σK, List.lookup]
      rw [show (j == 42) = false by simpa using h1, show (j == 44) = false by simpa using h2]]
    rfl
  have hs2 : SameOutside s1.data.dmem st2.data.dmem (scratchRet m0 S) := hfr.mono fun a ha => ha.elim
    (fun ho => frame_scratch_of hrt hS (by have := (hY a ho).1; omega) (by have := (hY a ho).2; have := h16; omega))
    (fun h' => (callee_stack hrt hSh hrsp (scratchRet_of_scratch h')).1)
  refine ⟨(hPH.of_eq fun j hj => hgC j (by omega) (by omega)) |> fun hP => ?_, htc, by rw [hgC 43 (by decide) (by decide)]; exact h43,
    ?_, ?_, by rw [hgC 38 (by decide) (by decide), hgC 39 (by decide) (by decide)]; exact hbufs, ?_⟩
  · exact ⟨PB.of_same h (by simp) (by simp) hP.1 (fun a ha => (hs2 a ha).trans (hleafS a ha))
      (hk1.trans hsv.2) hdf2 fun _ _ => rfl, hP.2⟩
  · show (BinOp.apply .shr .W64 (g 42) (BitVec.ofNat 64 1)).toNat = (gC σK [] [] (cI.envAt k g s0.data) st2.data 23).toNat >>> (t + 1)
    rw [hhalf, hgC 23 (by decide) (by decide), Nat.shiftRight_succ, hmdef]
  · show (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (g 42) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 5)).toNat =
      32 * ((gC σK [] [] (cI.envAt k g s0.data) st2.data 23).toNat >>> (t + 1))
    rw [shl5_toNat _ (by rw [hhalf]; omega), hhalf, hgC 23 (by decide) (by decide), Nat.shiftRight_succ, hmdef]
  · -- the level climbed
    rw [hgC 23 (by decide) (by decide), hgC 39 (by decide) (by decide)]
    unfold ClimbAt
    rw [climb_succ, Nat.zero_add, Nat.shiftRight_succ, Nat.shiftRight_succ, hmdef]
    have hcl : ClimbAt st first xs (g 23).toNat kc t s1.data.dmem (g 38) := by
      refine hclimb.of_agree fun i hi u hu => hso _ fun ha => ?_
      have h1 := inLim_frame (n := 96) hrt hS hb0' ha
      rw [hmdef] at hi
      have h2 := (bufs_facts hrt hSh hk0 hrsp hbufs (n := 32 * m) (n' := 32 * (m / 2)) (by omega) (by omega)
        (by omega) (by omega)).2.2.2 _ (Runtime.inRange_add (a := g 38) (show 32 * i + u < 32 * m by omega))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
      omega
    rw [ClimbAt, hmdef] at hcl
    rw [Nat.mul_div_cancel_left _ (by decide)] at hout
    exact level_hashMany hcl hme hfe hout

/-- **A level of chunk `k`'s climb** (`cK_stepR`). -/
theorem cK_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sh : Nat} (hSh : hashManyStack Sh + fsz ≤ S) (hspec : HashManySpec Sh) {kc t : Nat}
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g' s)
      s0 :=
  cK_stepR lift_step1 hp h hS hSh hspec.toAbsorbR hA

/-- **The climb's next level**: from `cK` after level `t`, below the cut, to `cI` with level `t + 1`. -/
theorem cI_next {tr : MachineState → (MachineState → Prop) → Prop} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {kc t : Nat} {g : Nat → BitVec 64} {s0 s : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0)
    (hm : Match (cK.envAt k g s0.data) wK.S0 s.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 43) (.lit 1)) (.lit 0))).eval (cK.envAt k g s0.data) = true)
    (hpc : s.pc = Host.addrOf (k + cI.i)) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cI
      (PI rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc (t + 1)) g' s)
      s := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hPH, htc, h43, h42, h44, hbufs, hclimb⟩ := hA.p
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cK.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hso := hm.sameOutside_within hA.wf eI_ww
  have hk1 : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have h88 : (rspOf m0).toNat - fsz ≤ (rspOf m0).toNat - 88 := Nat.sub_le_sub_left (by decide) _
  have hS88 : 88 ≤ S := Nat.le_trans (by decide) hS
  -- the levels left
  have hsub : (BinOp.apply .sub .W64 (g 43) (BitVec.ofNat 64 1)).toNat = st.cut - (t + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [h43]; have := (apre_flags h).1; omega
  have htc' : t + 1 < st.cut := by
    simp only [SBool.eval, Sym.eval] at hc
    change (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 43) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true at hc
    rw [eq_apply, hsub, BitVec.toNat_ofNat] at hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    omega
  have hσ : ∀ j, j ≤ 37 → gOf σI (cK.envAt k g s0.data) j = g j := fun j hj => by
    unfold gOf sv
    rw [show σI.lookup j = none by
      simp only [σI, List.lookup]
      repeat' (rw [show (j == _) = false by simp; omega])]
    rfl
  refine .done _ ⟨_, hA.nextF (B := cI) hm hpc (k0 := 18) (σ := σI) (p := 3) (lim := limF) eI_ok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eI_cov h)) .inr) ?_⟩
  have hsc : SameOutside s0.data.dmem s.data.dmem (scratchRet m0 S) := hso.mono fun a ha => by
    have := inLim_frame (n := 96) hrt hS hb0' ha
    exact frame_scratch_of hrt hS this.1 (by have := this.2; omega)
  have hP := hPH.of_eq hσ
  refine ⟨⟨PB.of_same h (by simp) (by simp) hP.1 hsc hk1 ((df_leaf hm).trans hPH.1.2.2.1) fun _ _ => rfl, hP.2⟩,
    htc', ?_, ?_, ?_, ?_⟩
  · show (BinOp.apply .sub .W64 (g 43) (BitVec.ofNat 64 1)).toNat = _
    exact hsub
  · show (g 42).toNat = (gOf σI (cK.envAt k g s0.data) 23).toNat >>> (t + 1)
    rw [hσ 23 (by omega)]; exact h42
  · exact hbufs.swap
  · show ClimbAt st first xs (gOf σI (cK.envAt k g s0.data) 23).toNat kc (t + 1) s.data.dmem (g 39)
    rw [hσ 23 (by omega)]
    obtain ⟨-, -, -, hsh, hbl, ⟨hc0, -⟩, -⟩ := hPH.1
    obtain ⟨q, hcq, hcutq, hq8, hfq⟩ := chunk_shape hsh hbl hc0 (apre_flags h).1 kc
    have hm1 : (g 23).toNat >>> (t + 1) ≤ 128 := by
      rw [Nat.shiftRight_eq_div_pow, hcq, Nat.pow_div (by omega) (by decide)]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (show 2 ^ 7 ≤ 128 by decide)
    refine hclimb.of_agree fun i hi u hu => hso _ fun ha => ?_
    have h1 := inLim_frame (n := 96) hrt hS hb0' ha
    have h2 := bufs_range hrt hS hbufs.swap (n := 32 * ((g 23).toNat >>> (t + 1))) (by omega)
      (Runtime.inRange_add (a := g 39) (show 32 * i + u < 32 * ((g 23).toNat >>> (t + 1)) by omega))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    omega

end

end

end ProverAsm.Commit.X64.Absorb
