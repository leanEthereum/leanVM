module

public import ProverAsm.Commit.X64.Absorb.A4
public import ProverAsm.Commit.X64.Absorb.C8
public import ProverAsm.Commit.X64.Absorb.Bits
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Hole

/-!
# `MerkleBuilder::absorb`: from `c8` to the claim

The block's checks: `n` a power of two, `first` a multiple of it, `first + n ≤ N` (`Block`, the add exact
since `first ≤ N`). Then the flags: initialized (the `Once` word `0`, the flags `fp`), to `c13`; or not (the
word `3`), and `OnceLock::initialize` (`OnceInitSpec`) makes `N >> log2 n` fresh clear flags, to `cO`. At
both the builder's `OnceLock` holds the flags (`OnceAt`), since from the claim on its bytes are dirty.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf usize_leaf)

open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The shape's facts from `c8` on: the row's bytes (ghost 22), the rows' (21), their count `n` (20), the
chunk `min(n, 256)` (23), the rows whole, and for a cut tree at least `2^cut` leaves of whole chunks. -/
def Shape (st : Builder) (xs : List K) (g : Nat → BitVec 64) : Prop :=
  (g 22).toNat = st.leaves.rowBytes ∧ (g 21).toNat = 8 * xs.length ∧
    (g 20).toNat = 8 * xs.length / st.leaves.rowBytes ∧ (g 23).toNat = min (g 20).toNat 256 ∧
    (g 20).toNat * st.leaves.rowBytes = 8 * xs.length ∧
    (st.cut ≠ 0 → 0 < (g 20).toNat >>> st.cut ∧ (g 20).toNat % (g 23).toNat = 0)

/-- The block: `n = 2^(g 25)` rows at `first`, a multiple of `n`, inside the tree's leaves; the blocks'
count `N >> (g 25)` (ghost 24). -/
def Block (st : Builder) (first : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 20).toNat = 2 ^ (g 25).toNat ∧ (g 25).toNat < 64 ∧ first % (g 20).toNat = 0 ∧
    first + (g 20).toNat ≤ st.numLeaves ∧ (g 24).toNat = st.numLeaves >>> (g 25).toNat

/-- The runtime at `σ` keeps what was live at `σ0`, its one new live block the flags `fp'` if there were none
(`fp`), and the `OnceLock`'s padding, the builder's bytes `308` to `312`, is as at the entry `m0`. -/
def OnceKeep (σ0 σ : RtState) (fp : Option (BitVec 64 × Nat)) (fp' : BitVec 64 × Nat) (m0 d : MachineData) :
    Prop :=
  KeepsLive σ0 σ ∧ (∀ b ∈ σ.live, b ∈ σ0.live ∨ (fp = none ∧ b = fp')) ∧
    ∀ i, 308 ≤ i → i < 312 →
      d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)

/-- `OnceKeep` in memory that agrees on the `OnceLock`'s 24 bytes. -/
theorem OnceKeep.of_agree {σ0 σ : RtState} {fp : Option (BitVec 64 × Nat)} {fp' : BitVec 64 × Nat}
    {m0 d d' : MachineData} (h : OnceKeep σ0 σ fp fp' m0 d)
    (he : ∀ i < 24, d'.dmem.get? (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i) =
      d.dmem.get? (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i)) : OnceKeep σ0 σ fp fp' m0 d' :=
  ⟨h.1, h.2.1, fun i h1 h2 => by
    have e := he (i - 288) (by omega)
    simp only [off] at e
    rw [addr_add, show 288 + (i - 288) = i by omega] at e
    rw [e]; exact h.2.2 i h1 h2⟩

/-- The runtime at `σ`, which keeps what was live and owns only what it owned or what was not data memory
at the entry, its one new live block the flags if there were none (`OnceKeep`); the builder's `OnceLock`
holding `fp'`'s flags, its padding as at the entry: each flag the runtime's at the entry, not data
memory then or in `X` (the builder's buffers), none the runtime's now and none on the stack, flag `i` the
byte `1` if block `i` is done; if there were no flags, `g 24` of them in a fresh heap block, else `fp`'s; the
hole left alone since the entry (`HoleKept`). -/
def OnceAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (X : BitVec 64 → Prop)
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ fp', RtIn rt σ0 m0 (fun _ => False) σ d ∧ OnceKeep σ0 σ fp fp' m0 d ∧
    OnceLockAt d.dmem (off (reg m0 .rdi) 288) (some fp') ∧ NoWrap fp'.1 fp'.2 ∧
    (∀ i < fp'.2, (σ0.own (off fp'.1 i) ∨ Unm m0 (off fp'.1 i) ∨ X (off fp'.1 i)) ∧ ¬σ.own (off fp'.1 i) ∧
      ¬scratchRet m0 S (off fp'.1 i) ∧ d.dmem.get? (off fp'.1 i) = some (if done i then 1 else 0)) ∧
    (fp = none → fp'.2 = (g 24).toNat ∧ Fresh S σ0 σ m0 d fp'.1 fp'.2) ∧
    (∀ f, fp = some f → fp' = f) ∧ HoleKept m0 d

/-- At `cO` and `c13`: the shape, the block, the flags; the bytes `Y` (the nodes and the counters) as at the
entry where they were data memory. -/
def PO [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ Shape st xs g ∧ Block st first g ∧ OnceAt rt S σ0 m0 X fp done g d ∧
    ∀ a, Y a → (m0.dmem.get? a).isSome → d.dmem.get? a = m0.dmem.get? a

/-- `σO` keeps ghosts 20 to 23. -/
theorem gO_low [Kraken.Labels] {E : Env} {j : Nat} (h20 : 20 ≤ j) (h23 : j ≤ 23) : gOf σO E j = E.vars j := by
  unfold gOf sv
  rcases (by omega : j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23) with rfl | rfl | rfl | rfl <;> rfl

/-- The shape survives an edge that keeps ghosts 20 to 23. -/
theorem Shape.of_eq {st : Builder} {xs : List K} {g g' : Nat → BitVec 64} (h : Shape st xs g)
    (he : ∀ j, 20 ≤ j → j ≤ 23 → g' j = g j) : Shape st xs g' := by
  obtain ⟨h22, h21, h20, h23, hmul, hcut⟩ := h
  have e20 := he 20 (by decide) (by decide)
  have e21 := he 21 (by decide) (by decide)
  have e22 := he 22 (by decide) (by decide)
  have e23 := he 23 (by decide) (by decide)
  refine ⟨by rw [e22]; exact h22, by rw [e21]; exact h21, by rw [e20]; exact h20, by rw [e23, e20]; exact h23,
    by rw [e20]; exact hmul, by rw [e20, e23]; exact hcut⟩

/-- The block survives an edge that keeps ghosts 20, 24 and 25. -/
theorem Block.of_eq {st : Builder} {first : Nat} {g g' : Nat → BitVec 64} (h : Block st first g)
    (e20 : g' 20 = g 20) (e24 : g' 24 = g 24) (e25 : g' 25 = g 25) : Block st first g' := by
  unfold Block; rw [e20, e24, e25]; exact h

/-- The `OnceLock`'s flags in memory that agrees on its 24 bytes and keeps what was data memory. -/
theorem onceLockAt_of_agree {d d' : DataMem} {q f : BitVec 64} {n : Nat} (h : OnceLockAt d q (some (f, n)))
    (he : ∀ i < 24, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) (hk : Kept d d') :
    OnceLockAt d' q (some (f, n)) := by
  obtain ⟨w, u0, u8, hm⟩ := h
  refine ⟨WordAt.of_agree w fun i hi => ?_, ProverAsm.Bus.X64.UsizeAt.of_eq u0 fun i hi => he i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq u8 fun i hi => ?_, fun i hi => hk _ (hm i hi)⟩
  · simp only [off]; rw [addr_add]; exact he _ (by omega)
  · simp only [off]; rw [addr_add]; exact he _ (by omega)

/-- **The flags across a change of memory** off the stack and in bytes `R`, data memory at the entry and
none of the runtime's, keeping what was data memory, with the `OnceLock`'s bytes and the flags outside. The
hole stays alone: the stack and `R` are data memory at the entry. -/
theorem OnceAt.of_sameR [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {X : BitVec 64 → Prop}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hrt : RtPre rt S σ0 m0) (h : OnceAt rt S σ0 m0 X fp done g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem (fun a => scratchRet m0 S a ∨ R a)) (hk : Kept d.dmem d'.dmem)
    (hp : ∀ i < 24, ¬scratchRet m0 S (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i) ∧
      ¬R (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i))
    (hR : ∀ a, R a → ¬σ0.own a ∧ (m0.dmem.get? a).isSome)
    (hRg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i))
    (hf : ∀ (σ : RtState) (fp' : BitVec 64 × Nat), (fp = none → Fresh S σ0 σ m0 d fp'.1 fp'.2) →
      (∀ f, fp = some f → fp' = f) → ∀ i < fp'.2, ¬R (off fp'.1 i))
    (h24 : g' 24 = g 24) :
    OnceAt rt S σ0 m0 X fp done g' d' := by
  obtain ⟨σ, ⟨f, n⟩, hσ, hkl, hol, hnw, hfl, hnone, hsome, hhk⟩ := h
  have hfR := hf σ (f, n) (fun h0 => (hnone h0).2) hsome
  refine ⟨σ, (f, n), hσ.frame hs hk (fun a ha ho => ?_)
      (fun l hl i hi hx => hx.elim (hrt.2.2.2.2.2 l hl i hi) (hRg l hl i hi)),
    hkl.of_agree (fun i hi => hs _ fun h' => h'.elim (hp i hi).1 (hp i hi).2),
    onceLockAt_of_agree hol (fun i hi => hs _ fun h' => h'.elim (hp i hi).1 (hp i hi).2) hk, hnw,
    fun i hi => ?_, fun h0 => ?_, hsome, fun p hph hn => ?_⟩
  · rcases ha with ha | ha
    · exact hσ.not_stack hrt (fun _ h => h.elim) ha ho
    · rcases hσ.2.2.2 a ho with h' | h' | h'
      · exact (hR a ha).1 h'
      · have := (hR a ha).2
        unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
      · exact h'
  · obtain ⟨h1, h2, h3, h4⟩ := hfl i hi
    exact ⟨h1, h2, h3, (hs _ fun h' => h'.elim h3 (hfR i hi)).trans h4⟩
  · obtain ⟨hc, hfr⟩ := hnone h0
    exact ⟨by rw [h24]; exact hc, ⟨fun j hj => hk _ (hfr.1.1 j hj), hfr.1.2.1, hfr.1.2.2⟩, hfr.2⟩
  · rw [hs p fun h' => ?_]
    · exact hhk p hph hn
    have hsm : (m0.dmem.get? p).isSome :=
      h'.elim (fun h' => hrt.1.2.2.isSome_of_inRange h') fun h' => (hR p h').2
    rw [Option.isNone_iff_eq_none.mp hn] at hsm
    cases hsm

/-- **The flags across a change of memory** off the stack, keeping what was data memory, with the
`OnceLock`'s bytes off the stack. -/
theorem OnceAt.of_same [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {X : BitVec 64 → Prop}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hrt : RtPre rt S σ0 m0) (h : OnceAt rt S σ0 m0 X fp done g d)
    (hs : SameOutside d.dmem d'.dmem (scratchRet m0 S)) (hk : Kept d.dmem d'.dmem)
    (hp : ∀ i < 24, ¬scratchRet m0 S (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i)) (h24 : g' 24 = g 24) :
    OnceAt rt S σ0 m0 X fp done g' d' :=
  h.of_sameR hrt (R := fun _ => False) (hs.mono fun _ h => .inl h) hk
    (fun i hi => ⟨hp i hi, id⟩) (fun _ h => h.elim) (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h) h24

/-- A 64-bit logical right shift by a count below 64. -/
theorem shr_toNat (x c : BitVec 64) (hc : c.toNat < 64) :
    (BinOp.apply .shr .W64 x c).toNat = x.toNat >>> c.toNat := by
  have := shr_apply_toNat x hc
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- **The block's checks**: `popcnt n == 1`, `(n - 1) & first == 0` and `first + n ≤ N`, with
`first ≤ N ≤ 2^62` and `n < 2^63`, give the block; the blocks' count `N >> tzcnt n`. -/
theorem block_of {st : Builder} {first : Nat} {n f : BitVec 64} {g' : Nat → BitVec 64}
    (hf : f.toNat = first) (hfN : first ≤ st.numLeaves) (hN : st.numLeaves ≤ 2 ^ 62) (hn : n.toNat < 2 ^ 63)
    (hpop : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 n) (BitVec.ofNat 64 1) = true)
    (hal : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 n
      (BitVec.ofNat 64 18446744073709551615)) f) (BitVec.ofNat 64 0) = true)
    (hle : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 f n) (BitVec.ofNat 64 st.numLeaves) &&
      !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 f n) (BitVec.ofNat 64 st.numLeaves)) = false)
    (h20 : g' 20 = n) (h25 : g' 25 = UnOp.apply .ctz .W64 n)
    (h24 : g' 24 = BinOp.apply .shr .W64 (BitVec.ofNat 64 st.numLeaves) (UnOp.apply .ctz .W64 n)) :
    Block st first g' := by
  obtain ⟨hpow, hk⟩ := popcnt_one hpop
  have hsum := le_apply hle
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat] at hsum
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
  refine ⟨by rw [h20, h25]; exact hpow, by rw [h25]; exact hk, by rw [h20, ← hf]; exact aligned_apply hpow hal,
    by rw [h20]; omega, ?_⟩
  rw [h24, h25, shr_toNat _ _ hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A block a callee entered at `d1` handed out fresh is fresh since the entry. -/
theorem fresh_entry (hrt : RtPre rt S σ0 m0) {d1 d2 : MachineData} (hk0 : Kept m0.dmem d1.dmem) {Sr : Nat}
    {σ' : RtState} {p : BitVec 64} {n : Nat} (hf : Fresh Sr σ0 σ' d1 d2 p n) : Fresh S σ0 σ' m0 d2 p n := by
  refine ⟨⟨hf.1.1, hf.1.2.1, fun i hi => ?_⟩, hf.2.1, hf.2.2⟩
  obtain ⟨hown, hno, -⟩ := hf.1.2.2 i hi
  have hold : σ0.own (p + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (p + BitVec.ofNat 64 i)).isNone :=
    hown.elim .inl fun h => h.elim (fun h => .inr (unm_of_kept hk0 h)) False.elim
  refine ⟨hold.elim .inl (fun h => .inr (.inl h)), hno, fun hs => ?_⟩
  rcases hold with ho | hu
  · exact hrt.2.2.2.1 _ hs ho
  · have := (stack_ok hrt hs).1
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **A byte the function only reads, after a leaf** from a cut whose dirty ranges lie in the frame, the
leaf's writes in the frame. -/
theorem mineF_leaf (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {X : BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s' : MachineState} {Sy : SState}
    (hA : AtF k m0 fsz σ0 S X c P g s) (hc : DirtyF fsz c = true) (hrs : c.rs[0]? = some (17, fsz + 8))
    (hm : Match (c.envAt k g s.data) Sy s'.data) (hw : writesWithin Sy limF = true) {a : BitVec 64}
    (ha : MineF σ0 S m0 X a) : s'.data.dmem.get? a = m0.dmem.get? a := by
  refine (hm.sameOutside_within hA.wf hw a fun hl => ?_).trans (mineF_kept hrt hS hA hc ha)
  have hs := inLim_scratch hrt hS hA hrs (l := limF) (by decide) hl
  exact ha.2.2.1 (by unfold scratch at hs; unfold scratchRet InRange at *; omega)

/-- **From `c8` to the claim**, for a block that fits (`MerkleFits`): `cO` after `OnceLock::initialize`, or `c13`;
or a stop in `OnceLock::initialize` (a failed allocation); under any step relation that takes the steps within
`absorb`'s accesses. The block's checks' panics are unreachable: `n = 2^kb` (`w8P274a`), `first` a multiple of
it (`w8P274b`), `first + n ≤ N` (`w8P286`). -/
theorem c8_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sr : Nat} (honce : OnceR rt σ0 S m0 st np first xs tr Sr) (hSr : Sr + fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually tr (fun s => AtStop s ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cO (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s ∨
        AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13 (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  obtain ⟨⟨hdf, hσ, h22, h21, h20, hxk, hhk⟩, h23, hmul, hcut⟩ := hA.p
  have hshape : Shape st xs g := ⟨h22, h21, h20, h23, hmul, hcut⟩
  have hL := apre_lenB h
  have hb0 : 0 < st.leaves.rowBytes := (apre_leaf h).1
  have hff := fits_facts h hfit
  have hn : (g 20).toNat = 2 ^ kb := h20.trans (fits_rows h hfit)
  have hn63 : (g 20).toNat < 2 ^ 63 := by rw [h20]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  have hB := apre_b h
  obtain ⟨-, ⟨K, hNK, hK62⟩, -, -, -, -, -, -, hNU, -, -, -, -, -, -, -, -, hlast⟩ := hB
  have hN62 : st.numLeaves ≤ 2 ^ 62 := by rw [hNK]; exact Nat.pow_le_pow_right (by decide) hK62
  have hfN := apre_firstN h
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hf4 : (g 4).toNat = first := by rw [h4]; exact apre_first h
  -- the regions, the loads
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c8.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  have hb0' : (c8.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (c8.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have l312 : (c8.envAt k g s0.data).load 1 312 8 = BitVec.ofNat 64 st.numLeaves :=
    load_mine hrt hS hA (by decide) hb1 hNU (p_mine8 h (by decide))
  have hword : ∀ v, WordAt m0.dmem (off (reg m0 .rdi) 304) 4 v →
      (c8.envAt k g s0.data).load 1 304 4 = BitVec.ofNat 64 v := by
    intro v hv
    apply load_of_wordAt
    rw [Env.base_eq hb1]
    exact hv.of_agree fun i hi => by
      rw [addr_add]; exact mineF_kept hrt hS hA (by decide) (p_mine h (show 304 + i < 328 by omega))
  -- the block, from the walk's conditions
  have hblock : ∀ {g' : Nat → BitVec 64},
      (SBool.not (.cmp .eq .W32 (.un .popcnt .W64 (.var 20)) (.lit 1))).eval (c8.envAt k g s0.data) = false →
      (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.var 20) (.lit 18446744073709551615))
        (.var 4)) (.lit 0))).eval (c8.envAt k g s0.data) = false →
      (SBool.and (.not (.cmp .ult .W64 (.bin .add .W64 (.var 4) (.var 20)) (.load 1 312 8)))
        (.not (.cmp .eq .W64 (.bin .add .W64 (.var 4) (.var 20)) (.load 1 312 8)))).eval
          (c8.envAt k g s0.data) = false →
      (∀ j, g' j = (sv σO j).eval (c8.envAt k g s0.data)) → Block st first g' := by
    intro g' hc1 hc2 hc3 hg'
    simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hc1 hc2 hc3
    rw [l312] at hc3
    refine block_of (n := g 20) (f := g 4) hf4 hfN hN62 hn63 hc1 hc2 hc3 (by rw [hg' 20]; rfl)
      (by rw [hg' 25]; rfl) ?_
    rw [hg' 24]
    show BinOp.apply .shr .W64 ((c8.envAt k g s0.data).load 1 312 8) (UnOp.apply .ctz .W64 (g 20)) = _
    rw [l312]
  have hin := cut_inRo h hS hA rfl rfl
  refine At2.walkRo hlift hp hA (by decide) hin (cuts := cuts) (jt := jumpTable code) (w8Ro.trans w8)
    ⟨trivial, trivial, trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨_, hcP, _⟩ => ?_, fun s ⟨_, hcP, _⟩ => ?_, fun s ⟨_, hcP, _⟩ => ?_,
    fun s1 ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n` not a power of two
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, Bool.not_eq_true'] at hcP
    exact absurd ((popcnt_pow (x := g 20) hn).symm.trans hcP) (by decide)
  · -- `first` not aligned
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, Bool.not_eq_true'] at hcP
    exact absurd ((aligned_of (f := g 4) hn (by rw [hn, hf4]; exact Nat.mod_eq_zero_of_dvd hff.2.1)).symm.trans
      hcP.1) (by decide)
  · -- the block past the leaves
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hcP
    have hle : (BinOp.apply .add .W64 (g 4) (g 20)).toNat ≤ ((c8.envAt k g s0.data).load 1 312 8).toNat := by
      rw [l312]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hff.2.2.1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hf4, hn]
      exact this
    exact absurd ((le_of hle).symm.trans hcP.1) (by decide)
  · -- the `Once` word `3`: `OnceLock::initialize`
    have hfp : fp = none := by
      rcases fp with _ | ⟨f, nf⟩
      · rfl
      · exfalso
        have := hc.1
        simp only [SBool.eval, Sym.eval, hword 0 hlast.1] at this
        revert this; decide
    subst hfp
    have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
    have hσ1 := rtIn_leaf hrt hS hX hA hregOk hm w8_call_ww (by decide) (got_not_frame hrt hS hA rfl (by decide)) hσ
    obtain ⟨⟨hnwp, happ⟩, -⟩ := aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [builderRegions])
    unfold NoWrap at hnwp
    unfold Apart at happ
    rw [toNat_sub_ofNat hS0] at happ
    simp only [builderBytes] at hnwp happ
    have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
      rw [show rspOf s1.data = _ from hm.regs .rsp _ w8_call_regs.2.2]
      exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
    have hrsp0 : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
    have hrdi : reg s1.data .rdi = off (reg m0 .rdi) 288 := by
      rw [show reg s1.data .rdi = _ from hm.regs .rdi _ w8_call_regs.1]; exact eval_ptr hb1 288
    have hq : (off (reg m0 .rdi) 288).toNat = (reg m0 .rdi).toNat + 288 := toNat_add_ofNat _ _ (by omega)
    have hrsi : reg s1.data .rsi = rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 24 := by
      rw [show reg s1.data .rsi = _ from hm.regs .rsi _ w8_call_regs.2.1]; exact eval_ptr hb0' 24
    -- the blocks' count
    obtain ⟨hpow, -, -, hsum, hcnt⟩ := hblock (g' := gOf σO (c8.envAt k g s0.data)) hc.2.2.2.1 hc.2.2.1 hc.2.1
      fun _ => rfl
    have hcntU : UsizeAt s1.data.dmem (reg s1.data .rsi) (gOf σO (c8.envAt k g s0.data) 24).toNat := by
      rw [hrsi]; exact usize_leaf hm hb0' (off := 24) (by decide) w8_count
    have hPre : OnceInitPre rt Sr σ0 (gOf σO (c8.envAt k g s0.data) 24).toNat none s1.data := by
      obtain ⟨⟨hsoff, hsown, hsgot⟩, hsap⟩ := slot_regions h
      have hs1 : (rspOf s1.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
        rw [hrsp, toNat_sub_ofNat (by rw [hrsp0]; omega), hrsp0]
      have hfz : fsz = 16528 := rfl
      have hS0f : fsz + Sr ≤ (rspOf m0).toNat := by omega
      have hrsiN : (reg s1.data .rsi).toNat = (rspOf m0).toNat - fsz + 24 := by
        rw [hrsi, toNat_add_ofNat _ _ (by rw [hrsp0]; omega), hrsp0]
      refine ⟨callee_rtPre hrt hX hSr hrsp hk0 hσ1, (df_leaf hm).trans hdf, ?_, ?_, ?_,
        ⟨(apre_vtable h).1.of_agree fun i hi =>
          mineF_leaf hrt hS hA (by decide) rfl hm w8_call_ww (slot_mine h hi), (apre_vtable h).2⟩,
        ⟨fun r hr => ?_, .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (List.pairwise_singleton _ _))⟩,
        hcntU, ?_⟩
      · rw [hrsp, hrsp0]; have := apre_align h; simp only [fsz] at hS ⊢; omega
      · rw [hrdi]; intro i hi; rw [addr_add]
        exact hk0 _ (apre_pmap h (288 + i) (show 288 + i < 328 by omega))
      · rw [hrdi]
        show WordAt _ (reg m0 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 16) 4 3
        rw [addr_add]
        exact WordAt.of_agree hlast fun i hi => by
          rw [addr_add]
          exact mineF_leaf hrt hS hA (by decide) rfl hm w8_call_ww (p_mine h (show 304 + i < 328 by omega))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        rotate_left
        · -- the closure's capture: `absorb`'s frame slot, the blocks' count
          refine ⟨⟨by unfold NoWrap; dsimp only; omega, by
            unfold Apart; dsimp only; rw [hrsiN, hs1]; omega⟩, fun i hi => ?_,
            fun l hl i hi hin => ?_⟩
          · dsimp only at hi ⊢
            exact (stack_ok hrt (frame_stack hrt hS (by rw [toNat_add_ofNat _ _ (by omega), hrsiN]; omega)
              (by rw [toNat_add_ofNat _ _ (by omega), hrsiN]; omega))).2
          · dsimp only at hin
            rw [inRange_iff (by omega), hrsiN] at hin
            exact hrt.2.2.2.2.2 l hl i hi (frame_stack hrt hS (by omega) (by omega))
        · refine ⟨⟨hsoff.1, ?_⟩, hsown, hsgot⟩
          have h2 := hsoff.2
          unfold Apart at h2 ⊢
          rw [toNat_sub_ofNat hS0] at h2
          rw [hs1]
          simp only [fsz, claimOnceSlot] at hS hSr h2 ⊢
          omega
        refine ⟨⟨by unfold NoWrap; dsimp only; rw [hrdi, hq]; omega, by
          unfold Apart; dsimp only; rw [hrdi, hq, hs1]; simp only [fsz] at hS hSr ⊢; omega⟩, fun i hi => ?_, ?_⟩
        · dsimp only
          rw [hrdi]
          show ¬σ0.own (reg m0 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 i)
          rw [addr_add]
          exact (p_mine h (show 288 + i < 328 by omega)).2.1
        · dsimp only
          rw [hrdi]
          exact gotApart_off ((apre_regions h).1 _ (List.mem_append_left _
            (List.mem_cons_of_mem _ List.mem_cons_self))).2.2 (by dsimp only [builderBytes]; omega)
            (by dsimp only [builderBytes]; omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have hb := hsap _ (show (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups none xs by
          simp [aRs, builderRegions])
        rcases hr with rfl | rfl
        · rw [hrdi]
          unfold Apart
          dsimp only
          rw [hq, hrsiN]
          omega
        · rw [hrdi]
          unfold Apart at hb ⊢
          dsimp only [builderBytes, claimOnceSlot] at hb ⊢
          rw [hq]
          omega
      · rw [List.mem_singleton] at hr
        subst hr
        have h2 := hsoff.2
        unfold Apart at h2 ⊢
        rw [toNat_sub_ofNat hS0] at h2
        dsimp only [claimOnceSlot] at h2 ⊢
        rw [hrsiN]
        omega
      · -- the count: `0 < n < 2^63`; its pointer, `absorb`'s frame slot, not null
        rw [hcnt, Nat.shiftRight_eq_div_pow]
        refine ⟨Nat.div_pos (by rw [← hpow]; omega) (Nat.two_pow_pos _),
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
            (Nat.lt_of_le_of_lt hN62 (Nat.pow_lt_pow_right (by decide) (by decide))), fun h0 => ?_⟩
        have h0N : (rspOf m0).toNat - fsz + 24 = 0 := hrsiN.symm.trans (congrArg BitVec.toNat h0)
        omega
    have hinO : ∀ a, InRange (reg s1.data .rdi) 24 a → InLim (c8.envAt k g s0.data) [(1, 288, 312)] a := by
      intro a ha
      rw [hrdi, inRange_iff (by rw [hq]; omega), hq] at ha
      exact ⟨(1, 288, 312), List.mem_singleton_self _, _, _, hb1, by dsimp only; omega, by dsimp only; omega⟩
    -- the call's accesses, within `absorb`'s
    have hwr : ∀ q, σ0.own q ∨ (s1.data.dmem.get? q).isNone ∨ scratchRet s1.data Sr q ∨
        InRange (reg s1.data .rdi) 24 q → absorbWr σ0 S m0 st np first xs q := by
      intro q hq
      rcases hq with hq | hq | hq | hq
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr (unm_of_kept hk0 hq))))
      · exact .inl (callee_stack hrt hSr hrsp hq).1
      · rw [hrdi] at hq; exact .inr (.inl hq)
    have hrd : ∀ q, InRange (reg s1.data .rsi) 8 q ∨ InRange claimOnceSlot.1 8 q ∨
        InRange (gotAddr "calloc") 8 q → absorbRd σ0 S m0 st np first xs q := by
      intro q hq
      rcases hq with hq | hq | hq
      · obtain ⟨j, hj, rfl⟩ := InRange.exists hq
        rw [hrsi, addr_add]
        exact .inl (.inl (frame_scratchRet h hS (by simp only [fsz]; omega)))
      · exact .inr (.inr (.inr (.inr (.inl hq))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨"calloc", by decide, hq⟩))))
    refine Eventually.monoR (At2.callSR hA hm hpc
      (Pc := fun m ↦ OnceInitPre rt Sr σ0 (gOf σO (c8.envAt k g s0.data) 24).toNat none m ∧
        (∀ q, σ0.own q ∨ (m.dmem.get? q).isNone ∨ scratchRet m Sr q ∨ InRange (reg m .rdi) 24 q →
          absorbWr σ0 S m0 st np first xs q) ∧
        ∀ q, InRange (reg m .rsi) 8 q ∨ InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q →
          absorbRd σ0 S m0 st np first xs q)
      (fun m hm ↦ honce _ m hm.1 hm.2.1 hm.2.2) ⟨hPre, hwr, hrd⟩
      rfl (σ := σO) (res := []) (resM := []) (p := 3) (lim := limF) (clim := [(1, 288, 312)]) (cp := [])
      (B := cO) (H' := fun _ _ => False) (P' := PO rt S σ0 m0 (Xa m0 st np up ups none) (Xn m0 st np up ups) st none done first xs)
      (Rc := fun a => σ0.own a ∨ scratch s1.data Sr a ∨ (s1.data.dmem.get? a).isNone) eO_ok ?_)
      fun s2 h => h.elim (fun h => .inr ⟨_, .inl h⟩) .inl
    rintro s2 ⟨σ', fp', hpost, hno, hkl, hdf2, hol, hfresh, -, hlive, hpad, hhk2⟩
    refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_, fun r b n hr i hi hrc => ?_, hpost.1.2,
        hpost.1.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eO_cov h))
        (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's writes: the runtime's, its stack, the `OnceLock`, what was not data memory
      rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inl (hinO a h)
      · exact .inr (.inl (.inr (.inr h)))
    · -- its footprint is outer memory or was not data memory
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (callee_out hrt hSr hrsp h).1
      · exact .inr (unm_of_kept hk0 h)
    · -- and misses `c8`'s regions
      rcases hrc with h' | h' | h'
      · exact (hregOk r b n hr).not_own hrt hS hX hσ1 hi h'
      · exact (hregOk r b n hr).call_apart hrt hSr hX hσ1 hrsp (G := fun _ => False) (fun a h => h.elim) hi
          (.inr (.inl h'))
      · have := hk1 _ (hA.wf.mapped r b n hr i hi)
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
    · -- after the call
      have hg : ∀ j, gC σO [] [] (c8.envAt k g s0.data) s2.data j = (sv σO j).eval (c8.envAt k g s0.data) :=
        fun _ => rfl
      obtain ⟨h2, hclear, hfr⟩ := hfresh rfl
      have hfe := fresh_entry hrt hk0 hfr
      rw [← h2] at hfe
      refine ⟨hdf2, hshape.of_eq fun j h1 h2 => (hg j).trans (gO_low h1 h2),
        hblock hc.2.2.2.1 hc.2.2.1 hc.2.1 hg, ⟨σ', fp', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => ?_⟩,
        ⟨hkl, hlive, fun i h1 h2 => ?_⟩,
        by rw [← hrdi]; exact hol, hfe.1.2.1, fun i hi => ?_, fun _ => ⟨h2, hfe⟩, (fun f hf => by cases hf),
        hhk.trans ((holeKept_of_match hm hA.wf rfl).trans hhk2)⟩,
        fun a ha hm0 => ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inl (unm_of_kept hk0 h'))
        · exact absurd ha (hno a h')
      · -- the padding: as at the call, as at the entry
        have e := hpad (i - 288) (by omega) (by omega)
        rw [hrdi] at e
        simp only [off] at e
        rw [addr_add, show 288 + (i - 288) = i by omega] at e
        rw [e]
        exact mineF_leaf hrt hS hA (by decide) rfl hm w8_call_ww (p_mine h (show i < 328 by omega))
      · obtain ⟨hold, hno', hstk⟩ := hfe.1.2.2 i hi
        refine ⟨hold.elim .inl fun h' => h'.elim (fun h' => .inr (.inl h')) False.elim, hno', hstk, ?_⟩
        rw [hclear i (by rw [← h2]; exact hi), (apre_flags h).2 i]
        rfl
      · -- the nodes and the counters: not the runtime's, the callee's stack, the `OnceLock` or unmapped
        have h1 : s1.data.dmem.get? a = m0.dmem.get? a := xa_leaf h hS hA rfl hm w8_call_ww hxk a (xn_xa ha)
        rw [← h1]
        refine hpost.2.2.2.1 a fun hr => ?_
        rcases hr with ho | hs | hg | hu
        · exact xn_not_own h ha ho
        · exact xa_off h (xn_xa ha) (callee_stack hrt hSr hrsp (scratchRet_of_scratch hs)).1
        · rw [hrdi] at hg
          have he : a = reg m0 .rdi + BitVec.ofNat 64 (288 + (a - off (reg m0 .rdi) 288).toNat) := by
            rw [← addr_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (off (reg m0 .rdi) 288),
              BitVec.sub_add_cancel]
          have hj : (a - off (reg m0 .rdi) 288).toNat < 24 := hg
          rw [he] at ha
          exact xn_not_builder h (by omega) ha
        · rw [h1] at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm0; cases hm0
  · -- the `Once` word `0`: the flags `fp`, to `c13`
    obtain ⟨f, nf, rfl⟩ : ∃ f nf, fp = some (f, nf) := by
      rcases fp with _ | ⟨f, nf⟩
      · exfalso
        have := hc.1
        simp only [SBool.eval, Sym.eval, hword 3 hlast] at this
        revert this; decide
      · exact ⟨f, nf, rfl⟩
    obtain ⟨w0, u288, u296, hmapf⟩ := hlast
    obtain ⟨hoff, hown⟩ := aRs_off h (r := (f, nf)) (by simp [aRs, builderRegions])
    have hk : Kept m0.dmem s.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hpl : ∀ i < 328, s.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
        m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) :=
      fun i hi => mineF_leaf hrt hS hA (by decide) rfl hm e13_ww (p_mine h hi)
    have hσ' := rtIn_leaf hrt hS hX hA hregOk hm e13_ww (by decide) (got_not_frame hrt hS hA rfl (by decide)) hσ
    have hol : OnceLockAt s.data.dmem (off (reg m0 .rdi) 288) (some (f, nf)) := by
      refine ⟨?_, ?_, ?_, fun i hi => hk _ (hmapf i hi)⟩
      · show WordAt _ (reg m0 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 16) 4 0
        rw [addr_add]
        exact WordAt.of_agree w0 fun i hi => by rw [addr_add]; exact hpl _ (by omega)
      · exact ProverAsm.Bus.X64.UsizeAt.of_eq u288 fun i hi => by rw [addr_add]; exact hpl _ (by omega)
      · show UsizeAt _ (reg m0 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 8) nf
        rw [addr_add]
        exact ProverAsm.Bus.X64.UsizeAt.of_eq u296 fun i hi => by rw [addr_add]; exact hpl _ (by omega)
    refine .done _ (.inr ⟨_, .inr (hA.nextF (B := c13) hm hpc (k0 := 18) (σ := σO) (p := 3) (lim := limF)
      e13_ok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) e13_cov h)) .inr)
      ⟨(df_leaf hm).trans hdf, hshape.of_eq fun j h1 h2 => gO_low h1 h2,
        hblock hc.2.2.2.1 hc.2.2.1 hc.2.1 fun _ => rfl, ⟨σ0, (f, nf), ⟨hσ'.1, hσ'.2.1, hσ'.2.2.1, fun a ha => .inl ha⟩,
        ⟨fun _ h => h, fun _ h => .inl h, fun i _ h2 => hpl i (by omega)⟩, hol, hoff.1, fun i hi => ?_, (fun h => by cases h), fun f' hf' => Option.some.inj hf',
        hhk.trans (holeKept_of_match hm hA.wf rfl)⟩,
        fun a ha _ => xa_leaf h hS hA rfl hm e13_ww hxk a (xn_xa ha)⟩)⟩)
    have hXf : Xa m0 st np up ups (some (f, nf)) (off f i) :=
      ⟨(f, nf), by simp [builderRegions], by
        unfold InRange; rw [show off f i - f = BitVec.ofNat 64 i by simp [off]]
        rw [BitVec.toNat_ofNat]; omega⟩
    obtain ⟨-, b, -, -, hv, -⟩ := apre_flags h
    refine ⟨.inr (.inr hXf), hown i hi, xa_off h hXf, ?_⟩
    rw [xa_leaf h hS hA rfl hm e13_ww hxk _ hXf]
    exact hv i hi

/-- **From `c8` to the claim** (`c8_stepR`). -/
theorem c8_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sr : Nat} (honce : OnceInitSpec rt Sr) (hSr : Sr + fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c8 (P8 rt σ0 m0 (Xa m0 st np up ups fp) st xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cO (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s ∨
        AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13 (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 :=
  c8_stepR lift_step1 hp h hS honce.toR hSr hA hfit

end

end

end ProverAsm.Commit.X64.Absorb
