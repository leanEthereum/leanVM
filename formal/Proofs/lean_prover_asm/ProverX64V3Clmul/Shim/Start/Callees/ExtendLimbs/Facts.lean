module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts
public import ProverX64V3Clmul.Shim.Start.Callees.PushMut

/-!
# `Vec<F192>::extend_trusted`: the precondition in numbers, the regions, the invariant

`StartK.ExtendLimbsSpec`'s precondition as numbers (`Facts`): the triples `vs` (`N` bytes, `n = N / 24`
elements) at `src` (RSI), the `Vec` at RDI with buffer `ptr`, length `len` and capacity `cap`, the
destination `dst = ptr + 24 len`. The destination is outer memory (`olds`), so that the cuts' born
regions (each a chunk of it) may lie anywhere in it; the invariant (`Com`) tracks its bytes: after
`c` elements, the first `24 c` bytes of `vs`. The runtime is `RtAt … []`: the destination is a live
block's, so the function's bytes (`Ent … []`).

- `untouched`: a byte outside the frame and the destination, neither the runtime's nor on the
  stack below the frame, keeps its entry's value at every cut;
- `fresh_chunks`: a cut's chunks (region 2 of the source, region 3 of the destination) are fresh;
- `cov_out`: a leaf's writes in the frame and in a chunk of the destination are the next cut's
  dirty ranges or outer memory;
- `copy_bytes`, `keep_bytes`: the destination's bytes across a leaf that copies a chunk or none.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion NotOwned)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off unm_of_kept)

set_option Elab.async false

@[expose] public section

/-! ## Ranges -/

/-- A range inside another, both not wrapping. -/
theorem inRange_mono {a b p : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m)
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat + n ≤ b.toNat + m) (h : InRange a n p) : InRange b m p := by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h
  rw [inRange_iff hb]
  omega

/-- Byte `i` of a range that does not wrap. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (ha : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at ha
  rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of `[a, a + n)` is no byte of a range apart from it. -/
theorem not_in_apart {a b p : BitVec 64} {n m : Nat} (ha : NoWrap a n) (hb : NoWrap b m)
    (hap : Apart a n b m) (h : InRange a n p) : ¬InRange b m p := by
  unfold NoWrap at ha hb
  unfold Apart at hap
  rw [inRange_iff ha] at h
  rw [inRange_iff hb]
  omega

/-! ## The precondition -/

abbrev vecA (m0 : MachineData) : BitVec 64 := reg m0 .rdi
abbrev capN (m0 : MachineData) : Nat := fieldOf m0.dmem (vecA m0) 0
abbrev ptrB (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0) 1)
abbrev lenN (m0 : MachineData) : Nat := fieldOf m0.dmem (vecA m0) 2
abbrev srcB (m0 : MachineData) : BitVec 64 := reg m0 .rsi
/-- The destination: slot `len` of the buffer. -/
abbrev dstB (m0 : MachineData) : BitVec 64 := ptrB m0 + BitVec.ofNat 64 (24 * lenN m0)

/-- The destination as outer memory: none when there is nothing to copy. -/
def olds (m0 : MachineData) (N : Nat) : List (BitVec 64 × Nat) :=
  if N = 0 then [] else [(dstB m0, N)]

/-- `extend_trusted`'s precondition, as `StartK.ExtendLimbsSpec` states it. -/
def Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (vs : List UInt8)
    (m : MachineData) : Prop :=
  let v := reg m .rdi; let cap := fieldOf m.dmem v 0
  let ptr := BitVec.ofNat 64 (fieldOf m.dmem v 1); let len := fieldOf m.dmem v 2
  Callees.FPre rt S σ [(.rdi, 24)] m ∧ BytesAt m.dmem (reg m .rsi) vs ∧
    reg m .rdx = reg m .rsi + BitVec.ofNat 64 vs.length ∧ vs.length % 24 = 0 ∧
    len + vs.length / 24 ≤ cap ∧ 24 * cap < 2 ^ 63 ∧ (cap ≠ 0 → (ptr, 24 * cap) ∈ σ.live) ∧
    (vs.length ≠ 0 → Disjoint [(reg m .rsi, vs.length), (ptr, 24 * cap), (v, 24), stackRegion m S]) ∧
    NotOwned σ [(reg m .rsi, vs.length)]

/-- What the precondition gives, in numbers. -/
structure Facts [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (vs : List UInt8)
    (m0 : MachineData) : Prop where
  fpre : FPre rt S σ [(.rdi, 24)] m0
  bytes : BytesAt m0.dmem (srcB m0) vs
  rdx : reg m0 .rdx = srcB m0 + BitVec.ofNat 64 vs.length
  mod : vs.length % 24 = 0
  room : lenN m0 + vs.length / 24 ≤ capN m0
  cap : 24 * capN m0 < 2 ^ 63
  live : capN m0 ≠ 0 → (ptrB m0, 24 * capN m0) ∈ σ.live
  -- the regions' layout, for a nonempty source (an empty one may sit anywhere, even at the
  -- dangling `8` with a buffer of none)
  nwS : vs.length ≠ 0 → NoWrap (srcB m0) vs.length
  nwB : vs.length ≠ 0 → NoWrap (ptrB m0) (24 * capN m0)
  aSB : vs.length ≠ 0 → Apart (srcB m0) vs.length (ptrB m0) (24 * capN m0)
  aSV : vs.length ≠ 0 → Apart (srcB m0) vs.length (vecA m0) 24
  aSS : vs.length ≠ 0 → Apart (srcB m0) vs.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  aBV : vs.length ≠ 0 → Apart (ptrB m0) (24 * capN m0) (vecA m0) 24
  aBS : vs.length ≠ 0 → Apart (ptrB m0) (24 * capN m0) (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  nown : NotOwned σ [(srcB m0, vs.length)]
  hS : 48 ≤ S

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8} {m0 : MachineData}

theorem facts (h : Pre rt S σ vs m0) (hS : 48 ≤ S) : Facts rt S σ vs m0 := by
  obtain ⟨hF, hby, hrdx, hmod, hroom, hcap, hlive, hdis, hno⟩ := h
  have hd : vs.length ≠ 0 → (NoWrap (srcB m0) vs.length ∧ NoWrap (ptrB m0) (24 * capN m0)) ∧
      (Apart (srcB m0) vs.length (ptrB m0) (24 * capN m0) ∧ Apart (srcB m0) vs.length (vecA m0) 24 ∧
        Apart (srcB m0) vs.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) ∧
      Apart (ptrB m0) (24 * capN m0) (vecA m0) 24 ∧
        Apart (ptrB m0) (24 * capN m0) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := fun hN ↦ by
    obtain ⟨hnw, hpw⟩ := hdis hN
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.pairwise_cons, List.Pairwise.nil, and_true] at hnw hpw
    obtain ⟨⟨hSB, hSV, hSS⟩, ⟨hBV, hBS⟩, -, -⟩ := hpw
    exact ⟨⟨hnw.1, hnw.2.1⟩, ⟨hSB, hSV, hSS⟩, hBV, hBS⟩
  exact ⟨hF, hby, hrdx, hmod, hroom, hcap, hlive, fun h ↦ (hd h).1.1, fun h ↦ (hd h).1.2,
    fun h ↦ (hd h).2.1.1, fun h ↦ (hd h).2.1.2.1, fun h ↦ (hd h).2.1.2.2, fun h ↦ (hd h).2.2.1,
    fun h ↦ (hd h).2.2.2, hno,
    hS⟩

namespace Facts
variable (F : Facts rt S σ vs m0)
include F

theorem stk : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨F.fpre.2.1.1.1, F.fpre.2.1.1.2.1⟩

theorem N_eq : vs.length = 24 * (vs.length / 24) := by have := F.mod; omega

theorem n_pos (hN : vs.length ≠ 0) : 0 < vs.length / 24 := by have := F.mod; omega

theorem cap_ne (hN : vs.length ≠ 0) : capN m0 ≠ 0 := by
  have := F.room; have := F.n_pos hN; omega

theorem liveB (hN : vs.length ≠ 0) : (ptrB m0, 24 * capN m0) ∈ σ.live := F.live (F.cap_ne hN)

theorem n_lt : vs.length / 24 < 2 ^ 59 := by have := F.room; have := F.cap; omega

/-- The destination's address, in numbers. -/
theorem dst_toNat (hN : vs.length ≠ 0) : (dstB m0).toNat = (ptrB m0).toNat + 24 * lenN m0 := by
  have h1 := F.nwB hN
  have h2 := F.room
  have h3 := F.n_pos hN
  unfold NoWrap at h1
  exact toNat_add_ofNat _ _ (by omega)

theorem dst_end (hN : vs.length ≠ 0) :
    (dstB m0).toNat + vs.length ≤ (ptrB m0).toNat + 24 * capN m0 := by
  rw [F.dst_toNat hN]; have := F.room; have := F.N_eq; omega

/-- The destination ends strictly below `2^64`, as every live block. -/
theorem dst_lt (hN : vs.length ≠ 0) : (dstB m0).toNat + vs.length < 2 ^ 64 := by
  have := ((F.fpre.2.1.2.2.1.2.2) _ (F.liveB hN)).2.2.2.2.2
  have := F.dst_end hN
  simp only at *
  omega

theorem nwD (hN : vs.length ≠ 0) : NoWrap (dstB m0) vs.length := by
  have := F.dst_end hN; have := F.nwB hN; unfold NoWrap at *; omega

theorem dst_in (hN : vs.length ≠ 0) {p : BitVec 64} (h : InRange (dstB m0) vs.length p) :
    InRange (ptrB m0) (24 * capN m0) p :=
  inRange_mono (F.nwD hN) (F.nwB hN) (by rw [F.dst_toNat hN]; omega) (F.dst_end hN) h

theorem aSD (hN : vs.length ≠ 0) : Apart (srcB m0) vs.length (dstB m0) vs.length := by
  have := F.aSB hN; have := F.dst_end hN; have := F.dst_toNat hN; unfold Apart at *; omega

theorem aDS (hN : vs.length ≠ 0) :
    Apart (dstB m0) vs.length (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  have := F.aBS hN; have := F.dst_end hN; have := F.dst_toNat hN; unfold Apart at *; omega

theorem aDV (hN : vs.length ≠ 0) : Apart (dstB m0) vs.length (vecA m0) 24 := by
  have := F.aBV hN; have := F.dst_end hN; have := F.dst_toNat hN; unfold Apart at *; omega

/-- Byte `i` of the destination: a live block's, data memory, none of the runtime's. -/
theorem dst_byte (hN : vs.length ≠ 0) {i : Nat} (hi : i < vs.length) :
    (m0.dmem.get? (dstB m0 + BitVec.ofNat 64 i)).isSome ∧ ¬σ.own (dstB m0 + BitVec.ofNat 64 i) := by
  have hlive := F.fpre.2.1.2.2.1
  have hbl := hlive.2.2 _ (F.liveB hN)
  have := F.room; have := F.N_eq
  rw [addr_add]
  exact ⟨hbl.1 _ (by simp only; omega), hlive.1 _ (F.liveB hN) _ (by simp only; omega)⟩

/-- The destination's bytes are none of the GOT slots'. -/
theorem dst_got (hN : vs.length ≠ 0) {p : BitVec 64} (h : InRange (dstB m0) vs.length p) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, p = gotAddr l + BitVec.ofNat 64 i → False := by
  intro l hl i hi hp
  exact F.fpre.2.1.2.2.2.2.1.2.1 _ (F.liveB hN) l hl i hi (hp ▸ F.dst_in hN h)

/-- The destination's bytes are the function's. -/
theorem dst_ent (hN : vs.length ≠ 0) {i : Nat} (hi : i < vs.length) :
    Ent σ S 48 m0 [] (dstB m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hm, ho⟩ := F.dst_byte hN hi
  have hstk := F.stk
  have hS := F.hS
  have hap := F.aDS hN
  have hnw := F.nwD hN
  refine ent_of F.fpre hm ho (fun h ↦ ?_) (fun r hr ↦ by cases hr)
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub hstk.1, toNat_off hnw hi] at *
  omega

/-- A byte of the destination is the function's. -/
theorem dst_ent' (hN : vs.length ≠ 0) {p : BitVec 64} (h : InRange (dstB m0) vs.length p) :
    Ent σ S 48 m0 [] p := by
  obtain ⟨i, hi, rfl⟩ := inRange_exists' (F.nwD hN) h
  exact F.dst_ent hN hi

/-! ### The destination as outer memory -/

omit [Host] F in
theorem inOlds {p : BitVec 64} : InRegions (olds m0 vs.length) p ↔ InRange (dstB m0) vs.length p := by
  by_cases hN : vs.length = 0
  · simp only [olds, hN, ↓reduceIte]
    refine ⟨fun h ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨_, hr, _⟩ := h
      cases hr
    · unfold InRange at hp
      omega
  · simp only [olds, hN, ↓reduceIte]
    refine ⟨fun h ↦ ?_, fun hp ↦ ⟨_, List.mem_singleton_self _, hp⟩⟩
    obtain ⟨r, hr, hp⟩ := h
    rw [List.mem_singleton] at hr
    subst hr
    exact hp

theorem oldOk : OldOk S [(.rdi, 24)] (olds m0 vs.length) m0 := by
  intro r hr
  unfold olds at hr
  split at hr
  · cases hr
  · rename_i hN
    rw [List.mem_singleton] at hr
    subst hr
    refine ⟨F.nwD hN, F.aDS hN, fun o ho ↦ ?_⟩
    simp only [objAddrs, List.map_cons, List.map_nil, List.mem_singleton] at ho
    subst ho
    exact F.aDV hN

/-- The source's bytes are not outer memory. -/
theorem src_not_out {i : Nat} (hi : i < vs.length) :
    ¬Out σ S 48 m0 (olds m0 vs.length) (srcB m0 + BitVec.ofNat 64 i) := by
  have hN : vs.length ≠ 0 := by omega
  have hin := inRange_add (F.nwS hN) hi
  have hstk := F.stk
  have hS := F.hS
  have hss := F.aSS hN
  have hnw := F.nwS hN
  rintro (h | h | h)
  · exact F.nown _ ⟨_, List.mem_singleton_self _, hin⟩ h
  · unfold Apart at hss
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [rsp_sub hstk.1]; omega), rsp_sub hstk.1, toNat_off hnw hi] at h
    rw [rsp_sub hstk.1] at hss
    omega
  · exact not_in_apart (F.nwS hN) (F.nwD hN) (F.aSD hN) hin ((Facts.inOlds).mp h)

end Facts

end

/-! ## Arithmetic -/

/-- A literal `2^64 - k` is `-k`. Stated over `k` so that no `2^64`-sized literal reaches a
decision procedure (rule 34). -/
theorem ofNat_neg_lit {k : Nat} (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 (2 ^ 64 - k) = -(BitVec.ofNat 64 k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- **The four-element loop's count** `R = n & mask4`, for `8 ≤ n < 2^60`: at most `n`, a multiple
of `4`, positive. -/
theorem mask4_props {n : Nat} (h8 : 8 ≤ n) (hlt : n < 2 ^ 60) :
    mask4 &&& n ≤ n ∧ (mask4 &&& n) % 4 = 0 ∧ 0 < mask4 &&& n := by
  refine ⟨Nat.and_le_right, ?_, ?_⟩
  · change (mask4 &&& n) % 2 ^ 2 = 0
    rw [← Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.land_assoc, show (2 : Nat) ^ 2 - 1 = 3 from rfl,
      Nat.land_comm n 3, ← Nat.land_assoc, show mask4 &&& 3 = 0 by decide, Nat.zero_and]
  · have e : n = n &&& (2 ^ 60 - 1) := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
    rw [show (2 : Nat) ^ 60 - 1 = mask4 ||| 3 by decide, Nat.and_or_distrib_left,
      Nat.land_comm n mask4] at e
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, Nat.zero_or] at e
    have : n &&& 3 ≤ 3 := Nat.and_le_right
    omega

/-! ## The invariant -/

section
variable [Kraken.Labels]

/-- **What every cut keeps**, after `c` elements: DF clear, the runtime at `σ`, the hole left
alone, the destination's first `24 c` bytes those of `vs`. -/
def Com (rt : Runtime) (σ : RtState) (vs : List UInt8) (m0 : MachineData) (c : Nat)
    (d : MachineData) : Prop :=
  d.df = false ∧ RtAt rt σ m0 [] σ d ∧ HoleKept m0 d ∧ BytesAt d.dmem (dstB m0) (vs.take (24 * c))

end

/-! ## Bytes no cut writes -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- The frame's 48 bytes below the entry's RSP. -/
abbrev frm (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 48

/-- **A byte no cut writes**: outside the frame and the destination, none of the runtime's, not on
the stack below the frame, data memory: at a cut whose dirty ranges lie in the frame and the
destination, as at the entry. -/
theorem untouched {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ S 48 m0 (olds m0 vs.length)) NoH c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → InRange (frm m0) 48 a ∨
      InRange (dstB m0) vs.length a)
    {a : BitVec 64} (hf : ¬InRange (frm m0) 48 a) (hD : ¬InRange (dstB m0) vs.length a)
    (ho : ¬σ.own a) (hs : ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a)
    (hm : (m0.dmem.get? a).isSome) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h ↦ ?_
  rcases h with h | h | (h | h | h) | h
  · exact (hd a h).elim hf hD
  · exact h
  · exact ho h
  · exact hs h
  · exact hD ((Facts.inOlds).mp h)
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- **The source at a cut**, as at the entry. -/
theorem src_at (F : Facts rt S σ vs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ S 48 m0 (olds m0 vs.length)) NoH c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → InRange (frm m0) 48 a ∨
      InRange (dstB m0) vs.length a) :
    BytesAt st.data.dmem (srcB m0) vs := fun i hi ↦ by
  have hN : vs.length ≠ 0 := by omega
  have hno := F.src_not_out hi
  have hstk := F.stk
  have hS := F.hS
  have hss := F.aSS hN
  have hnw := F.nwS hN
  rw [untouched hA hd (fun h ↦ ?_) (fun h ↦ hno (.inr (.inr ((Facts.inOlds).mpr h))))
    (fun h ↦ hno (.inl h)) (fun h ↦ hno (.inr (.inl h))) (by rw [F.bytes i hi]; rfl)]
  · exact F.bytes i hi
  · unfold Apart at hss
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega), toNat_off hnw hi] at h
    rw [rsp_sub hstk.1] at hss
    omega

/-- **The `Vec`'s bytes at a cut**, as at the entry. -/
theorem vec_at (F : Facts rt S σ vs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ S 48 m0 (olds m0 vs.length)) NoH c P g st)
    (hd : ∀ a, InLim (c.envAt k g st.data) c.dirty a → InRange (frm m0) 48 a ∨
      InRange (dstB m0) vs.length a) {i : Nat} (hi : i < 24) :
    st.data.dmem.get? (vecA m0 + BitVec.ofNat 64 i) = m0.dmem.get? (vecA m0 + BitVec.ofNat 64 i) := by
  have hob := F.fpre.2.2.1 (vecA m0, 24) List.mem_cons_self
  dsimp only at hob
  have hnw : NoWrap (vecA m0) 24 := hob.2.1
  have hvs := hob.2.2.1
  have hstk := F.stk
  have hS := F.hS
  have hin := inRange_add hnw hi
  refine untouched hA hd (fun h ↦ ?_) (fun h ↦ ?_) (hob.2.2.2.1 i hi) (fun h ↦ ?_) (hob.1 i hi)
  · unfold Apart at hvs
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega), toNat_off hnw hi] at h
    rw [rsp_sub hstk.1] at hvs
    omega
  · have hN : vs.length ≠ 0 := fun h0 ↦ by rw [h0] at h; unfold InRange at h; omega
    exact not_in_apart (F.nwD hN) hnw (F.aDV hN) h hin
  · unfold Apart at hvs
    unfold NoWrap at hnw
    rw [inRange_iff (by rw [rsp_sub hstk.1]; omega), rsp_sub hstk.1, toNat_off hnw hi] at h
    rw [rsp_sub hstk.1] at hvs
    omega

/-! ## The chunks -/

theorem frm_toNat (F : Facts rt S σ vs m0) : (frm m0).toNat = (rspOf m0).toNat - 48 := by
  have := F.stk; have := F.hS; exact rsp_sub (by omega)

/-- **A cut's chunks are fresh**: region 2, `w` bytes of the source at `o`, read-only; region 3,
the destination's at `o`, born, outer memory. -/
theorem fresh_chunks (F : Facts rt S σ vs m0) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    {w o : Nat} (hreg : B.regions g' = [(frm m0, 56), (vecA m0, 24),
      (srcB m0 + BitVec.ofNat 64 o, w), (dstB m0 + BitVec.ofNat 64 o, w)])
    (hborn : B.born = [3]) (hw : 0 < w) (how : o + w ≤ vs.length) (hk : Kept m0.dmem d.dmem) :
    Fresh2 m0 d (Out σ S 48 m0 (olds m0 vs.length)) B g' 2 := by
  have hN : vs.length ≠ 0 := by omega
  have hstk := F.stk
  have hS := F.hS
  have hfr := frm_toNat F
  have hss := F.aSS hN
  have hsv := F.aSV hN
  have hsd := F.aSD hN
  have hds := F.aDS hN
  have hdv := F.aDV hN
  have hnS := F.nwS hN
  have hnD := F.nwD hN
  unfold NoWrap at hnS hnD
  unfold Apart at hss hsv hsd hds hdv
  rw [rsp_sub hstk.1] at hss hds
  have eS : (srcB m0 + BitVec.ofNat 64 o).toNat = (srcB m0).toNat + o := toNat_off (F.nwS hN) (by omega)
  have eD : (dstB m0 + BitVec.ofNat 64 o).toNat = (dstB m0).toNat + o := toNat_off (F.nwD hN) (by omega)
  intro r hr b n hb
  rw [hreg] at hb
  match r, hr, hb with
  | 2, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun _ i hi ↦ ?_,
      fun h ↦ absurd h (by simp [hborn])⟩
    · rw [addr_add]
      exact hk _ (by rw [F.bytes (o + i) (by omega)]; rfl)
    · rw [hreg] at hb2
      unfold Apart
      rw [eS]
      match r2, hb2 with
      | 0, hb2 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [hfr]; omega
      | 1, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        omega
      | 2, _ => exact absurd rfl hne
      | 3, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [eD]; omega
      | r2 + 4, hb2 => simp at hb2
    · rw [addr_add]
      exact F.src_not_out (by omega)
  | 3, _, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ ↦ ?_,
      fun h ↦ absurd (by simp [hborn]) h, fun _ i hi ↦ ?_⟩
    · rw [addr_add]
      exact hk _ (F.dst_byte hN (by omega)).1
    · rw [hreg] at hb2
      unfold Apart
      rw [eD]
      match r2, hb2 with
      | 0, hb2 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [hfr]; omega
      | 1, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        omega
      | 2, hb2 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [eS]; omega
      | 3, _ => exact absurd rfl hne
      | r2 + 4, hb2 => simp at hb2
    · rw [addr_add]
      exact .inl (.inr (.inr ((Facts.inOlds).mpr (inRange_add (F.nwD hN) (by omega)))))
  | r + 4, _, hb => simp at hb

/-- A byte of the chunk at `o` is one of the destination's. -/
theorem chunk_in (F : Facts rt S σ vs m0) {o w : Nat} (how : o + w ≤ vs.length) {a : BitVec 64}
    (h1 : (dstB m0 + BitVec.ofNat 64 o).toNat ≤ a.toNat)
    (h2 : a.toNat < (dstB m0 + BitVec.ofNat 64 o).toNat + w) : InRange (dstB m0) vs.length a := by
  have hw : 0 < w := by omega
  have hN : vs.length ≠ 0 := by omega
  have hnD := F.nwD hN
  rw [toNat_off hnD (by omega)] at h1 h2
  unfold NoWrap at hnD
  rw [inRange_iff hnD]
  omega

/-- **A leaf's writes**, in the frame (region 0 of its cut, up to 48) or in the cut's chunk of the
destination (region 3, `w` bytes at `o`), are in the frame or the destination. -/
theorem lim_in (F : Facts rt S σ vs m0) {env : Env} {L : List (Nat × Nat × Nat)} {w : Nat}
    (h0 : env.regions[0]? = some (frm m0, 56))
    (h3 : ∀ b n, env.regions[3]? = some (b, n) → n = w ∧
      ∃ o, b = dstB m0 + BitVec.ofNat 64 o ∧ o + w ≤ vs.length)
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 3 && decide (q.2.2 ≤ w))) = true)
    {a : BitVec 64} (h : InLim env L a) : InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
  have hqq := List.all_eq_true.mp hL q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hqq
  rcases hqq with ⟨hq0, hq1⟩ | ⟨hq3, hq4⟩
  · rw [hq0, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have := frm_toNat F; have := F.stk; have := F.hS
    refine .inl ?_
    rw [inRange_iff (by omega)]
    omega
  · rw [hq3] at hb
    obtain ⟨rfl, o, rfl, how⟩ := h3 _ _ hb
    exact .inr (chunk_in F how (by omega) (by omega))

/-- **Into the next cut's frame**: a byte of the frame or the destination is in a cut's dirty
range `(0, 0, 48)` over its frame, or outer memory. -/
theorem cov_out (F : Facts rt S σ vs m0) {B : Cut2} {env : Env} {H : BitVec 64 → Prop}
    (h0 : env.regions[0]? = some (frm m0, 56)) (hd : (0, 0, 48) ∈ B.dirty) {a : BitVec 64}
    (h : InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a) :
    InLim env B.dirty a ∨ H a ∨ Out σ S 48 m0 (olds m0 vs.length) a := by
  rcases h with h | h
  · have := frm_toNat F; have := F.stk; have := F.hS
    rw [inRange_iff (by omega)] at h
    exact .inl ⟨_, hd, _, _, h0, by simp only; omega, by simp only; omega⟩
  · exact .inr (.inr (.inr (.inr ((Facts.inOlds).mpr h))))

/-- **A leaf leaves the hole alone**: it changes only its regions' bytes, which are data memory. -/
theorem hole_step {env : Env} {Sy : SState} {d d' : MachineData} (he : env.mem0 = d.dmem)
    (hm : Match env Sy d') (hwf : env.WFRo) : HoleKept d d' := fun p _ hn ↦ by
  by_cases hin : ∃ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) ∧ b.toNat ≤ p.toNat ∧ p.toNat < b.toNat + n
  · obtain ⟨r, b, n, hb, h1, h2⟩ := hin
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    have := hwf.mapped r b n hb i hi
    rw [he, Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · rw [hm.outside p fun r b n hb h ↦ hin ⟨r, b, n, hb, h⟩, he]
    exact hn

/-! ## The destination's bytes across a leaf -/

/-- **The copied prefix kept** across a change of memory outside the frame and the destination's
bytes from `24 c` on. -/
theorem prefix_kept (F : Facts rt S σ vs m0) {d d' : DataMem} {R : BitVec 64 → Prop}
    (hso : SameOutside d d' R) {c : Nat} (hc : 24 * c ≤ vs.length)
    (hR : ∀ a, R a → InRange (frm m0) 48 a ∨ InRange (vecA m0) 24 a ∨
      InRange (dstB m0 + BitVec.ofNat 64 (24 * c)) (vs.length - 24 * c) a)
    {i : Nat} (hi : i < 24 * c) :
    d'.get? (dstB m0 + BitVec.ofNat 64 i) = d.get? (dstB m0 + BitVec.ofNat 64 i) := by
  have hN : vs.length ≠ 0 := by omega
  refine hso _ fun h ↦ ?_
  have hnD := F.nwD hN
  have hds := F.aDS hN
  have hfr := frm_toNat F
  have hstk := F.stk
  have hS := F.hS
  have e1 := toNat_off hnD (i := i) (by omega)
  have e2 := toNat_add_ofNat (dstB m0) (24 * c) (by have := F.dst_lt hN; omega)
  unfold NoWrap at hnD
  unfold Apart at hds
  rw [rsp_sub hstk.1] at hds
  have hdv := F.aDV hN
  have hob := F.fpre.2.2.1 (vecA m0, 24) List.mem_cons_self
  dsimp only at hob
  have hnV : NoWrap (vecA m0) 24 := hob.2.1
  unfold NoWrap at hnV
  unfold Apart at hdv
  rcases hR _ h with h | h | h
  · rw [inRange_iff (by omega), e1, hfr] at h
    omega
  · rw [inRange_iff hnV, e1] at h
    omega
  · rw [inRange_iff (by omega), e1, e2] at h
    omega

/-- **No copy**: the prefix of `c` elements kept. -/
theorem keep_bytes (F : Facts rt S σ vs m0) {d d' : DataMem} {R : BitVec 64 → Prop}
    (hso : SameOutside d d' R) {c : Nat} (hc : 24 * c ≤ vs.length)
    (hR : ∀ a, R a → InRange (frm m0) 48 a ∨ InRange (vecA m0) 24 a ∨
      InRange (dstB m0 + BitVec.ofNat 64 (24 * c)) (vs.length - 24 * c) a)
    (hdst : BytesAt d (dstB m0) (vs.take (24 * c))) : BytesAt d' (dstB m0) (vs.take (24 * c)) :=
  fun i hi ↦ by
    have hi' : i < 24 * c := by simp only [List.length_take] at hi; omega
    rw [prefix_kept F hso hc hR hi']
    exact hdst i hi

/-- **A chunk copied**: a leaf whose writes lie in the frame and the destination's chunk at `24 c`
(region 3, `w` bytes), each byte of the chunk from the source's chunk (region 2): the prefix of
`24 c + w` bytes. -/
theorem copy_bytes (F : Facts rt S σ vs m0) {env : Env} {Sy : SState} {d' : MachineData}
    (hm : Match env Sy d') (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hlim : writesWithin Sy L = true) {c w : Nat} (hc : 24 * c + w ≤ vs.length)
    (hb2 : env.regions[2]? = some (srcB m0 + BitVec.ofNat 64 (24 * c), w))
    (hb3 : env.regions[3]? = some (dstB m0 + BitVec.ofNat 64 (24 * c), w))
    (hL : ∀ a, InLim env L a → InRange (frm m0) 48 a ∨ InRange (vecA m0) 24 a ∨
      InRange (dstB m0 + BitVec.ofNat 64 (24 * c)) (vs.length - 24 * c) a)
    (hx : ∀ i < w, findWrite 3 i Sy.mem = some (.load 2 (i / 8 * 8) 8, i % 8))
    (hsrc : BytesAt env.mem0 (srcB m0) vs) (hdst : BytesAt env.mem0 (dstB m0) (vs.take (24 * c))) :
    BytesAt d'.dmem (dstB m0) (vs.take (24 * c + w)) := fun i hi ↦ by
  have hi' : i < 24 * c + w := by simp only [List.length_take] at hi; omega
  rw [List.getElem_take]
  by_cases hlt : i < 24 * c
  · rw [prefix_kept F (hm.sameOutside_within hwf hlim) (by omega) hL hlt, hdst i
      (by simp only [List.length_take]; omega), List.getElem_take]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 24 * c + j := ⟨i - 24 * c, by omega⟩
    have hj : j < w := by omega
    rw [← addr_add, hm.mem 3 _ w hb3 j hj]
    unfold memByte
    rw [hx j hj]
    simp only
    rw [show Sym.eval env (.load 2 (j / 8 * 8) 8) = env.load 2 (j / 8 * 8) 8 from rfl,
      byteOf_load (Nat.mod_lt _ (by decide)) (le_refl _), Env.base_eq hb2,
      show j / 8 * 8 + j % 8 = j by omega, addr_add, hsrc (24 * c + j) (by omega)]
    rfl

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
