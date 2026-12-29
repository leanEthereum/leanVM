module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Facts
public import ProverAsm.Bus.X64.LayoutTables.Extend.Start

/-!
# `Vec<F192>::extend_trusted`: the cuts' facts and the edges into them

The facts at each cut (`PO`, `PT`, `PF`, `PE`): `Com` after the elements copied so far, and the
ghosts the cut names. An edge into a cut (`into_one`, `into_two`, `into_four`, `into_fin`) needs
the edge's check, the leaf's writes in the frame and the destination, and the facts; the regions,
their freshness and the frame follow (`next_loop`, `next_fin`). `com_step` carries `Com` across a
leaf; the arithmetic of the symbolic values is at the end.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub toNat_off)

set_option Elab.async false

@[expose] public section

/-! ## The cuts' facts -/

section
variable [Kraken.Labels]

/-- The number of elements. -/
abbrev nOf (vs : List UInt8) : Nat := vs.length / 24

/-- **At `one`** before element `i` (even): ghost 20 the buffer, 21 `n`, 24 `len + i`, 25 `i`,
22 and 23 the chunks' bases. -/
def PO (rt : Runtime) (σ : RtState) (vs : List UInt8) (m0 : MachineData) (i : Nat) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d ↦
  Com rt σ vs m0 i d ∧ i < nOf vs ∧ i % 2 = 0 ∧ g 20 = ptrB m0 ∧
    g 21 = BitVec.ofNat 64 (nOf vs) ∧ g 24 = BitVec.ofNat 64 (lenN m0 + i) ∧
    g 25 = BitVec.ofNat 64 i ∧ g 22 = srcB m0 + BitVec.ofNat 64 (24 * i) ∧
    g 23 = dstB m0 + BitVec.ofNat 64 (24 * i)

/-- **At `two`** before pair `j` of the loop entered at element `i0` (`n - i0` even): ghost 21
`n`, 24 `len + i0`, 25 `i0 - n`, 26 and 27 the source's and destination's element `i0`, 28
`40 + 48 j`, 29 `-2 j`, 22 and 23 the chunks' bases (element `i0 + 2 j`). -/
def PT (rt : Runtime) (σ : RtState) (vs : List UInt8) (m0 : MachineData) (i0 j : Nat) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d ↦
  Com rt σ vs m0 (i0 + 2 * j) d ∧ i0 + 2 * j + 2 ≤ nOf vs ∧ (nOf vs - i0) % 2 = 0 ∧
    g 21 = BitVec.ofNat 64 (nOf vs) ∧ g 24 = BitVec.ofNat 64 (lenN m0 + i0) ∧
    g 25 = BitVec.ofNat 64 i0 - BitVec.ofNat 64 (nOf vs) ∧
    g 26 = srcB m0 + BitVec.ofNat 64 (24 * i0) ∧ g 27 = dstB m0 + BitVec.ofNat 64 (24 * i0) ∧
    g 28 = BitVec.ofNat 64 (40 + 48 * j) ∧ g 29 = -BitVec.ofNat 64 (2 * j) ∧
    g 22 = srcB m0 + BitVec.ofNat 64 (24 * (i0 + 2 * j)) ∧
    g 23 = dstB m0 + BitVec.ofNat 64 (24 * (i0 + 2 * j))

/-- **At `four`** before quadruple `j` of `R` elements (a positive multiple of `4`, at most `n`):
ghost 20 the buffer, 21 `n`, 25 `R`, 24 `len + R`, 26 `96 j`, 27 the destination, 28 `R - 4 j`, 22
and 23 the chunks' bases. -/
def PF (rt : Runtime) (σ : RtState) (vs : List UInt8) (m0 : MachineData) (R j : Nat) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d ↦
  Com rt σ vs m0 (4 * j) d ∧ 4 * j + 4 ≤ R ∧ R ≤ nOf vs ∧ R % 4 = 0 ∧ g 20 = ptrB m0 ∧
    g 21 = BitVec.ofNat 64 (nOf vs) ∧ g 25 = BitVec.ofNat 64 R ∧
    g 24 = BitVec.ofNat 64 (lenN m0 + R) ∧ g 26 = BitVec.ofNat 64 (96 * j) ∧ g 27 = dstB m0 ∧
    g 28 = BitVec.ofNat 64 (R - 4 * j) ∧ g 22 = srcB m0 + BitVec.ofNat 64 (96 * j) ∧
    g 23 = dstB m0 + BitVec.ofNat 64 (96 * j)

/-- **At `fin`**: all `n` elements copied, ghost 24 `len + n`. -/
def PE (rt : Runtime) (σ : RtState) (vs : List UInt8) (m0 : MachineData) :
    (Nat → BitVec 64) → MachineData → Prop := fun g d ↦
  Com rt σ vs m0 (nOf vs) d ∧ g 24 = BitVec.ofNat 64 (lenN m0 + nOf vs)

end

/-! ## Words -/

/-- A product's `BitVec`. -/
theorem ofNat_mul' (a b : Nat) : BitVec.ofNat 64 (a * b) = BitVec.ofNat 64 a * BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- A sum's `BitVec`. -/
theorem ofNat_add' (a b : Nat) : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 a + BitVec.ofNat 64 b :=
  BitVec.ofNat_add a b

/-- `(x + 2 x) · 8`, as `leaq (x,x,2)` and the scale `8` compute it, is `24 x`. -/
theorem tri8 (x : BitVec 64) :
    (x + x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = x * BitVec.ofNat 64 24 := by
  rw [show BitVec.ofNat 64 24 = BitVec.ofNat 64 3 * BitVec.ofNat 64 8 from rfl,
    show x + x * BitVec.ofNat 64 2 = x * BitVec.ofNat 64 3 by
      rw [show BitVec.ofNat 64 3 = 1 + BitVec.ofNat 64 2 from rfl, BitVec.mul_add,
        show (1 : BitVec 64) = 1#64 from rfl, BitVec.mul_one],
    BitVec.mul_assoc]

/-- `24 i` as a word, from `i`'s. -/
theorem tri8_nat (i : Nat) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (24 * i) := by
  rw [tri8, ofNat_mul' 24 i, BitVec.mul_comm]

/-- `n` as a word, read back. -/
theorem toNat_ofNat_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Two numbers below `2^64` with the same word are equal. -/
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this

/-- The destination's element `len + i` is the buffer's, `ptr + 24 (len + i)`. -/
theorem dst_elem (m0 : MachineData) (i : Nat) :
    ptrB m0 + BitVec.ofNat 64 (lenN m0 + i) * BitVec.ofNat 64 24 =
      dstB m0 + BitVec.ofNat 64 (24 * i) := by
  rw [dstB, BitVec.add_assoc, ← ofNat_add', ← ofNat_mul' _ 24, Nat.mul_comm, Nat.mul_add]

/-- The source's element `i`. -/
theorem src_elem (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i * BitVec.ofNat 64 24 = p + BitVec.ofNat 64 (24 * i) := by
  rw [← ofNat_mul', Nat.mul_comm]

section
variable [Kraken.Labels] {env : Env}

/-- `elemAt p x`'s value: `p + 24 x`. -/
theorem elemAt_eval (p x : Sym) :
    (elemAt p x).eval env = p.eval env + x.eval env * BitVec.ofNat 64 24 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [tri8]

end

/-! ## The edges -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- The function's outer memory: the runtime's, the stack below the frame, the destination. -/
abbrev OutE (σ : RtState) (S : Nat) (m0 : MachineData) (vs : List UInt8) : BitVec 64 → Prop :=
  Out σ S 48 m0 (olds m0 vs.length)

/-- A loop cut's regions: the frame, the `Vec`, the source's and the destination's chunks of `w`
bytes at `o`. -/
abbrev loopRs (m0 : MachineData) (o w : Nat) : List (BitVec 64 × Nat) :=
  [(frm m0, 56), (vecA m0, 24), (srcB m0 + BitVec.ofNat 64 o, w), (dstB m0 + BitVec.ofNat 64 o, w)]

/-- **The ghosts below 18 across an edge** are the cut's. -/
theorem low_ghost {A B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {σs : List (Nat × Sym)}
    {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B p Sy lim = true)
    {j : Nat} (hj : j < 18) : gOf σs (A.envAt k g d) j = g j := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  show (sv σs j).eval _ = _
  rw [fixed_sv hok.1.1.1.1.1.1.1.1 hj]
  rfl

/-- The frame's bytes are the function's. -/
theorem frm_ent (F : Facts rt S σ vs m0) {a : BitVec 64} (h : InRange (frm m0) 48 a) :
    Ent σ S 48 m0 [] a := by
  have hstk := F.stk
  have hS := F.hS
  have hnw : NoWrap (frm m0) 48 := by unfold NoWrap; rw [frm_toNat F]; omega
  obtain ⟨i, hi, rfl⟩ := inRange_exists' hnw h
  exact ((frame_facts F.fpre (oldOk_nil _ _ _) (fsz := 48) (by omega)).1 _ List.mem_cons_self).2 i
    (by omega)

/-- The frame's bytes are the call's stack. -/
theorem frm_scr (F : Facts rt S σ vs m0) {a : BitVec 64} (h : InRange (frm m0) 48 a) :
    scratchRet m0 S a := by
  have hstk := F.stk
  have hS := F.hS
  have hf := frm_toNat F
  unfold scratchRet
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by rw [rsp_sub hstk.1]; omega), rsp_sub hstk.1]
  omega

/-- **`Com` across a leaf** whose writes lie in the frame and the destination, given the
destination's bytes after it. -/
theorem com_step (F : Facts rt S σ vs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin Sy lim = true) {c c' : Nat} (hC : Com rt σ vs m0 c st.data)
    (hW : ∀ a, InLim (A.envAt k g st.data) lim a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    (hB : BytesAt st'.data.dmem (dstB m0) (vs.take (24 * c'))) : Com rt σ vs m0 c' st'.data := by
  obtain ⟨hdf, hrt, hh, -⟩ := hC
  have hso := hm.sameOutside_within hA.wf hlim
  have hN : ∀ {a}, InRange (dstB m0) vs.length a → vs.length ≠ 0 := fun h h0 ↦ by
    rw [h0] at h; unfold InRange at h; omega
  refine ⟨hm.df.trans hdf, hrt.frame (S := S) (fsz := 48) hso (hm.kept_ro hA.wf) (fun a h ↦ ?_) (fun l hl i hi h ↦ ?_),
    hh.trans (hole_step rfl hm hA.wf), hB⟩
  · rcases hW a h with h | h
    · exact frm_ent F h
    · exact F.dst_ent' (hN h) h
  · rcases hW _ h with h | h
    · exact F.fpre.2.1.2.2.2.2.2 l hl i hi (frm_scr F h)
    · exact F.dst_got (hN h) h l hl i hi rfl

/-- **Into a loop cut**: its regions `loopRs`, fresh at the edge; the leaf's writes and the
source cut's dirty ranges in the frame and the destination. -/
theorem next_loop (F : Facts rt S σ vs m0) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B 2 Sy lim = true)
    {o w : Nat} (hreg : B.regions (gOf σs (A.envAt k g st.data)) = loopRs m0 o w)
    (hborn : B.born = [3]) (hw : 0 < w) (how : o + w ≤ vs.length)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    (hdB : (0, 0, 48) ∈ B.dirty) (hP : P' (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (OutE σ S m0 vs) NoH B P' (gOf σs (A.envAt k g st.data)) st' :=
  hA.next_out hm hpc hok (fresh_chunks F hreg hborn hw how (hA.kept.trans (hm.kept_ro hA.wf)))
    hal (by rw [hbd]; intro q hq; cases hq)
    (fun a h ↦ h.elim (fun h ↦ cov_out F (H := NoH _)
      (show (B.regions (gOf σs (A.envAt k g st.data)))[0]? = _ by rw [hreg]; rfl) hdB (hcov a h))
      False.elim) hP

/-- **Into `fin`**, whose regions are the frame and the `Vec`. -/
theorem next_fin (F : Facts rt S σ vs m0) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B 2 Sy lim = true)
    (hreg : B.regions (gOf σs (A.envAt k g st.data)) = [(frm m0, 56), (vecA m0, 24)])
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    (hdB : (0, 0, 48) ∈ B.dirty) (hP : P' (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (OutE σ S m0 vs) NoH B P' (gOf σs (A.envAt k g st.data)) st' :=
  hA.next_out hm hpc hok
    (fun r hr b n hb ↦ by
      rw [hreg] at hb
      match r, hr, hb with
      | r + 2, _, hb => simp at hb)
    (by rw [hal]; intro q hq; cases hq) (by rw [hbd]; intro q hq; cases hq)
    (fun a h ↦ h.elim (fun h ↦ cov_out F (H := NoH _)
      (show (B.regions (gOf σs (A.envAt k g st.data)))[0]? = _ by rw [hreg]; rfl) hdB (hcov a h))
      False.elim) hP

/-- **A leaf's write to a chunk** at element `c` of the destination, `w` bytes. -/
theorem lim3_in (F : Facts rt S σ vs m0) {env : Env} {c w : Nat}
    (h3 : env.regions[3]? = some (dstB m0 + BitVec.ofNat 64 (24 * c), w)) (hc : 24 * c + w ≤ vs.length)
    {a : BitVec 64} (h : InLim env [(3, 0, w)] a) :
    InRange (frm m0) 48 a ∨ InRange (vecA m0) 24 a ∨
      InRange (dstB m0 + BitVec.ofNat 64 (24 * c)) (vs.length - 24 * c) a := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [h3] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨hb1, hb2⟩ := hb
  simp only at hlo hhi
  rw [← hb1] at hlo hhi
  have hw : 0 < w := by omega
  have hN : vs.length ≠ 0 := by omega
  have hlt := F.dst_lt hN
  have e := toNat_add_ofNat (dstB m0) (24 * c) (by omega)
  refine .inr (.inr ?_)
  rw [inRange_iff (by rw [e]; omega)]
  omega

/-! ## Into the cuts -/

/-- The source cut's frame and dirty ranges, when its regions 0 and 3 are the frame and a chunk of
the destination (or none), lie in the frame and the destination. -/
theorem cov_of (F : Facts rt S σ vs m0) {env : Env} {L : List (Nat × Nat × Nat)} {w : Nat}
    (h0 : env.regions[0]? = some (frm m0, 56))
    (h3 : ∀ b n, env.regions[3]? = some (b, n) → n = w ∧
      ∃ o, b = dstB m0 + BitVec.ofNat 64 o ∧ o + w ≤ vs.length)
    (hL : L.all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 3 && decide (q.2.2 ≤ w))) = true)
    {a : BitVec 64} (h : InLim env L a) : InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a :=
  lim_in F h0 h3 hL h

/-- **Into `one`** before element `i`. -/
theorem into_one (F : Facts rt S σ vs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + one.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A one 2 Sy lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    {i : Nat} (hP : PO rt σ vs m0 i (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (OutE σ S m0 vs) NoH one (PO rt σ vs m0 i) (gOf σs (A.envAt k g st.data)) st' := by
  set g' := gOf σs (A.envAt k g st.data) with hg'
  obtain ⟨-, hi, -, h20, -, h24, h25, h22, h23⟩ := id hP
  have h17 : g' 17 = frm m0 := (low_ghost hok (by decide)).trans hA.fixed.base_eq
  have h5 : g' 5 = vecA m0 := (low_ghost hok (by decide)).trans (hA.fixed.regs .rdi)
  have h4 : g' 4 = srcB m0 := (low_ghost hok (by decide)).trans (hA.fixed.regs .rsi)
  have hreg : one.regions g' = loopRs m0 (24 * i) 24 := by
    show [(g' 17, 56), (g' 5, 24), (g' 22, 24), (g' 23, 24)] = _
    rw [h17, h5, h22, h23]
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  refine next_loop F hA hm hpc hok hreg rfl (by decide) (by omega) (fun q hq ↦ ?_) rfl hcov
    (by decide) hP
  simp only [one, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show (elemAt _ _).eval _ = _ + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, elemAt_eval, show (one.envAt k g' st'.data).base 2 = g' 22 from
      Env.base_eq (show (one.regions g')[2]? = _ from rfl)]
    show g' 4 + g' 25 * _ = _
    rw [h4, h25, h22, src_elem]
  · show (elemAt _ _).eval _ = _ + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, elemAt_eval, show (one.envAt k g' st'.data).base 3 = g' 23 from
      Env.base_eq (show (one.regions g')[3]? = _ from rfl)]
    show g' 20 + g' 24 * _ = _
    rw [h20, h24, h23, dst_elem]

/-- **Into `two`** before pair `j` of the loop entered at `i0`. -/
theorem into_two (F : Facts rt S σ vs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + two.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A two 2 Sy lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    {i0 j : Nat} (hP : PT rt σ vs m0 i0 j (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (OutE σ S m0 vs) NoH two (PT rt σ vs m0 i0 j) (gOf σs (A.envAt k g st.data)) st' := by
  set g' := gOf σs (A.envAt k g st.data) with hg'
  obtain ⟨-, hi, -, -, -, -, h26, h27, h28, -, h22, h23⟩ := id hP
  have h17 : g' 17 = frm m0 := (low_ghost hok (by decide)).trans hA.fixed.base_eq
  have h5 : g' 5 = vecA m0 := (low_ghost hok (by decide)).trans (hA.fixed.regs .rdi)
  have hreg : two.regions g' = loopRs m0 (24 * (i0 + 2 * j)) 48 := by
    show [(g' 17, 56), (g' 5, 24), (g' 22, 48), (g' 23, 48)] = _
    rw [h17, h5, h22, h23]
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  refine next_loop F hA hm hpc hok hreg rfl (by decide) (by omega) (fun q hq ↦ ?_) rfl hcov
    (by decide) hP
  simp only [two, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g' 26) (g' 28) = (two.envAt k g' st'.data).base 2 + BitVec.ofInt 64 40
    rw [Env.base_eq (show (two.regions g')[2]? = some (g' 22, 48) from rfl),
      show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h26, h28, h22, addr_add, addr_add]
    congr 2
    omega
  · show BinOp.apply .add .W64 (g' 27) (g' 28) = (two.envAt k g' st'.data).base 3 + BitVec.ofInt 64 40
    rw [Env.base_eq (show (two.regions g')[3]? = some (g' 23, 48) from rfl),
      show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h27, h28, h23]
    generalize dstB m0 = D
    rw [addr_add, addr_add]
    congr 2
    omega

/-- **Into `four`** before quadruple `j` of `R`. -/
theorem into_four (F : Facts rt S σ vs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + four.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A four 2 Sy lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    {R j : Nat} (hP : PF rt σ vs m0 R j (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (OutE σ S m0 vs) NoH four (PF rt σ vs m0 R j) (gOf σs (A.envAt k g st.data)) st' := by
  set g' := gOf σs (A.envAt k g st.data) with hg'
  obtain ⟨-, hj, hR, -, -, -, -, -, h26, h27, -, h22, h23⟩ := id hP
  have h17 : g' 17 = frm m0 := (low_ghost hok (by decide)).trans hA.fixed.base_eq
  have h5 : g' 5 = vecA m0 := (low_ghost hok (by decide)).trans (hA.fixed.regs .rdi)
  have h4 : g' 4 = srcB m0 := (low_ghost hok (by decide)).trans (hA.fixed.regs .rsi)
  have hreg : four.regions g' = loopRs m0 (96 * j) 96 := by
    show [(g' 17, 56), (g' 5, 24), (g' 22, 96), (g' 23, 96)] = _
    rw [h17, h5, h22, h23]
  have hN := F.N_eq
  have hn : nOf vs = vs.length / 24 := rfl
  refine next_loop F hA hm hpc hok hreg rfl (by decide) (by omega) (fun q hq ↦ ?_) rfl hcov
    (by decide) hP
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (g' 4) (g' 26) = (four.envAt k g' st'.data).base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (four.regions g')[2]? = some (g' 22, 96) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h4, h26, h22]
  · show BinOp.apply .add .W64 (g' 27) (g' 26) = (four.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (four.regions g')[3]? = some (g' 23, 96) from rfl),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h27, h26, h23]

/-- **Into `fin`**. -/
theorem into_fin (F : Facts rt S σ vs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 48 (OutE σ S m0 vs) NoH A P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + fin.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A fin 2 Sy lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a →
      InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a)
    (hP : PE rt σ vs m0 (gOf σs (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (OutE σ S m0 vs) NoH fin (PE rt σ vs m0) (gOf σs (A.envAt k g st.data)) st' := by
  set g' := gOf σs (A.envAt k g st.data) with hg'
  have h17 : g' 17 = frm m0 := (low_ghost hok (by decide)).trans hA.fixed.base_eq
  have h5 : g' 5 = vecA m0 := (low_ghost hok (by decide)).trans (hA.fixed.regs .rdi)
  have hreg : fin.regions g' = [(frm m0, 56), (vecA m0, 24)] := by
    show [(g' 17, 56), (g' 5, 24)] = _
    rw [h17, h5]
  exact next_fin F hA hm hpc hok hreg rfl rfl hcov (by decide) hP

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
