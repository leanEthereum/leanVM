module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Edges
public import ProverX64V3Clmul.Shim.DecodeHint.Names.Kit

/-!
# `decode_hint`'s arm `AllocArm`: a turn of the sizes' loop

At `szLoop` (`SzF`, index `i` of the `Vec` `(n, q, i)`) the walk reads size `i` in region `8`, the
block's slot `i` is region `9` and the `Vec`'s words are the frame's (`sz_at`). A turn that stores
size `i`'s `u32` in slot `i` and the length `i + 1` keeps the `Vec`'s capacity and pointer, the
sizes stored before, `arm`, the block handed out and the runtime (`sz_step`). A byte written there
is the frame's or the block's (`cov9`), and the conditions the walks test are facts about the
record's words, the count and the sizes (`cond_hi`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At digit_eq)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept)

set_option Elab.async false

public section

/-! ## Words -/

/-- A word below `2^32` is below `2^64`. -/
theorem lt64 {x : Nat} (h : x < 2 ^ 32) : x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide))

/-- A number below `2^36` is below `2^64`. -/
theorem lt64' {x : Nat} (h : x < 2 ^ 36) : x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide))

/-- **A word's high half zero** as a test of its value. -/
theorem cond_hi [Kraken.Labels] {E : Env} {x : Sym} {v : Nat} (h : (x.eval E).toNat = v) :
    (SBool.cmp .eq .W64 (.bin .shr .W64 x (.lit 32)) (.lit 0)).eval E = decide (v < 2 ^ 32) := by
  rw [DecodeOp.eval_eq0, DecodeOp.toNat_shr32, h]
  exact decide_eq_decide.mpr div32

/-- A `u32` from a 4-byte write of `v` at `o` in region `r`. -/
theorem u32_reg [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) {o : Nat}
    (ho : o + 4 ≤ n) {v : Sym} (hf : ∀ i < 4, findWrite r (o + i) Sy.mem = some (v, i)) :
    wordOf d.dmem (b + BitVec.ofNat 64 o) 4 = (v.eval env).toNat % 2 ^ 32 := by
  refine (ProverAsm.Runtime.wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ ?_).2
  rw [addr_add, hm.mem r b n hr (o + i) (by omega)]
  unfold memByte
  rw [hf i hi]
  dsimp only
  congr 1
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  have := digit_eq (v.eval env).toNat 0 i hi
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.zero_add] at this
  exact this.symm

/-- `(i + 1) · 4` as a word. -/
theorem mul4_succ {i : Nat} (h : 4 * (i + 1) < 2 ^ 64) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 1) * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide),
    Nat.mul_comm]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-- **A word of the frame's `Vec`**, as a number. -/
theorem load_vecN {ex : List (BitVec 64 × Nat)} {E : Env} (hreg : E.regions = regs8 m0 ++ ex)
    {o : Nat} (j : Nat) (ho : o = 32 + 8 * j) :
    ((Sym.load 0 o 8).eval E).toNat = fieldOf E.mem0 (vecA m0) j := by
  rw [load_vec hreg j ho, BitVec.toNat_ofNat]
  unfold fieldOf
  rw [Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]

/-! ## The bytes a turn writes -/

/-- **A byte of a range of the frame's region** is one of the function's bytes at the entry. -/
theorem lim0_ent (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {E : Env}
    {ex : List (BitVec 64 × Nat)} (hreg : E.regions = regs8 m0 ++ ex) {o n : Nat}
    (hn : n ≤ frameSize + 8) {a : BitVec 64} (h : InLim E [(0, o, n)] a) :
    Ent σ0 S frameSize m0 [] a := by
  obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hx
  subst hx
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 frameSize, frameSize + 8) := by
    rw [hreg]; rfl
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨hnw, hent⟩ := regs8_ent hpre hS _ (List.mem_of_getElem?
    (show (regs8 m0)[0]? = some (rspOf m0 - BitVec.ofNat 64 frameSize, frameSize + 8) from rfl))
  dsimp only at h1 h2 hnw hent
  obtain ⟨t, ht, rfl⟩ := Callees.inRange_exists' (p := a) hnw
    ((inRange_nat hnw).mpr ⟨by omega, by omega⟩)
  exact hent t ht

/-- **A byte off the stack** is kept by a leaf that writes only the frame. -/
theorem frame_kept {c : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {ex : List (BitVec 64 × Nat)} (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own))
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data) {o n : Nat}
    (hwl : writesWithin Sy [(0, o, n)] = true) (hn : n ≤ frameSize + 8) {a : BitVec 64}
    (hs : ¬ scratchRet m0 S a) : st'.data.dmem.get? a = st.data.dmem.get? a := by
  refine hm.sameOutside_within hA.wf hwl a fun h ↦ hs ?_
  obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hx
  subst hx
  have h0 : (c.envAt k g st.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 frameSize, frameSize + 8) := by rw [hreg]; rfl
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  dsimp only at h1 h2
  exact frame_scr hpre hS (by omega) (by omega)

omit [Host] in
/-- **A byte of the block's slot** is none of the function's bytes at the entry. -/
theorem lim9_not_ent {Sx : Nat} {σ1 : RtState} {d : MachineData} {E : Env} {q : BitVec 64}
    {i n : Nat} (hH : Handed Sx σ0 σ1 (fun _ ↦ False) m0 d q (4 * n))
    (hr : E.regions[9]? = some (q + BitVec.ofNat 64 (4 * i), 4)) (hi : i < n) {a : BitVec 64}
    (h : InLim E [(9, 0, 4)] a) (he : Ent σ0 S frameSize m0 [] a) : False :=
  not_ent_of (handed_byte hH (inLim9 hr hi hH.2.1 h)) he

/-- **The bytes a turn may write**: `A`'s dirty ranges with `lim` to `B`'s, the block's slot the
outer memory or not data memory at the entry. -/
theorem cov9 {B : Cut2} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {Sx : Nat}
    {σ1 : RtState} {d : MachineData} {q : BitVec 64} {i n : Nat}
    (hH : Handed Sx σ0 σ1 (fun _ ↦ False) m0 d q (4 * n))
    (hr9 : (szLoop.envAt k g st.data).regions[9]? = some (q + BitVec.ofNat 64 (4 * i), 4))
    (hi : i < n) (hcv : (szLoop.dirty ++ lim).all (covered σ [] szLoop B) = true) :
    ∀ a, InLim (szLoop.envAt k g st.data) (szLoop.dirty ++ (lim ++ [(9, 0, 4)])) a ∨ HU m0 g a →
      InLim (B.envAt k (gOf σ (szLoop.envAt k g st.data)) st'.data) B.dirty a ∨
        HU m0 (gOf σ (szLoop.envAt k g st.data)) a ∨ OutD σ0 S m0 a := by
  intro a h
  rcases h with h | h
  · rw [← List.append_assoc] at h
    rcases inLim_append.mp h with h | h
    · exact .inl (covered_all (fun _ _ ↦ rfl) hcv h)
    · rcases handed_byte hH (inLim9 hr9 hi hH.2.1 h) with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inl h)
  · exact .inr (.inl h)

/-! ## At `szLoop` -/

/-- **At `szLoop`**, index `i` of the `Vec` `(n, q, i)`: the regions, region `8` size `i`'s slot
and region `9` the block's slot `i` (the cut's aliases), the `Vec`'s words and size `i` as the walk
reads them. -/
theorem sz_at (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) szLoop P g st (rtRel σ0.own))
    (h46 : (g 46).toNat = szp m0) {i n q : Nat} (h47 : (g 47).toNat = 8 * i)
    (hvec : VecAt st.data.dmem m0 n q i) (hin : i < n) (hle : n ≤ arms.length) (hn : n < 2 ^ 32) :
    (szLoop.envAt k g st.data).regions = regs8 m0 ++ [(g 51, 8), (g 52, 4)] ∧
    (szLoop.envAt k g st.data).regions[8]? =
      some (BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i), 8) ∧
    (szLoop.envAt k g st.data).regions[9]? =
      some (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i), 4) ∧
    ((Sym.load 0 32 8).eval (szLoop.envAt k g st.data)).toNat = n ∧
    ((Sym.load 0 48 8).eval (szLoop.envAt k g st.data)).toNat = i ∧
    ((Sym.load 8 0 8).eval (szLoop.envAt k g st.data)).toNat = arms.getD i 0 := by
  have hreg : (szLoop.envAt k g st.data).regions = regs8 m0 ++ [(g 51, 8), (g 52, 4)] :=
    cut_regions (ex := [(51, 8), (52, 4)]) rfl hA rfl
  have hv1 : fieldOf (szLoop.envAt k g st.data).mem0 (vecA m0) 1 = q := hvec.2.1
  have hv2 : fieldOf (szLoop.envAt k g st.data).mem0 (vecA m0) 2 = i := hvec.2.2
  have hb8 : (szLoop.envAt k g st.data).base 8 = g 51 := Env.base_eq (n := 8) (by rw [hreg]; rfl)
  have hb9 : (szLoop.envAt k g st.data).base 9 = g 52 := Env.base_eq (n := 4) (by rw [hreg]; rfl)
  have h51 : g 51 = BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i) := by
    have hal := hA.m.aliases (.bin .add .W64 (.var 46) (.var 47)) 8 0 rfl
    rw [BitVec.ofInt_ofNat, BitVec.add_zero, hb8] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (g 46) (g 47) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ofNat_toNat_eq h46, ofNat_toNat_eq h47]
  have h52 : g 52 = BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i) := by
    have hal := hA.m.aliases
      (.bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.load 0 48 8) (.lit 4))) 9 0 rfl
    rw [BitVec.ofInt_ofNat, BitVec.add_zero, hb9] at hal
    rw [← hal]
    show BinOp.apply .add .W64 ((Sym.load 0 40 8).eval _)
      (BinOp.apply .mul .W64 ((Sym.load 0 48 8).eval _) (BitVec.ofNat 64 4)) = _
    rw [load_vec hreg (o := 40) 1 rfl, load_vec hreg (o := 48) 2 rfl, hv1, hv2]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (lt64 (show i < 2 ^ 32 by omega)), Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide),
      Nat.mul_comm]
  have hr8 : (szLoop.envAt k g st.data).regions[8]? =
      some (BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i), 8) := by
    rw [hreg, ← h51]; rfl
  refine ⟨hreg, hr8, by rw [hreg, ← h52]; rfl, by rw [load_vecN hreg (o := 32) 0 rfl]; exact hvec.1,
    by rw [load_vecN hreg (o := 48) 2 rfl]; exact hv2, ?_⟩
  -- size `i`: the entry's word, the sizes listed
  have hsl : (BitVec.ofNat 64 (szp m0), 8 * arms.length) ∈ ListedR names arms m0 := by
    simp [ListedR]
  show ((szLoop.envAt k g st.data).load 8 0 8).toNat = _
  rw [Callees.load8, Env.base_eq hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _),
    BitVec.add_zero, ← hpre.2.2.2.2.1 i (by omega)]
  unfold fieldOf
  refine ProverAsm.Runtime.wordOf_congr fun t ht ↦ ?_
  rw [addr_add]
  exact listed_kept hpre hS hA hreg rfl (fun _ h ↦ h) hsl (i := 8 * i + t) (by omega)
    (hpre.2.2.2.2.2.2.2.1 _ (by omega))

/-- **A turn of the loop**: the leaf stores size `i`'s `u32` in the block's slot `i` (region `9`)
and the length `i + 1` (the frame's word at `48`); after it the `Vec` `(n, q, i + 1)`, the first
`i + 1` sizes in the block, `arm`, the block handed out and the runtime as before. -/
theorem sz_step (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) szLoop P g st (rtRel σ0.own))
    (hm : Match (szLoop.envAt k g st.data) Sy st'.data)
    (hwl : writesWithin Sy ([(0, 48, 56)] ++ [(9, 0, 4)]) = true)
    (h48 : ∀ t < 8, findWrite 0 (48 + t) Sy.mem = some (.bin .add .W64 (.load 0 48 8) (.lit 1), t))
    (h9 : ∀ t < 4, findWrite 9 (0 + t) Sy.mem = some (.un .trunc .W32 (.load 8 0 8), t))
    (h46 : (g 46).toNat = szp m0) {i n q : Nat} (h47 : (g 47).toNat = 8 * i)
    {σ1 : RtState} (hrt : RtH rt σ0 m0 σ1 st.data) (hvec : VecAt st.data.dmem m0 n q i)
    (hin : i < n) (hle : n ≤ arms.length) (hn : n < 2 ^ 32)
    (hH : Handed S σ0 σ1 (fun _ ↦ False) m0 st.data (BitVec.ofNat 64 q) (4 * n))
    (hlv : (BitVec.ofNat 64 q, 4 * n) ∈ σ1.live)
    (hel : ∀ j < i, u32At st.data.dmem (BitVec.ofNat 64 q) (4 * j) = arms.getD j 0)
    (hsz : arms.getD i 0 < 2 ^ 32) {rest : List Nat} (harm : ArmAt m0 arms rest st.data.dmem) :
    VecAt st'.data.dmem m0 n q (i + 1) ∧
      (∀ j < i + 1, u32At st'.data.dmem (BitVec.ofNat 64 q) (4 * j) = arms.getD j 0) ∧
      ArmAt m0 arms rest st'.data.dmem ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 st'.data (BitVec.ofNat 64 q) (4 * n) ∧
      RtH rt σ0 m0 σ1 st'.data := by
  obtain ⟨hreg, -, hr9, -, hL48, hsz8⟩ := sz_at hpre hS hA h46 h47 hvec hin hle hn
  have hfs : frameSize = 112 := rfl
  have hnw := hH.2.1
  unfold NoWrap at hnw
  have hr0 : (szLoop.envAt k g st.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 frameSize, frameSize + 8) := by rw [hreg]; rfl
  obtain ⟨hnw0, hent0⟩ := regs8_ent hpre hS _ (List.mem_of_getElem?
    (show (regs8 m0)[0]? = some (rspOf m0 - BitVec.ofNat 64 frameSize, frameSize + 8) from rfl))
  dsimp only at hnw0 hent0
  unfold NoWrap at hnw0
  have hso : ∀ a, ¬ InLim (szLoop.envAt k g st.data) ([(0, 48, 56)] ++ [(9, 0, 4)]) a →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a h ↦ hm.sameOutside_within hA.wf hwl a h
  -- the frame's word at `48`: its bytes
  have hw48 : ∀ {a : BitVec 64}, InLim (szLoop.envAt k g st.data) [(0, 48, 56)] a →
      (rspOf m0 - BitVec.ofNat 64 frameSize).toNat + 48 ≤ a.toNat ∧
        a.toNat < (rspOf m0 - BitVec.ofNat 64 frameSize).toNat + 56 := fun {a} h ↦ by
    obtain ⟨x, hx, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hx
    subst hx
    rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨h1, h2⟩
  -- the function's bytes off the frame's word at `48`, the block's off slot `i`: kept
  have hkeepE : ∀ a, Ent σ0 S frameSize m0 [] a → ¬ InLim (szLoop.envAt k g st.data) [(0, 48, 56)] a →
      st'.data.dmem.get? a = st.data.dmem.get? a := fun a he h0 ↦
    hso a fun h ↦ (inLim_append.mp h).elim h0 fun h ↦ lim9_not_ent hH hr9 hin h he
  have hkeepB : ∀ a, InRange (BitVec.ofNat 64 q) (4 * n) a →
      ¬ InLim (szLoop.envAt k g st.data) [(9, 0, 4)] a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a hb h9 ↦ hso a fun h ↦ (inLim_append.mp h).elim
      (fun h ↦ not_ent_of (handed_byte hH hb) (lim0_ent hpre hS hreg (by decide) h)) h9
  -- the `Vec`'s capacity and pointer: kept
  have hvw : ∀ j < 2, fieldOf st'.data.dmem (vecA m0) j = fieldOf st.data.dmem (vecA m0) j := by
    intro j hj
    unfold fieldOf
    refine ProverAsm.Runtime.wordOf_congr fun t ht ↦ ?_
    rw [addr_add, vecA_add]
    refine hkeepE _ (hent0 (32 + (8 * j + t)) (by omega)) fun h ↦ ?_
    have := hw48 h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  -- the length `i + 1`
  have hw2 : fieldOf st'.data.dmem (vecA m0) 2 = i + 1 := by
    have := u64_reg hm hr0 (o := 48) (by decide) h48
    unfold fieldOf
    rw [vecA_add, show 32 + 8 * 2 = 48 from rfl, this]
    show (BinOp.apply .add .W64 ((Sym.load 0 48 8).eval _) (BitVec.ofNat 64 1)).toNat = _
    rw [load_vec hreg (o := 48) 2 rfl, show fieldOf (szLoop.envAt k g st.data).mem0 (vecA m0) 2 = i
      from hvec.2.2]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt64 (show i + 1 < 2 ^ 32 by omega))]
  -- the slots: those before `i` kept, slot `i` size `i`'s `u32`
  have hslot : ∀ j < i + 1, u32At st'.data.dmem (BitVec.ofNat 64 q) (4 * j) = arms.getD j 0 := by
    intro j hj
    rcases Nat.lt_or_ge j i with hji | hji
    · rw [← hel j hji]
      unfold u32At
      refine ProverAsm.Runtime.wordOf_congr fun t ht ↦ ?_
      rw [addr_add]
      refine hkeepB _ ((inRange_nat hnw).mpr ?_) fun ⟨x, hx, b, sz, hb, h1, h2⟩ ↦ ?_
      · rw [toNat_add_ofNat _ _ (by omega)]
        omega
      · rw [List.mem_singleton] at hx
        subst hx
        rw [hr9, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        have e1 : (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i)).toNat =
            (BitVec.ofNat 64 q).toNat + 4 * i := toNat_add_ofNat _ _ (by omega)
        have e2 : (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * j + t)).toNat =
            (BitVec.ofNat 64 q).toNat + (4 * j + t) := toNat_add_ofNat _ _ (by omega)
        rw [e1, e2] at h1 h2
        omega
    · obtain rfl : j = i := by omega
      unfold u32At
      have := u32_reg hm hr9 (o := 0) (by decide) h9
      rw [BitVec.add_zero] at this
      rw [this, DecodeOp.toNat_trunc32, hsz8, Nat.mod_mod, Nat.mod_eq_of_lt hsz]
  -- `arm`: kept
  have harm' : ArmAt m0 arms rest st'.data.dmem := harm.congr fun t ht ↦ by
    have he := (regs8_ent hpre hS (reg m0 .r8, 16) (List.mem_of_getElem?
      (show (regs8 m0)[2]? = some (reg m0 .r8, 16) from rfl))).2 t ht
    refine hkeepE _ he fun h ↦ arm_not_scr hpre ht ?_
    have := hw48 h
    exact frame_scr hpre hS (by omega) (by omega)
  refine ⟨⟨(hvw 0 (by decide)).trans hvec.1, (hvw 1 (by decide)).trans hvec.2.1, hw2⟩, hslot, harm',
    Callees.handed_kept hH (hm.kept_ro hA.wf),
    rt9 hpre hS hA hreg hm (lim := [(0, 48, 56)]) hwl (by decide) hrt hlv hH.2.1
      fun a h ↦ inLim9 hr9 hin hH.2.1 h⟩

end

end

end ProverX64V3Clmul.Shim.DecodeHint
