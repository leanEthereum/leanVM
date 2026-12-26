module

public import ProverAsm.Whir.X64.FoldRows.Body
public import ProverAsm.Bus.X64.Coarsen.Vec
public import ProverAsm.Model.Whir.Induce.LanesEquiv

/-!
# `fold_rows`: an output stored

The second lookup reduces `c2`; the output `lo + r·s` is stored in its slot (`out_limb0`, …), one
more in the `Vec` (`VInv.snoc`, the model's output by `foldRows_getD`). Then the next row of the
chunk (`ih`), the next chunk (`oh`), or, no rows left, the `Vec` returned (`l2_step`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open ProverAsm.Field.Lanes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64.Coarsen (cov_blk)
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wL2 := run code (jumpTable code) cuts l2.i l2.S

/-- The second lookup's mask: `c2`'s high word's nibble in both lanes. -/
def mask2 : List Sym := [nibS (.var 61), nibS (.var 61)]

/-- The output's limbs as the code computes them. -/
def o0 : Sym := xo (.var 66) (xo (zS (.var 62)) (.var 50))
def o1 : Sym := xo (.var 67) (xo (zS (.var 63)) (.var 51))
def o2 : Sym := xo (xo (.var 54) (zS (.var 61)))
  (xo (xo (.var 60) (shufLaneSym tabV mask2 0)) (.bin .mul .W64 (zS (.var 61)) (.lit 8)))

/-- The output: `lo + r·(lo + hi)`. -/
abbrev outE (rows : List E) (w : Nat) (r : E) (c t : Nat) : E :=
  loOf rows w c t + r * sOf rows w c t

/-- The edge from `l2` to `ih`: the next row. -/
def σNx : List (Nat × Sym) :=
  [(40, .bin .add .W64 (.lit 24) (.var 40)),
    (47, .bin .sub .W64 (.bin .add .W64 (.var 29) (.bin .add .W64 (.lit 24) (.var 40))) (.lit 16))]

/-- The edge from `l2` to `oh`: the next chunk. -/
def σCh : List (Nat × Sym) := [(28, .var 45), (29, .var 46), (26, .bin .add .W64 (.var 41) (.var 26))]

/-! ## Words -/

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 := by
  rw [mul64, BitVec.shiftLeft_eq_mul_twoPow]; rfl

theorem nib_eval [Kraken.Labels] {env : Env} {x : Sym} : (nibS x).eval env = x.eval env >>> 60 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [nibS, shr60, Sym.eval, UnOp.apply, BinOp.apply, low, ext, shiftCount_lit .W64 _
    (show 60 < 64 by decide), shiftCount_lit .W64 _ (show 32 < 64 by decide), Width.bits,
    BitVec.setWidth_eq, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi]
    congr 1
    omega

/-- **An element from its limbs' words.** -/
theorem eAt_of_limbs {d : DataMem} {a : BitVec 64} {x : E}
    (h : ∀ j : Fin 3, UsizeAt d (a + BitVec.ofNat 64 (8 * j.val)) (x.limb j).lane.toNat) : EAt d a x := by
  intro i hi
  have hi' : i < 24 := by rwa [E_toBytes_length] at hi
  have hb := (h ⟨i / 8, by omega⟩).2 (i % 8) (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  have he := E_limb_bytes x ⟨i / 8, by omega⟩ (i % 8) (by omega)
  simp only [show 8 * (i / 8) + i % 8 = i by omega] at he
  rw [hb, he]
  simp

/-! ## The `Vec`, one more -/

theorem outOf_get {rows : List E} {w : Nat} {r : E} {c t : Nat} (hw : 0 < w) (ht : t < w)
    (hc : 2 * w * c < rows.length) :
    (outOf rows w r)[w * c + t]? = some (outE rows w r c t) := by
  have hd : (w * c + t) / w = c := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmd : (w * c + t) % w = t := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have hlen : w * c + t < (rows.length + 2 * w - 1) / (2 * w) * w := by
    have := cap_room hw hc
    unfold capOf at this
    omega
  simp [outOf, ProverAsm.Model.Whir.Induce.foldRows, hlen, hd, hmd, outE, sOf, loOf, hiOf]
  rw [show 2 * c * w = 2 * w * c by ac_rfl]

section
variable {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {rows : List E} {w : Nat} {r : E}

/-- **One more output in the `Vec`**: its bytes at the slot past the length, the rest kept. -/
theorem VInv.snoc [Kraken.Labels] {cap len : Nat} {p : BitVec 64} {d d' : MachineData}
    (hv : VInv rt σ0 m0 rows w r cap p len d) (hlt : len < cap) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ a, R a → Wr σ0 m0 a ∨ ∃ i < 24, a = p + BitVec.ofNat 64 (24 * len) + BitVec.ofNat 64 i)
    {x : E} (hx : EAt d'.dmem (p + BitVec.ofNat 64 (24 * len)) x)
    (hout : (outOf rows w r)[len]? = some x) :
    VInv rt σ0 m0 rows w r cap p (len + 1) d' := by
  obtain ⟨σ, hrt, hkl, h0, h8, hle, ⟨-, hby⟩, hblk⟩ := hv
  obtain ⟨hlive, hnb⟩ := hblk (by omega)
  have hnw := hnb.2.1
  unfold NoWrap at hnw
  have hslot : ∀ i < 24, p + BitVec.ofNat 64 (24 * len) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (24 * len + i) :=
    fun i _ => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hnot : ∀ a, R a → ¬σ.own a := fun a ha ho => by
    rcases hR a ha with h | ⟨i, hi, rfl⟩
    · exact h.not_blk (hrt.2.2 _ ho)
    · rw [hslot i hi] at ho; exact (hnb.2.2 _ (by omega)).2 ho
  have htake : (outOf rows w r).take (len + 1) = (outOf rows w r).take len ++ [x] := by
    rw [List.take_add_one, hout]; rfl
  have hlen : ((outOf rows w r).take len).length = len := by
    obtain ⟨hl', -⟩ := List.getElem?_eq_some_iff.mp hout
    simp only [List.length_take]
    omega
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h => by
    rcases hR _ h with h | ⟨j, hj, he⟩
    · exact h.2.2 l hl i hi rfl
    · refine hrt.got.2.1 _ (by rw [hlive]; exact List.mem_cons_self ..) l hl i hi ?_
      rw [he, hslot j hj]
      exact ProverAsm.Commit.X64.inRange_add _ (by omega)
  refine ⟨σ, hrt.frame hs hk hnot hgot, hkl, h0, h8, by omega, ?_, fun _ => ⟨hlive, hnb.kept hk⟩⟩
  rw [htake]
  refine ⟨by unfold NoWrap; rw [List.length_append, hlen]; simp; omega, fun i hi => ?_⟩
  have hi' : i < 24 * len + 24 := by
    simp only [List.flatMap_append, List.length_append, flatMap_toBytes_length, hlen,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, E_toBytes_length] at hi
    omega
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  · by_cases hi1 : i < 24 * len
    · rw [List.getElem_append_left (by rw [flatMap_toBytes_length, hlen]; omega)]
      rw [hs _ fun ha => ?_]
      · exact hby i (by rw [flatMap_toBytes_length, hlen]; omega)
      · rcases hR _ ha with h | ⟨j, hj, he⟩
        · exact h.not_blk ((hnb.2.2 i (by omega)).1)
        · rw [hslot j hj] at he
          have := congrArg BitVec.toNat he
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
          omega
    · rw [List.getElem_append_right (by rw [flatMap_toBytes_length, hlen]; omega)]
      simp only [flatMap_toBytes_length, hlen]
      have := hx (i - 24 * len) (by rw [E_toBytes_length]; omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * len + (i - 24 * len) = i by omega] at this

end

/-- The last chunk: the capacity is its outputs past the chunks before it. -/
theorem cap_last {n w c : Nat} (hc : 2 * w * c < n) (hn : n ≤ 2 * w * c + 2 * w) :
    capOf n w = w * c + w := by
  unfold capOf
  rw [Nat.div_eq_of_lt_le (k := c + 1) (by ring_nf at hc hn ⊢; omega) (by ring_nf at hc hn ⊢; omega)]
  ring

/-! ## The output's limbs -/

section
variable [Kraken.Labels] {env : Env} {r s lo : E}

theorem out_limb0 (h66 : env.vars 66 ^^^ zv (env.vars 62) = lw0 (r * s)) (h50 : env.vars 50 = lw0 lo) :
    o0.eval env = lw0 (lo + r * s) := by
  simp only [o0, xo, zS, Sym.eval, xor64, add64]
  rw [lw0_add, ← h66, h50]
  simp only [zv]
  ac_rfl

theorem out_limb1 (h67 : env.vars 67 ^^^ zv (env.vars 63) = lw1 (r * s)) (h51 : env.vars 51 = lw1 lo) :
    o1.eval env = lw1 (lo + r * s) := by
  simp only [o1, xo, zS, Sym.eval, xor64, add64]
  rw [lw1_add, ← h67, h51]
  simp only [zv]
  ac_rfl

theorem out_limb2 (hsh : (shufLaneSym tabV mask2 0).eval env = spill (env.vars 61 >>> 60))
    (h60 : red (env.vars 60) (env.vars 61) = lw2 (r * s)) (h54 : env.vars 54 = lw2 lo) :
    o2.eval env = lw2 (lo + r * s) := by
  simp only [o2, xo, zS, Sym.eval, xor64, add64, mul8, hsh]
  rw [lw2_add, ← h60, h54, red_asm,
    show env.vars 61 ^^^ (env.vars 61 + env.vars 61) = env.vars 61 + env.vars 61 ^^^ env.vars 61 from
      BitVec.xor_comm _ _]
  ac_rfl

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

omit [Host] in
/-- A byte of the slot's range: one of its 24. -/
theorem inLim_slot {env : Env} {b : BitVec 64} (hb : env.regions[5]? = some (b, 24))
    {a : BitVec 64} (h : InLim env [(5, 0, 24)] a) : ∃ i < 24, a = b + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact addr_of_range (by simpa using h1) (by simpa using h2)

/-- **The output stored**: the next row, the next chunk, or the `Vec` returned. -/
theorem l2_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) l2 (PL2 rt σ0 m0 rows w r) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 rows w r m0 st' ∨
      (∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) oh (POh rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧ g' 26 = g 41 + g 26) ∨
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) ih (PIh rt σ0 m0 rows w r) g' st' (rtRel σ0.own) ∧ g' 26 = g 26 ∧ g' 41 = g 41) st := by
  obtain ⟨c, t, hBs, h41, h56, ⟨h50, h51, h54⟩, h0, h1, h2⟩ := hA.p
  obtain ⟨hdf, h24, hlt, h30, h31, h34, hcn, ht, hLw, h29, h26, h40, h42, h43, h44, h45, h46, hv⟩ := hBs
  obtain ⟨-, -, -, -, -, -, -, hw, hw0, hw2, -⟩ := pre_parts hpre
  have h2w : (g 2).toNat = w := by rw [show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]; exact hw
  have hroom := cap_room hw0 hcn
  set E0 := l2.envAt k g st.data with hE0
  have h17 := base17 hA
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  -- the second lookup
  have hv4 : VecOk E0 mask2 ((st.data.zmms.get512 .mm4).setWidth 128) :=
    vecOk_setWidth (hA.m.vregs .mm4 mask2 rfl)
  have hsh : (shufLaneSym tabV mask2 0).eval E0 = spill (g 61 >>> 60) :=
    shuf_spill hv4 (by decide) ((hv4 0 (by decide)).trans nib_eval) (nib_lt _)
  -- the output
  have hout := outOf_get (r := r) hw0 ht hcn
  have ho0 := out_limb0 (env := E0) h0 h50
  have ho1 := out_limb1 (env := E0) h1 h51
  have ho2 := out_limb2 (env := E0) hsh h2 h54
  -- the slot: in the block
  have hvv := hv
  obtain ⟨σb, -, -, -, -, -, -, hblk⟩ := hv
  obtain ⟨-, hnb⟩ := hblk (by omega)
  have hslot : g 56 = g 25 + BitVec.ofNat 64 (24 * (w * c + t)) := by
    rw [h56, h43, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; ring
  have hb5 : E0.regions[5]? = some (g 56, 24) := rfl
  have hblk5 : ∀ i < 24, Hp σ0 m0 g (g 56 + BitVec.ofNat 64 i) := fun i hi => by
    rw [hslot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hnb.2.2 _ (by omega)).1
  -- the stores
  have hstore : ∀ {st' : MachineState} {Sy : SState}, Match E0 Sy st'.data →
      (∀ t' < 8, findWrite 5 (0 + t') Sy.mem = some (o0, t')) →
      (∀ t' < 8, findWrite 5 (8 + t') Sy.mem = some (o1, t')) →
      (∀ t' < 8, findWrite 5 (16 + t') Sy.mem = some (o2, t')) →
      EAt st'.data.dmem (g 25 + BitVec.ofNat 64 (24 * (w * c + t))) (outE rows w r c t) := by
    intro st' Sy hm w0 w1 w2
    rw [← hslot]
    refine eAt_of_limbs fun j => ?_
    match j with
    | 0 => have := usize_leaf (off := 0) hm hb5 (by decide) w0; rw [ho0] at this; exact this
    | 1 => have := usize_leaf (off := 8) hm hb5 (by decide) w1; rw [ho1] at this; exact this
    | 2 => have := usize_leaf (off := 16) hm hb5 (by decide) w2; rw [ho2] at this; exact this
  have hsnoc : ∀ {st' : MachineState} {Sy : SState} (hm : Match E0 Sy st'.data)
      {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy (lim ++ [(5, 0, 24)]) = true)
      (hl : OnStd l2 lim = true),
      EAt st'.data.dmem (g 25 + BitVec.ofNat 64 (24 * (w * c + t))) (outE rows w r c t) →
      VInv rt σ0 m0 rows w r (capOf rows.length w) (g 25) (w * c + t + 1) st'.data := by
    intro st' Sy hm lim hw hl hx
    refine hvv.snoc (by omega)
      (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (fun a ha => ?_) hx hout
    rcases inLim_append.mp ha with ha | ha
    · exact .inl (wr_of_lim hpre hS hA (by decide +kernel) hl ha)
    · obtain ⟨i, hi, rfl⟩ := inLim_slot hb5 ha
      exact .inr ⟨i, hi, by rw [hslot]⟩
  have heq : ∀ b : Bool, (SBool.cmp .eq .W64 (.var 2) (.var 41)).eval E0 = b → (b = true ↔ w = t + 1) :=
    fun b hb => by
      rw [← hb]
      show CmpOp.apply .eq .W64 (g 2) (g 41) = true ↔ _
      rw [eq64, beq_iff_eq]
      constructor
      · intro h; rw [← h2w, ← h41, h]
      · intro h; apply BitVec.eq_of_toNat_eq; rw [h2w, h41, h]
  have hL : chunkLen rows.length w c ≤ 2 * w := by unfold chunkLen; omega
  have hcov : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      ((l2.dirty ++ lim).filter (·.1 != 5)).all (covered σ [] l2 B) = true →
      ((l2.dirty ++ lim).filter (·.1 == 5)).all (fun q => decide (q.2.2 ≤ sizeAt l2.toCut 5)) = true →
      ∀ a, InLim E0 (l2.dirty ++ lim) a ∨ Hp σ0 m0 g a →
        InLim (B.envAt k (gOf σ E0) st'.data) B.dirty a ∨ Hp σ0 m0 (gOf σ E0) a := by
    intro B σ st' lim hc hr a h
    exact h.elim (fun h => cov_blk (σ := σ) (ex := []) (B := B) (r := 5) (fun _ _ => rfl) hc hr hb5
      (Hb := Hp σ0 m0 (gOf σ E0)) hblk5 h) .inr
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL2 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no rows left: the `Vec` returned
    have hz : rows.length - 2 * w * c - chunkLen rows.length w c = 0 := by
      have := (zero_test 45 hc.1).mp rfl
      rw [← h45]; exact this
    have hwt : w = t + 1 := (heq true hc.2.1).mp rfl
    have hcap : capOf rows.length w = w * c + t + 1 := by
      rw [cap_last hcn (by unfold chunkLen at hz; omega)]; omega
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 176), (1, 0, 24), (5, 0, 24)]) (by decide +kernel)
    have hv' := hsnoc hm (lim := [(0, 0, 176), (1, 0, 24)]) (by decide +kernel) (by decide +kernel)
      (hstore hm (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have hb1 : E0.regions[1]? = some (reg m0 .rdi, 24) := by
      show some (g 5, 24) = _; rw [h5]
    have w0 := usize_leaf (off := 0) (v := .var 24) hm hb1 (by decide) (by decide +kernel)
    have w8 := usize_leaf (off := 8) (v := .var 25) hm hb1 (by decide) (by decide +kernel)
    have w16 := usize_leaf (off := 16) (v := .bin .add .W64 (.var 41) (.var 26)) hm hb1 (by decide)
      (by decide +kernel)
    change UsizeAt _ _ (g 24).toNat at w0
    change UsizeAt _ _ (BinOp.apply .add .W64 (g 41) (g 26)).toNat at w16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h24] at w0
    rw [add64, BitVec.toNat_add, h41, h26, Nat.mod_eq_of_lt (by unfold lmax at hlt; omega),
      show t + 1 + w * c = capOf rows.length w by omega] at w16
    refine .done _ (.inl (.inl ⟨e1, e2, post_of hpre (p := g 25) e3 ((df_leaf hm).trans hdf)
      (exit_frame hpre hS hA (by decide +kernel) (by decide +kernel) e4) ?_ hlt w0 w8 w16⟩))
    rw [← hcap] at hv'; exact hv'
  · -- the next chunk
    have hnz : rows.length - 2 * w * c - chunkLen rows.length w c ≠ 0 := fun h => by
      have := (zero_test 45 hc.1).mpr (by show (g 45).toNat = 0; rw [h45]; exact h)
      cases this
    have hwt : w = t + 1 := (heq true hc.2.1).mp rfl
    have hL2 : chunkLen rows.length w c = 2 * w := by unfold chunkLen at hnz ⊢; omega
    have hv' := hsnoc hm (lim := [(0, 0, 176)]) (by decide +kernel) (by decide +kernel)
      (hstore hm (by decide +kernel) (by decide +kernel) (by decide +kernel))
    refine .done _ (.inr (.inl ⟨_, hA.next (B := oh) hm hpc (σ := σCh) (p := 5) (lim := [(0, 0, 176), (5, 0, 24)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (hcov (by decide +kernel) (by decide +kernel))
      ⟨(df_leaf hm).trans hdf, h24, hlt, h30, h31, h34, c + 1, by rw [Nat.mul_add]; omega, ?_, ?_, ?_, ?_⟩, add64 _ _⟩))
    · show (g 45).toNat = _
      rw [h45, hL2, Nat.mul_add]; omega
    · show g 46 = _
      rw [h46, h29, hL2, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; ring
    · show (BinOp.apply .add .W64 (g 41) (g 26)).toNat = _
      rw [add64, BitVec.toNat_add, h41, h26, Nat.mod_eq_of_lt (by unfold lmax at hlt; omega)]
      rw [Nat.mul_add]; omega
    · rw [show w * (c + 1) = w * c + t + 1 by rw [Nat.mul_add]; omega]; exact hv'
  · -- the next row
    have hwt : w ≠ t + 1 := fun h => by
      have := (heq false hc.1).mpr h
      cases this
    have ht1 : t + 1 < w := by omega
    have hrow := lo_lt hcn ht1 hLw
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hv' := hsnoc hm (lim := []) (by decide +kernel) (by decide +kernel)
      (hstore hm (by decide +kernel) (by decide +kernel) (by decide +kernel))
    have e40 : gOf σNx E0 40 = BitVec.ofNat 64 (16 + 24 * (t + 1)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 40) = _
      rw [add64, h40, ← BitVec.ofNat_add]; congr 1; ring
    have e47 : gOf σNx E0 47 = g 29 + BitVec.ofNat 64 (24 * (t + 1)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 29) (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 40)))
        (BitVec.ofNat 64 16) = _
      rw [add64 (BitVec.ofNat 64 24), h40, ← BitVec.ofNat_add, show 24 + (16 + 24 * t) = 16 + 24 * (t + 1) by ring,
        slot_eval]
    refine .done _ (.inr (.inr ⟨_, hA.next (B := ih) hm hpc (σ := σNx) (p := 5) (lim := [(5, 0, 24)])
      (by decide +kernel)
      (fresh_row hpre hS hk (by decide +kernel) rfl rfl rfl h17 h5 hrow
        (by show some (gOf σNx E0 47, 24) = _; rw [e47, h29, row_addr]))
      (fun q hq => ?_) (fun q hq => by cases hq) (hcov (by decide +kernel) (by decide +kernel))
      ⟨(df_leaf hm).trans hdf, h24, hlt, h30, h31, h34, c, t + 1, hcn, ht1, hLw, h29, h26, h41, e40,
        h42, h43, h44, h45, h46, e47, by rw [← Nat.add_assoc]; exact hv'⟩, rfl, rfl⟩))
    simp only [ih, List.mem_singleton] at hq
    subst hq
    show g 29 + gOf σNx E0 40 = (ih.envAt k (gOf σNx E0) st'.data).base 5 + BitVec.ofInt 64 16
    rw [Env.base_eq (show (ih.envAt k (gOf σNx E0) st'.data).regions[5]? = some (gOf σNx E0 47, 24) from rfl),
      e40, e47, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; ring

end

end

end ProverAsm.Whir.X64.FoldRows
