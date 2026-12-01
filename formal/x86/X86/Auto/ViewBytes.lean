module

public import X86.Auto.ViewEntry
public import X86.Auto.ViewAt
public meta import Lean.Elab.Tactic
public meta import X86.Sym

/-!
# Reading a leaf's memory as a model's bytes

A hash input, a record, an address: bytes a walk wrote, read as the model's byte list. `byteOfSym s t i` (decidable):
the symbolic byte `s` is byte `i` of the value `t` (`.un (.bytes i 1) .W64 t`, or both literals). **`At2H.leafLE`**:
if each byte `o + i` (`i < n`) of region `r` at the leaf is byte `i` of `t` (one `decide +kernel` over all of them),
the `n` bytes there are `leBytesOf n (t.eval env)`, the little-endian bytes of one value: a field of the model's
layout read in one step, its value then evaluated once (`ev_*`, `apBytes`, `apTrunc32`). Fields join by
`bytesOf_append`; `leBytesOf_congr` moves a field to the model's form of its value.

`leaf_bytes hA hm [h := (r, o, n), …]`: `h : bytesOf d.dmem (base + o) n = leBytesOf n (t.eval env)` with `t` read off
the walk's state (byte `0`'s value), checked by the kernel.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The symbolic byte `s` is byte `i` of `t`. -/
def byteOfSym (s t : Sym) (i : Nat) : Bool :=
  s == .un (.bytes i 1) .W64 t ||
    match t with
    | .lit c => s == .lit (c / 256 ^ i % 256)
    | _ => false

theorem u8_congr {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  exact h

theorem apBytes (v : BitVec 64) (i : Nat) : (UnOp.apply (.bytes i 1) .W64 v).toNat = v.toNat / 256 ^ i % 256 := by
  simp only [UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
  rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  have : v.toNat / 256 ^ i % 2 ^ (8 * 1) < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [Nat.mod_eq_of_lt this]

theorem apTrunc32 (v : BitVec 64) : (UnOp.apply .trunc .W32 v).toNat = v.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, low, ext, Width.bits]
  simp
  omega

/-- What `byteOfSym` says. -/
theorem byteOfSym_eval [Labels] {s t : Sym} {i : Nat} (hi : i < 8) (h : byteOfSym s t i = true) (env : Env) :
    (s.eval env).toNat % 256 = (t.eval env).toNat / 256 ^ i % 256 := by
  unfold byteOfSym at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [beq_iff_eq.mp h, ev_un, apBytes, Nat.mod_mod]
  · cases t with
    | lit c =>
      rw [beq_iff_eq.mp h, ev_lit, ev_lit, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : c / 256 ^ i % 256 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
      rw [Nat.mod_eq_of_lt h1, Nat.mod_mod]
      have h8 : 2 ^ 64 = 256 ^ i * 256 ^ (8 - i) := by
        rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
      have hd : 256 ∣ 256 ^ (8 - i) := by
        have := Nat.pow_dvd_pow 256 (show 1 ≤ 8 - i by omega)
        simpa using this
      rw [h8, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]
    | _ => cases h

/-- A byte of data memory, as a one-byte load. -/
theorem byte_wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (d.get? a).getD 0 = UInt8.ofNat (wordN d a 1).toNat := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm 0 (by omega))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  have h := loadInt_of_get? d a 1 (fun _ => v) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hv)
  have e : wordN d a 1 = BitVec.ofNat 64 v.toNat := by
    unfold wordN
    rw [h, Option.getD_some]
    simp [Int.ofBytes]
  rw [e, hv]
  simp

/-- `bytesOf` over a concatenation. -/
theorem bytesOf_append (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  unfold bytesOf
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Little-endian bytes of two values that agree on them. -/
theorem leBytesOf_congr {n : Nat} {v w : BitVec 64} (h : ∀ i < n, v.toNat / 256 ^ i % 256 = w.toNat / 256 ^ i % 256) :
    leBytesOf n v = leBytesOf n w := by
  unfold leBytesOf
  apply List.map_congr_left
  intro i hi
  rw [Nat.pow_mul]
  exact u8_congr (h i (List.mem_range.mp hi))

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {d : MachineData}

/-- **A field of a leaf's memory**: bytes `o … o + n - 1` of region `r` are byte `0 … n - 1` of `t`. -/
theorem At2H.leafLE (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S d) {r j sz : Nat}
    (hr : A.rs[r]? = some (j, sz)) {o n : Nat} (hle : o + n ≤ sz) (hn : n ≤ 8) (t : Sym)
    (h : (List.range n).all (fun i => byteOfSym (loadSym S.mem r (o + i) 1) t i) = true) :
    bytesOf d.dmem (g j + BitVec.ofNat 64 o) n = leBytesOf n (t.eval (A.envAt k g st.data)) := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  unfold bytesOf leBytesOf
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hw := wordN_leaf hm hA.wf hb (o := o + i) (n := 1) (by omega) (by omega)
  have hmp : Mapped d.dmem (g j + BitVec.ofNat 64 (o + i)) 1 := fun q hq => by
    obtain rfl : q = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rw [hm.mem r (g j) sz hb (o + i) (by omega)]
    unfold memByte
    split
    · rfl
    · exact hA.wf.mapped r (g j) sz hb (o + i) (by omega)
  have hbi := byteOfSym_eval (by omega) (List.all_eq_true.mp h i hi) (A.envAt k g st.data)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, byte_wordN1 hmp, hw, Nat.pow_mul]
  exact u8_congr hbi

end

/-! ## Byte loops over two regions -/

/-- `bytesOf` one byte longer. -/
theorem bytesOf_succ (d : DataMem) (a : BitVec 64) (j : Nat) :
    bytesOf d a (j + 1) = bytesOf d a j ++ [(d.get? (a + BitVec.ofNat 64 j)).getD 0] := by
  unfold bytesOf
  rw [List.range_succ, List.map_append]
  rfl

/-- **A byte loop's prefix extended** by one equal byte. -/
theorem pfx_succ {d : DataMem} {a b : BitVec 64} {j : Nat} (h : bytesOf d a j = bytesOf d b j)
    (he : (d.get? (a + BitVec.ofNat 64 j)).getD 0 = (d.get? (b + BitVec.ofNat 64 j)).getD 0) :
    bytesOf d a (j + 1) = bytesOf d b (j + 1) := by
  rw [bytesOf_succ, bytesOf_succ, h, he]

/-- **A byte loop's exit on a differing byte**: the `n`-byte strings differ. -/
theorem pfx_ne {d : DataMem} {a b : BitVec 64} {j n : Nat} (hj : j < n)
    (he : (d.get? (a + BitVec.ofNat 64 j)).getD 0 ≠ (d.get? (b + BitVec.ofNat 64 j)).getD 0) :
    bytesOf d a n ≠ bytesOf d b n := fun h => he (by
  have := congrArg (fun l => l.getD j 0) h
  simpa [bytesOf, hj] using this)

/-- A byte of data memory as a one-byte load: below 256. -/
theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 256 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm 0 (by omega))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv
  have h := loadInt_of_get? d a 1 (fun _ => v) (fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hv)
  have : v.toNat < 256 := v.toBitVec.isLt
  unfold wordN
  rw [h, Option.getD_some]
  simp [Int.ofBytes]
  omega

/-- Two bytes of data memory: their one-byte loads' low bytes are equal exactly when the bytes are. -/
theorem low8_wordN1 {d : DataMem} {a b : BitVec 64} (ha : Mapped d a 1) (hb : Mapped d b 1) :
    (low .W8 (wordN d a 1) == low .W8 (wordN d b 1)) = decide ((d.get? a).getD 0 = (d.get? b).getD 0) := by
  have la := wordN1_lt ha
  have lb := wordN1_lt hb
  rw [byte_wordN1 ha, byte_wordN1 hb]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [low, Width.bits, BitVec.toNat_setWidth] at this
    rw [Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lb] at this
    rw [this]
  · intro h
    have := congrArg UInt8.toNat h
    simp only [UInt8.toNat_ofNat'] at this
    apply BitVec.eq_of_toNat_eq
    simp only [low, Width.bits, BitVec.toNat_setWidth]
    omega

/-- A byte loop's compare (`movb (%ra,%x), %bl; cmpb (%rb,%x), %bl`). -/
theorem cmpB_eval [Labels] (env : Env) (r x : Sym) (ra rb : Nat) :
    (SBool.cmp .eq .W8 (.bin .merge .W8 r (.un .trunc .W8 (.loadx ra 0 x 1))) (.loadx rb 0 x 1)).eval env =
      (low .W8 (env.load ra (x.eval env).toNat 1) == low .W8 (env.load rb (x.eval env).toNat 1)) := by
  rw [sev_cmp, ev_bin, ev_un]
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow, UnOp.apply, Sym.eval, Nat.zero_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [low, ext, BitVec.toNat_setWidth]

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte loop's compare at a cut**: byte `x` of two regions (`n` bytes each, `x < n`) equal. -/
theorem At2H.cmpB (hA : At2H k m0 fsz O A P g st) {ra rb ja jb n : Nat} (ha : A.rs[ra]? = some (ja, n))
    (hb : A.rs[rb]? = some (jb, n)) (r : Sym) {x : Sym} (hx : (x.eval (A.envAt k g st.data)).toNat < n) :
    (SBool.cmp .eq .W8 (.bin .merge .W8 r (.un .trunc .W8 (.loadx ra 0 x 1))) (.loadx rb 0 x 1)).eval
      (A.envAt k g st.data) =
    decide ((st.data.dmem.get? (g ja + BitVec.ofNat 64 (x.eval (A.envAt k g st.data)).toNat)).getD 0 =
      (st.data.dmem.get? (g jb + BitVec.ofNat 64 (x.eval (A.envAt k g st.data)).toNat)).getD 0) := by
  have hra : (A.regions g)[ra]? = some (g ja, n) := by rw [Cut.regions_get, ha]; rfl
  have hrb : (A.regions g)[rb]? = some (g jb, n) := by rw [Cut.regions_get, hb]; rfl
  have ma : Mapped st.data.dmem (g ja) n := hA.wf.mapped ra _ _ hra
  have mb : Mapped st.data.dmem (g jb) n := hA.wf.mapped rb _ _ hrb
  rw [cmpB_eval, show (A.envAt k g st.data).load ra _ 1 = (Sym.load ra _ 1).eval (A.envAt k g st.data) from rfl,
    show (A.envAt k g st.data).load rb _ 1 = (Sym.load rb _ 1).eval (A.envAt k g st.data) from rfl,
    ev_loadN (k := k) hra ma (by omega), ev_loadN (k := k) hrb mb (by omega)]
  exact low8_wordN1 (ma.shift (by omega)) (mb.shift (by omega))

end

end

open Lean Elab Tactic Meta

/-- The value whose byte `0` the symbolic byte `s` is. -/
meta def valOfByte0 (s : Expr) : MetaM Expr := do
  let s ← whnf s
  match s.getAppFnArgs with
  | (``X86.Sym.un, #[_, _, t]) => Meta.reduce t
  | (``X86.Sym.lit, _) => return s
  | _ => throwError "leaf_bytes: byte 0 is {s}"

/-- `leaf_bytes hA hm [h := (r, o, n), …]`: each field's bytes at the leaf as one value's (`At2H.leafLE`). A literal
field's value is byte 0's; give it explicitly as `(r, o, n, t)` when the field's other bytes are not zero. -/
syntax "leaf_bytes " term:max term:max " [" (ident " := " "(" num ", " num ", " num (", " term)? ")"),* "]" : tactic

elab_rules : tactic
  | `(tactic| leaf_bytes $hA $hm [$[$ns := ($rs, $os, $nn $[, $ts]?)],*]) => withMainContext do
    let hmT ← whnfR (← instantiateMVars (← inferType (← elabTerm hm none)))
    let some S := (hmT.getAppArgs)[hmT.getAppNumArgs - 2]? | throwError "leaf_bytes: not a Match"
    for i in [0:ns.size] do
      let t ← match ts[i]! with
        | some t => pure t
        | none => do
          let s ← Meta.reduce (mkApp4 (mkConst ``X86.Sym.loadSym) (mkApp (mkConst ``X86.Sym.SState.mem) S)
            (mkNatLit rs[i]!.raw.toNat) (mkNatLit os[i]!.raw.toNat) (mkNatLit 1))
          let t ← valOfByte0 s
          Term.exprToSyntax t
      evalTactic (← `(tactic| have $(ns[i]!) := At2H.leafLE $hA $hm (r := $(rs[i]!)) rfl (o := $(os[i]!))
        (n := $(nn[i]!)) (by decide) (by decide) $t (by decide +kernel)))

end X86.Auto.V
