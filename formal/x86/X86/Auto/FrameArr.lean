module

public import X86.Auto.RulesE

/-!
# Arrays at a symbolic index in a region (frame arrays)

A frame array (`[u32; 9]` of exponents, `[u64; 13]` of results) indexed by a loop counter is read and written at
`o + s * i` with `i` symbolic. The walks reach such an access when the cut gives the counter a bound
(`Skel.bounds := [(directive, x, B)]`, the step `At2H.walkB`): a load where the walk has not written the array is
`Sym.loadx r o (x * s) w` (a read of the memory at the cut), a store writes each of the `B` slots
`mkIte (x = k) v old` (`SState.storeSlots`). The view of the array is `ArrW d b o s w B f`: element `k` (`w` bytes
at `b + o + s k`) is `f k`.

- `ArrW.loadx`: a `loadx` of the array at a cut, as the element.
- `slotsOk` / `At2H.leafArr`: a leaf whose writes left slot `k` as `x = k ? v : old` (decided), the array after the
  leaf the old one with element `x` set (`ArrW.set`).
- `ArrW.keep`: the array kept by memory equal on its bytes.
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- **A frame array**: `B` elements of `w` bytes at stride `s` from `b + o`, element `k` the value `f k`. -/
def ArrW (d : DataMem) (b : BitVec 64) (o s w B : Nat) (f : Nat → BitVec 64) : Prop :=
  ∀ k < B, wordN d (b + BitVec.ofNat 64 (o + s * k)) w = f k

/-- The leaf's slots: slot `k` of the array is, as a term, `x = k ? v : (the cut's bytes)`. -/
def slotsOk (ws : List Write) (r o s w : Nat) (x v : Sym) (B : Nat) : Bool :=
  (List.range B).all fun k =>
    loadSym ws r (o + s * k) w == mkBytes (mkIte (mkCmp .eq .W64 x (.lit k)) v (.load r (o + s * k) w)) 0 w

theorem bytesOf_id {x : BitVec 64} {n : Nat} (hn : n ≤ 8) (h : x.toNat < 2 ^ (8 * n)) : Sym.bytesOf x 0 n = x := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Sym.bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem load_lt {env : Env} (r o n : Nat) (hn : n ≤ 8) : (env.load r o n).toNat < 2 ^ (8 * n) := by
  unfold Env.load
  have hl := natOfBytes_lt ((List.range n).map fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0)
  simp only [List.length_map, List.length_range] at hl
  have : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hl

theorem ArrW.keep {d d' : DataMem} {b : BitVec 64} {o s w B : Nat} {f : Nat → BitVec 64} (h : ArrW d b o s w B f)
    (hk : ∀ k < B, wordN d' (b + BitVec.ofNat 64 (o + s * k)) w = wordN d (b + BitVec.ofNat 64 (o + s * k)) w) :
    ArrW d' b o s w B f := fun k hk' => (hk k hk').trans (h k hk')

/-- The array with element `X` set to `v`. -/
theorem ArrW.set {d d' : DataMem} {b : BitVec 64} {o s w B : Nat} {f : Nat → BitVec 64} (h : ArrW d b o s w B f)
    {X : Nat} {v : BitVec 64}
    (hk : ∀ k < B, wordN d' (b + BitVec.ofNat 64 (o + s * k)) w =
      if X = k then v else wordN d (b + BitVec.ofNat 64 (o + s * k)) w) :
    ArrW d' b o s w B (fun k => if X = k then v else f k) := fun k hk' => by
  dsimp only
  rw [hk k hk']
  split
  · rfl
  · exact h k hk'

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

theorem regionAt {d : MachineData} {r j sz : Nat} (hr : A.rs[r]? = some (j, sz)) :
    (A.envAt k g d).regions[r]? = some (g j, sz) := by
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, hr]
  rfl

/-- **A load of the array at a cut** (`loadx` with index `s X`): element `X`. -/
theorem ArrW.loadx (hA : At2H k m0 fsz O A P g st) {r j sz : Nat} (hr : A.rs[r]? = some (j, sz))
    {o s w B : Nat} {f : Nat → BitVec 64} (ha : ArrW st.data.dmem (g j) o s w B f) {idx : Sym} {X : Nat} (hX : X < B)
    (hi : (idx.eval (A.envAt k g st.data)).toNat = s * X) (hfit : o + s * X + w ≤ sz) :
    (Sym.loadx r o idx w).eval (A.envAt k g st.data) = f X := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := regionAt hr
  show (A.envAt k g st.data).load r (o + (idx.eval (A.envAt k g st.data)).toNat) w = f X
  rw [hi, ← ha X hX]
  exact load_eqN hb (hA.wf.mapped r _ _ hb) (by omega)

/-- **A leaf storing element `x` of the array** (`slotsOk` decided): every element after the leaf the cut's, element
`x` the stored value's low `w` bytes. -/
theorem At2H.leafArr (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {r j sz : Nat} (hr : A.rs[r]? = some (j, sz)) {o s w B : Nat} {x v : Sym} (hw : w ≤ 8) (hB : B ≤ 2 ^ 64)
    (hfit : o + s * (B - 1) + w ≤ sz) (hok : slotsOk S.mem r o s w x v B = true) {X : Nat}
    (hX : (x.eval (A.envAt k g st.data)).toNat = X) :
    ∀ k' < B, wordN st'.data.dmem (g j + BitVec.ofNat 64 (o + s * k')) w =
      if X = k' then Sym.bytesOf (v.eval (A.envAt k g st.data)) 0 w
      else wordN st.data.dmem (g j + BitVec.ofNat 64 (o + s * k')) w := by
  intro k' hk'
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := regionAt hr
  have hle : o + s * k' + w ≤ sz := by
    have : s * k' ≤ s * (B - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h1 := hm.loadSym hA.wf hb hle hw
  have hl : wordN st'.data.dmem (g j + BitVec.ofNat 64 (o + s * k')) w =
      (loadSym S.mem r (o + s * k') w).eval (A.envAt k g st.data) := by
    unfold wordN
    rw [h1.1]
    simp
  have he := List.all_eq_true.mp hok k' (List.mem_range.mpr hk')
  rw [beq_iff_eq] at he
  rw [hl, he, eval_mkBytes, eval_mkIte, eval_mkCmp]
  have hkx : k' < 2 ^ 64 := by omega
  have hc : CmpOp.eq.apply .W64 (x.eval (A.envAt k g st.data)) ((Sym.lit k').eval (A.envAt k g st.data)) =
      decide (X = k') := by
    simp only [CmpOp.apply, low_W64, Sym.eval]
    by_cases hxk : X = k'
    · subst hxk
      rw [← hX, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      simp
    · simp only [hxk, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro h
      apply hxk
      rw [← hX, h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkx]
  rw [hc]
  by_cases hxk : X = k'
  · simp only [hxk, decide_true, ite_true]
  · simp only [hxk, decide_false, Bool.false_eq_true, ite_false]
    show Sym.bytesOf ((A.envAt k g st.data).load r (o + s * k') w) 0 w = _
    rw [bytesOf_id hw (load_lt _ _ _ hw)]
    exact load_eqN hb (hA.wf.mapped r _ _ hb) hle

/-- **The array after a leaf storing element `X`** (`At2H.leafArr`): the cut's with element `X` set. -/
theorem At2H.leafArrSet (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {r j sz : Nat} (hr : A.rs[r]? = some (j, sz)) {o s w B : Nat} {x v : Sym} (hw : w ≤ 8) (hB : B ≤ 2 ^ 64)
    (hfit : o + s * (B - 1) + w ≤ sz) (hok : slotsOk S.mem r o s w x v B = true) {X : Nat}
    (hX : (x.eval (A.envAt k g st.data)).toNat = X) {f : Nat → BitVec 64} (ha : ArrW st.data.dmem (g j) o s w B f) :
    ArrW st'.data.dmem (g j) o s w B
      (fun k' => if X = k' then Sym.bytesOf (v.eval (A.envAt k g st.data)) 0 w else f k') :=
  ha.set (At2H.leafArr hA hm hr hw hB hfit hok hX)

end

end

end X86.Auto
