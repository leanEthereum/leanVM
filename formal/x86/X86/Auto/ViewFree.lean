module

public import X86.Auto.ViewVec
public import X86.Auto.ViewCall
public import X86.Auto.StdVec
public import X86.Auto.Align

/-!
# `free` over views; frame reads

`At2H.freeV`: `free(x)` of a block of the views (the cut's first heap range): `At2H.freeJ` with its block facts read
off the views, then `Views.free`, in one rule; the continuation gets the views without the block and every cell but
the block and the call's window unchanged. `H_add`: the heap of a cut with one range added (`toHeap`'s cut).
`At2H.ldF`: a frame word a template loads; `VecV.ldF` a vector header's words in the frame.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.RustStd

@[expose] public section

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- The heap of a cut with one range added to an empty heap. -/
theorem H_add {A0 : Cut2H} (hh : A0.heap = []) {d : MachineData} {e : Sym × Sym} {x : BitVec 64} {n : Nat}
    (he : (e.1.eval (A0.envAt k g d), (e.2.eval (A0.envAt k g d)).toNat) = (x, n)) :
    ({ A0 with heap := A0.heap ++ [e], hregs := [] } : Cut2H).H k g d = [(x, n)] := by
  show heapOf (A0.heap ++ [e]) (A0.envAt k g d) = _
  rw [hh]
  simp only [heapOf, List.nil_append, List.map_cons, List.map_nil]
  rw [he]

/-- **A frame word** a template loads, read from memory. -/
theorem At2H.ldF (hA : At2H k m0 fsz O A P g st) (hr : A.rs[0]? = some (17, fsz + 8)) (o : Nat)
    (ho : o + 8 ≤ fsz + 8) :
    (Sym.load 0 o 8).eval (A.envAt k g st.data) = word st.data.dmem (fb m0 fsz + BitVec.ofNat 64 o) := by
  have hb := X86.Auto.At2H.base0 hA hr
  exact ev_load (c := A.toCut) hb (hA.wf.mapped 0 _ _ hb) ho

omit [XHostV] in
/-- A region of a cut: its base ghost's value and its size. -/
theorem region {A : Cut2H} {r j sz : Nat} (hr : A.rs[r]? = some (j, sz)) {b : BitVec 64} {n : Nat}
    (hbn : (A.regions g)[r]? = some (b, n)) : b = g j ∧ n = sz := by
  rw [Cut.regions_get, hr] at hbn
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbn
  exact ⟨hbn.1.symm, hbn.2.symm⟩

omit [XHostV] in
/-- **A function's footprint** with allocating callees (outer ranges `allocO ++ J`) and no heap range: the callees'
window and the frame, the registry, bytes that were not data memory at the entry. -/
theorem foot_alloc [AllocModel] {c : Nat} {J : List (BitVec 64 × Nat)} (hJ : J1 m0 J)
    (hsp : stack + c + fsz ≤ (rspOf m0).toNat) {a : BitVec 64} (h : Foot m0 fsz (allocO m0 fsz c ++ J) [] a) :
    InRange (winBase m0 fsz c) (stack + c + fsz) a ∨ InRange base size a ∨ m0.dmem.get? a = none := by
  have hw : (winBase m0 fsz c).toNat = (rspOf m0).toNat - (stack + c + fsz) := toNat_below hsp
  rcases h with h | ⟨o, ho, h⟩ | ⟨o, ho, _⟩
  · refine .inl ((inRange_iff (by omega)).mpr ?_)
    have := (inRange_iff (by rw [toNat_below (by omega)]; omega)).mp h
    rw [toNat_below (by omega)] at this
    omega
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · refine .inl ((inRange_iff (by omega)).mpr ?_)
        have := (inRange_iff (by dsimp only; omega)).mp h
        dsimp only at this
        omega
      · exact .inr (.inl h)
    · have h1 := hJ.2 o ho
      have h0 := hJ.1 o ho 0 (by rw [h1]; omega)
      rw [BitVec.add_zero] at h0
      rw [h1] at h
      have : a = o.1 := by unfold InRange at h; bv_omega
      subst this
      exact .inr (.inr h0)
  · cases ho

omit [XHostV] in
/-- A subtraction of a literal (`x + k`, `k + c = 2^64`), as a number. -/
theorem toNat_addNeg {x : BitVec 64} {k c : Nat} (hk : k + c = 2 ^ 64) (hc : c ≤ x.toNat) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat - c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

omit [XHostV] in
/-- A capacity times a literal item size, as a number. -/
theorem toNat_mulLit {c e : Nat} (hc : c < 2 ^ 64) (h : e * c < 2 ^ 64) :
    (BitVec.ofNat 64 c * BitVec.ofNat 64 e).toNat = e * c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp
  have he : e < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hc0) h
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt he,
    Nat.mul_comm, Nat.mod_eq_of_lt h]

/-- **A register at a leaf**: `1 << x`, `x` a named value below 64, as a number. -/
theorem At2H.argShl1 {d : MachineData} (hm : Match (A.envAt k g st.data) S d) (r : Reg64) (j : Nat)
    (h : (S.reg r).any (fun u => linEq u (.bin .shl .W64 (.lit 1) (.var j))) = true) (hj : (g j).toNat < 64) :
    (reg d r).toNat = 2 ^ (g j).toNat := by
  cases hs : S.reg r with
  | none => rw [hs] at h; cases h
  | some u =>
    rw [hs] at h
    have e := (hm.regs r u hs).trans (linEq_eval (env := A.envAt k g st.data) h)
    rw [ev_bin, ev_lit, ev_var, vars_envAt] at e
    have hx : g j = BitVec.ofNat 64 (g j).toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (g j).isLt])
    have hp : 2 ^ (g j).toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hj
    rw [show reg d r = _ from e, hx, ap_shl, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (g j).isLt, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hp]
    simpa using hp

section
variable {α : Type} {D : Dec α} {h p : BitVec 64} {cap len : Nat} {f : Nat → α}

/-- **A vector's header in the frame** (at offset `o`): its capacity word and its pointer word (offset `o'`) as a
template loads them. -/
theorem VecV.ldF (hv : VecV D st.data.dmem h p cap len f) (hA : At2H k m0 fsz O A P g st)
    (hr : A.rs[0]? = some (17, fsz + 8)) {o o' : Nat} (hh : h = fb m0 fsz + BitVec.ofNat 64 o) (ho' : o' = o + 8)
    (ho : o + 24 ≤ fsz + 8) (hc : cap < 2 ^ 64) :
    (Sym.load 0 o 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 cap ∧
      (Sym.load 0 o' 8).eval (A.envAt k g st.data) = p := by
  subst ho'
  rw [At2H.ldF hA hr o (by omega), At2H.ldF hA hr (o + 8) (by omega), ← hh, ← hv.capWord hc,
    BitVec.ofNat_add, ← BitVec.add_assoc, ← hh]
  exact ⟨rfl, hv.ptrEq⟩

end

variable [AllocModel] {c : Nat} {J : List (BitVec 64 × Nat)}

open Classical in
/-- **A block fresh since the entry as the cut's heap range** (`At2H.outToHeap`, before its `free`): apart from the
callees' window and every region of the cut (data memory at the entry), from the registry. -/
theorem At2H.toHeapV (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c) (hJ : J1 m0 J)
    (hc : 0 < stack + c) (hh : A.heap = []) (hr : A.hregs = [])
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → Mapped m0.dmem b n)
    {e : Sym × Sym} {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l))
    (hx : Fresh m0.dmem st.data.dmem x l) (hl : 0 < l) :
    At2H k m0 fsz (allocO m0 fsz c ++ J.filter fun o => decide (Apart x l o.1 o.2))
      { A with heap := A.heap ++ [e], hregs := [] } P g st := by
  refine At2H.outToHeap hA hr hJ.2 he hx.1 hx.2.2.1 (fun _ o ho => ?_) (fun y hy => ?_)
    (fun r b n hb => sep_fresh (hreg r b n hb) hx.2.1) hA.p
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact (Ap.apart (x := (_, _)) (y := (x, l)) (sep_fresh hw.map hx.2.1) hc hl).symm
    · exact hx.2.2.2
  · simp [Cut2H.H, heapOf, hh] at hy

/-- **`free(x)` of a block of the views**, `x` the block of `A`'s first heap range: the block leaves the views
(`Views.free`), every cell but it (cell `ix`) and the call's window (cell `Iw`) unchanged. -/
theorem At2H.freeV (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" i))
    (hfree : Spec (Labels.label "free") FreePre FreePost) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : freeOk2H σ0 res resM A B S lim [] = true) (hfc : frameCall A.toCut S fsz = true) (h0 : isH A 0 = false)
    {x : BitVec 64} {n : Nat} (hx : (A.H k g st.data)[0]? = some (x, n)) (hdi : reg st1.data .rdi = x)
    (hx0 : x ≠ 0) {own ro B1 B2 : List Rng} (hV : Views m0.dmem st1.data.dmem own ro (B1 ++ (x, n) :: B2))
    {Iw : Nat} (hwin : WIn (own ++ B1 ++ (x, n) :: B2) Iw (win st1.data, stack)) (ix : Nat)
    (hix : own.length + B1.length = ix := by rfl)
    (hB : ∀ st2 : MachineState, Views m0.dmem st2.data.dmem own ro (B1 ++ B2) →
      (∀ j c, (own ++ B1 ++ (x, n) :: B2)[j]? = some c → j ∉ [ix, Iw] →
        SameOn st1.data.dmem st2.data.dmem c) →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
        (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  have hxB : (x, n) ∈ B1 ++ (x, n) :: B2 := by simp
  have hxL : (x, n) ∈ own ++ (B1 ++ (x, n) :: B2) ++ ro := List.mem_append_left _ (List.mem_append_right _ hxB)
  refine At2H.freeJ hA hw hm hpc hfree hi hok hfc h0 hx (hV.pos _ hxB) hdi (hV.lv hxB) hx0
    (fun j hj => hV.fresh _ hxB _ (DispatchKit.inRange_self (hV.sep.nw _ hxL) hj)) fun st2 hq => ?_
  obtain ⟨-, hq2⟩ := id hq
  rw [hdi] at hq2
  obtain ⟨-, hlive, hkeep, hfr, hsv⟩ := hq2 _ (hV.lv hxB) hx0
  obtain ⟨hV2, hk2⟩ := hV.free (I := [Iw]) (.cons hwin .nil)
    (hfr.mono fun a h => h.imp_right (Or.imp_right fun h => ⟨_, List.mem_singleton_self _, h⟩)) hsv.2.1 hlive hkeep
  exact hB st2 hV2 (hix ▸ hk2)

end

end

end X86.Auto.V
