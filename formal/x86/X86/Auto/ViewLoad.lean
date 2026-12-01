module

public import X86.Auto.ViewInv
public import X86.Auto.ViewEntry
public import X86.Cfg.Sim2HeapAdd

/-!
# Source regions read from the views; read-only cells as heap ranges

`At2H.ldOwn`/`ldRo`: a template's load of region `r` (`n` bytes from ghost `j`, `off` bytes into a views cell `(x, l)`)
as that cell's bytes: the current memory for an owned cell, the entry's for a read-only one (`Views.ro`). The cell's
`Mapped` and the address come from the views; no `ev_loadN` with its region facts by hand. `ldOwnW`/`ldRoW`: the same
for an 8-byte load, as `word`.

`At2H.addHeapRo`: a read-only cell of the views joins the heap ranges with no apartness asked of it, so an empty slice
(`n = 0`) needs no positional fact and no separate cut: every region, heap range and outer range but the registry lies
in an owned cell, and `Sep` keeps read-only cells apart from owned ones (vacuously when empty).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [XHostV] [AllocModel] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {c : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {own ro B : List Rng}

omit [AllocModel] in
theorem ld_cell {x : BitVec 64} {l : Nat} (hmap : Mapped st.data.dmem x l) {r j n : Nat} (hr : c.rs[r]? = some (j, n))
    {off : Nat} (hg : g j = x + BitVec.ofNat 64 off) (hn : off + n ≤ l) {o w : Nat} (ho : o + w ≤ n) :
    (c.envAt k g st.data).load r o w = wordN st.data.dmem (x + BitVec.ofNat 64 (off + o)) w := by
  have hb : (c.regions g)[r]? = some (g j, n) := by rw [Cut.regions_get, hr]; rfl
  refine (ev_loadN (k := k) hb (by rw [hg]; exact hmap.shift hn) ho).trans ?_
  rw [hg, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A load from an owned cell**, as the current memory's bytes. -/
theorem At2H.ldOwn (hS : Sep st.data.dmem own ro) {x : BitVec 64} {l : Nat} (hc : (x, l) ∈ own ++ ro)
    {r j n : Nat} (hr : c.rs[r]? = some (j, n)) {off : Nat} (hg : g j = x + BitVec.ofNat 64 off) (hn : off + n ≤ l)
    {o w : Nat} (ho : o + w ≤ n) :
    (c.envAt k g st.data).load r o w = wordN st.data.dmem (x + BitVec.ofNat 64 (off + o)) w :=
  ld_cell (hS.map _ hc) hr hg hn ho

/-- **A load from a read-only cell**, as the entry's bytes. -/
theorem At2H.ldRo {d0 : DataMem} (hV : Views d0 st.data.dmem own ro B) {x : BitVec 64} {l : Nat} (hc : (x, l) ∈ ro)
    {r j n : Nat} (hr : c.rs[r]? = some (j, n)) {off : Nat} (hg : g j = x + BitVec.ofNat 64 off) (hn : off + n ≤ l)
    {o w : Nat} (ho : o + w ≤ n) :
    (c.envAt k g st.data).load r o w = wordN d0 (x + BitVec.ofNat 64 (off + o)) w := by
  have hc' : (x, l) ∈ own ++ B ++ ro := List.mem_append_right _ hc
  rw [ld_cell (hV.sep.map _ hc') hr hg hn ho]
  have hnw := hV.sep.nw _ hc'
  exact wordN_congr fun i hi => hV.ro _ hc _ (inRange_off hnw (by dsimp only at hn ⊢; omega))

theorem At2H.ldOwnW (hS : Sep st.data.dmem own ro) {x : BitVec 64} {l : Nat} (hc : (x, l) ∈ own ++ ro)
    {r j n : Nat} (hr : c.rs[r]? = some (j, n)) {off : Nat} (hg : g j = x + BitVec.ofNat 64 off) (hn : off + n ≤ l)
    {o : Nat} (ho : o + 8 ≤ n) :
    (c.envAt k g st.data).load r o 8 = word st.data.dmem (x + BitVec.ofNat 64 (off + o)) :=
  At2H.ldOwn hS hc hr hg hn ho

theorem At2H.ldRoW {d0 : DataMem} (hV : Views d0 st.data.dmem own ro B) {x : BitVec 64} {l : Nat} (hc : (x, l) ∈ ro)
    {r j n : Nat} (hr : c.rs[r]? = some (j, n)) {off : Nat} (hg : g j = x + BitVec.ofNat 64 off) (hn : off + n ≤ l)
    {o : Nat} (ho : o + 8 ≤ n) :
    (c.envAt k g st.data).load r o 8 = word d0 (x + BitVec.ofNat 64 (off + o)) :=
  At2H.ldRo hV hc hr hg hn ho

/-- **A read-only cell as one more heap range**, empty or not: every region, heap range and outer range of `A` but the
registry inside an owned cell. -/
theorem At2H.addHeapRo {A : Cut2H} {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2H k m0 fsz O A P g st) (hr : A.hregs = []) (hS : Sep st.data.dmem own ro) {e : Sym × Sym}
    {x : BitVec 64} {l : Nat}
    (he : (e.1.eval (A.envAt k g st.data), (e.2.eval (A.envAt k g st.data)).toNat) = (x, l)) (hc : (x, l) ∈ ro)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∃ c ∈ own, Wi (b, n) c)
    (hheap : ∀ y ∈ A.H k g st.data, ∃ c ∈ own, Wi y c)
    (hO : ∀ o ∈ O, o = (base, size) ∨ 0 < o.2 ∧ ∃ c ∈ own, Wi o c) (hP : P' g st.data) :
    At2H k m0 fsz O { A with heap := A.heap ++ [e], hregs := [] } P' g st := by
  have hc' : (x, l) ∈ own ++ ro := List.mem_append_right _ hc
  have ap : ∀ y : Rng, (∃ c ∈ own, Wi y c) → Ap y (x, l) := fun y ⟨c, hc1, hw⟩ =>
    ap_wi hw (wi_refl _) (hS.ro c hc1 _ hc)
  refine At2H.addHeap hA hr he (hS.nw _ hc') (hS.map _ hc') (fun hl o ho => ?_) (fun y hy => ap y (hheap y hy))
    (fun r b n hb => ap (b, n) (hreg r b n hb)) hP
  rcases hO o ho with rfl | ⟨hp, h⟩
  · exact hS.reg _ hc'
  · exact ((ap o h).apart hp hl).symm

end

end

end X86.Auto.V
