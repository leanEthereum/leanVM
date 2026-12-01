module

public import X86.Auto.Rules
public import X86.Std.VecPush

/-!
# `Vec::push` at a leaf (X86/Std adapter)

`X86.RustStd.pushStore` is stated over memory: a step that wrote only the slot `ptr + e len` and the length word took
the vector to one more item. At a walk's leaf the step's writes are `limOf S`; `pushShape` decides that they lie in
two regions of the cut (the slot's, an element region carved at `ptr + e len`, and the header's, its bytes 16..24),
and `At2H.pushVec` hands `pushStore` the frame it needs. No register or offset of the site appears: the regions are
the cut's, the length's new value is the leaf's `loadSym` (closed by `auto_vc`).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.RustStd

@[expose] public section

/-- The leaf writes only `e` bytes of region `re` (the slot) and bytes `16..24` of region `rv` (the length). -/
def pushShape (S : SState) (re rv e : Nat) : Bool :=
  (limOf S).all fun q => (q.1 == re && q.2.2 ≤ e) || (q.1 == rv && 16 ≤ q.2.1 && q.2.2 ≤ 24)

theorem inLim_push {env : Env} {S : SState} {re rv e : Nat} (h : pushShape S re rv e = true) {p v : BitVec 64}
    {ne nv : Nat} (hp : env.regions[re]? = some (p, ne)) (hv : env.regions[rv]? = some (v, nv))
    (hpn : p.toNat + e ≤ 2 ^ 64) (hvn : v.toNat + 24 ≤ 2 ^ 64) {a : BitVec 64} (ha : InLim env (limOf S) a) :
    InRange p e a ∨ InRange (v + BitVec.ofNat 64 16) 8 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨hr, hle⟩ | ⟨⟨hr, h16⟩, hle⟩
  · rw [hr, hp, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    rw [inRange_iff hpn]
    omega
  · rw [hr, hv, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega

variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **A push at a leaf**: the leaf's writes in the slot (region `re`, at `ptr + e len`) and the length word (region
`rv`, the header), the new length `len + 1`: the vector with one more item, the header's capacity and pointer and
the registry kept. -/
theorem At2H.pushVec {α : Type} {D : Dec α} (hA : At2H k m0 fsz O A P g st)
    (hm : Match (A.envAt k g st.data) S st'.data) {re rv : Nat} (hsh : pushShape S re rv D.e = true) {v : BitVec 64}
    {ne nv : Nat}
    (hp : (A.envAt k g st.data).regions[re]? =
      some (ptrAt st.data.dmem v + BitVec.ofNat 64 (D.e * lenAt st.data.dmem v), ne))
    (hv : (A.envAt k g st.data).regions[rv]? = some (v, nv)) (hle : D.e ≤ ne) (h24 : 24 ≤ nv)
    (hV : VecAt st.data.dmem v D.e) (he : 0 < D.e) (hlt : lenAt st.data.dmem v < capAt st.data.dmem v)
    (hvG : Apart v 24 base size) (hlen : lenAt st'.data.dmem v = lenAt st.data.dmem v + 1) :
    VecAt st'.data.dmem v D.e ∧ word st'.data.dmem v = word st.data.dmem v ∧
      ptrAt st'.data.dmem v = ptrAt st.data.dmem v ∧ (∀ q, live st'.data.dmem q = live st.data.dmem q) ∧
      items D st'.data.dmem v = items D st.data.dmem v ++
        [D.get st'.data.dmem (ptrAt st.data.dmem v + BitVec.ofNat 64 (D.e * lenAt st.data.dmem v))] := by
  have hpn := hA.wf.noWrap re _ _ hp
  have hvn := hA.wf.noWrap rv _ _ hv
  unfold NoWrap at hpn hvn
  refine pushStore hV he hlt (by unfold NoWrap; omega) hvG (fun a ha => ?_) hlen (hm.kept hA.wf)
  exact (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun h =>
    ha (inLim_push hsh hp hv (by omega) (by omega) h)

end

end X86.Auto
