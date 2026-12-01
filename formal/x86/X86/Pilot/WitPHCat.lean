module

public import X86.Pilot.WitPHFree2
public import X86.Pilot.ConcatDefs

/-!
# `Witness::prove`'s head: `concat` from a call site

`concat`'s precondition at a call site (`catPre`): the result's slot at region 0's `o`, the slices' array at `s`, `n`
slices each apart from the stack and the registry. `catCall`: back from it, the frame (`CX m o 24 (stack + 136)`),
the registry at data bytes, the caller's words and registers, the result's header words, block and bytes.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk)

@[expose] public section

/-- `concat`'s label. -/
def catL : Label := X86.Code.F.Concat_3cd5b863.sym

section
variable [XHostV] [AllocModel]

/-- **`concat`'s precondition** at a call site. -/
theorem catPre {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o s n : Nat} (ho1 : 32 ≤ o)
    (ho2 : o + 24 ≤ 87936) (hs1 : 32 ≤ s) (hs2 : s + 16 * n ≤ 87936)
    (hdi : Concat.outOf st1.data = G m + BitVec.ofNat 64 o) (hsi : Concat.srcOf st1.data = G m + BitVec.ofNat 64 s)
    (hdx : Concat.nOf st1.data = n) (hn : 1 ≤ n) (htot : 16 * Concat.T st1.data ≤ 9223372036854775800)
    (hsl : ∀ i < n, Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 s) i ≠ 0 →
      Mapped st1.data.dmem (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 s) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 s) i) ∧
      NoWrap (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 s) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 s) i) ∧
      Apart (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 s) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 s) i) (Stack K m).1 (Stack K m).2 ∧
      Apart (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 s) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 s) i) base size) :
    Concat.Pre st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have ga := gm.ga
  have hsp := h.sp
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have eW : (W 96 st1.data).toNat = (G m).toNat + 24 - (stack + 96) := by
    unfold W; rw [hsp, toNat_below (by rw [e24]; omega), e24]
  have eZ : (Concat.Zc st1.data).toNat = (G m).toNat + 24 - 136 := by
    unfold Concat.Zc; rw [hsp, toNat_below (by rw [e24]; omega), e24]
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have es : (G m + BitVec.ofNat 64 s).toNat = (G m).toNat + s := toNat_add_ofNat _ _ (by omega)
  obtain ⟨wM, wN, wG⟩ := bd_stk hpre (by omega) bd (b := W 96 st1.data) (n := stack + 96 + 8)
    (by rw [eW]; omega) (by rw [eW]; omega)
  obtain ⟨zM, zN, zG⟩ := bd_stk hpre (by omega) bd (b := Concat.Zc st1.data) (n := 48)
    (by rw [eZ]; omega) (by rw [eZ]; omega)
  obtain ⟨oM, oN, oG⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 o) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  obtain ⟨aM, aN, aG'⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 s) (n := 16 * n)
    (by rw [es]; omega) (by rw [es]; omega)
  have hs1' := gm.s1
  have hs2' := gm.s2
  refine ⟨⟨by rw [hsp, e24]; omega, wM.of_kept h.k1, wN, wG, by rw [h.df, bd.cf.df]; exact hpre.stk.df⟩,
    by rw [hsp, e24]; omega, by rw [hsp, e24]; omega, zM.of_kept h.k1, zN, zG, by rw [hdx]; exact hn, htot,
    by rw [hdi]; exact oM.of_kept h.k1, by rw [hdi]; exact oN, by rw [hdi]; unfold Apart; rw [eo, eW]; omega,
    by rw [hdi]; unfold Apart; rw [eo, eZ]; omega, by rw [hdi]; exact oG,
    by rw [hsi, hdx]; exact aM.of_kept h.k1, by rw [hsi, hdx]; exact aN,
    by rw [hsi, hdx]; unfold Apart; rw [es, eW]; omega, by rw [hsi, hdx]; unfold Apart; rw [es, eZ]; omega,
    by rw [hsi, hdx]; exact aG', fun i hi hl => ?_⟩
  rw [hsi] at hl ⊢
  rw [hdx] at hi
  obtain ⟨pM, pN, pS, pG⟩ := hsl i hi hl
  exact ⟨pM, pN, subApart (by omega) hpre pS (by rw [eW]; omega) (by rw [eW]; omega),
    subApart (by omega) hpre pS (by rw [eZ]; omega) (by rw [eZ]; omega), pG⟩

end

end

end X86.Pilot.WitPHead
