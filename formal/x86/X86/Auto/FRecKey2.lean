module

public import X86.Auto.FRecKey1

/-!
# `fors_recover`: the key's `th`, its precondition

`th(pk_seed, fors_adrs(idx, FORS_ROOTS), roots)` writing the output: its cells as pieces of the caller's, the
window a piece of the stack cell, the output the output's cell, the address and the 24 roots pieces of the frame.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

/-- The checks of the key `th`'s pieces over the cells' sizes. -/
theorem keyPieces_ok {ns : List Nat} {s hl : Nat} (h0 : ns.getD 0 0 = s + 1880) (h2 : ns.getD 2 0 = 16)
    (h3 : ns.getD 3 0 = 16) (hr : ns.getD (6 + hl + 1) 0 = 192) (hlen : 6 + hl + 2 ≤ ns.length) :
    piecesOk ns 6 [(0, s + 224, 1096), (2, 0, 16)]
      [(3, 0, 16), (0, s + 1344, 32), (0, s + 1440, 384), (6 + hl + 1, 0, 192)] = true := by
  simp only [piecesOk, pwB, pcAp, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true, List.cons_append, List.nil_append]
  omega

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- **`th`'s cells at the key's call** as pieces of the caller's. -/
theorem keySep (hp : PreV hs m) {d : MachineData} {hsC : List Strm}
    (hV : HintsV d.dmem (own m) (ro m) (hF m) hsC) (hrsp : rspOf d = rspOf m - BitVec.ofNat 64 560)
    (hdi : reg d .rdi = outF m) (hsi : reg d .rsi = pkF m) (hdx : reg d .rdx = rspOf m - BitVec.ofNat 64 528)
    (hcx : reg d .rcx = rspOf m - BitVec.ofNat 64 432) (hr8 : reg d .r8 = BitVec.ofNat 64 384) :
    Sep d.dmem (ThS.own d) (ThS.ro d) := by
  have hok := keyPieces_ok (s := stack) (hl := (hintsCells d.dmem (hF m) hsC).length)
    (ns := (own m ++ hintsCells d.dmem (hF m) hsC ++ ro m).map (·.2)) (by simp [own]) (by simp [own]) (by simp [own])
    (by simp only [List.map_append, own, ro, PfF.ro, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        generalize (hintsCells d.dmem (hF m) hsC).length = n
        rw [show 6 + n + 1 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 1 by omega]
        rfl)
    (by simp [own, ro, PfF.ro]; omega)
  have h := hV.sepPieces hok
  have hF : HashTh.F d = W FRF m + BitVec.ofNat 64 (stack + 224) := thF_eq hp hrsp
  have hO : HashTh.outOf d = outF m := hdi
  have hA : HashTh.adOf d = W FRF m + BitVec.ofNat 64 (stack + 1344) := by
    rw [w_add hp (o := stack + 1344) (x := 528) (by omega)]
    exact hdx
  have hMs : HashTh.msOf d = W FRF m + BitVec.ofNat 64 (stack + 1440) := by
    rw [w_add hp (o := stack + 1440) (x := 432) (by omega)]
    exact hcx
  have hL : HashTh.mlOf d = 384 := by unfold HashTh.mlOf; exact congrArg BitVec.toNat hr8
  refine h.congr ?_ ?_
  · simp only [List.map_cons, List.map_nil, ThS.own, hF, hO]
    simp [pc, own]
  · simp only [List.map_cons, List.map_nil, ThS.ro, hA, hL, hMs, show HashTh.pkOf d = pkF m from hsi]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [pc, own]
    · simp [pc, own]
    · simp [pc, own]
    · unfold pc
      rw [List.getElem?_append_right (by simp [own]; omega)]
      simp only [List.length_append, own, List.length_cons, List.length_nil]
      rw [show ∀ n : Nat, 6 + n + 1 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 1 from fun n => by omega]
      simp [ro, PfF.ro]

end

end

end X86.Auto.FRec
