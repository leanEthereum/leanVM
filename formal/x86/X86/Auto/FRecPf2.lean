module

public import X86.Auto.FRecPf1

/-!
# `fors_recover`: the call to `path_fold`, its cells

`path_fold`'s owned cells (`PfF.own`) and read-only cells as pieces of the caller's, the window with its return slot
the stack cell's low part, the leaf's block, the output, the closure and its two targets pieces of the frame.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- The checks of `path_fold`'s pieces over the cells' sizes. -/
theorem pfPieces_ok {ns : List Nat} {s c hl : Nat} (hc : c < 24) (h0 : ns.getD 0 0 = s + 1880) (h1 : ns.getD 1 0 = 24)
    (h3 : ns.getD 3 0 = 16) (h5 : ns.getD 5 0 = 4224) (hn : ns.getD (6 + hl) 0 = 13)
    (hr : ns.getD (6 + hl + 1) 0 = 192) (hlen : 6 + hl + 2 ≤ ns.length) :
    piecesOk ns 6 [(0, 0, s + 1320), (0, s + 1424, 16), (0, s + 1408, 16), (1, 0, 24), (0, s + 1344, 24),
      (5, 176 * c, 160), (3, 0, 16), (0, s + 1328, 8), (0, s + 1400, 8)]
      [(6 + hl, 0, 13), (6 + hl + 1, 0, 192)] = true := by
  simp only [piecesOk, pwB, pcAp, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true, List.cons_append, List.nil_append]
  omega

theorem pc_nm (hc : List Rng) : pc (own m ++ hc ++ ro m) (6 + hc.length, 0, 13) = (nmA + BitVec.ofNat 64 0, 13) := by
  unfold pc
  rw [List.getElem?_append_right (by simp [own]; omega)]
  simp only [List.length_append, own, List.length_cons, List.length_nil]
  rw [show ∀ n : Nat, 6 + n - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 0 from fun n => by omega]
  simp [ro, PfF.ro]

theorem pc_rc (hc : List Rng) :
    pc (own m ++ hc ++ ro m) (6 + hc.length + 1, 0, 192) = (tbl rcL + BitVec.ofNat 64 0, 192) := by
  unfold pc
  rw [List.getElem?_append_right (by simp [own]; omega)]
  simp only [List.length_append, own, List.length_cons, List.length_nil]
  rw [show ∀ n : Nat, 6 + n + 1 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 1 from fun n => by omega]
  simp [ro, PfF.ro]

/-- **`path_fold`'s views at the call** as pieces of the caller's. -/
theorem pfSep (hpre : PreV hs m) {c : Nat} (hc : c < 24) {d : MachineData} {hsC : List Strm}
    (hV : HintsV d.dmem (own m) (ro m) (hF m) hsC) (hrsp : rspOf d = rspOf m - BitVec.ofNat 64 560)
    (hdi : reg d .rdi = rspOf m - BitVec.ofNat 64 464) (hsi : reg d .rsi = rspOf m - BitVec.ofNat 64 448)
    (hr8 : reg d .r8 = hF m) (hr9 : reg d .r9 = rspOf m - BitVec.ofNat 64 528)
    (hcx : reg d .rcx = opF m + BitVec.ofNat 64 (176 * c))
    (hw0 : word d.dmem (rspOf m - BitVec.ofNat 64 528) = pkF m)
    (hw1 : word d.dmem (rspOf m - BitVec.ofNat 64 528 + BitVec.ofNat 64 8) = rspOf m - BitVec.ofNat 64 544)
    (hw2 : word d.dmem (rspOf m - BitVec.ofNat 64 528 + BitVec.ofNat 64 16) = rspOf m - BitVec.ofNat 64 472) :
    HintsV d.dmem (PfF.own d) (PfF.ro d) (PfF.hOf d) hsC := by
  have hok := pfPieces_ok (s := stack) (c := c) (hl := (hintsCells d.dmem (hF m) hsC).length) hc
    (ns := (own m ++ hintsCells d.dmem (hF m) hsC ++ ro m).map (·.2)) (by simp [own]) (by simp [own])
    (by simp [own]) (by simp [own])
    (by simp only [List.map_append, own, ro, PfF.ro, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        generalize (hintsCells d.dmem (hF m) hsC).length = n
        rw [show 6 + n - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 0 by omega]
        rfl)
    (by simp only [List.map_append, own, ro, PfF.ro, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
        generalize (hintsCells d.dmem (hF m) hsC).length = n
        rw [show 6 + n + 1 - (0 + 1 + 1 + 1 + 1 + 1 + 1 + n) = 1 by omega]
        rfl)
    (by simp [own, ro, PfF.ro]; omega)
  have h := hV.pieces' (P := [(0, 0, stack + 1320), (0, stack + 1424, 16), (0, stack + 1408, 16), (1, 0, 24),
      (0, stack + 1344, 24), (5, 176 * c, 160), (3, 0, 16), (0, stack + 1328, 8), (0, stack + 1400, 8)])
    (Q := [(6 + (hintsCells d.dmem (hF m) hsC).length, 0, 13), (6 + (hintsCells d.dmem (hF m) hsC).length + 1, 0, 192)])
    (by simp [own]) (by simp [own]) hok
  simp only [List.map_cons, List.map_nil, pc_nm, pc_rc] at h
  simp [pc, own] at h
  have h' : stack + 1872 ≤ (rspOf m).toNat := hpre.sp
  have eW : W PfF.FR d = W FRF m := by
    unfold W
    simp only [PfF.FR, FRF]
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by rw [toNat_below (by omega_only [h'])]; omega_only [h']), toNat_below (by omega_only [h']),
      toNat_below (by omega_only [h'])]
    omega_only [h']
  have e1 : PfF.curOf d = W FRF m + BitVec.ofNat 64 (stack + 1424) := by
    unfold PfF.curOf
    rw [show d.regs.get64 .rsi = rspOf m - BitVec.ofNat 64 448 from hsi, w_add hpre (o := stack + 1424) (x := 448)
      (by omega)]
  have e2 : PfF.outOf d = W FRF m + BitVec.ofNat 64 (stack + 1408) := by
    unfold PfF.outOf
    rw [show d.regs.get64 .rdi = rspOf m - BitVec.ofNat 64 464 from hdi, w_add hpre (o := stack + 1408) (x := 464)
      (by omega)]
  have e4 : PfF.envOf d = W FRF m + BitVec.ofNat 64 (stack + 1344) := by
    unfold PfF.envOf
    rw [show d.regs.get64 .r9 = rspOf m - BitVec.ofNat 64 528 from hr9, w_add hpre (o := stack + 1344) (x := 528)
      (by omega)]
  have e6 : PfF.pkP d = pkF m := by
    unfold PfF.pkP
    rw [show PfF.envOf d = rspOf m - BitVec.ofNat 64 528 from hr9]
    exact hw0
  have e7 : PfF.idxP d = W FRF m + BitVec.ofNat 64 (stack + 1328) := by
    unfold PfF.idxP
    rw [show PfF.envOf d = rspOf m - BitVec.ofNat 64 528 from hr9, hw1, w_add hpre (o := stack + 1328) (x := 544)
      (by omega)]
  have e8 : PfF.cP d = W FRF m + BitVec.ofNat 64 (stack + 1400) := by
    unfold PfF.cP
    rw [show PfF.envOf d = rspOf m - BitVec.ofNat 64 528 from hr9, hw2, w_add hpre (o := stack + 1400) (x := 472)
      (by omega)]
  have ep : PfF.pathOf d = opF m + BitVec.ofNat 64 (176 * c) := hcx
  have eh : PfF.hOf d = hF m := hr8
  unfold PfF.own
  rw [eW, e1, e2, e4, e6, e7, e8, ep, eh]
  exact h

end

end

end X86.Auto.FRec
