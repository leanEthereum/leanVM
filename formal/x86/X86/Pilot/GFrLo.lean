module

public import X86.Pilot.GFrSetup4
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: `first_nonce` from the frame, and the batch loop

`fnPre`, `fnFix`: `first_nonce`'s precondition from `Fix` (the template at 168 or 376) and `Fix` after it. `loTurn`:
batch `b`'s `first_nonce` (`w60`), then the next batch or the nonce found (`w71`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A table apart from the stack window and the registry is as at the entry under `Fix`. -/
theorem Fix.tbl {K : Nat} {m d : MachineData} (hF : Fix K m d) {a : BitVec 64} {bs : List UInt8}
    (hb : BytesAt m.dmem a bs) (hn : NoWrap a bs.length) (hw : Apart a bs.length (W K m) (stack + K + 8))
    (hg : Apart a bs.length base size) (hwn : NoWrap (W K m) (stack + K + 8)) :
    BytesAt d.dmem a bs := by
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hn bg hwn
  unfold Apart at hw hg
  refine hb.of_sameOutside hF.fr fun i hi hr => ?_
  rcases hr with hr | hr
  · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
    omega
  · rw [inRange_iff bg, toNat_add_ofNat _ _ (by omega)] at hr
    omega

omit [AllocModel] [XHostV] in
theorem mask_len1 : (maskBytes 1).length = 32 := by decide +kernel
omit [AllocModel] [XHostV] in
theorem mask_len7 : (maskBytes 7).length = 32 := by decide +kernel

/-- **`first_nonce`'s precondition** at a call from the frame's base, the template at `o`. -/
theorem fnPre {K D : Nat} {m : MachineData} (h : Pre K D m) {d : MachineData} (hF : Fix K m d)
    (hsp : rspOf d = G m) {o : Nat} (ho : o = 168 ∨ o = 376) (hdi : reg d .rdi = G m + BitVec.ofNat 64 o)
    (hsi : reg d .rsi = BitVec.ofNat 64 (laneN (tIn m))) : FirstNonce.Pre d := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hT : (FirstNonce.TOf d).toNat = (G m).toNat - 2832 := by
    unfold FirstNonce.TOf; rw [hsp, toNat_below (by omega)]
  have hp : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨tM, tN⟩ := part_ok fM fN hF.kept (b := G m + BitVec.ofNat 64 o) (n := 200) (by omega) (by omega)
  obtain ⟨kM, kN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hF.kept (b := FirstNonce.TOf d) (n := 2840) (by omega)
    (by omega)
  have hl := laneN_lt h.gf.n4
  have rcW := h.gf.rcW
  have m0W := h.m0W
  have m1W := h.m1W
  unfold Apart at rcW m0W m1W
  refine ⟨by rw [show FirstNonce.tplOf d = _ from hdi]; exact tM,
    by rw [show FirstNonce.tplOf d = _ from hdi]; exact tN, ?_,
    by rw [hsp]; omega, kM, kN, hF.df.trans h.gf.stk.df,
    by rw [show FirstNonce.tplOf d = _ from hdi]; unfold Apart; omega,
    hF.tbl h.gf.rcAt (by rw [rcBytes_length]; exact h.gf.rcNw) (by rw [rcBytes_length]; exact h.gf.rcW)
      (by rw [rcBytes_length]; exact h.rcG) h.gf.stk.wNw, h.gf.rcNw,
    hF.tbl h.m0At (by rw [mask_len1]; exact h.m0Nw) (by rw [mask_len1]; exact h.m0W) (by rw [mask_len1]; exact h.m0G)
      h.gf.stk.wNw,
    h.m0Nw, h.m0Al,
    hF.tbl h.m1At (by rw [mask_len7]; exact h.m1Nw) (by rw [mask_len7]; exact h.m1W) (by rw [mask_len7]; exact h.m1G)
      h.gf.stk.wNw,
    h.m1Nw, h.m1Al, by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, h.rcM0, h.rcM1, h.m0M1⟩
  unfold FirstNonce.atOf
  rw [show d.regs.get64 .rsi = _ from hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hl (by decide))]
  omega

/-- **`Fix` after `first_nonce`** called from the frame's base. -/
theorem fnFix {K D : Nat} {m : MachineData} (h : Pre K D m) {d d' : MachineData} (hF : Fix K m d)
    (hsp : rspOf d = G m) (hQ : FirstNonce.Post d d') : Fix K m d' := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  have hT : (FirstNonce.TOf d).toNat = (G m).toNat - 2832 := by
    unfold FirstNonce.TOf; rw [hsp, toNat_below (by omega)]
  obtain ⟨-, hf, hs⟩ := hQ
  refine hF.call h hf (fun q hq => .inl ?_) hs.2.1 hs.2.2 (live_eq hf fun i hi hr => ?_)
  · rw [inRange_iff (by omega), hT] at hq
    unfold Lo
    rw [inRange_iff (by omega)]
    omega
  · rw [inRange_iff (by omega), hT, toNat_add_ofNat _ _ (by omega)] at hr
    omega

omit [XHostV] in
/-- The template under `Fix`. -/
theorem fnTpl {K : Nat} {m d : MachineData} (hF : Fix K m d) {o : Nat} (ho : o = 168 ∨ o = 376)
    (hdi : reg d .rdi = G m + BitVec.ofNat 64 o) : FirstNonce.tplState d = stT (tA (tIn m)) := by
  unfold FirstNonce.tplState
  rw [show FirstNonce.tplOf d = _ from hdi]
  rcases ho with rfl | rfl
  · exact hF.tpl
  · exact hF.cpy

end

end

end X86.Pilot.GFr
