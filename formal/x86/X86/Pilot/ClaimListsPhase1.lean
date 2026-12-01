module

public import X86.Pilot.ClaimListsTurn2
public import X86.Pilot.FromElemUsize

/-!
# `statement::claim_lists`'s first phase

From the entry (`wA`): the size's check, then for `n1 = 0` the second phase (`Mid`), else `__rust_alloc(64 n1, 1)` and,
from its return (`wB`), the first loop's head.
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- The first size check passes for `64 n < 2 ^ 63`. -/
theorem chk1_ok [Labels] {E : Env} (L C : Sym) (hx : 64 * (L.eval E).toNat < 2 ^ 63) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 C (.ite (.msb .W64 (.bin .and .W64 (.bin .shl .W64 L (.lit 6))
      (.bin .shl .W64 L (.lit 6)))) (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 L (.lit 58))
      (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 L (.lit 58)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval E =
      true := by
  have hs : (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6)).toNat = 64 * (L.eval E).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6))
      (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6)))).msb = false := by
    rw [low_W64, andZ, BitVec.msb_eq_decide, hs]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (L.eval E) (BitVec.ofNat 64 58))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 58) = 58 from rfl]
    rw [show (L.eval E).ushiftRight 58 = L.eval E >>> 58 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

/-- `x & x = 0` as the value's zero test. -/
theorem zt [Labels] {E : Env} (L : Sym) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 L L) (.lit 0)).eval E = b) : b = true ↔ (L.eval E).toNat = 0 := by
  simp only [SBool.eval, Sym.eval, eqN, andZ] at h
  rw [← h]
  simp

/-- `64 n`'s zero test, for `64 n < 2 ^ 63`: `n = 0`. -/
theorem zt6 [Labels] {E : Env} (L : Sym) (hx : 64 * (L.eval E).toNat < 2 ^ 63) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 L (.lit 6)) (.bin .shl .W64 L (.lit 6))) (.lit 0)).eval E =
      b) : b = true ↔ (L.eval E).toNat = 0 := by
  refine (zt _ h).trans ?_
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem g8 (m : MachineData) : G m + BitVec.ofNat 64 8 = R 176 m := by
  unfold G R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

/-- The entry's environment: the frame, `out`, the header. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec

omit [XHostV] in
theorem nwR {m : MachineData} (hpre : Pre m) : NoWrap (R 176 m) 176 := by
  have g := hpre.geo
  have gr := g.r
  have gtop := g.top
  unfold NoWrap
  omega

omit [XHostV] in
/-- An environment over the frame, `out` and the header, at any machine keeping the entry's data memory. -/
theorem E3_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64} :
    (Env.ofMachine d [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) ret).WF := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have oW := hpre.oW
  have cW := hpre.cW
  have oc := hpre.oc
  have onw := hpre.oNw
  have cnw := hpre.cNw
  unfold Apart at oW cW oc
  unfold NoWrap at onw cnw
  have m0 := (stk hpre hk (b := G m) (n := 192) (by omega) (by omega)).1
  have m1 := hpre.oMap.of_kept hk
  have m2 := hpre.cMap.of_kept hk
  env_auto

/-- The pushes and the return address in the frame: the caller's words. -/
theorem cf_entry {k : Nat} {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData}
    (hm : Match (EA k m) S d) (hpu : pushOk S = true) (hrg : S.regions = [192, 48, 48]) :
    CallFrame m (G m) (ws m) d := by
  have hwf := E3_wf hpre (Kept.refl m.dmem) (ret := (Host.addrOf (k + 23)).toBitVec)
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hm0 := (stk hpre (Kept.refl m.dmem) (b := G m) (n := 192) (by omega) (by omega)).1
  have hW : ∀ o, o + 8 ≤ 192 → word d.dmem (G m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EA k m) :=
    fun o ho => hm.word hwf (r := 0) (sz := 192) (by rw [hrg]; rfl) rfl ho
  unfold pushOk at hpu
  ok_split hpu with h1 h2 h3 h4 h5
  refine ⟨fun pr hpr => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl
  · exact (hW 152 (by decide)).trans (by rw [h1]; rfl)
  · exact (hW 160 (by decide)).trans (by rw [h2]; rfl)
  · exact (hW 168 (by decide)).trans (by rw [h3]; rfl)
  · exact (hW 176 (by decide)).trans (by rw [h4]; rfl)
  · refine (hW 184 (by decide)).trans ?_
    rw [h5]
    show (EA k m).load 0 184 8 = _
    rw [load_eq (r := 0) rfl hm0 (by decide), show G m + BitVec.ofNat 64 184 = rspOf m from below_add _ _]

/-- The entry walks' writes, in the frame from 8: below the return address. -/
theorem fr_entry {k : Nat} {m : MachineData} (hpre : Pre m) {S : SState} {d : MachineData}
    (hm : Match (EA k m) S d) (hww : writesWithin S [(0, 8, 184)] = true) :
    SameOutside m.dmem d.dmem (InRange (R 176 m) 176) := by
  have hwf := E3_wf hpre (Kept.refl m.dmem) (ret := (Host.addrOf (k + 23)).toBitVec)
  have g := hpre.geo
  have gg := g.g
  have gr := g.r
  have glo := g.lo
  have gtop := g.top
  refine (frR hm hwf hww (r := 0) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => ?_
  simp only [List.mem_singleton] at hpr
  subst hpr
  exact (inRange_iff (nwR hpre)).mpr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩

omit [XHostV] in
/-- Writes below the return address keep the registry. -/
theorem live_R {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (R 176 m) 176)) :
    ∀ q, live d' q = live d q := live_eq hf fun j hj hx => by
  have g := hpre.geo
  have gr := g.r
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  unfold Apart at kG
  rw [inRange_iff (nwR hpre), toNat_add_ofNat _ _ (by omega)] at hx
  omega

omit [XHostV] in
/-- `R 176` lies in the stack below the return address. -/
theorem R_F1 {m : MachineData} (hpre : Pre m) (p : BitVec 64) {q : BitVec 64} (h : InRange (R 176 m) 176 q) :
    F1 m p q := by
  have g := hpre.geo
  have gr := g.r
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  rw [inRange_iff (nwR hpre)] at h
  exact .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩))

/-- **`n1 = 0`**: the second phase with the dangling pointer. -/
theorem mid0 {k : Nat} {m : MachineData} (hpre : Pre m) {st' : MachineState} (hn : n1 m = 0)
    (hm' : Match (EA k m) wA.S1 st'.data) (hpc' : st'.pc = Host.addrOf (k + 63)) : Mid k m 1 st' := by
  have hwf := E3_wf hpre (Kept.refl m.dmem) (ret := (Host.addrOf (k + 23)).toBitVec)
  ok_split wA_ok with hbx hcx hsp h14 h15 hks hpu h24 h32 hww hrg a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have hl : l1 m = 0 := BitVec.eq_of_toNat_eq hn
  have hf := fr_entry hpre hm' hww
  have hW : ∀ o, o + 8 ≤ 192 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym wA.S1.mem 0 o 8).eval (EA k m) := fun o ho => hm'.word hwf (r := 0) (sz := 192) (by rw [hrg]; rfl) rfl ho
  refine ⟨hpc', by ra [], by ra [], by rw [hl]; exact (reg_of hm' h15).trans rfl, (reg_of hm' hcx).trans rfl,
    by reg_auto [],
    fun q hq => reg_all hm' hks hq,
    cf_entry hpre hm' hpu hrg, by rw [hW 24 (by decide), h24, hl]; rfl, by rw [hW 32 (by decide), h32]; rfl,
    ⟨fun _ => rfl, fun h => absurd hn h⟩, fun h => absurd hn h, fun q _ => live_R hpre hf q,
    hf.mono fun q h => R_F1 hpre 1 h⟩

end

end

end X86.Pilot.ClaimLists
