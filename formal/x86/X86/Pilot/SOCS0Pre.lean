module

public import X86.Pilot.SOCS0

/-!
# `stack_open::commit`: `commit_words`' precondition at its call

From `C0`: its stack inside the precondition's (`SX + 1128 ≤ K`), the result in the frame, the stack's words, the
arguments `whir::commit`'s assertions bound, its tables kept by the walk's writes to the frame, the image loaded and
apart from what the call writes.
-/

namespace X86.Pilot.SOCS0

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.SOCModel X86.Pilot.SOCCuts X86.Pilot.SOCKit
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- A table apart from the stack misses the frame's writes. -/
theorem notB {K : Nat} {m : MachineData} (hpre : Pre K m) {a : BitVec 64} {n : Nat}
    (ha : Apart a n (Stack K m).1 (Stack K m).2) (hn : NoWrap a n) :
    ∀ i < n, ¬InRange (B m) 224 (a + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨-, bN, -⟩ := stackPart hpre (b := B m) (n := 224) (by omega) (by omega)
  exact fun i hi => not_inRange_of_apart (apart_part hpre ha (by omega) (by omega)) hn bN hi

omit [XHostV] [AllocModel] in
/-- `2^(log_n - 6 + log_inv_rate)` leaves of 64 words stay far from overflow. -/
theorem bnd_of {a : Nat} (h : a ≤ 50) : 64 * 64 * 2 ^ a < 2 ^ 63 := by
  have h1 : 2 ^ a ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) h
  have h2 : 64 * 64 * 2 ^ a ≤ 64 * 64 * 2 ^ 50 := Nat.mul_le_mul_left _ h1
  omega_only [h2]

/-- **`commit_words`' precondition at the call.** -/
theorem cwPre {K SX : Nat} {m d : MachineData} (hpre : Pre K m) (hK : SX + 1128 ≤ K) (c : C0 m d) :
    WhirCommit.Pre SX d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have ln7 := hpre.ln7
  have ln40 := hpre.ln40
  have nl1 := hpre.nl1
  have lnrt := hpre.lnrt
  have hal := hpre.al
  have hk : Kept m.dmem d.dmem := c.cf.kept
  have hsp : (rspOf d).toNat = (rspOf m).toNat - 224 := by rw [c.rsp, hB]
  have hW : (WhirCommit.W SX d).toNat = (rspOf m).toNat - 224 - (1128 + SX) := by
    unfold WhirCommit.W; rw [toNat_below (by omega_only [h0, h8, hK, hsp]), hsp]
  obtain ⟨wM, wN, wG⟩ := stackPart hpre (b := WhirCommit.W SX d) (n := SX + 1152)
    (by rw [hW]; omega_only [h0, h8, hK]) (by rw [hW]; omega_only [h0, h8, hK])
  have hO : (WhirCommit.outOf d).toNat = (rspOf m).toNat - 224 + 96 := by
    unfold WhirCommit.outOf; rw [c.rdi]; exact bN hpre (by decide)
  obtain ⟨oM, oN, oG⟩ := stackPart hpre (b := WhirCommit.outOf d) (n := 64) (by rw [hO]; omega_only [h0, h8])
    (by rw [hO]; omega_only [h0, h8])
  have F := And.intro h0 <| And.intro h8 <| And.intro hK <| And.intro hsp <| And.intro hal <| And.intro hW hO
  have hmsg : WhirCommit.msgP d = stP m := c.rsi
  have hml : WhirCommit.mlOf d = stN m := by unfold WhirCommit.mlOf; rw [c.rdx]; rfl
  have nl64 := hpre.nl64
  have G := And.intro F <| And.intro ln7 <| And.intro ln40 <| And.intro nl1 <| And.intro nl64 lnrt
  have hrw : (WhirCommit.argsOf d).rw = nLanes m := by
    show (reg d .rcx).toNat = _
    rw [c.rcx, BitVec.toNat_ofNat]; omega_only [nl64]
  have hlw : (WhirCommit.argsOf d).lw = 64 := by show (reg d .r8).toNat = _; rw [c.r8]; rfl
  have hld : (WhirCommit.argsOf d).ld = lnOf m - 6 + rtOf m := by
    have := hpre.lnrt
    show (reg d .r9).toNat = _
    rw [c.r9, BitVec.toNat_ofNat]; omega_only [lnrt, ln7]
  have hlir : (WhirCommit.argsOf d).lir = rtOf m := by
    show (word d.dmem (rspOf d + BitVec.ofNat 64 8)).toNat = _
    rw [c.rsp]; exact congrArg BitVec.toNat c.w8
  have hmlA : (WhirCommit.argsOf d).ml = stN m := hml
  have sS := apart_part hpre hpre.sS (b := WhirCommit.W SX d) (k := SX + 1152) (by rw [hW]; omega_only [G])
    (by rw [hW]; omega_only [G])
  have sO := apart_part hpre hpre.sS (b := WhirCommit.outOf d) (k := 64) (by rw [hO]; omega_only [G])
    (by rw [hO]; omega_only [G])
  have tB := hpre.tS.mono (b := B m) (n' := 224) (by rw [hS1, hB]; omega_only [h0, h8, hK])
    (by rw [hS1, hS2, hB]; omega_only [h0, h8, hK])
  obtain ⟨bM, bN', -⟩ := stackPart hpre (b := B m) (n := 224) (by omega_only [h0, h8, hK, hB])
    (by omega_only [h0, h8, hK, hB])
  obtain ⟨t1, t2, t3, t4⟩ := tB.notIn hpre.tabs bN'
  have hS : ∀ {b q : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat + 8 → InRange b n q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun h1 h2 h => stack_in hpre h1 h2 h
  have hs0 := hpre.imgSep
  unfold ImgSep at hs0
  have himg : X86.Code.ImageLoaded d := Loaded.of_sameOutside hpre.img c.fr
    (hs0.imp fun _ _ _ h i hi hr => h i hi (.inl (hS (by omega_only [h0, h8, hK, hB])
      (by omega_only [h0, h8, hK, hB]) hr)))
  have hsep : WhirCommit.ImgSep SX d := hs0.imp fun _ _ _ h i hi hr => h i hi <| by
    rcases hr with hr | hr | hr
    · exact .inl (hS (by rw [hW]; omega_only [G]) (by rw [hW]; omega_only [G]) hr)
    · exact .inr (.inl hr)
    · exact .inl (hS (by rw [hO]; omega_only [G]) (by rw [hO]; omega_only [G]) hr)
  refine ⟨by omega_only [G], by omega_only [G], wM.of_kept hk, wN, wG, c.cf.df.trans hpre.stk.df, oM.of_kept hk, oN,
    by unfold Apart; rw [hO, hW]; omega_only [G], oG, by rw [hmsg, hml]; exact hpre.sM.of_kept hk,
    by rw [hmsg, hml]; exact hpre.sN, by rw [hmsg, hml]; exact sS, by rw [hmsg, hml]; exact hpre.sG,
    by rw [hmsg, hml]; exact sO, by rw [hrw]; omega_only [G], by rw [hrw, hlw]; omega_only [G],
    by rw [hlir, hld]; omega_only [G],
    by rw [hmlA, hrw, hld, hlir, show lnOf m - 6 + rtOf m - rtOf m = lnOf m - 6 by omega_only [G]]; exact hpre.lanes,
    by rw [hlw, hld]; exact bnd_of (by omega_only [G]), hpre.tabs.keep c.fr t1 t2 t3 t4,
    hpre.tS.mono (by rw [hS1, hW]; omega_only [G]) (by rw [hS1, hS2, hW]; omega_only [G]),
    hpre.tS.mono (by rw [hS1, hO]; omega_only [G]) (by rw [hS1, hS2, hO]; omega_only [G]), hpre.tG,
    HashManyCall.BytesAt.keep hpre.ivAt c.fr fun i hi =>
      notB hpre hpre.ivS hpre.ivNw i (by rwa [F64Inv.stepBytes_length] at hi),
    hpre.ivNw, apart_part hpre hpre.ivS (by rw [hW]; omega_only [G]) (by rw [hW]; omega_only [G]),
    apart_part hpre hpre.ivS (by rw [hO]; omega_only [G]) (by rw [hO]; omega_only [G]), hpre.ivG,
    HashManyCall.BytesAt.keep hpre.zAt c.fr fun i hi =>
      notB hpre hpre.zS hpre.zNw i (by rwa [List.length_replicate] at hi),
    hpre.zNw, apart_part hpre hpre.zS (by rw [hW]; omega_only [G]) (by rw [hW]; omega_only [G]),
    apart_part hpre hpre.zS (by rw [hO]; omega_only [G]) (by rw [hO]; omega_only [G]), hpre.zG, himg, hsep,
    by rw [hlir]; exact hpre.rt1⟩

end

end

end X86.Pilot.SOCS0
