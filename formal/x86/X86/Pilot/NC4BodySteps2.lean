module

public import X86.Pilot.NC4BodySteps1
public import X86.Pilot.LayerState

/-!
# `skip::sums`' fold body (`New_call_4`), stage 1: `Layer::state`

`Layer::state`'s precondition at the call from the task's (`ls_pre`, the entry's memory carried), and the call from
the walk's call leaf back to 110 (`vcall`).
-/

namespace X86.Pilot.NC4BodySteps2

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1

@[expose] public section

/-- A region aliased at a loaded pointer. -/
theorem alias_ld [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r0 r : Nat} {B b : BitVec 64} {N n o : Nat} (h0 : R[r0]? = some (B, N)) (hmap : Mapped d.dmem B N)
    (ho : o + 8 ≤ N) (hr : R[r]? = some (b, n)) (hw : word d.dmem (B + BitVec.ofNat 64 o) = b) :
    (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) = (Env.ofMachine d R vars ret).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show (Sym.load r0 o 8).eval (Env.ofMachine d R vars ret) =
    (Env.ofMachine d R vars ret).load r0 o 8 from rfl, load_eq h0 hmap ho, hw]
  simp

/-- A read region's byte, apart from the stack and the slots, kept. -/
theorem rdB {m : MachineData} {d : DataMem} {i : Nat} (hpre : Pre m) (hi : i ≤ eOf m)
    (hf : SameOutside m.dmem d (Wr m i))
    {a : BitVec 64} {n : Nat} (hna : NoWrap a n) (hk : Apart a n (T0 m) 93896) (ho : Apart a n (outS m) (oN m))
    {o : Nat} (hon : o < n) : d.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) := by
  have k0 := hpre.kNw
  have o0 := hpre.oNw
  unfold NoWrap at k0 o0 hna
  unfold Apart at hk ho
  unfold oN at ho o0
  refine hf _ fun h => ?_
  have ha : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  have : 5184 * (i - sOf m) ≤ 5184 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
  rcases h with h | h
  · rw [inRange_iff (by omega), ha] at h; omega
  · rw [inRange_iff (by omega), ha] at h; omega

/-- **`Layer::state`'s precondition** at a call with the task's arguments, and its result as the task's block. -/
theorem ls_pre {m : MachineData} (hpre : Pre m) (hb : BP1 m) {j : Nat} (ht : TP m j) {i : Nat} (hi : i ≤ eOf m)
    {d : MachineData} (hf : SameOutside m.dmem d.dmem (Wr m i)) (hk : Kept m.dmem d.dmem)
    (hdi : d.regs.get64 .rdi = wtP m) (hsi : d.regs.get64 .rsi = stp m) (hdx : d.regs.get64 .rdx = sg m j)
    (hcx : d.regs.get64 .rcx = gb m j) (hsp : rspOf d = F m + BitVec.ofNat 64 24) :
    LayerState.Pre d ∧ LayerState.iptrOf d + LayerState.offOf d <<< 3 = blkT m j := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW : ∀ o, o + 8 ≤ 56 → word d.dmem (wtP m + BitVec.ofNat 64 o) = word m.dmem (wtP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hi hf hb.wNw hb.wK hb.wO ho
  have eS : LayerState.selfOf d = wtP m := hdi
  have eLog : LayerState.logOf d = lgW m := by
    unfold LayerState.logOf lgW
    rw [eS, rdB hpre hi hf hb.wNw hb.wK hb.wO (o := 24) (by omega)]
  have eHeld : LayerState.heldOf d = heldW m := by unfold LayerState.heldOf heldW; rw [eLog]
  have eWr : LayerState.writtenOf d = wrW m := by unfold LayerState.writtenOf wrW; rw [eS, hW 48 (by omega)]
  have eVl : LayerState.vlenOf d = vlW m := by unfold LayerState.vlenOf vlW; rw [eS, hW 16 (by omega)]
  have eVp : LayerState.vptrOf d = vpW m := by unfold LayerState.vptrOf vpW; rw [eS, hW 8 (by omega)]
  have eSg : LayerState.segsOf d = sgW m := by unfold LayerState.segsOf sgW; rw [eS, hW 32 (by omega)]
  have eG : LayerState.gOf d = gb m j := hcx
  have eIdx : LayerState.idxOf d = idxT m j := by unfold LayerState.idxOf idxT; rw [eG, eWr]
  have eRnd : LayerState.rndOf d = rndT m j := by unfold LayerState.rndOf rndT; rw [hdx, eSg, hsi]
  have eOff : LayerState.offOf d = offT m j := by unfold LayerState.offOf offT; rw [eRnd]
  have eEl : LayerState.elemOf d = elT m j := by unfold LayerState.elemOf elT; rw [eVp, eIdx]
  have eIl : LayerState.ilenOf d = ilT m j := by
    unfold LayerState.ilenOf ilT; rw [eEl, rdW hpre hi hf ht.eNw ht.eK ht.eO (o := 16) (by omega)]
  have eIp : LayerState.iptrOf d = ipT m j := by
    unfold LayerState.iptrOf ipT; rw [eEl, rdW hpre hi hf ht.eNw ht.eK ht.eO (o := 8) (by omega)]
  have hf24 := f_add hpre (o := 24) (by omega)
  have wK := hb.wK
  have eK := ht.eK
  have wN := hb.wNw
  have eN := ht.eNw
  unfold Apart at wK eK
  unfold NoWrap at wN eN
  refine ⟨⟨by rw [eG, eHeld]; exact ht.hg, by rw [eIdx, eVl]; exact ht.hi, by rw [eOff, eIl]; exact ht.ho,
    by rw [eIl, eOff]; exact ht.hr, by rw [eS]; exact hb.wMap.of_kept hk, by rw [eS]; exact hb.wNw,
    by rw [eEl]; exact ht.eMap.of_kept hk, by rw [eEl]; exact ht.eNw, ?_, ?_, ?_, ?_⟩, by rw [eIp, eOff]; rfl⟩
  · rw [hsp]
    exact (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk
  · rw [NoWrap, hsp]; omega
  · rw [eS, Apart, hsp]; omega
  · rw [eEl, Apart, hsp]; omega

end

end X86.Pilot.NC4BodySteps2
