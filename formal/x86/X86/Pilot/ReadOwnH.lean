module

public import X86.Pilot.ReadOwnG

/-!
# `Mem::read` under `AtO`: the store, the return, the contract

`stepD`: the walk from `cD` stores the cell's index in the slot and the new length, then returns: the reads pushed
(`pushedD`), the frame (the slot's bytes not data memory at the erased entry). `spec`: the four steps joined.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat}

theorem cd_regs {m : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hD : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cD P g st) :
    cD.regions g = rgs m g ++ [(g 23, 4)] := by
  show [(g 17, 56), (g 5, 144), (g 18, 21), (g 23, 4)] = _
  rw [show g 17 = rspOf m - BitVec.ofNat 64 48 from hD.fixed.base_eq, show g 5 = MOf m from hD.fixed.regs .rdi]
  rfl

omit [XHostV] in
/-- A byte of `self` is in no slot of the block. -/
theorem notSlotM {m : MachineData} {g : Nat → BitVec 64} {d : DataMem} (R : Room m g d) {q : BitVec 64}
    (hq : InRange (MOf m) 144 q) : ¬InRange (ptrAt d (RV m)) (capAt d (RV m) * 4) q :=
  fun h => (R.fr q h).2 ⟨1, MOf m, 144, rfl, hq⟩

/-- **The reads after the store**: still a vector, one longer, the old elements, the cell's index. -/
theorem pushedD {m : MachineData} (hpre : Pre m) {g : Nat → BitVec 64} {st st' : MachineState} {dA : DataMem}
    (hD : AtO k (m0' m) 48 (allocO (m0' m) 48 328) cD (FD m) g st) (hF : FGd m g st.data dA)
    (h23 : g 23 = ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 (4 * lenAt m.dmem (RV m)))
    (hm : Match (cD.envAt k g st.data) wD.S0 st'.data) : Pushed m st'.data.dmem := by
  have R := hF.room
  have hreg := cd_regs hD
  obtain ⟨J, -, hD2⟩ := hD.at2
  have hlt := R.lt
  have hcok := R.cok
  have hnw := R.nw
  have mN := hpre.mN
  have hrv := rv_nat hpre
  unfold NoWrap at hnw mN
  have hws := hm.sameOutside_within hD.wf exD.2.2.1
  have hb1 : (cD.regions g)[1]? = some (MOf m, 144) := by rw [hreg]; rfl
  have hb3 : (cD.regions g)[3]? = some (g 23, 4) := by rw [hreg]; rfl
  -- a byte the walk does not write keeps its value
  have hkeep : ∀ q, ¬((MOf m).toNat + 120 ≤ q.toNat ∧ q.toNat < (MOf m).toNat + 128) →
      ¬InRange (g 23) 4 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
    intro q h1 h2
    refine hws q fun ⟨x, hx, b, sz, hb, q1, q2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · change (cD.regions g)[1]? = some (b, sz) at hb
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact h1 ⟨q1, q2⟩
    · change (cD.regions g)[3]? = some (b, sz) at hb
      rw [hb3, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hs := (R.nw.shift (o := 4 * lenAt m.dmem (RV m)) (n' := 4) (by omega) (by decide))
      rw [← h23] at hs
      unfold NoWrap at hs
      exact h2 ((inRange_iff hs).mpr ⟨by simpa using q1, by simpa using q2⟩)
  have hslotB : ∀ i < 4, InRange (ptrAt st.data.dmem (RV m)) (capAt st.data.dmem (RV m) * 4)
      (g 23 + BitVec.ofNat 64 i) :=
    fun i hi => by rw [h23]; exact slot_in R i hi
  -- the header's first sixteen bytes
  have hhd : ∀ i < 16, st'.data.dmem.get? (RV m + BitVec.ofNat 64 i) =
      st.data.dmem.get? (RV m + BitVec.ofNat 64 i) := by
    intro i hi
    have hq : InRange (MOf m) 144 (RV m + BitVec.ofNat 64 i) := by
      rw [inRange_iff mN, toNat_add_ofNat _ _ (by omega)]
      omega
    refine hkeep _ (fun h => by rw [toNat_add_ofNat _ _ (by omega)] at h; omega) fun hs => ?_
    obtain ⟨hj, he⟩ := inRange_eq hs
    exact notSlotM R hq (by rw [← he]; exact hslotB _ hj)
  have hw0 : word st'.data.dmem (RV m) = word st.data.dmem (RV m) := word_congr fun i hi => hhd i (by omega)
  have hp' : ptrAt st'.data.dmem (RV m) = ptrAt st.data.dmem (RV m) := word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hhd _ (by omega)
  have hcap' : capAt st'.data.dmem (RV m) = capAt st.data.dmem (RV m) := by unfold capAt; rw [hw0]
  -- the new length
  have hl' : lenAt st'.data.dmem (RV m) = lenAt m.dmem (RV m) + 1 := by
    have h := Store.match_wordN hm hD.wf (r := 1) (o := 120) (w := 8) (b := MOf m) (sz' := 144)
      (by rw [exD.2.2.2.2.2.2]; rfl) hb1 (by decide) (by decide)
    rw [exD.2.2.2.1] at h
    show (word st'.data.dmem (RV m + BitVec.ofNat 64 16)).toNat = _
    rw [show RV m + BitVec.ofNat 64 16 = MOf m + BitVec.ofNat 64 120 by
      unfold RV; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    show (wordN st'.data.dmem (MOf m + BitVec.ofNat 64 120) 8).toNat = _
    rw [h]
    show (BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    have hl64 : lenAt m.dmem (RV m) + 1 < 2 ^ 64 := by omega
    rw [R.g20, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lenAt m.dmem (RV m) < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt hl64]
  -- the block's bytes below the slot
  have hblk : ∀ b < 4 * lenAt m.dmem (RV m),
      st'.data.dmem.get? (ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 b) =
        st.data.dmem.get? (ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 b) := by
    intro b hb
    have hin : InRange (ptrAt st.data.dmem (RV m)) (capAt st.data.dmem (RV m) * 4)
        (ptrAt st.data.dmem (RV m) + BitVec.ofNat 64 b) := by rw [off_in (by omega)]; omega
    refine hkeep _ (fun h => notSlotM R ((inRange_iff mN).mpr ⟨by omega, by omega⟩) hin) fun hs => ?_
    rw [h23, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hs
    omega
  have hlv : live st'.data.dmem (ptrAt st.data.dmem (RV m)) = some (capAt st.data.dmem (RV m) * 4) :=
    (live_leaf hD2 (List.mem_append_left _ (reg_memO _ _ _)) hm exD.2.2.1 fitD _).trans R.live
  refine ⟨⟨by rw [hl', hcap']; omega, by rw [hcap']; exact hcok, fun _ => ?_⟩, hl', fun j hj => ?_, ?_⟩
  · rw [hp', hcap']
    refine ⟨R.p0, hlv, R.map.of_kept (hm.kept hD.wf), R.nw, R.gA, apart_of_out R.nw (by omega) (by decide)
      fun i hi hin => notSlotM R ?_ hin⟩
    rw [inRange_iff mN, toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hp']
    refine Eq.trans ?_ (R.el j hj)
    unfold u32At
    exact wordN_congr (d := st.data.dmem) (d' := st'.data.dmem) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hblk _ (by omega)
  · rw [hp']
    unfold u32At
    have h := Store.match_wordN hm hD.wf (r := 3) (o := 0) (w := 4) (b := g 23) (sz' := 4)
      (by rw [exD.2.2.2.2.2.2]; rfl) hb3 (by decide) (by decide)
    rw [BitVec.add_zero, exD.2.2.2.2.1] at h
    rw [← h23, h]
    show UnOp.apply .trunc .W32 (g 4) = _
    rw [Store.trunc32, show g 4 = reg m .rsi from hD.fixed.regs .rsi]
    rfl

end

end X86.Pilot.ReadOwn
