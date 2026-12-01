module

public import X86.Pilot.NC3BodyModel
public import X86.Pilot.NC3Block

/-!
# `product::polynomial`'s pool task (`New_call_3`): `layer.task(j)`'s precondition

`B93`: the body's precondition for `layer.task(j)`: the closure (32 bytes), the layer (16), the witness (56) and the
maps' vector (24) data memory at the entry, not wrapping, apart from the stack, the slots, the registry and each
other; `held` nonzero; for every task of every item `T93`, `Layer::state`'s precondition at `j / held`, `j % held`
over the entry's memory, its element (24 bytes) placed as the regions are.

`rdB`, `rdW`: such a region's bytes and words through the item and frame writes; `ls_pre`: `Layer::state`'s
precondition at the call, its result the task's block.
-/

namespace X86.Pilot.NC3BodyS93Defs

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC3Model X86.Pilot.NC3BodyModel X86.Pilot.NC3Kit

@[expose] public section

variable [AllocModel]

/-- A region read through the body: data memory at the entry, not wrapping, apart from the stack, the slots and the
registry. -/
structure Rd (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (T0 m) (KN + 8)
  o : Apart a n (outS m) (oN m)
  g : Apart base size a n

/-- Task `j`'s part: `Layer::state`'s precondition at `j / held`, `j % held`; the element read through the body. -/
structure T93 (m : MachineData) (j : Nat) : Prop where
  hg : (gb m j).toNat < heldW m
  hi : (idxT m j).toNat < (vlW m).toNat
  ho : (offT m j).toNat ≤ (ilT m j).toNat
  hr : ¬(ilT m j - offT m j).toNat ≤ 12799
  e : Rd m (elT m j) 24

/-- The body's part for `layer.task(j)`. -/
structure B93 (m : MachineData) : Prop where
  f : Rd m (fcP m) 32
  l : Rd m (lyP m) 16
  w : Rd m (wtP m) 56
  v : Rd m (mvP m) 24
  fl : Apart (fcP m) 32 (lyP m) 16
  fw : Apart (fcP m) 32 (wtP m) 56
  fv : Apart (fcP m) 32 (mvP m) 24
  lw : Apart (lyP m) 16 (wtP m) 56
  lv : Apart (lyP m) 16 (mvP m) 24
  wv : Apart (wtP m) 56 (mvP m) 24
  hdPos : hd m ≠ 0
  tp : ∀ i j, sOf m ≤ i → i < eOf m → loN m i ≤ j → j < hiN m i → T93 m j

section
variable [XHostV]

/-- **A read region's byte** through the item and writes below the aligned area. -/
theorem rdB {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hI : It c m i d0 st) {a : BitVec 64} {n : Nat} (hr : Rd m a n) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d X) (hX : ∀ p, X p → Lo m p) {o : Nat} (hon : o < n) :
    d.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have bw := base_nw (self := ‹AllocModel›)
  have hna := hr.nw
  have hk := hr.k
  have ho := hr.o
  have hg := hr.g
  unfold NoWrap at o0 hna bw
  unfold Apart KN at hk
  unfold Apart at ho hg
  unfold oN at ho o0
  have hle : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by have := hI.lt; omega)
  have ha : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hsome : (m.dmem.get? (a + BitVec.ofNat 64 o)).isSome := hr.map o hon
  have e1 : d.get? (a + BitVec.ofNat 64 o) = st.data.dmem.get? (a + BitVec.ofNat 64 o) := hf _ fun h => by
    have := hX _ h
    unfold Lo at this
    rw [ha] at this
    omega
  have e2 : st.data.dmem.get? (a + BitVec.ofNat 64 o) = d0.get? (a + BitVec.ofNat 64 o) := hI.fr _ fun h => by
    rcases h with h | h | h
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha] at h; unfold KN at h; omega
    · rw [inRange_iff bw, ha] at h; omega
    · have := hI.k0 _ hsome; rw [h] at this; exact absurd this (by decide)
  have e3 : d0.get? (a + BitVec.ofNat 64 o) = m.dmem.get? (a + BitVec.ofNat 64 o) := hI.dn.frame _ fun h => by
    rcases h with h | h | h | h
    · rw [inRange_iff (by omega), ha] at h; omega
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha] at h; unfold KN at h; omega
    · rw [inRange_iff bw, ha] at h; omega
    · rw [h] at hsome; exact absurd hsome (by decide)
  rw [e1, e2, e3]

/-- **A read region's word** through the item and writes below the aligned area. -/
theorem rdW {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hI : It c m i d0 st) {a : BitVec 64} {n : Nat} (hr : Rd m a n) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d X) (hX : ∀ p, X p → Lo m p) {o : Nat} (hon : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rdB hpre hI hr hf hX (by omega)

/-- **`Layer::state`'s precondition** at a call with the task's arguments, and its result as the task's block. -/
theorem ls_pre {c : Cf} {m : MachineData} (hpre : Pre m) (hb : B93 m) {i j : Nat} (ht : T93 m j) {d0 : DataMem}
    {st : MachineState} (hI : It c m i d0 st) {d : MachineData} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d.dmem X) (hX : ∀ p, X p → Lo m p) (hk : Kept m.dmem d.dmem)
    (hdi : d.regs.get64 .rdi = wtP m) (hsi : d.regs.get64 .rsi = stp m) (hdx : d.regs.get64 .rdx = sg m j)
    (hcx : d.regs.get64 .rcx = gb m j) (hsp : rspOf d = F m + BitVec.ofNat 64 24) :
    LayerState.Pre d ∧ LayerState.iptrOf d + LayerState.offOf d <<< 3 = blkT m j := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW : ∀ o, o + 8 ≤ 56 → word d.dmem (wtP m + BitVec.ofNat 64 o) = word m.dmem (wtP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hI hb.w hf hX ho
  have eS : LayerState.selfOf d = wtP m := hdi
  have eLog : LayerState.logOf d = lgW m := by
    unfold LayerState.logOf lgW
    rw [eS, rdB hpre hI hb.w hf hX (o := 24) (by omega)]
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
    unfold LayerState.ilenOf ilT; rw [eEl, rdW hpre hI ht.e hf hX (o := 16) (by omega)]
  have eIp : LayerState.iptrOf d = ipT m j := by
    unfold LayerState.iptrOf ipT; rw [eEl, rdW hpre hI ht.e hf hX (o := 8) (by omega)]
  have hf24 := f_add hpre (o := 24) (by omega)
  have wK := hb.w.k
  have eK := ht.e.k
  have wN := hb.w.nw
  have eN := ht.e.nw
  unfold Apart KN at wK eK
  unfold NoWrap at wN eN
  have k0 := hpre.kNw
  unfold NoWrap KN at k0
  refine ⟨⟨by rw [eG, eHeld]; exact ht.hg, by rw [eIdx, eVl]; exact ht.hi, by rw [eOff, eIl]; exact ht.ho,
    by rw [eIl, eOff]; exact ht.hr, by rw [eS]; exact hb.w.map.of_kept hk, by rw [eS]; exact hb.w.nw,
    by rw [eEl]; exact ht.e.map.of_kept hk, by rw [eEl]; exact ht.e.nw, ?_, ?_, ?_, ?_⟩, by rw [eIp, eOff]; rfl⟩
  · rw [hsp]
    exact (mapped_sub hpre.kMap hpre.kNw (by rw [hf24]; omega_only [g1, g2, g3, g4]) (by
      rw [hf24]; unfold KN; omega_only [g1, g2, g3, g4])).of_kept hk
  · rw [NoWrap, hsp, hf24]; omega_only [g1, g2, g3, g4, g5]
  · rw [eS, Apart, hsp, hf24]; omega_only [wK, wN, g1, g2, g3, g4]
  · rw [eEl, Apart, hsp, hf24]; omega_only [eK, eN, g1, g2, g3, g4]

end

end

end X86.Pilot.NC3BodyS93Defs
