module

public import X86.Pilot.LayoutBuildN7T44
public import X86.Pilot.NC7RgProgram

/-!
# `New_call_7`'s contract with its blocks apart

`newCall7Rg`'s contract also giving the range's output blocks pairwise apart (`ApB`): each task's block is fresh at
its head, where the earlier slots' blocks are data memory, and the earlier slots' words stay (`slot_keep`); the exit
comes only after the range's last task (`entryE`, `taskRgE`).
-/

namespace X86.Pilot.LBN7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps11 X86.Pilot.NC7Round1 X86.Pilot.NC7Rg

@[expose] public section

variable [XHost] [AllocModel]

/-- Slot `g`'s block. -/
def bP (m : MachineData) (d : DataMem) (g : Nat) : BitVec 64 := word d (slot m g + BitVec.ofNat 64 8)

/-- The blocks of slots `sOf m .. g` pairwise apart. -/
def ApB (m : MachineData) (d : DataMem) (g : Nat) : Prop :=
  ∀ g1 g2, sOf m ≤ g1 → g1 < g2 → g2 < g → Apart (bP m d g1) (8 * lenOf m) (bP m d g2) (8 * lenOf m)

variable {k : Nat} {m : MachineData} {d : DataMem} {g : Nat}

/-- An earlier slot's block word through task `g`. -/
theorem slot_keep (hpre : PreRC m) (hd : Hd m g d) {g1 : Nat} (h1 : sOf m ≤ g1) (h2 : g1 < g) {d' : DataMem}
    {e' : Nat} (he : e' ≤ eOf m) (hf : SameOutside d d' (XT (reb m d g) e')) : bP m d' g1 = bP m d g1 := by
  have hP := hpre.toPre
  have P' := pre_reb hpre hd
  have es := reb_s (m := m) (d := d) (g64 hd)
  have hg := hd.hi
  have n1 := slot_nat hP h1 (by omega : g1 < eOf m)
  have n2 := slot_nat hP (by omega : sOf m ≤ g) hg
  have onw := hP.oNw
  unfold NoWrap at onw
  have l1 : 24 * (g1 - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hm : Mapped (reb m d g).dmem (slot m g1) 24 := by
    have := (hP.oMap.shift (o := 24 * (g1 - sOf m)) (n' := 24) l1).of_kept hd.kept
    rwa [← slot_g h1] at this
  have hn : NoWrap (slot m g1) 24 := by unfold NoWrap; rw [n1]; omega
  have hW : Apart (WB (reb m d g)) (WIN + 41720) (slot m g1) 24 := by
    rw [reb_WB]
    have := hP.fO
    unfold Apart at this ⊢
    rw [n1]
    omega
  have hO : Apart (slot (reb m d g) (sOf (reb m d g))) (24 * (eOf (reb m d g) - sOf (reb m d g))) (slot m g1) 24 := by
    rw [es, reb_e, e_slot hpre hd]
    unfold Apart
    rw [n2, n1]
    omega
  have hR : Apart base size (slot m g1) 24 := by
    have := hP.oR
    unfold Apart at this ⊢
    rw [n1]
    omega
  refine word_congr fun i hi => hf _ ?_
  rw [addr_add]
  exact notXT P' hm hn hW hO hR (by rw [reb_e]; exact he) (8 + i) (by omega)

/-- **A task**, its blocks kept apart, the registry's invariant carried. -/
theorem taskD (hp : Placed code k) (hR : RoundAll k) (hpre : PreRC m)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (st : MachineState)
    (hT : TH k m g st) (hg : Rg m st.data.dmem) (ha : ApB m st.data.dmem g) :
    Eventually (stepX) (fun st' => ((TH k m (g + 1) st' ∧ ApB m st'.data.dmem (g + 1)) ∨
      (X593 k m st' ∧ ApB m st'.data.dmem (eOf m))) ∧ Rg m st'.data.dmem) st := by
  have hd := hd_of hT
  have es := reb_s (m := m) (d := st.data.dmem) (g64 hd)
  have hhi := hT.hi
  have hlp := len_pos hpre.toPre
  refine Eventually.mono (LBN7.taskRgE hp hR (preR_reb hpre hd) hca hfr htr st rfl (th_reb hpre hT))
    fun st' ⟨h, R1, oP, R2⟩ => ?_
  have hDg : Done (reb m st.data.dmem g) g st'.data.dmem :=
    h.elim (fun h => h.done g (by rw [es]; exact Nat.le_refl _) (Nat.lt_succ_self g))
      fun h => h.1.done g (by rw [es]; exact Nat.le_refl _) (by rw [reb_e]; exact hhi)
  have hkp : Kept st.data.dmem st'.data.dmem := h.elim (fun h => h.cf.kept) fun h => h.1.cf.kept
  have apN : ∀ e', e' ≤ eOf m → SameOutside st.data.dmem st'.data.dmem (XT (reb m st.data.dmem g) e') →
      ApB m st'.data.dmem (g + 1) := fun e' he hf g1 g2 h1 h12 h2 => by
    have k1 := slot_keep hpre hd h1 (by omega) he hf
    rcases Nat.lt_or_ge g2 g with h2' | h2'
    · rw [k1, slot_keep hpre hd (by omega) h2' he hf]
      exact ha g1 g2 h1 h12 h2'
    · rw [show g2 = g by omega, k1]
      have b1 := (hT.done g1 h1 (by omega)).blk
      have bg := hDg.blk
      rw [e_slot hpre hd, e_len hpre hd] at bg
      refine DispatchKit.apart_of_notIn (by omega) (by omega) fun p hp hq => ?_
      obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hp
      obtain ⟨j, hj, e⟩ := DispatchAlloc.inRange_rep hq
      have hz : st.data.dmem.get? (bP m st'.data.dmem g + BitVec.ofNat 64 j) = none := bg.fresh j hj
      have hs : (st.data.dmem.get? (bP m st.data.dmem g1 + BitVec.ofNat 64 i)).isSome := b1.map i hi
      rw [e, hz] at hs
      exact absurd hs (by decide)
  refine ⟨?_, fun q hq => (R1 q (hT.cf.kept q hq)).trans (hg.1 q hq), fun hi => ?_⟩
  · rcases h with h | ⟨h, he⟩
    · exact .inl ⟨th_back hpre hT h R1, apN (g + 1) (by have := h.hi; rw [reb_e] at this; omega) h.frame⟩
    · rw [reb_e] at he
      refine .inr ⟨x593_back hpre hT h R1, ?_⟩
      rw [← he]
      exact apN (eOf (reb m st.data.dmem g)) (Nat.le_of_eq reb_e) h.frame
  have hinv := hg.2 hi
  have hb := hDg.blk
  have hn : 0 < 8 * lenOf (reb m st.data.dmem g) := by rw [e_len hpre hd]; omega
  have e : word st'.data.dmem (slot (reb m st.data.dmem g) g + BitVec.ofNat 64 8) = oP := by
    rcases R2 _ _ hb.lv with h0 | h0
    · obtain ⟨a, -, -⟩ := hinv _ _ h0
      have hz := hb.fresh 0 hn
      rw [BitVec.add_zero] at hz
      have hz' : st.data.dmem.get? (word st'.data.dmem (slot (reb m st.data.dmem g) g + BitVec.ofNat 64 8)) = none :=
        hz
      rw [hz'] at a
      exact absurd a (by decide)
    · exact h0
  rw [e] at hb
  exact regInv_step hinv hkp R1 R2 hn hb.map hb.fresh hb.lv

/-- **The tasks**, their blocks apart, the registry's invariant carried. -/
theorem tasksD (hp : Placed code k) (hR : RoundAll k) (hpre : PreRC m)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) (st : MachineState)
    (h : (∃ g, TH k m g st ∧ ApB m st.data.dmem g) ∨ (X593 k m st ∧ ApB m st.data.dmem (eOf m)))
    (hr : Rg m st.data.dmem) :
    Eventually (stepX) (fun st' => (X593 k m st' ∧ ApB m st'.data.dmem (eOf m)) ∧ Rg m st'.data.dmem) st := by
  rcases h with ⟨g, hT, ha⟩ | hX
  · exact Sym.loop (Q := fun st' => (X593 k m st' ∧ ApB m st'.data.dmem (eOf m)) ∧ Rg m st'.data.dmem)
      (fun n s => ∃ g, (TH k m g s ∧ ApB m s.data.dmem g ∧ Rg m s.data.dmem) ∧ n = eOf m - g)
      (fun _ s ⟨g, ⟨hT, ha, r⟩, hn⟩ =>
        Eventually.mono (taskD hp hR hpre hca hfr htr s hT r ha) fun _ ⟨h', r'⟩ => h'.elim
          (fun ⟨hT', ha'⟩ => .inr ⟨eOf m - (g + 1), by have := hT.hi; have := hT'.hi; omega, g + 1,
            ⟨hT', ha', r'⟩, rfl⟩)
          fun h' => .inl ⟨h', r'⟩)
      ⟨g, ⟨hT, ha, hr⟩, rfl⟩
  · exact .done _ ⟨hX, hr⟩

/-- **`New_call_7`'s contract with the registry's effect and its blocks apart.** -/
theorem specD (hp : Placed code k) (hR : RoundAll k)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost))
    (hfr : Spec (Labels.label "free") FreePre FreePost)
    (htr : Spec (Labels.label trL) Transpose64.Pre Transpose64.Post) :
    Spec (Host.addrOf k) PreRC
      (fun m m' => Post m m' ∧ DispatchAlloc.RegKept m m' ∧ (RegInv m.dmem → RegInv m'.dmem) ∧
        ApB m m'.dmem (eOf m)) := fun m hpre =>
  Eventually.bind (LBN7.entryE hp hpre.toPre) fun s0 ⟨h0, l0⟩ =>
    have r0 : Rg m s0.data.dmem := ⟨fun q _ => l0 q, fun hi => Reg0Alloc.regInv_same hi (fun q => l0 q)
      (h0.elim (fun h => h.cf.kept) fun h => h.1.cf.kept)⟩
    have i0 : (∃ g, TH k m g s0 ∧ ApB m s0.data.dmem g) ∨ (X593 k m s0 ∧ ApB m s0.data.dmem (eOf m)) :=
      h0.elim (fun h => .inl ⟨_, h, fun _ _ h1 h12 h2 => absurd h2 (by omega)⟩)
        fun ⟨h, hn⟩ => .inr ⟨h, fun _ _ h1 h12 h2 => absurd (by omega : sOf m < eOf m) hn⟩
    Eventually.bind (tasksD hp hR hpre hca hfr htr s0 i0 r0) fun s1 ⟨⟨h1, a1⟩, r1⟩ =>
      Eventually.mono (exitRg hp hpre.toPre s1 h1) fun s2 ⟨⟨hpc, hsp, hpost⟩, hd⟩ =>
        ⟨hpc, hsp, hpost, fun q hq => by rw [hd]; exact r1.1 q hq, fun hi => by rw [hd]; exact r1.2 hi,
          by rw [hd]; exact a1⟩

end

end X86.Pilot.LBN7

namespace X86.Pilot

@[expose] public section

/-- **The Keccak permutation's pool task, its blocks apart**: `newCall7Rg`'s contract, also the range's output blocks
pairwise apart. -/
theorem newCall7D [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_7.offset)
      (fun m => NC7Img.PreRI m ∧
        Apart (NC7Inv1.slot m (NC7Inv1.sOf m)) (24 * (NC7Inv1.eOf m - NC7Inv1.sOf m)) (NC7Inv1.clo m) 32)
      (fun m m' => NC7Inv1.Post m m' ∧ DispatchAlloc.RegKept m m' ∧ (Alloc.RegInv m.dmem → Alloc.RegInv m'.dmem) ∧
        LBN7.ApB m m'.dmem (NC7Inv1.eOf m)) :=
  (LBN7.specD (X86.Code.F.New_call_7.placed h) (nc7RoundAll h) hlibc.callocOk hlibc.free (transpose64At h)).pre
    fun _ ⟨hm, hc⟩ => ⟨hm.toOld, hc⟩

end

end X86.Pilot
