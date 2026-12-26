module

public import ProverAsm.Commit.X64.Finish.DropEntry

/-!
# `drop_in_place::<Progress>`: the return

`dpost_of`: a state with the frame popped, memory changed only on the scratch stack, in the outer
memory and where the entry had no data memory, the runtime at `σ` with the blocks `F` freed, is
`DropPost`'s. `dtail_done`: the tail call of `free` on the outer box, from such a state, returns with
`DropPost`.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- Level `j`'s counters' block. -/
abbrev lvl (ups : List (BitVec 64)) (cnt : Nat → Nat) (j : Nat) : BitVec 64 × Nat :=
  (ups.getD j 0, 8 * cnt j)

/-- The blocks freed once `j` levels' counters are: the flags' buffer and those. -/
def freedL (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n j : Nat) :
    List (BitVec 64 × Nat) :=
  (fp, n) :: (List.range j).map (lvl ups cnt)

theorem freedL_succ (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n j : Nat) :
    freedL ups cnt fp n (j + 1) = freedL ups cnt fp n j ++ [lvl ups cnt j] := by
  simp [freedL, List.range_succ]

theorem freedL_zero (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) :
    freedL ups cnt fp n 0 = [(fp, n)] := rfl

theorem freedL_inner {ups : List (BitVec 64)} {cnt : Nat → Nat} {fp : BitVec 64} {n j : Nat}
    (hj : j ≤ ups.length) {f : BitVec 64 × Nat} (hf : f ∈ freedL ups cnt fp n j) :
    f ∈ innerBlocks ups cnt fp n := by
  simp only [freedL, List.mem_cons, List.mem_map, List.mem_range] at hf
  simp only [innerBlocks, levelBlocks, List.mem_append, List.mem_map, List.mem_range,
    List.mem_singleton]
  rcases hf with rfl | ⟨i, hi, rfl⟩
  · exact .inr rfl
  · exact .inl ⟨i, by omega, rfl⟩

theorem freedL_sub {up : BitVec 64} {ups : List (BitVec 64)} {cnt : Nat → Nat} {fp : BitVec 64}
    {n j : Nat} (hj : j ≤ ups.length) {f : BitVec 64 × Nat} (hf : f ∈ freedL ups cnt fp n j) :
    f ∈ dropBlocks up ups cnt fp n :=
  List.mem_cons_of_mem _ (freedL_inner hj hf)

/-- The function's return. -/
def DDone [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (up : BitVec 64) (ups : List (BitVec 64))
    (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropPost rt S σ0 up ups cnt fp n m0 st.data

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {up fp : BitVec 64}
  {ups : List (BitVec 64)} {cnt : Nat → Nat} {n : Nat} {m0 : MachineData}

/-- The runtime's postcondition at a state with the frame popped. -/
theorem drt_of (hpre : DropPre rt S σ0 up ups cnt fp n m0) {σ : RtState} {m1 : MachineData}
    (hsv : SavedRel (RelF σ0 (Xd ups cnt fp n)) m0 m1)
    (hso : SameOutside m0.dmem m1.dmem (fun a =>
      scratch m0 S a ∨ OutF σ0 S 48 m0 (Xd ups cnt fp n) a ∨ Unm m0 a))
    (hrt : RtIn rt σ0 m0 (Xd ups cnt fp n) σ m1) (ht : SameThreads σ0 σ) :
    RtPostFree rt S σ0 σ (InRegions (dropBlocks up ups cnt fp n)) m0 m1 := by
  have hX : ∀ a, Xd ups cnt fp n a → InRegions (dropBlocks up ups cnt fp n) a :=
    fun a ⟨r, hr, h⟩ => ⟨r, List.mem_cons_of_mem _ hr, h⟩
  refine ⟨rtPostFree_saved hsv fun a h => h.elim .inl fun h => .inr (hX a h), hrt.1, hrt.2.1,
    hso.mono fun a h => ?_, fun a h => ?_, hrt.2.2.1, ht⟩
  · rcases h with h | h | h
    · exact .inr (.inl h)
    · rcases out_scratch (dpre_rt hpre) h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (hX a h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt.2.2.2 a h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hX a h))

/-- **`DropPost` at a state with the frame popped.** -/
theorem dpost_of (hpre : DropPre rt S σ0 up ups cnt fp n m0) {σ : RtState} {m1 : MachineData}
    {F : List (BitVec 64 × Nat)} (hsv : SavedRel (RelF σ0 (Xd ups cnt fp n)) m0 m1) (hdf : m1.df = false)
    (hso : SameOutside m0.dmem m1.dmem (fun a =>
      scratch m0 S a ∨ OutF σ0 S 48 m0 (Xd ups cnt fp n) a ∨ Unm m0 a))
    (hrt : RtIn rt σ0 m0 (Xd ups cnt fp n) σ m1) (hl : LiveIn σ0 σ F)
    (hF : ∀ f ∈ F, f ∈ dropBlocks up ups cnt fp n) : DropPost rt S σ0 up ups cnt fp n m0 m1 :=
  ⟨σ, drt_of hpre hsv hso hrt hl.2.2, hdf, hl.1, fun b hb hb2 hap => hl.2.1 b hb hb2 fun f hf => hap f (hF f hf)⟩

/-- **The tail call of `free` on the outer box** returns with `DropPost`. -/
theorem dtail_done (hpre : DropPre rt S σ0 up ups cnt fp n m0) {Sr : Nat} (hfree : FreeSpec rt Sr)
    (hSr : Sr ≤ S) {σ : RtState} {st : MachineState} (hpc : st.pc = Kraken.label! "free")
    (hrsp : rspOf st.data = rspOf m0) (hret : retOf st.data = retOf m0) (hsv : SavedRel (RelF σ0 (Xd ups cnt fp n)) m0 st.data)
    (hdf : st.data.df = false)
    (hso : SameOutside m0.dmem st.data.dmem (fun a =>
      scratch m0 S a ∨ OutF σ0 S 48 m0 (Xd ups cnt fp n) a ∨ Unm m0 a))
    (hrt : RtIn rt σ0 m0 (Xd ups cnt fp n) σ st.data) (hl : LiveIn σ0 σ (freedL ups cnt fp n ups.length))
    (hrdi : reg st.data .rdi = up) (hlen : 0 < ups.length) :
    Eventually (step1 Host.exe) (DDone rt S σ0 up ups cnt fp n m0) st := by
  have hrt0 := dpre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt0
  have hX := fun a h => xd_off (a := a) hpre h
  have hmemU : (up, 16 * ups.length) ∈ dropBlocks up ups cnt fp n := List.mem_cons_self
  obtain ⟨hlive0, hmapU⟩ := dpre_blocks hpre _ hmemU (by simp only; omega)
  have hoffU := (dRs_off hpre (List.mem_cons_of_mem _ hmemU)).1
  have hapU : ∀ f ∈ freedL ups cnt fp n ups.length, 0 < f.2 → Apart up (16 * ups.length) f.1 f.2 := by
    intro f hf _
    have hpw := (dpre_regions hpre).2
    simp only [List.pairwise_cons, dropBlocks] at hpw
    exact hpw.2.1 f (freedL_inner le_rfl hf)
  have hlive : (up, 16 * ups.length) ∈ σ.live := hl.mem hlive0 (by simp only; omega) hapU
  have hsr : ∀ a, scratchRet st.data Sr a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hrsp] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at ha
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
    omega
  have hPc : RtPre rt Sr σ st.data := by
    refine ⟨⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1,
      fun a ha => hrt.not_stack hrt0 hX (hsr a ha), hrt.2.2.1,
      fun l hl i hi ha => hrt0.2.2.2.2.2 l hl i hi (hsr _ ha)⟩
    · have hsr' : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - Sr + i)) := by
        unfold scratchRet InRange
        have hcan : ∀ x y : BitVec 64, x + y - x = y := fun x y => by bv_omega
        rw [hcan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have := hsv.kept.getRt (R := fun a => σ0.own a ∨ Xd ups cnt fp n a)
        (fun h => h.elim (stack_ok hrt0 hsr').2 fun h => hX _ h hsr') (hrt0.1.2.2 (S - Sr + i) (by omega))
      have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - Sr + i) =
          rspOf st.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [hrsp, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
          toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
        omega
      rwa [he] at this
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  have hoffR : ∀ i < 16 * ups.length, ¬scratchRet d Sr (up + BitVec.ofNat 64 i) := fun i hi h => by
    have h1 := hoffU.1
    have h2 := hoffU.2
    have hr : rspOf d = rspOf m0 := hrsp
    unfold NoWrap at h1
    unfold Apart at h2
    dsimp only at h1 h2
    unfold scratchRet at h
    rw [hr, inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega),
      toNat_add_ofNat _ _ (by omega)] at h
    rw [toNat_sub_ofNat hS0] at h2
    omega
  refine Eventually.mono (hfree σ (16 * ups.length) d
    ⟨⟨hPc, .inr ⟨hrdi ▸ hlive, hrdi ▸ (show Mapped d.dmem up (16 * ups.length) from fun i hi => (hrt.2.1.2.2 _ hlive).1 i hi), hrdi ▸ ⟨hoffU.1, hoffR⟩⟩⟩, hdf⟩) fun st' h => ?_
  obtain ⟨hpc', hrsp', ⟨σ', hal⟩, hdf'⟩ := h
  rw [hrdi] at hal
  have hpost : RtPostFree rt Sr σ σ' (InRange up (16 * ups.length)) d st'.data ∧
      LiveIn σ0 σ' (freedL ups cnt fp n ups.length ++ [(up, 16 * ups.length)]) := by
    rcases hal with ⟨-, hp1, hl1⟩ | ⟨-, hp1, hl1⟩
    · exact ⟨(hp1.mono_rt fun _ h => h.elim).toFree, hl.same hl1 hp1.2.2.2.2.2.2 _⟩
    · exact ⟨hp1, hl.erase (by simp only; omega) hl1 hp1.2.2.2.2.2.2⟩
  refine ⟨hpc'.trans hret, by rw [hrsp', hrsp], σ',
    RtPostFree.trans_rt (drt_of hpre hsv hso hrt hl.2.2) hpost.1 hrsp hSr (fun a h => ⟨_, hmemU, h⟩) hS0, hdf',
    fun b hb => hpost.2.1 b hb, fun b hb hb2 hap => hpost.2.2.1 b hb hb2 fun f hf hf2 => ?_⟩
  simp only [List.mem_append, List.mem_singleton] at hf
  rcases hf with hf | rfl
  · exact hap f (freedL_sub le_rfl hf) hf2
  · exact hap _ hmemU hf2

end

end

end ProverAsm.Commit.X64.Finish
