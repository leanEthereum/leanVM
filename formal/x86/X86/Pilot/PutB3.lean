module

public import X86.Pilot.PutB2

/-!
# `Mem::put`: the work list's first element

`stepB28`: `w28` from `A28`: the work list `[cell]` in the new block, its header in the frame, to the outer loop's
head (`H36`). `buf_fr`: the work list's block is apart from the frame.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel]

/-- **The work list's block is apart from the frame.** -/
theorem buf_fr {m : MachineData} (hpre : Pre m) {d : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) : Apart P (cap * 4) (F m) 120 :=
  frold_apart hM.pold hM.pnw (by have := hM.c1; omega) (by decide) (fr_map hpre).1 (fr_map hpre).2
    fun q hq hin => by
      obtain ⟨hk, he⟩ := inRange_eq hin
      rw [← he] at hq
      exact win_notMemQ hpre (fr_win hpre hk) hq

variable [XHostV]

theorem stepB28 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hA : A28 k m st) : Eventually (stepX) (fun s => ∃ f, H36 k m s f) st := by
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hA.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  have hM := hA.mm
  have aBF := buf_fr hpre hM
  have hBm : Mapped st.data.dmem (reg st.data .rax) 4 := hM.pmap
  have hBn : NoWrap (reg st.data .rax) 4 := hM.pnw
  unfold Apart at aBF
  let E := Env.ofMachine st.data [(F m, 120), (reg st.data .rax, 4)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩, ⟨hBm, hBn⟩] [aBF]
  have hm : Match E S28 st.data := by match_with using [S28] [hA.rsp, hA.r12] []
  ok_split w28_ok with k0 sp0 r120 mem0 rg0 k1 ax1 bx1 bp1 sp1 r121 l24 l16 l1 ww1 rg1
  walk_open hp w28 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq, BinOp.apply, BitVec.and_self] at h
    exact absurd h hA.nz
  · obtain ⟨g1, g2, g3, g4⟩ := geo hpre
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((F m).toNat + 16 ≤ q.toNat ∧ q.toNat < (F m).toNat + 32) ∨ InRange (reg st.data .rax) 4 q :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp only [E, Env.ofMachine_regions] at hb <;> cases hb <;>
          dsimp only at h1 h2
        · exact .inl ⟨h1, h2⟩
        · right; unfold NoWrap at hBn; rw [X86.Sym.inRange_iff hBn]; omega
    have hFq : ∀ t, t < 120 → (F m + BitVec.ofNat 64 t).toNat = (F m).toNat + t := fun t ht =>
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht])
    have hnot : ∀ t, (t < 16 ∨ 32 ≤ t) → t < 120 →
        ¬(((F m).toNat + 16 ≤ (F m + BitVec.ofNat 64 t).toNat ∧
        (F m + BitVec.ofNat 64 t).toNat < (F m).toNat + 32) ∨
        InRange (reg st.data .rax) 4 (F m + BitVec.ofNat 64 t)) := fun t ht ht' h => by
      rcases h with h | h
      · rw [hFq t ht'] at h; omega
      · unfold NoWrap at hBn
        rw [X86.Sym.inRange_iff hBn, hFq t ht'] at h
        unfold NoWrap at mFn
        omega
    have hfW : SameOutside st.data.dmem st1.data.dmem fun q =>
        Win m q ∨ ∃ i < 1 * 4, q = reg st.data .rax + BitVec.ofNat 64 i := hf1.mono fun q h => by
      rcases h with h | h
      · exact .inl (win_of hpre (by omega_only [h, g2, g3]) (by omega_only [h, g2, g3]))
      · obtain ⟨hk', he⟩ := inRange_eq h
        exact .inr ⟨_, hk', he.symm⟩
    have hM1 := Mm.keepWB hpre hM hfW (fun q h => h) hk1 (Nat.le_refl 1)
      (by have := lc_le (memOf st.data.dmem (MOf m)); omega)
    have hw1 : ∀ o, o + 8 ≤ 120 →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym w28.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 120) (by rw [rg1]; rfl) rfl ho
    have hwk : ∀ t, (t + 8 ≤ 16 ∨ 32 ≤ t) → t + 8 ≤ 120 →
        word st1.data.dmem (F m + BitVec.ofNat 64 t) = word st.data.dmem (F m + BitVec.ofNat 64 t) :=
      fun t ht ht' => hf1.word fun i hi h => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        exact hnot (t + i) (by omega) (by omega) h
    have hc1 : u32 st1.data.dmem (at' (reg st.data .rax) (4 * 0)) = cOf m := by
      have h := Store.match_wordN hm1 hwf (r := 1) (o := 0) (w := 4) (sz := 4) (by rw [rg1]; rfl) rfl
        (by decide) (by decide)
      rw [l1] at h
      unfold u32 at'
      rw [show 4 * 0 = 0 from rfl, h]
      show (UnOp.apply .trunc .W32 (st.data.regs.get64 .rbp)).toNat = _
      rw [Store.trunc32, show st.data.regs.get64 .rbp = _ from hA.rbp, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := hpre.c32
      omega
    have htd : todoL st1.data.dmem (reg st.data .rax) 1 = [cOf m] := by
      rw [todoL_succ, hc1]; rfl
    refine .done _ ⟨(memOf st.data.dmem (MOf m)).ned + 1, hpc1, reg st.data .rax, 1, 1,
      memOf st.data.dmem (MOf m), ⟨by reg_fast [] [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hA.cf.words.keep hf1
        fun p hp j hj => ?_, hm1.df.trans hA.cf.df, fun q hq hs => hk1 q (hA.cf.kept q hq hs)⟩⟩, hM1,
      Nat.le_refl 1, by rw [htd]; exact hA.R.symm⟩
    · exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hA.r15
    · exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hA.r14
    · show st1.data.regs.get64 _ = _; rw [reg_of hm1 bx1]; rfl
    · show st1.data.regs.get64 _ = _; rw [reg_of hm1 bp1]; rfl
    · rw [hwk 40 (.inr (by decide)) (by decide)]; exact hA.vhi
    · rw [hw1 16 (by decide), l16]; rfl
    · rw [hw1 24 (by decide), l24]; rfl
    · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hnot _ (.inr (by omega)) (by omega)

end

end X86.Pilot.Put
