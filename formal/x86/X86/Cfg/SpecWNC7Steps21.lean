module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps21
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps21`

`t44` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps21

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The task's end**: slot `g` written, the next task's head or the exit. -/
theorem t44W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP oP : BitVec 64}
    (st : MachineState) (hF : F44 k m g sP uP oP st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => TH k m (g + 1) st' ∨ X593 k m st') st := by
  have hP := hpre.toPre
  have pf := hF.pf
  have hcf := hF.cf
  have hkm := hcf.kept
  have h1 := pf.lo
  have h2 := pf.hi
  obtain ⟨hmG, hnG⟩ := mapG hP hkm
  obtain ⟨-, hsn, hsa, hsm0⟩ := slot_facts hP h1 h2
  have hsm := hsm0.of_kept hkm
  unfold NoWrap at hnG hsn
  unfold Apart at hsa
  have hal : outP m + BitVec.ofNat 64 (3 * g) * BitVec.ofNat 64 8 = slot m g := by
    unfold slot
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  let E := Env.ofMachine st.data [(G m, 41720), (slot m g, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have l120 : E.load 0 120 8 = outP m :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG, wsE]))
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 (lenOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l24 : E.load 0 24 8 = oP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l160 : E.load 0 160 8 = BitVec.ofNat 64 (g + 1) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  have l152 : E.load 0 152 8 = reg m .rdx :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG, wsE]))
  have l168 : E.load 0 168 8 = BitVec.ofNat 64 (4096 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG]))
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (102400 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG]))
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := hF.rbx
  have hm : Match E SO st.data := by match_auto using [SO] [hF.rsp, l120, hbx, hal]
  ok_split yG_0 with ax bx cx dx sp k1 k2 w104 w56 w48 s0 s8 s16 ww rg
  have hcfE : CallFrame m (G m) (wsE m) st.data :=
    cf_sub hcf fun p hp => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
  have he : eOf m < 2 ^ 64 := (reg m .rdx).isLt
  walk_leavesWX hp yG hwf
    (cov2 yG yG_w rfl rfl (covG7 hP) (covSlot7 hP h1 h2)) hF.pc hm [] as st1 hm1 hc1 hpc1
  all_goals
    have hX : ∀ q, (∃ p ∈ [((0 : Nat), (48 : Nat), (64 : Nat)), (0, 104, 112), (1, 0, 24)], ∃ b sz,
        E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
        InRange (WB m) (WIN + 41712) q ∨ InRange (slot m g) 24 q := fun q ⟨p, hp, b, sz, hb, hb1, hb2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      all_goals simp +zetaDelta only [Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      all_goals obtain ⟨rfl, rfl⟩ := hb
      · exact .inl (fr_in0 hP (lo := 48) (n := 64) ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          (by rw [toNat_add_ofNat _ _ (by omega)]; dsimp only at hb1 hb2; omega)) (by decide))
      · exact .inl (fr_in0 hP (lo := 104) (n := 8) ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
          (by rw [toNat_add_ofNat _ _ (by omega)]; dsimp only at hb1 hb2; omega)) (by decide))
      · exact .inr ((inRange_iff (by omega)).mpr (by dsimp only at hb1 hb2; omega))
    have hf1 := hm1.sameOutside_within hwf ww
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hreg : ∀ i < size, ¬(∃ p ∈ [((0 : Nat), (48 : Nat), (64 : Nat)), (0, 104, 112), (1, 0, 24)], ∃ b sz,
        E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ (base + BitVec.ofNat 64 i).toNat ∧
        (base + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2) := fun i hi h => by
      rcases hX _ h with h | h
      · exact not_inRange_of_apart hP.fR.symm base_nw hP.fNw hi (h.mono (by omega))
      · exact not_inRange_of_apart hP.oR.symm base_nw hP.oNw hi
          ((slot_in hP h1 h2 h).mono (Nat.mul_le_mul_left _ (by omega)))
    have hl1 := MallocKit.live_eq hf1 hreg
    have hw0 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yG.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hw1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (slot m g + BitVec.ofNat 64 o) =
        (loadSym yG.S0.mem 1 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
    have hcfE1 : CallFrame m (G m) (wsE m) st1.data :=
      CallFrame.walkA hcfE hm1 hwf ww (r := 0) rfl rfl ⟨.inl rfl, .inl rfl, .inr (Or.symm hsa), trivial⟩
    have hoX : ∀ i < 8 * lenOf m, ¬(∃ p ∈ [((0 : Nat), (48 : Nat), (64 : Nat)), (0, 104, 112), (1, 0, 24)], ∃ b sz,
        E.regions[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ (oP + BitVec.ofNat 64 i).toNat ∧
        (oP + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2) := fun i hi h => by
      rcases hX _ h with h | h
      · exact blk_out hP pf.oB hi (.inl h)
      · have := mapped_in hP.oMap ((slot_in hP h1 h2 h).mono (Nat.mul_le_mul_left _ (by omega)))
        rw [pf.oB.fresh i hi] at this
        exact absurd this (by decide)
    have hp8 : word st1.data.dmem (slot m g + BitVec.ofNat 64 8) = oP := by rw [hw1 8 (by decide), s8]; exact l24
    have hD : ∀ g', sOf m ≤ g' → g' < g + 1 → Done m g' st1.data.dmem := fun g' hg1 hg2 => by
      rcases Nat.lt_or_ge g' g with hlt | hge
      · exact Done.slotW hP hkm (pf.done g' hg1 hlt) hg1 hlt h2 hf1 hX hk1 hl1
      obtain rfl : g' = g := by omega
      refine ⟨?_, ?_, ?_, fun j hj => ?_⟩
      · have := hw1 0 (by decide)
        rw [BitVec.add_zero] at this
        rw [this, s0]
        exact l32
      · rw [hw1 16 (by decide), s16]
        exact l32
      · rw [hp8]
        exact Blk.so pf.oB hf1 hoX (hl1 oP)
      · rw [hp8, ← pf.out j hj]
        exact hf1.word fun i hi h => hoX (8 * j + i) (by omega)
          (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
    have hfr : SameOutside m.dmem st1.data.dmem (XT m (g + 1)) := by
      refine (pf.frame.trans hf1).mono fun q hq => ?_
      rcases hq with (hq | hq | hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl (hq.mono (Nat.mul_le_mul_left _ (by omega))))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr hq))
      · rcases hX q hq with h | h
        · exact .inl h
        · exact .inr (.inl (slot_in hP h1 h2 h))
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [hF.rsp]
    first
    | (have hc := NC7Conds.eq_t hc1.1
       have hge : g + 1 = eOf m := by
         have h3 := congrArg BitVec.toNat hc
         rw [show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl,
           show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, l160, l152, BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega)] at h3
         exact h3
       refine .done _ (.inr ⟨hpc1, cf_sub hcfE1 fun p hp => List.mem_append_left _ hp, hsp1, fun g' hg1 hg2 =>
         hD g' hg1 (by omega), hge ▸ hfr⟩))
    | (have hc := NC7Conds.eq_f hc1.1
       have hne : g + 1 ≠ eOf m := fun h => hc (by
         rw [show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl,
           show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl, l160, l152]
         apply BitVec.eq_of_toNat_eq
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
         exact h)
       refine .done _ (.inl ⟨hpc1, by omega, by omega, ⟨fun p hp => ?_, hcfE1.df, hcfE1.kept⟩, hsp1, ?_, hD, hfr⟩)
       · simp only [wsG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
         rcases hp with hp | rfl | rfl | rfl
         · exact hcfE1.words p hp
         · rw [hw0 48 (by decide), w48]
           exact l160
         · rw [hw0 56 (by decide), w56]
           val_auto [l56]
         · rw [hw0 104 (by decide), w104]
           val_auto [l104]
       · show st1.data.regs.get64 .rbx = _
         reg_auto [l168])

end

end X86.Pilot.NC7Steps21

end
