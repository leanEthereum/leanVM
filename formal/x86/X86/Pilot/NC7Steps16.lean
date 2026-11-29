module

public import X86.Pilot.NC7Steps15
public import X86.Pilot.NC7Inv2
public import X86.Pilot.NC7Facts3

/-!
# `New_call_7`: past the output's `calloc` to the round head

At 285 (`A285`): the output's block `oP` at RAX, zero, apart from the other blocks; its length and the last round in
frame words 32 and 64. Then `g + 1`, the output's pointer and the state's offsets to the frame, to the round head 314
with round 0 (`o285`, `H314`).
-/

namespace X86.Pilot.NC7Steps16

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Facts3

@[expose] public section

variable [Host] [AllocModel]

/-- The frame's words past the output's `calloc`: its length and the last round. -/
def ws285 (m : MachineData) (g : Nat) (sP uP : BitVec 64) : List (Nat × BitVec 64) :=
  wsB m g sP uP ++ [(32, BitVec.ofNat 64 (lenOf m)), (64, BitVec.ofNat 64 (if keepOf m then 24 else 24 - depthOf m))]

/-- **After the output's `calloc`** (285): its block at RAX, zero; θ's registers set; the state loaded. -/
structure A285 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 285)
  tf : TF m g sP uP (ws285 m g sP uP) st.data
  oB : Blk m st.data.dmem oP (8 * lenOf m)
  oZ : ∀ i < 8 * lenOf m, st.data.dmem.get? (oP + BitVec.ofNat 64 i) = some 0
  os : Apart oP (8 * lenOf m) sP 102400
  ou : Apart oP (8 * lenOf m) uP 102400
  oD : ∀ g', sOf m ≤ g' → g' < g →
    Apart oP (8 * lenOf m) (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)
  rax : reg st.data .rax = oP
  rbx : reg st.data .rbx = 0
  r12 : reg st.data .r12 = sP
  r15 : reg st.data .r15 = BitVec.ofNat 64 NC7Inv2.mag5
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 21216
  st0 : Loaded m g sP 25 0 st.data.dmem

omit [Host] [AllocModel] in
theorem atOf_zero {m : MachineData} (hd : 1 ≤ depthOf m) : atOf m 0 = 0 := by
  unfold atOf
  split
  · rfl
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]

omit [Host] [AllocModel] in
theorem wrOf_zero {m : MachineData} (hd : 1 ≤ depthOf m) : wrOf m 0 = 0 := by
  unfold wrOf
  split
  · rfl
  · exact atOf_zero hd

/-- **285 to the round head** (314, round 0). -/
theorem o285 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP oP : BitVec 64}
    (st : MachineState) (hA : A285 k m g sP uP oP st) :
    Eventually (step1 Host.exe) (H314 k m g sP uP oP 0) st := by
  have hP := hpre.toPre
  have hcf := hA.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hne : reg st.data .rax ≠ 0 := by rw [hA.rax]; exact hA.oB.ne
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.tf.rsp]
  have l48 : E.load 0 48 8 = BitVec.ofNat 64 g :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [ws285, wsB, wsG]))
  walk_leaves hp yO2 hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  all_goals try (exfalso
                 have h0 := NC7Conds.zero_t hc1.1
                 simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h0
                 exact hne (BitVec.eq_of_toNat_eq (y := 0) h0))
  ok_split yO2_1 with ax sp r10 r14 k1 k2 l176 l88 l160 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (184 - 24)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 24) (hi := 184) rfl (by unfold NoWrap; omega)
      (by decide)
  have hX : ∀ q, InRange (G m + BitVec.ofNat 64 24) (184 - 24) q → InRange (WB m) (WIN + 41712) q :=
    fun q h => fr_in0 hP h (by decide)
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yO2.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf0 : CallFrame m (G m) (ws285 m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
  have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by
    refine ⟨fun p hp => ?_, hcf0.df, hcf0.kept⟩
    simp only [wsR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcf0.words p (List.mem_append_left _ hp)
    · rw [hw1 24 (by decide), l24]
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
      exact hA.rax
    · exact hcf0.word_at (by simp [ws285])
    · exact hcf0.word_at (by simp [ws285])
    · rw [hw1 160 (by decide), l160]
      val_auto [l48]
    · rw [hw1 88 (by decide), l88]
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .r12 = sP from hA.r12]
    · rw [hw1 176 (by decide), l176]
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .r12 = sP from hA.r12]
  have htf := TF.step hP hA.tf hcf1 (by reg_auto [hA.tf.rsp]) hf1 (fun q h => .inl (hX q h)) hk1
    (notIn_fr2 hP (by decide) (by decide) (by decide))
  have hlp := len_pos hP
  have hoA := blk_apart hP hA.oB (by omega)
  have hoX : ∀ i < 8 * lenOf m, ¬InRange (G m + BitVec.ofNat 64 24) (184 - 24) (oP + BitVec.ofNat 64 i) :=
    fun i hi h => not_inRange_of_apart hoA hA.oB.nw hP.fNw hi ((hX _ h).mono (by omega))
  have hl := MallocKit.live_eq hf1 (reg_notG hP (by decide))
  have hL := Loaded.keep hP hA.tf.sB hA.st0 hf1 hX
  refine .done _ ⟨hpc1, ⟨htf, ⟨hA.oB.ne, hA.oB.nw, hA.oB.map.of_kept hk1, hA.oB.rg, hA.oB.fresh,
    (hl oP).trans hA.oB.lv⟩, hA.os, hA.ou, fun g' h1 h2 => ?_⟩, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · rw [slot_word hP hcf.kept h1 (by have := hA.tf.hi; omega) hf1 (fun q h => .inl (hX q h)) (by decide)]
    exact hA.oD g' h1 h2
  · show st1.data.regs.get64 .r10 = _
    reg_auto []
  · rw [atOf_zero hP.d1]
    show st1.data.regs.get64 .r14 = _
    reg_auto []
  · show st1.data.regs.get64 .r12 = _
    reg_auto [hA.r12]
  · show st1.data.regs.get64 .rbx = _
    reg_auto [hA.rbx]
  · show st1.data.regs.get64 .r15 = _
    reg_auto [hA.r15]
  · show st1.data.regs.get64 .rbp = _
    reg_auto [hA.rbp]
  · rw [hL j hj]
    split
    · rfl
    · next h => exact absurd (.inl (by omega)) h
  · rw [wrOf_zero hP.d1]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    refine word_zero ((hA.oB.map.of_kept hk1).shift (by omega)) fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hf1 _ (hoX _ (by omega))]
    exact hA.oZ _ (by omega)

end

end X86.Pilot.NC7Steps16
