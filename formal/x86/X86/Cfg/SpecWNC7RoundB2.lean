module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7RoundB2
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Round5
public import X86.Cfg.SpecWNC7Round7
public import X86.Cfg.SpecWNC7Round8
public import X86.Cfg.SpecWNC7Round9
public import X86.Cfg.SpecWNC7RoundB1
public import X86.Cfg.SpecWNC7Spec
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
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7RoundB2`

`u551`, `u556` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7RoundB2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Facts3 X86.Pilot.NC7Round1 X86.Pilot.NC7Round2
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **551**: lane `l`'s head, block 0 next. -/
theorem u551W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l : Nat} (st : MachineState) (hU : U551 k m g sP uP oP r l st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (U556 k m g sP uP oP r l 0) st := by
  have hP := hpre.toPre
  have hrf := hU.uf.rf
  have htf := hrf.tf
  obtain ⟨hmG, hnG⟩ := mapG hP htf.cf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  walk_leavesWX hp yU1 hwf
    (allWithin_box yU1 yU1_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hU.pc hm [] as
        st1 hm1 hc1 hpc1
  ok_split yU1_0 with bx sp r13 r15 ka kb mm rg
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
  have huf := hU.uf
  refine .done _ ⟨hpc1, ⟨RF.of_eq hrf hd1 hm1.df (by rw [hsp1, htf.rsp]), huf.rl, huf.nk, huf.dv,
    by rw [hd1]; exact huf.w80, by rw [hd1]; exact huf.w96, ?_, by rw [hd1]; exact huf.sat, ?_⟩, hU.l25, by decide,
    ?_, ?_, ?_, ?_, ?_⟩
  · show st1.data.regs.get64 .rbp = _
    rw [reg_all hm1 ka (by simp)]
    exact huf.rbp
  · rw [hd1, Nat.mul_zero, Nat.add_zero]
    exact huf.out
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r13]
    exact add1_val hU.r13
  · show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 r15]
    rfl
  · show st1.data.regs.get64 .r12 = _
    rw [reg_all hm1 kb (by simp)]
    exact hU.r12
  · show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx, Nat.mul_zero, Nat.add_zero]
    exact hU.r12
  · show st1.data.regs.get64 .r14 = _
    rw [reg_all hm1 kb (by simp), Nat.mul_zero, Nat.add_zero]
    exact hU.r14

/-- **556 to 567**: the column copied to the rows, then `transpose64`. -/
theorem u556W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre Transpose64.Wt Transpose64.Post) {g : Nat} {sP
        uP oP : BitVec 64}
    {r l w : Nat} (st : MachineState) (hU : U556 k m g sP uP oP r l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (U567 k m g sP uP oP r l w) st := by
  have hP := hpre.toPre
  have huf := hU.uf
  have hrf := huf.rf
  have htf := hrf.tf
  have hcf := htf.cf
  have hl := hU.l25
  have hw := hU.w8
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := htf.sB
  have hsG := s_frame hP hsB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * l + 8 * w)) 4040 := hsB.map.shift (by omega)
  let E := Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0)
    (Host.addrOf (k + 567)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SCol .rbx) st.data := by match_auto using [SCol] [htf.rsp, hU.rbx]
  walk_leavesWX hp yU2 hwf
    (allWithin_box yU2 yU2_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hU.pc hm [] as
        st1 hm1 hc1 hpc1
  ok_split yU2_0 with ax cxW di sp ka kb ra hrw ww rg
  have hfX := X86.Match.sameOutside_lim hm1 hwf ww (r := 0) (b := G m) (sz := 41720) rfl
    (by unfold NoWrap; omega) (by decide)
  have hX1 : ∀ q, (∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 184, 696)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) → InRange (WB m) (WIN + 41712) q := by
    rintro q ⟨p, hp, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fr_in0 hP h (by decide)
    · exact fr_in0 hP h (by decide)
  have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data :=
    CallFrame.walkA hcf hm1 hwf ww (r := 0) rfl rfl ⟨.inl rfl, .inl rfl, trivial⟩
  have hsp1 : rspOf st1.data = G m := by reg_auto []
  have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 184 := by
    show st1.data.regs.get64 .rdi = _
    reg_auto []
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m g) :=
    (htf.frame.trans hfX).mono fun q h => h.elim id fun h => .inl (hX1 q h)
  -- The rows before the call: the state's column.
  have hrows : ∀ z < 64, word st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * z)) =
      stateAt (inpOf m) g r (8 * (64 * l + z) + w) := fun z hz => by
    rw [hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl (by omega)]
    have hv := List.all_eq_true.mp hrw z (List.mem_range.mpr hz)
    simp only [beq_iff_eq] at hv
    rw [hv]
    show E.load 1 (0 + 64 * z) 8 = _
    rw [load_eq (r := 1) rfl hmC (by omega), add_off3 sP (show 4096 * l + 8 * w + (0 + 64 * z) =
      0 + 8 * (8 * (64 * l + z) + w) by omega), BitVec.add_zero]
    exact huf.sat _ (by omega)
  have hB1 : Transpose64.B st1.data = G m - BitVec.ofNat 64 96 := by unfold Transpose64.B; rw [hsp1]
  have ha1 : Transpose64.aOf st1.data = G m + BitVec.ofNat 64 184 := hdi1
  refine CallFrame.stepWX (env := E) hcf1 hpc1 htr (tr_pre hP (Nat.le_of_lt htf.hi) hcf1.kept hfr1 hdi1 hsp1)
      (trWin7 hP hdi1 hsp1)
    (X := fun p => InRange (Transpose64.aOf st1.data) 512 p ∨ InRange (Transpose64.B st1.data) 96 p)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs => .done _ ?_
  · intro p hp j hj h
    rw [ha1, hB1] at h
    rcases h with h | h
    · exact ws_off hP (wsR_rows m g sP uP oP) (o := 184) (n := 512) (by decide) (by decide) (by decide) p hp j hj h
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
      exact below_notIn hP (by have := hws p hp; omega) h
  have hfc := hq.2.1
  rw [ha1, hB1] at hfc
  have hf2 := hfX.trans hfc
  have hX2 : ∀ q, ((∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 184, 696)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) ∨
      (InRange (G m + BitVec.ofNat 64 184) 512 q ∨ InRange (G m - BitVec.ofNat 64 96) 96 q)) →
      InRange (WB m) (WIN + 41712) q := fun q h => h.elim (hX1 q) fun h => h.elim
        (fun h => fr_in0 hP h (by decide)) (below_in hP)
  have hk2 : Kept st.data.dmem st2.data.dmem := (hm1.kept hwf).trans hq.2.2.2.1
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have h23 : ¬((∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 184, 696)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) (G m + BitVec.ofNat 64 23)) ∨
      (InRange (G m + BitVec.ofNat 64 184) 512 (G m + BitVec.ofNat 64 23) ∨
        InRange (G m - BitVec.ofNat 64 96) 96 (G m + BitVec.ofNat 64 23))) := by
    rintro (⟨p, hp, h⟩ | h | h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact notIn_fr2 hP (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
    · exact below_notIn hP (by decide) h
  have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 184 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h8 ho =>
    hf2.word fun i hi h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with ⟨p, hp, h⟩ | h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> (dsimp only at h; exact notIn_fr2 hP (by omega) (by decide) (by omega) h)
      · exact notIn_fr2 hP (by omega) (by decide) (by omega) h
      · exact below_notIn hP (by omega) h
  have hrg : ∀ q, calleeSaved q = true → q ≠ .rax → q ≠ .rcx → q ≠ .rdi → q ≠ .rsp →
      st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq h1 h2 h3 h4 => by
    rw [hcs q hq]
    cases q <;> first | (refine reg_all hm1 ka ?_; simp; done) | (refine reg_all hm1 kb ?_; simp; done) |
      (exfalso; revert hq; decide) | (exfalso; exact h1 rfl) | (exfalso; exact h2 rfl) | (exfalso; exact h3 rfl) |
      (exfalso; exact h4 rfl)
  refine ⟨hpc2, ⟨RF.step hP hrf hcf2 hsp2' hf2 (fun q h => .inl (hX2 q h)) hk2 h23, huf.rl, huf.nk, huf.dv,
    (hfw 80 (by decide) (by decide)).trans huf.w80, (hfw 96 (by decide) (by decide)).trans huf.w96,
    (hrg .rbp rfl (by decide) (by decide) (by decide) (by decide)).trans huf.rbp,
    SAt.keepF hP hsB huf.sat hf2 hX2, OutAt.keepF hP hrf.oB huf.out hf2 hX2⟩, hl, hw, ?_, ?_, ?_, ?_, ?_,
    fun z hz => ?_⟩
  · exact (hrg .r13 rfl (by decide) (by decide) (by decide) (by decide)).trans hU.r13
  · exact (hrg .r15 rfl (by decide) (by decide) (by decide) (by decide)).trans hU.r15
  · exact (hrg .r12 rfl (by decide) (by decide) (by decide) (by decide)).trans hU.r12
  · exact (hrg .rbx rfl (by decide) (by decide) (by decide) (by decide)).trans hU.rbx
  · exact (hrg .r14 rfl (by decide) (by decide) (by decide) (by decide)).trans hU.r14
  · have ht := hq.1 z hz
    rw [ha1, ← add_off2 (G m) rfl] at ht
    rw [ht]
    unfold tr
    congr 2
    unfold Transpose64.words
    refine List.map_congr_left fun i hi => ?_
    rw [ha1, ← add_off2 (G m) rfl]
    exact hrows i (List.mem_range.mp hi)

end

end X86.Pilot.NC7RoundB2

end
