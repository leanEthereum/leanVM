module

public import X86.Pilot.NC35TurnPatT5
public import X86.Pilot.MbuFrame
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, `dot_block`'s call

From `dot_block`'s turn `j` (349, `step349`): the accumulators spilled, `pi`'s eight elements copied to frame 3744,
`words`' eight in YMM0 and YMM1, `mul_base_unreduced` (its contract `MbuFrame.PostS`) into frame 1696, to 371 (`M371`):
the spills the sums over the turns before `j`, frame 1696 turn `j`'s products.
-/

namespace X86.Pilot.NC35TurnPatT6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35TurnPatT3 X86.Pilot.NC35TurnPatT5

@[expose] public section

/-- `mul_base_unreduced`'s label. -/
def mbuL : Label := X86.Code.F.Mul_base_unreduced.sym

section
variable [AllocModel]

/-- A walk's writes below `G m` or in frame windows (decided). -/
theorem fr_win2 {m : MachineData} (hpre : Pre m) {lim3 : List (Nat × Nat × Nat)} {lim : List (Nat × Nat)}
    (hd : lim3.all (fun q => decide (q.2.2 ≤ 32) || lim.any fun w => decide (w.1 + 32 ≤ q.2.1) &&
      decide (q.2.2 ≤ w.2 + 32) && decide (w.2 ≤ 5888)) = true) {q : BitVec 64}
    (h : ∃ p ∈ lim3, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) :
    ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∧ ((∃ w ∈ lim, (G m).toNat + w.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  obtain ⟨p, hp, a, b⟩ := h
  have hp' := List.all_eq_true.mp hd p hp
  rw [Bool.or_eq_true] at hp'
  rcases hp' with c | c
  · simp only [decide_eq_true_eq] at c
    exact ⟨⟨by omega_only [a, f1], by omega_only [b, c, f0, g3, g4]⟩, .inr (.inl (by omega_only [b, c, f0, g3]))⟩
  · obtain ⟨w, hw, hw'⟩ := List.any_eq_true.mp c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
    exact ⟨⟨by omega_only [a, f1], by omega_only [b, hw', f0, g3, g4]⟩,
      .inl ⟨w, hw, by omega_only [a, hw', f0, g3], by omega_only [b, hw', f0, g3]⟩⟩

end

section
variable [XHost] [AllocModel]

/-- **After `mul_base_unreduced`** (371) in `dot_block`'s turn `j`. Region offsets (from `F m`): the spills at `spO u`,
the products at 1728. -/
structure M371 (k : Nat) (m : MachineData) (t h : Nat) (d0 : DataMem) (A : Alc) (p j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 371)
  pk : PK m t h d0 A p st
  w184 : fwd m st.data.dmem 184 = BitVec.ofNat 64 (qi m t h p)
  w400 : fwd m st.data.dmem 400 = pat m (p + 1)
  act : active m p h = true
  dot : (sm m t h && active m p (h - 1)) = false
  r13 : st.data.regs.get64 .r13 = pat m p
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1696
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 3744
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * j)
  lt : j < 8
  sp : ∀ u < 8, ∀ L < 4, word st.data.dmem (F m + BitVec.ofNat 64 (spO u + 8 * L)) = dA m t h p j (4 * u + L)
  out : ∀ u < 8, ∀ L < 4, word st.data.dmem (F m + BitVec.ofNat 64 (1728 + 32 * u + 8 * L)) =
    oW m t h p j (4 * u + L)

end

/-- The factors `mul_base_unreduced` reads: `words`' elements `8 j ..` (YMM0, YMM1 from frame `1184 + RBX`). -/
theorem fac349 [Labels] {E : Env} {d : MachineData} {w : Nat → BitVec 64}
    (h0 : d.zmms.get512 .mm0 = (VSym.lanes4 (.loadx 0 1216 (.reg .rbx) 8) (.loadx 0 1224 (.reg .rbx) 8)
      (.loadx 0 1232 (.reg .rbx) 8) (.loadx 0 1240 (.reg .rbx) 8)).eval E)
    (h1 : d.zmms.get512 .mm1 = (VSym.lanes4 (.loadx 0 1248 (.reg .rbx) 8) (.loadx 0 1256 (.reg .rbx) 8)
      (.loadx 0 1264 (.reg .rbx) 8) (.loadx 0 1272 (.reg .rbx) 8)).eval E)
    (hl : ∀ e < 8, E.load 0 (1216 + 8 * e + (E.regs .rbx).toNat) 8 = w e) :
    ∀ e < 8, MulBaseUnreduced.factor d e = w e := by
  intro e he
  unfold MulBaseUnreduced.factor
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  all_goals simp only [h0, h1, Nat.reduceLT, ↓reduceIte, Nat.reduceMod, VSym.eval, Sym.eval,
    BitVec.zeroExtend_eq_setWidth]
  all_goals lane_simp
  · exact hl 0 (by decide)
  · exact hl 1 (by decide)
  · exact hl 2 (by decide)
  · exact hl 3 (by decide)
  · exact hl 4 (by decide)
  · exact hl 5 (by decide)
  · exact hl 6 (by decide)
  · exact hl 7 (by decide)

theorem word_of_li {d : DataMem} {a x : BitVec 64} (h : Mem.loadInt d a 8 = some (x.toNat : Int)) :
    word d a = x := by
  unfold word
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHost]

/-- **Turn `j`'s products** from `mul_base_unreduced`'s Post, its input `pi`'s elements and factors `words`'. -/
theorem out371 {m : MachineData} {t h p j : Nat} {d1 d2 : MachineData}
    (hpost : MulBaseUnreduced.Post d1 d2) (hdi : d1.regs.get64 .rdi = F m + BitVec.ofNat 64 1728)
    (hsi : d1.regs.get64 .rsi = F m + BitVec.ofNat 64 3776)
    (hpi : ∀ k < 16, word d1.dmem (F m + BitVec.ofNat 64 (3776 + 8 * k)) = piW m p (16 * j + k))
    (hfa : ∀ e < 8, MulBaseUnreduced.factor d1 e = blk m t h (8 * j + e)) :
    ∀ u < 8, ∀ L < 4, word d2.dmem (F m + BitVec.ofNat 64 (1728 + 32 * u + 8 * L)) = oW m t h p j (4 * u + L) := by
  intro u hu L hL
  have hJ : 4 * u + L < 32 := by omega
  have h1 := word_of_li (hpost _ hJ)
  simp only [reg, hdi, add_off] at h1
  rw [show 1728 + 32 * u + 8 * L = 1728 + 8 * (4 * u + L) by omega, h1]
  unfold MulBaseUnreduced.outWord oW
  simp only [reg, hsi, add_off]
  rw [hpi _ (by omega), hfa _ (by omega), Nat.add_assoc]

end

section
variable [XHost] [AllocModel]

/-- **`dot_block`'s call** (349 to 371). -/
theorem step349 {k : Nat} (hp : Placed code k)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData} (hpre : Pre m)
    (hP : BP m) {t h : Nat} {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState)
    (hL : L349 k m t h d0 A p j st) : Eventually (stepX) (M371 k m t h d0 A p j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hL.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  have hj := hL.lt
  have hSl := (SA m).isLt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmP, hnP⟩ := ro_map hP (o := .pats) trivial hk
  have zP := (hP.ro .pats trivial (by simp only [oAt]; omega_only [hlt])).2.2.1
  dsimp only [oAt] at zP hmP hnP
  unfold Apart at zP
  have ep := pat_nat hP hlt
  have hnP' := hnP
  unfold NoWrap at hnP'
  have h1p : 1048 * p + 1048 ≤ 1048 * paN m := by omega_only [hlt]
  have epi : (pat m p + BitVec.ofNat 64 (24 + 128 * j)).toNat = (pat m p).toNat + (24 + 128 * j) :=
    toNat_add_ofNat _ _ (by omega_only [ep, h1p, hnP', hj])
  have mpi : Mapped st.data.dmem (pat m p + BitVec.ofNat 64 (24 + 128 * j)) 128 :=
    mapped_sub hmP hnP (by omega_only [epi, ep]) (by omega_only [epi, ep, h1p, hj])
  have npi : NoWrap (pat m p + BitVec.ofNat 64 (24 + 128 * j)) 128 := by
    unfold NoWrap; omega_only [epi, ep, h1p, hnP', hj]
  let E := Env.ofMachine st.data [(F m, 5920), (pat m p + BitVec.ofNat 64 (24 + 128 * j), 128)] (fun _ => 0)
    (Host.addrOf (k + 371)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨mpi, npi⟩, trivial⟩
    (.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      unfold Apart
      omega_only [zP, epi, ep, h1p, hj, f1, f2, g0, g1]) (.cons (fun _ h => absurd h List.not_mem_nil) .nil))
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hr13 := hL.r13
  have hrbx := hL.rbx
  have hm : Match E S349 st.data := by
    match_with using [S349] [hrsp] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx)
        (BitVec.ofNat 64 2)) = _
      rw [hr13, hrbx, mulN, Env.base_eq rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, show BitVec.ofInt 64 (-24) = BitVec.ofNat 64 18446744073709551592 by decide,
        ← BitVec.ofNat_add]
      refine congrArg (pat m p + ·) (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show 24 + 128 * j + 18446744073709551592 = 64 * j * 2 + 18446744073709551616 by omega]
      exact (Nat.add_mod_right _ _).symm
    · show (st.data.regs.get64 .rbx).toNat < 449
      rw [hrbx, BitVec.toNat_ofNat]
      show 64 * j % 2 ^ 64 < 449
      rw [Nat.mod_eq_of_lt (by omega_only [hj])]
      omega_only [hj]
  ok_split w349_ok with adi asi asp acs am0 am1 api asp4 aww arg
  walk_open hp w349 hwf hL.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hd1 : ([(0, 24, 32), (0, 128, 192), (0, 256, 320), (0, 448, 576), (0, 3776, 3904)] : List (Nat × Nat × Nat)).all
      (fun q => decide (q.2.2 ≤ 32) || ([(96, 160), (224, 288), (416, 544), (3744, 3872)] : List (Nat × Nat)).any
        fun w => decide (w.1 + 32 ≤ q.2.1) && decide (q.2.2 ≤ w.2 + 32) && decide (w.2 ≤ 5888)) = true := by decide
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (fr_win2 hpre hd1 h).1.2) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 asp).trans (eval_ptr rfl 24)
  have hcs1 : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_cs hm1 acs hq
  have hdi1 : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 1728 :=
    (reg_of hm1 adi).trans (hL.r12.trans (f_g m 1696).symm)
  have hsi1 : st1.data.regs.get64 .rsi = F m + BitVec.ofNat 64 3776 :=
    (reg_of hm1 asi).trans (hL.r14.trans (f_g m 3744).symm)
  have hk01 := hk.trans hk1
  obtain ⟨hmF1, hnF1⟩ := mapF hpre hk01
  have fa : ∀ o, o ≤ 5920 → (F m + BitVec.ofNat 64 o).toNat = (F m).toNat + o := fun o ho => f_add hpre ho
  have hPre : MulBaseUnreduced.Pre st1.data := by
    show Mapped _ (reg st1.data .rsi) 128 ∧ _
    simp only [reg, hsi1, hdi1, hsp1]
    refine ⟨mapped_sub hmF1 hnF1 (by rw [fa 3776 (by decide)]; omega_only [])
        (by rw [fa 3776 (by decide)]; omega_only []),
      by unfold NoWrap; rw [fa 3776 (by decide)]; omega_only [f2, hSl],
      by rw [fa 3776 (by decide)]; omega_only [f0, g2, g3],
      mapped_sub hmF1 hnF1 (by rw [fa 1728 (by decide)]; omega_only []) (by rw [fa 1728 (by decide)]; omega_only []),
      by unfold NoWrap; rw [fa 1728 (by decide)]; omega_only [f2, hSl],
      by rw [fa 1728 (by decide)]; omega_only [f0, g2, g3],
      mapped_sub hmF1 hnF1 (by rw [fa 24 (by decide)]; omega_only []) (by rw [fa 24 (by decide)]; omega_only []),
      by unfold NoWrap; rw [fa 24 (by decide)]; omega_only [f2, hSl], ?_, ?_, ?_⟩
    · unfold Apart; rw [fa 3776 (by decide), fa 1728 (by decide)]; omega_only []
    · unfold Apart; rw [fa 3776 (by decide), fa 24 (by decide)]; omega_only []
    · unfold Apart; rw [fa 1728 (by decide), fa 24 (by decide)]; omega_only []
  have hXo : ∀ q, InRange (reg st1.data .rdi) 256 q → (F m).toNat + 1728 ≤ q.toNat ∧ q.toNat < (F m).toNat + 1984 :=
    fun q hq => by
      simp only [reg, hdi1] at hq
      rw [inRange_iff (by rw [fa 1728 (by decide)]; omega_only [f2, hSl]), fa 1728 (by decide)] at hq
      exact ⟨hq.1, by omega_only [hq]⟩
  refine CallFrame.step hcf1 hpc1 hmbu hPre (X := InRange (reg st1.data .rdi) 256) (fun d' hq => ⟨hq.2.1, hq.2.2⟩)
    (sv_safe hpre hk01 fun q h => .inl (by have := hXo q h; omega_only [this, f2]))
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  have hf2 := hq2.2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq2.2.2.2.1
  have hsp2 : rspOf st2.data = G m := by rw [rsp_back hsp1 hsp2]; exact f32 m
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (hcs1 q hq)
  -- `PK` through the walk and the callee.
  have hd2 : ([(0, 24, 32), (0, 128, 192), (0, 256, 320), (0, 448, 576), (0, 3776, 3904)] : List (Nat × Nat × Nat)).all
      (fun q => decide (q.2.2 ≤ 32) || ([(96, 160), (224, 288), (416, 544), (3744, 3872), (1696, 1952)] :
        List (Nat × Nat)).any fun w => decide (w.1 + 32 ≤ q.2.1) && decide (q.2.2 ≤ w.2 + 32) &&
          decide (w.2 ≤ 5888)) = true := by decide
  have hf12 := hf1.trans hf2
  have hX12 : ∀ q, ((∃ p ∈ [(0, 24, 32), (0, 128, 192), (0, 256, 320), (0, 448, 576), (0, 3776, 3904)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) ∨ InRange (reg st1.data .rdi) 256 q) →
      ((Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∧
      ((∃ w ∈ [(96, 160), (224, 288), (416, 544), (3744, 3872), (1696, 1952)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat) := fun q h => by
    rcases h with h | h
    · exact fr_win2 hpre hd2 h
    · have := hXo q h
      exact ⟨⟨by omega_only [this, f1], by omega_only [this, f2]⟩, .inl ⟨(1696, 1952), by simp,
        by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩⟩
  have hK2 := pk_stk hpre hK hf12 (fun q h => (hX12 q h).1) _ (fun q h => (hX12 q h).2) (by decide +kernel)
    (by decide +kernel) (by decide) (hk1.trans hk2) ((hq2.2.2.2.2).trans hm1.df) hsp2
    ((hcs .rbp rfl).trans hB.rbp) ((hcs .r15 rfl).trans hB.r15)
  have hwin : ∀ lo hi, (lo = 184 ∧ hi = 192 ∨ lo = 400 ∧ hi = 408) →
      ∀ w ∈ ([(96, 160), (224, 288), (416, 544), (3744, 3872), (1696, 1952)] : List (Nat × Nat)),
        w.2 ≤ lo ∨ hi ≤ w.1 := fun lo hi hl w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega_only [hl]
  have hw12 := fun q h => (hX12 q h).2
  -- The spills: the sums before turn `j`.
  have hsp : ∀ u < 8, ∀ L < 4, word st2.data.dmem (F m + BitVec.ofNat 64 (spO u + 8 * L)) =
      dA m t h p j (4 * u + L) := fun u hu L hL4 => by
    have hs : spO u ≤ 544 := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
      all_goals decide
    rw [hf2.word fun i hi hx => by
      have := hXo _ hx
      rw [add_off, fa _ (by omega_only [hs, hL4, hi])] at this
      omega_only [this, hs, hL4, hi]]
    rw [hm1.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl (by omega_only [hs, hL4])]
    rw [beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp asp4 u (List.mem_range.mpr hu)) L
      (List.mem_range.mpr hL4)), spill_lane E _ L hL4]
    show (st.data.zmms.get512 (accR u)).extractLsb' (64 * L) 64 = _
    rw [hL.acc u hu, v4_lane _ _ _ _ L hL4]
    obtain rfl | rfl | rfl | rfl : L = 0 ∨ L = 1 ∨ L = 2 ∨ L = 3 := by omega
    all_goals rfl
  -- The products.
  have hpi : ∀ k' < 16, word st1.data.dmem (F m + BitVec.ofNat 64 (3776 + 8 * k')) = piW m p (16 * j + k') :=
    fun k' hk' => by
      rw [hm1.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl (by omega_only [hk']),
        beq_iff_eq.mp (List.all_eq_true.mp api k' (List.mem_range.mpr hk'))]
      show E.load 1 (8 * k') 8 = _
      rw [load_eq (r := 1) rfl mpi (by omega_only [hk'])]
      have := ro_w hpre hP (o := .pats) trivial hB (j := 1048 * p + (24 + 8 * (16 * j + k')))
        (by dsimp only [oAt]; omega_only [h1p, hk', hj])
      dsimp only [oAt] at this
      unfold piW ew pat
      rw [add_off, add_off, add_off, show 1048 * p + (24 + 128 * j + 8 * k') = 1048 * p + (24 + 8 * (16 * j + k')) by
        omega]
      exact this
  have hfa : ∀ e < 8, MulBaseUnreduced.factor st1.data e = blk m t h (8 * j + e) :=
    fac349 (hm1.vregs _ _ am0) (hm1.vregs _ _ am1) fun e he => by
      show E.load 0 (1216 + 8 * e + (st.data.regs.get64 .rbx).toNat) 8 = _
      rw [hrbx, BitVec.toNat_ofNat, show 64 * j % 2 ^ 64 = 64 * j from Nat.mod_eq_of_lt (by omega_only [hj]),
        load_eq (r := 0) rfl hmF (by omega_only [he, hj]),
        show 1216 + 8 * e + 64 * j = (1184 + 8 * (8 * j + e)) + 32 by omega, f_g]
      exact hK.fb.wd _ (by omega_only [he, hj])
  exact .done _ ⟨hpc2, hK2,
    (fwd_win hpre hf12 hw12 (hwin 184 192 (.inl ⟨rfl, rfl⟩)) (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hL.w184,
    (fwd_win hpre hf12 hw12 (hwin 400 408 (.inr ⟨rfl, rfl⟩)) (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hL.w400,
    hL.act, hL.dot, (hcs .r13 rfl).trans hr13, (hcs .r12 rfl).trans hL.r12, (hcs .r14 rfl).trans hL.r14,
    (hcs .rbx rfl).trans hrbx, hj, hsp, out371 hq2.1 hdi1 hsi1 hpi hfa⟩

end

end

end X86.Pilot.NC35TurnPatT6
