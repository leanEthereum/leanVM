module

public import X86.Pilot.ExecScalarsRowDefs
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the row's words (`wR1`)

`r1_row`: after `wR1 t` the frame holds the row: `pc` at 512, `fp` at 516, the counts from 520 (kept), the bytecode
read after them. `r1_cut`: the leaf at the copy without growing gives `CpAt`.
-/

namespace X86.Pilot.ExecScalarsRowStep1

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsHeadStep

@[expose] public section

theorem rowL_0 {S : Sem} (s : StW S.G) (r : ArmR S) : (rowL s r).getD 0 0 = s.pc := rfl
theorem rowL_1 {S : Sem} (s : StW S.G) (r : ArmR S) : (rowL s r).getD 1 0 = s.fp := rfl

theorem rowL_c {S : Sem} (s : StW S.G) (r : ArmR S) {i : Nat} (hi : i < r.2.1.length) :
    (rowL s r).getD (2 + i) 0 = r.2.1.getD i 0 := by
  unfold rowL
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [show 2 + i - (0 + 1 + 1) = i by omega]

theorem rowL_b {S : Sem} (s : StW S.G) (r : ArmR S) : (rowL s r).getD (2 + r.2.1.length) 0 = s.tr.bc s.pc := by
  unfold rowL
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [show 2 + r.2.1.length - (0 + 1 + 1 + r.2.1.length) = 0 by omega]
  rfl

/-- The bytes a walk's write list `lim` misses at frame offset `o` (region offsets from `F8`). -/
theorem offL_of {lim : List (Nat × Nat × Nat)} {o n : Nat}
    (h : ∀ p ∈ lim, p.2.2 ≤ 8 + o ∨ 8 + o + n ≤ p.2.1) :
    offL lim o n = true := by
  unfold offL
  rw [List.all_eq_true]
  intro p hp
  rcases h p hp with h | h
  · simp [h]
  · simp [h]

variable [AllocModel] [XHostV]

/-- The row's writes. -/
def limR (t : Nat) : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 520, 528), (0, 528 + 4 * rW t, 532 + 4 * rW t)]

theorem r1_row {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st : MachineState}
    (hR : RowAt GR k m s r st) {S' : SState} {st1 : MachineState} {ret : BitVec 64}
    (hm1 : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret) S' st1.data) (hl : r1Com r.1 S' = true)
    (hf : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ limR r.1, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2) :
    ∀ i < 3 + rowW r.1, u32 st1.data.dmem (at' (Fr m) (512 + 4 * i)) = (rowL s r).getD i 0 := by
  have bd := hR.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).WF := by env_with [hF8] []
  simp only [r1Com, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, -⟩, -⟩, -⟩, -⟩ := hl
  have hw := hR.wid
  have hn := rowW_le r.1
  have hpc := hR.ok.pc
  have hfp := hR.ok.fp
  have hbc : s.tr.bc s.pc < 2 ^ 32 := by
    have := hR.ok.bc s.pc
    have := hR.ok.steps
    unfold maxSteps at *
    omega
  intro i hi
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · unfold u32
      rw [Nat.mul_zero, Nat.add_zero, ← f8_at hs 512,
        match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl (by decide) (by decide), g2]
      show (UnOp.apply .trunc .W32 ((Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).load 0 432 8)).toNat = _
      rw [load_eq (r := 0) rfl hF8.1 (by decide)]
      have h424 : word st.data.dmem (F8 m + BitVec.ofNat 64 432) = BitVec.ofNat 64 s.pc :=
        (congrArg (word st.data.dmem) (f8_at hs 424)).trans hR.sv.1
      rw [h424, trunc_ofNat hpc, BitVec.toNat_ofNat, rowL_0]
      omega
    · unfold u32
      rw [Nat.mul_one, ← f8_at hs 516,
        match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl (by decide) (by decide), g3]
      show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r14)).toNat = _
      have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 s.fp := hR.r14
      rw [h14, trunc_ofNat hfp, BitVec.toNat_ofNat, rowL_1]
      omega
  rcases Nat.lt_or_ge (i - 2) r.2.1.length with hc | hc
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 + j := ⟨i - 2, by omega⟩
    have hj : j < r.2.1.length := by omega
    rw [rowL_c s r hj, ← hR.row j hj, show 512 + 4 * (2 + j) = 520 + 4 * j by omega]
    unfold u32
    rw [(walk_agree hs hf (o := 520 + 4 * j) (n := 4) (by omega) (offL_of fun p hp => by
      simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only <;> first | omega | (rw [rW_eq]; omega))).wdN (Nat.le_refl 4)]
  · obtain rfl : i = 2 + r.2.1.length := by omega
    rw [rowL_b]
    unfold u32
    have e : at' (Fr m) (512 + 4 * (2 + r.2.1.length)) = F8 m + BitVec.ofNat 64 (528 + 4 * rW r.1) := by
      rw [show 528 + 4 * rW r.1 = 8 + (512 + 4 * (2 + r.2.1.length)) by rw [rW_eq, hw.2]; omega]
      exact (f8_at hs _).symm
    rw [e, match_wordN hm1 hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl (by rw [rW_eq]; omega) (by decide), g4]
    show (UnOp.apply .trunc .W32 ((Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).load 0 56 8)).toNat = _
    rw [load_eq (r := 0) rfl hF8.1 (by decide)]
    have h48 : word st.data.dmem (F8 m + BitVec.ofNat 64 56) = BitVec.ofNat 64 (s.tr.bc s.pc) :=
      (congrArg (word st.data.dmem) (f8_at hs 48)).trans hR.w48
    rw [h48, trunc_ofNat hbc, BitVec.toNat_ofNat]
    omega

omit [AllocModel] [XHostV] in
theorem inScr8_limR (t : Nat) : inScr8 (limR t) = true := by
  unfold limR rW
  split
  · decide
  · split <;> decide

omit [AllocModel] [XHostV] in
theorem offL_limR {t o n : Nat} (h : o + n ≤ 512 ∨ 520 ≤ o ∧ o + n ≤ 520 + 4 * rowW t ∨
    524 + 4 * rowW t ≤ o) : offL (limR t) o n = true :=
  offL_of fun p hp => by
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> dsimp only <;> first | omega | (rw [rW_eq]; omega)

omit [AllocModel] [XHostV] in
theorem ofNat_toNat2 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := BitVec.eq_of_toNat_eq (by simp)

omit [XHostV] in
/-- The header's words at the walk's start. -/
theorem hdrE {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) {t : Nat}
    (ht : t < 6) (ret : BitVec 64) :
    (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).load 0 (744 + 24 * t) 8 =
      BitVec.ofNat 64 (capAt st.data.dmem (tv (Fr m) t)) ∧
    (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).load 0 (752 + 24 * t) 8 =
      ptrAt st.data.dmem (tv (Fr m) t) ∧
    (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).load 0 (760 + 24 * t) 8 =
      BitVec.ofNat 64 (lenAt st.data.dmem (tv (Fr m) t)) := by
  have hs := bd.stk
  have hF8 := f8_map hs bd
  refine ⟨?_, ?_, ?_⟩
  · rw [load_eq (r := 0) rfl hF8.1 (by omega), show 744 + 24 * t = 8 + (736 + 24 * t) by omega, f8_at hs]
    exact (ofNat_toNat2 _).symm
  · rw [load_eq (r := 0) rfl hF8.1 (by omega), show 752 + 24 * t = 8 + (736 + 24 * t + 8) by omega, f8_at hs]
    unfold ptrAt tv
    rw [show at' (Fr m) (736 + 24 * t) + 8#64 = at' (Fr m) (736 + 24 * t + 8) from at_add _ _ 8]
  · rw [load_eq (r := 0) rfl hF8.1 (by omega), show 760 + 24 * t = 8 + (736 + 24 * t + 16) by omega, f8_at hs]
    unfold lenAt tv
    rw [show at' (Fr m) (736 + 24 * t) + 16#64 = at' (Fr m) (736 + 24 * t + 16) from at_add _ _ 16, ofNat_toNat2]

/-- **The copy without growing**: `CpAt` from `wR1`'s leaf at 887. -/
theorem r1_cut {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st : MachineState}
    (hR : RowAt GR k m s r st) (hlt : s.steps < maxSteps) {S' : SState} {st1 : MachineState} {ret : BitVec 64}
    (hm1 : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret) S' st1.data) (hl : r1Cut r.1 S' = true)
    (hc : (gC r.1).eval (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret) = false)
    (hpc1 : st1.pc = Host.addrOf (k + 887)) : CpAt GR k m s r st1 := by
  have bd := hR.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).WF := by env_with [hF8] []
  have hl' := hl
  simp only [r1Cut, Bool.and_eq_true, beq_iff_eq] at hl'
  obtain ⟨⟨hcom, g1⟩, g2⟩ := hl'
  have hcom' := hcom
  simp only [r1Com, Bool.and_eq_true, beq_iff_eq] at hcom'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := hcom'
  have hw := hR.wid
  have ht := hw.1
  have hn := rowW_le r.1
  have hf0 := frR hm1 hwf g2 (r := 0) rfl (by simp)
  have hf : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ limR r.1, (F8 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F8 m).toNat + p.2.2 := hf0.mono fun q ⟨p, hp, h⟩ => ⟨p, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> simp [limR, hp], h⟩
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) :=
    hf.mono fun q hq => scr_of8 hs (inScr8_limR r.1) hq
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hR.dec hscr hk1 hm1.df hrsp1
  have fA := fun (o n : Nat) (h1 : o + n ≤ 1744) (h2 : offL (limR r.1) o n = true) => walk_agree hs hf h1 h2
  obtain ⟨eC, -, eL⟩ := hdrE bd ht ret
  have hlen : lenAt st.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length := len_dec hR.dec.2.2.2 ht
  have hle := (bd.rep.rows r.1 ht).le
  have hcap := hc
  rw [gC_eval eC eL hle (word st.data.dmem (tv (Fr m) r.1)).isLt (by rw [rW_eq]; omega)] at hcap
  have hroom : (s.tr.rows r.1).length + (3 + rowW r.1) ≤ capAt st.data.dmem (tv (Fr m) r.1) := by
    rw [← rW_eq, ← hlen]
    simp only [decide_eq_false_iff_not] at hcap
    omega
  have hhdr := fA (736 + 24 * r.1) 24 (by omega) (offL_limR (.inr (.inr (by omega))))
  refine ⟨hpc1, b1, ?_, ?_, ?_, ?_, ?_, ?_, r1_row hR hm1 hcom hf, ?_, ⟨?_, ?_⟩, d1, hR.ok, hR.nxt, hR.fpc, hw,
    hlt⟩
  · exact (reg_of hm1 g9).trans hR.rbp
  · exact (reg_of hm1 g5).trans (by rw [rW_eq]; rfl)
  · refine (reg_of hm1 g6).trans ?_
    show (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret).load 0 (760 + 24 * r.1) 8 = _
    rw [eL, hlen]
  · refine (reg_of hm1 g7).trans ((eval_ptr rfl _).trans ?_)
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega]
    exact f8_at hs _
  · exact (reg_of hm1 g8).trans (by rw [rW_eq]; rfl)
  · unfold u32
    rw [(fA 60 4 (by decide) (offL_limR (.inl (by decide)))).wdN (Nat.le_refl 4)]
    exact hR.w60
  · have e : capAt st1.data.dmem (tv (Fr m) r.1) = capAt st.data.dmem (tv (Fr m) r.1) := by
      unfold capAt tv; rw [hhdr.wd (by decide)]
    rw [e]
    exact hroom
  · exact ((fA 424 8 (by decide) (offL_limR (.inl (by decide)))).wd (Nat.le_refl 8)).trans hR.sv.1
  · exact ((fA 504 8 (by decide) (offL_limR (.inl (by decide)))).wd (Nat.le_refl 8)).trans hR.sv.2

end

end X86.Pilot.ExecScalarsRowStep1
