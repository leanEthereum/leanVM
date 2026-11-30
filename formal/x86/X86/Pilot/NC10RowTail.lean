module

public import X86.Pilot.NC10Stage2
public import X86.Pilot.NC10RowCuts
public import X86.Pilot.NC10RowWalks

/-!
# `New_call_10`'s row: the tail (`w393`)

R12 down by one, R13 a row on, RCX `staged`'s words left, R9 `i + 1`, four times the row up by four; to the next row's
head or the rows' end.
-/

namespace X86.Pilot.NC10RowTail

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowWalks

@[expose] public section

variable [AllocModel] [XHost]

omit [XHost] in
/-- A row's `Fix` and RBP give the stage's `Base`. -/
theorem _root_.X86.Pilot.NC10RowCuts.Fix.base {cv : Cv} {m : MachineData} {t j : Nat} {c p : BitVec 64} {i : Nat}
    {st : MachineState}
    (h : Fix cv m t j c p i st) (hbp : reg st.data .rbp = chE m t) : Base cv m t j c p st :=
  ⟨h.lo, h.hi, h.jlt, h.rsp, hbp, h.stg, h.frame, h.done, h.cur⟩

/-- **The row's tail** (393) to the next row's head or the rows' end. -/
theorem s393 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At393 k cv m t j c p i st) :
    Eventually (stepX) (fun st' => At116 k cv m t j c p (i + 1) st' ∨ At404 k cv m t j c p st') st := by
  have hF := h.fix
  have hB := hF.base h.rbp
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hF.jlt
  have hil := hF.ilt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hwf : (EG st.data m).WF := by env_with [⟨fm, fn⟩] [g2]
  have hm : Match (EG st.data m) S393 st.data := by match_with using [S393] [hF.rsp] [g2]
  ok_split w393_ok with akp acx adx asp ar9 ar12 ar13 aw104 aww arg
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (sl m t j - i) := h.r12
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 →
      (Sym.load 0 o 8).eval (EG st.data m) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have h0 : CallFrame m (G m) (wsJ m t c p j ++ wsR m t j ++ [(256, BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)),
      (264, BitVec.ofNat 64 i)]) st.data :=
    ⟨WordsAt.sub hw fun x hx => by
      simp only [wsW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with (hx | hx) | hx | hx
      · exact .inl (.inl (.inl hx))
      · exact .inl (.inl (.inr hx))
      · exact .inr (.inl hx)
      · exact .inr (.inr hx), h.cf.df, hk⟩
  walk_open hp w393 hwf h.pc hm [hr12] [sl3, hil] as st1 hm1 hc1 hpc1
  all_goals
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
      frame_only [hm1.sameOutside_within hwf aww] [g2]
    have h1 := CallFrame.walk1 h0 hm1 hwf aww (r := 0) rfl rfl rfl
    have h104 : word st1.data.dmem (G m + BitVec.ofNat 64 104) = BitVec.ofNat 64 (4 * (rowOf t j (i + 1))) := by
      rw [hm1.word hwf (r := 0) (sz := 392) (by rw [arg]; rfl) rfl (by decide), aw104]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) ((Sym.load 0 104 8).eval (EG st.data m)) = _
      rw [hL 104 (by decide), hw (104, BitVec.ofNat 64 (4 * (4096 * t + 64 * j + i))) (by simp [wsW, wsI]), addN]
      congr 1
      simp only [rowOf]
      omega
    have hB1 := hB.step hpre hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 akp (by simp)).trans hB.rbp)
    have hS := Staged.keep hb ht hB.stg (by omega) (fun _ h => g_some hpre h) hf h.next
  · -- the next row
    have hi1 : i + 1 < sl m t j := by leaf_only hc1 [hr12] [sl3, hil]
    refine .done _ (.inl ⟨hpc1, hB1, hi1, ?_, ?_, ?_, ?_, (kreg hm1 akp (by simp)).trans h.rbx, ?_,
      ⟨WordsAt.append (WordsAt.sub h1.words fun x hx => by
        simp only [List.mem_append] at hx ⊢
        exact .inl hx) fun x hx => by
          simp only [wsI, List.mem_singleton] at hx
          subst hx
          exact h104, h1.df, h1.kept⟩, hS⟩)
    · show st1.data.regs.get64 .r9 = _
      rw [reg_of hm1 ar9]
      show BinOp.apply .add .W64 ((Sym.load 0 264 8).eval (EG st.data m)) (BitVec.ofNat 64 1) = _
      rw [hL 264 (by decide), hw (264, BitVec.ofNat 64 i) (by simp [wsW]), addN]
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 ar12]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hr12, subN (by omega), Nat.sub_sub]
    · show st1.data.regs.get64 .rcx = _
      rw [reg_of hm1 acx]
      show BinOp.apply .sub .W64 ((Sym.load 0 256 8).eval (EG st.data m)) (st.data.regs.get64 .r14) = _
      have hle : widthOf m * (i + 1) ≤ 64 * widthOf m := by
        rw [Nat.mul_comm 64]; exact Nat.mul_le_mul_left _ (by omega)
      rw [hL 256 (by decide), hw (256, BitVec.ofNat 64 (64 * widthOf m - widthOf m * i)) (by simp [wsW]), hr14,
        subN (by rw [Nat.mul_succ] at hle; omega), Nat.sub_sub, ← Nat.mul_succ]
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 ar13]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 8)) = _
      rw [hr13, hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 2
      have := Nat.mul_add (widthOf m) i 1
      omega
    · show st1.data.regs.get64 .rdx = _
      rw [reg_of hm1 adx, hL 48 (by decide)]
      exact hw (48, cw m 64) (by simp [wsW, wsJ, wsS, wsT, wsE])
  · -- the rows' end
    have hi1 : i + 1 = sl m t j := by leaf_only hc1 [hr12] [sl3, hil]
    rw [hi1] at hS
    exact .done _ (.inr ⟨hpc1, hB1, ⟨WordsAt.sub h1.words fun x hx => by
      simp only [List.mem_append] at hx ⊢
      exact .inl hx, h1.df, h1.kept⟩, hS⟩)

end

end X86.Pilot.NC10RowTail
