module

public import X86.Pilot.ConstraintsProveSetupW86
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`'s setup: to the first round (`w86`'s leaf to 102)

For `n ≠ 0`: `n` to R15, `n - 1` to frame 624, `72 nA` to 176 and the tables to 184, their end to 160 and RBX, the
claim and `u` cleared. The rounds' head `C102` at round 0 from the model's start `rs0`: the tables new, the `eq`
table of `zeta[..n-1]`, `chi` zero; the transcript as at the entry, its rest the whole program.
-/

namespace X86.Pilot.ConstraintsProveSetupRound

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveSetupEq
open X86.Pilot.ConstraintsProveSetupFe X86.Pilot.ConstraintsProveSetupW86 X86.Pilot.ConstraintsProveSetupPre
open X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `72 nA`, as `w86` computes it from frame 72. -/
theorem nA72 (hpre : Pre K Kc D m) {k : Nat} {tp : BitVec 64} {st : MachineState} (h : C86 k K m tp st) :
    (Sym.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))).eval (E86 k m st) =
      BitVec.ofNat 64 (72 * nA m) := by
  have hn32 := hpre.n32
  have hl : (Sym.load 0 104 8).eval (E86 k m st) = BitVec.ofNat 64 (nA m) :=
    (load86 hpre h.bd (o := 72) (by decide)).trans (h.ws (72, BitVec.ofNat 64 (nA m)) (by simp [wsE]))
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.load 0 104 8).eval (E86 k m st)) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 ((Sym.load 0 104 8).eval (E86 k m st)) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 8)) = _
  rw [hl, X86.Cfg.mulN, X86.Cfg.mulN, X86.Cfg.addN]
  congr 1
  omega

omit [XHost] [AllocModel] in
/-- `n - 1` by adding `-1`. -/
theorem dec_eq {n : Nat} (h1 : 1 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by
  rw [addB]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 1 + BitVec.ofNat 64 18446744073709551615 : BitVec 64) = 0 by decide]
  exact BitVec.add_zero _

/-- **To the first round** (`w86`'s leaf to 102, `n ≠ 0`). -/
theorem toC102 (hpre : Pre K Kc D m) {k : Nat} {tp : BitVec 64} {st : MachineState} (h : C86 k K m tp st)
    {S : SState} (hok : (keeps S [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14] &&
      S.reg .rax == some (.lit 0) &&
      S.reg .rbx == some (.bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64
        (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))) (.reg .r13)) && S.reg .rsp == some (.ptr 0 32) &&
      S.reg .r11 == some (.lit 0) && S.reg .r15 == some (.reg .rbx) &&
      loadSym S.mem 0 192 8 == .bin .add .W64 (.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul
        .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))) (.reg .r13) && loadSym S.mem 0 64 8 == .lit 0 &&
      loadSym S.mem 0 72 8 == .lit 0 &&
      loadSym S.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
        .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) &&
      loadSym S.mem 0 656 8 == .bin .add .W64 (.reg .rbx) (.lit 18446744073709551615) &&
      loadSym S.mem 0 216 8 == .reg .r13 &&
      writesWithin S [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)] &&
      S.regions == [832, 48]) = true)
    {d1 : MachineData} {pc1 : Int64} (hm1 : Match (E86 k m st) S d1) (hpc1 : pc1 = Host.addrOf (k + 102))
    (hn : nOf m ≠ 0) : C102 k K m tp 0 (rs0 (airsOf m) (zetaOf m)) ⟨d1, pc1⟩ := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨hwf, -⟩ := env86 hpre h
  have hB := h.bd
  have h40 := n40 hpre
  ok_split hok with kp ax bx sp r11 r15 l192 l64 l72 l208 l656 l216 ww rg
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hlim : [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)].all (fun p => decide (p.2.2 ≤ 832)) =
    true := by decide
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hL1 : ∀ q, Xof m [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)] q → Lo K m q :=
    fun q hq => xof_lo hpre hlim hq
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hL1 _ hx) i hi rfl
  have kp' : ∀ q ∈ [Reg64.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14],
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hbd : Body K m ⟨d1, pc1⟩ :=
    body_lo hpre hB hf1 hL1 hk1 hm1.df hsp1 ((kp' .rbp (by simp)).trans hB.rbp)
  have hw1 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = (loadSym S.mem 0 (o + 32) 8).eval (E86 k m st) :=
    fun o ho => by rw [← r0_add]; exact hm1.word hwf (r := 0) (sz := 832) (by rw [rg]; rfl) rfl (by omega)
  have h72 := nA72 hpre h
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (nOf m) := h.rbx
  have hend : BinOp.apply .add .W64 (BitVec.ofNat 64 (72 * nA m)) (st.data.regs.get64 .r13) =
      tp + BitVec.ofNat 64 (72 * nA m) := by
    rw [addB, show st.data.regs.get64 .r13 = tp from h.r13, BitVec.add_comm]
  have hrbx : reg d1 .rbx = tp + BitVec.ofNat 64 (72 * nA m) := by
    rw [show reg d1 .rbx = _ from hm1.regs .rbx _ bx]
    show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))).eval (E86 k m st))
      (st.data.regs.get64 .r13) = _
    rw [h72, hend]
  -- The tables, the owned blocks and the vectors, kept by writes below the frame's protected words.
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htabs := tabs_keep0 h.tabs (fun i hi => by rw [getD_new m hi]; rfl) (h.hp.map _ hT).2
    (blk_keep hpre h.hp hf1 hL1 hT)
  have hkw : ∀ o, o + 8 ≤ 800 → missW [(0, 64, 80), (0, 192, 200), (0, 208, 224), (0, 656, 664)] o = true →
      word d1.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho hm => kw hpre hf1 ho hm
  have hblks : blks m d1.dmem tp = blks m st.data.dmem tp :=
    blks_eq (fun i hi => tab_none h.tabs hi) (fun i hi => tab_none htabs hi) (hkw 472 (by decide) (by decide))
      (hkw 480 (by decide) (by decide)) (hkw 584 (by decide) (by decide)) (hkw 592 (by decide) (by decide))
  have hvec : ∀ o xs, o = 472 ∨ o = 584 → (VecAt st.data.dmem (fa m o) 16 ∧ vecV st.data.dmem (fa m o) = xs) →
      VecAt d1.dmem (fa m o) 16 ∧ vecV d1.dmem (fa m o) = xs := by
    intro o xs ho hv
    have hmem : blkR st.data.dmem (fa m o) 16 ∈ blks m st.data.dmem tp := by
      rcases ho with rfl | rfl <;> simp [blks]
    refine vec_callK hv hk1 (fun q _ => hlv1 q) ?_ ?_ ?_ (blk_keep hpre h.hp hf1 hL1 hmem)
    · rcases ho with rfl | rfl
      · exact hkw 472 (by decide) (by decide)
      · exact hkw 584 (by decide) (by decide)
    · rw [fa_add]; rcases ho with rfl | rfl
      · exact hkw 480 (by decide) (by decide)
      · exact hkw 592 (by decide) (by decide)
    · rw [fa_add]; rcases ho with rfl | rfl
      · exact hkw 488 (by decide) (by decide)
      · exact hkw 600 (by decide) (by decide)
  have hws0 := wordsAt_miss hpre h.ws hf1 (os := [168, 280, 312, 616, 72, 608]) rfl (by decide)
  refine ⟨hpc1, hbd, Nat.pos_of_ne_zero hn, (hm1.regs .r15 _ r15).trans hbx,
    (hm1.regs .rax _ ax).trans (show BitVec.ofNat 64 0 = FieldPowers.lo 0 by decide),
    (hm1.regs .r11 _ r11).trans (show BitVec.ofNat 64 0 = FieldPowers.hi 0 by decide),
    (kp' .r13 (by simp)).trans h.r13, hrbx, ?_, ⟨?_, tabs_new htabs fun i hi => tau_le m hi, ?_,
      hvec 472 _ (.inl rfl) h.eqV, hvec 584 _ (.inr rfl) h.chiV, by simp [rs0, nOf]⟩, ?_⟩
  · intro p hp
    simp only [wsN, eW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl) | rfl | rfl
    · show word d1.dmem (fa m 160) = _
      rw [hw1 160 (by decide), l192]
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8))
        (.bin .mul .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.lit 8))).eval (E86 k m st))
        (st.data.regs.get64 .r13) = _
      rw [h72, hend]
    · show word d1.dmem (fa m 624) = _
      rw [hw1 624 (by decide), l656]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 18446744073709551615) = _
      rw [hbx, dec_eq (by omega)]
    · show word d1.dmem (fa m 40) = _
      rw [hw1 40 (by decide), l72]
      show BitVec.ofNat 64 0 = FieldPowers.lo 0
      decide
    · show word d1.dmem (fa m 32) = _
      rw [hw1 32 (by decide), l64]
      show BitVec.ofNat 64 0 = FieldPowers.hi 0
      decide
  · intro p hp
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hws0 (72, _) (by simp [wsE])
    · exact hws0 (168, _) (by simp [wsE, ws0])
    · show word d1.dmem (fa m 176) = _
      rw [hw1 176 (by decide), l208]
      exact h72
    · show word d1.dmem (fa m 184) = _
      rw [hw1 184 (by decide), l216]
      exact h.r13
    · exact hws0 (280, _) (by simp [wsE, ws0])
    · exact hws0 (312, _) (by simp [wsE, ws0])
    · exact hws0 (608, _) (by simp [wsE])
    · exact hws0 (616, _) (by simp [wsE, ws0])
  · rw [hblks]
    exact heap_lo hpre h.hp hf1 hL1 hk1 hB.psSt
  · rw [show psAt m d1.dmem = s0 m from (ps_lo hB hf1 hL1).trans h.ps]
    exact ⟨hpre.run, fun _ _ h => h⟩

end

end

end X86.Pilot.ConstraintsProveSetupRound
