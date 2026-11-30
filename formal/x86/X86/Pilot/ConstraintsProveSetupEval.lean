module

public import X86.Pilot.ConstraintsProveSetupRound
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`'s setup: to the evaluations (`w86`'s leaf to 766)

For `n = 0` with airs: no round; `72 nA` to 176 and the tables to 184, `evals = Vec::new()` at 200 (capacity 0,
dangling 8, length 0), `chi`'s pointer to RBX and its length (`n = 0`) to R14. The evaluations' cut `C766` at table 0
from the model's start `rs0`, whose rest `restE` is then the whole program.
-/

namespace X86.Pilot.ConstraintsProveSetupEval

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveSetupEq
open X86.Pilot.ConstraintsProveSetupFe X86.Pilot.ConstraintsProveSetupW86 X86.Pilot.ConstraintsProveSetupPre
open X86.Pilot.ConstraintsProveSetupRound
open X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveMax (toN)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- Without rounds, the program is its evaluations from the start. -/
theorem whole_eval (h0 : nOf m = 0) :
    whole m = restE (rs0 (airsOf m) (zetaOf m)).chi ((rs0 (airsOf m) (zetaOf m)).tabs.drop 0) [] := by
  unfold whole proveM restE
  rw [show maxTau (airsOf m) = 0 from h0]
  rfl

omit [XHost] [AllocModel] in
/-- A vector's length from its elements. -/
theorem len_of {d : DataMem} {v : BitVec 64} {xs : List V} (h : vecV d v = xs) : lenAt d v = xs.length := by
  rw [← h]; unfold vecV elV; simp

/-- **To the evaluations** (`w86`'s leaf to 766, `n = 0`, airs). -/
theorem toC766 (hpre : Pre K Kc D m) {k : Nat} {tp : BitVec 64} {st : MachineState} (h : C86 k K m tp st)
    {S : SState} (hok : (keeps S [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
      S.reg .rax == some (.lit 0) && S.reg .rbx == some (.load 0 624 8) &&
      S.reg .rcx == some (.load 0 104 8) && S.reg .rsp == some (.ptr 0 32) &&
      S.reg .r14 == some (.load 0 632 8) && S.reg .r15 == some (.lit 0) &&
      loadSym S.mem 0 248 8 == .lit 0 && loadSym S.mem 0 240 8 == .lit 8 &&
      loadSym S.mem 0 232 8 == .lit 0 &&
      loadSym S.mem 0 208 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 104 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
        .W64 (.load 0 104 8) (.lit 8)) (.lit 8)) && loadSym S.mem 0 216 8 == .reg .r13 &&
      writesWithin S [(0, 208, 224), (0, 232, 256)] && S.regions == [832, 48]) = true)
    {d1 : MachineData} {pc1 : Int64} (hm1 : Match (E86 k m st) S d1) (hpc1 : pc1 = Host.addrOf (k + 766))
    (hn0 : nOf m = 0) (hA : nA m ≠ 0) : C766 k K m tp (rs0 (airsOf m) (zetaOf m)) 0 [] ⟨d1, pc1⟩ := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨hwf, -⟩ := env86 hpre h
  have hB := h.bd
  ok_split hok with kp ax bx cx sp r14 r15 l248 l240 l232 l208 l216 ww rg
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hlim : [(0, 208, 224), (0, 232, 256)].all (fun p => decide (p.2.2 ≤ 832)) = true := by decide
  have hf1 : SameOutside st.data.dmem d1.dmem (Xof m [(0, 208, 224), (0, 232, 256)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hL1 : ∀ q, Xof m [(0, 208, 224), (0, 232, 256)] q → Lo K m q := fun q hq => xof_lo hpre hlim hq
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => lo_reg hpre (hL1 _ hx) i hi rfl
  have kp' : ∀ q ∈ [Reg64.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13],
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hbd : Body K m ⟨d1, pc1⟩ :=
    body_lo hpre hB hf1 hL1 hk1 hm1.df hsp1 ((kp' .rbp (by simp)).trans hB.rbp)
  have hw1 : ∀ o, o + 8 ≤ 800 → word d1.dmem (fa m o) = (loadSym S.mem 0 (o + 32) 8).eval (E86 k m st) :=
    fun o ho => by rw [← r0_add]; exact hm1.word hwf (r := 0) (sz := 832) (by rw [rg]; rfl) rfl (by omega)
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htabs := tabs_keep0 h.tabs (fun i hi => by rw [getD_new m hi]; rfl) (h.hp.map _ hT).2
    (blk_keep hpre h.hp hf1 hL1 hT)
  have hkw : ∀ o, o + 8 ≤ 800 → missW [(0, 208, 224), (0, 232, 256)] o = true →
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
  have hlen := len_of h.chiV.2
  rw [List.length_replicate] at hlen
  -- `evals`: capacity 0, dangling 8, length 0.
  have e200 : word d1.dmem (fa m 200) = 0 := by rw [hw1 200 (by decide), l232]; rfl
  have e216 : word d1.dmem (fa m 216) = 0 := by rw [hw1 216 (by decide), l248]; rfl
  have hc0 : capAt d1.dmem (fa m 200) = 0 := by unfold capAt; rw [e200]; rfl
  have hl0 : lenAt d1.dmem (fa m 200) = 0 := by unfold lenAt; rw [fa_add, e216]; rfl
  have hbz : blkR d1.dmem (fa m 200) 16 = (ptrAt d1.dmem (fa m 200), 0) := by
    unfold blkR blkAt; simp only [hc0, ↓reduceIte]
  refine ⟨hpc1, hbd, Nat.pos_of_ne_zero hA, (hm1.regs .r15 _ r15).trans rfl, (kp' .r13 (by simp)).trans h.r13, ?_,
    ?_, ⟨?_, tabs_new htabs fun i hi => by have := tau_le m hi; omega, ?_, hvec 472 _ (.inl rfl) h.eqV,
      hvec 584 _ (.inr rfl) h.chiV, by simp [rs0, nOf]⟩,
      ⟨⟨by show lenAt d1.dmem (fa m 200) ≤ capAt d1.dmem (fa m 200); omega,
      by show capAt d1.dmem (fa m 200) * 16 < 2 ^ 63; rw [hc0]; decide, fun h => absurd hc0 h⟩, ?_⟩, ?_, ?_⟩
  · rw [show reg d1 .rbx = _ from hm1.regs .rbx _ bx, load86 hpre hB (o := 592) (by decide)]
    unfold ptrAt
    rw [fa_add, hkw 592 (by decide) (by decide)]
  · rw [show reg d1 .r14 = _ from hm1.regs .r14 _ r14, load86 hpre hB (o := 600) (by decide), ← hlen]
    unfold lenAt
    rw [fa_add]
    exact toN _
  · intro p hp
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hws0 (72, _) (by simp [wsE])
    · exact hws0 (168, _) (by simp [wsE, ws0])
    · show word d1.dmem (fa m 176) = _
      rw [hw1 176 (by decide), l208]
      exact nA72 hpre h
    · show word d1.dmem (fa m 184) = _
      rw [hw1 184 (by decide), l216]
      exact h.r13
    · exact hws0 (280, _) (by simp [wsE, ws0])
    · exact hws0 (312, _) (by simp [wsE, ws0])
    · exact hws0 (608, _) (by simp [wsE])
    · exact hws0 (616, _) (by simp [wsE, ws0])
  · rw [hblks]
    exact heap_lo hpre h.hp hf1 hL1 hk1 hB.psSt
  · unfold vecV elV; rw [hl0]; rfl
  · rw [hbz, hblks]
    exact heap_cons0 (heap_lo hpre h.hp hf1 hL1 hk1 hB.psSt) _
  · rw [show psAt m d1.dmem = s0 m from (ps_lo hB hf1 hL1).trans h.ps, ← whole_eval hn0]
    exact ⟨hpre.run, fun _ _ h => h⟩

end

end

end X86.Pilot.ConstraintsProveSetupEval
