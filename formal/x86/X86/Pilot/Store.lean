module

public import X86.Pilot.StoreC

/-!
# Pilot: `cpu::execute::Mem::store`

`store(&mut self, cell, v)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `w0` to `at` (`stepA`), `w13`
to the two `Ok` returns (`okLeaf`) or to `fault` (`errCall`), `w33` to the `Err` return (`errExit`).
-/

namespace X86.Pilot.Store

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Store_57b0a0e0

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The `Err` return**: the tag 1 and the box. -/
theorem errExit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st)
    (hwf : (E13 k m st).WF) (hcon : Conflict m st.data.dmem) {st3 : MachineState} (hC : C33 k m st st3) :
    Eventually (stepX) (Ret m) st3 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFd : Mapped st.data.dmem (F m) 104 := hwf.mapped 0 _ _ rfl
  have hFn : NoWrap (F m) 104 := hwf.noWrap 0 _ _ rfl
  have hOd : Mapped st.data.dmem (outOf m) 16 :=
    hA.cf.kept_of hpre.oM fun i hi => notArr_of hpre.pg hpre.oN hpre.oA hi
  have hk3 : Kept st.data.dmem st3.data.dmem := hC.cf.kept
  have aFO : Apart (F m) 104 (outOf m) 16 := (apW hpre hpre.oW).symm
  unfold Apart at aFO
  let E := Env.ofMachine st3.data [(F m, 104), (outOf m, 16)] (fun _ => 0) 0
  have hwf3 : E.WF := by env_with [⟨hFd.of_kept hk3, hFn⟩, ⟨hOd.of_kept hk3, hpre.oN⟩] [aFO]
  have hbx : st3.data.regs.get64 .rbx = outOf m := (hC.cs .rbx rfl).trans hA.rbx
  have hm3 : Match E S33 st3.data := by match_with using [S33] [hC.rsp, hbx] []
  have e1 := w13_leaves
  simp only [Bool.and_eq_true] at e1
  obtain ⟨-, hR⟩ := e1
  unfold errRet at hR
  ok_split hR with hpop hsp h0 h8 hww hrg
  walk_open hp w33 hwf3 hC.pc hm3 [] [] as st4 hm4 hc4 hpc4
  refine .done _ ?_
  have hF3 : Mapped st3.data.dmem (F m) 104 := hFd.of_kept hk3
  have hbox : word st4.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st3.data .rax := by
    have h := hm4.word hwf3 (r := 1) (sz := 16) (o := 8) (by rw [hrg]; rfl) rfl (by decide)
    rw [h8] at h
    exact h
  have aBO : Apart (reg st3.data .rax) 56 (outOf m) 16 :=
    ExecGrow.apart_fresh hC.fr.1 (by decide) (by decide) hC.fr.2.1 hOd
  have hf4 : SameOutside st3.data.dmem st4.data.dmem (InRange (outOf m) 16) :=
    (frR hm4 hwf3 hww (r := 1) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff hpre.oN]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have nb : ∀ o n, o + n ≤ 56 → ∀ i < n, ¬InRange (outOf m) 16 (reg st3.data .rax + BitVec.ofNat 64 o +
      BitVec.ofNat 64 i) := fun o n h i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact not_inRange_of_apart aBO hC.fr.1 hpre.oN (by omega)
  have hB := hC.box
  have b0 := base_nw (self := ‹AllocModel›)
  have oG := hpre.oG
  refine ⟨exit_ret (r := 0) (sz := 104) (o := 96) rfl hF3 (by decide)
      (hC.cf.words (96, word m.dmem (rspOf m)) (by simp [ws])) hpc4,
    exit_rsp hm4 (r := 0) rfl hsp (by rw [show BitVec.ofNat 64 104 = BitVec.ofNat 64 96 + 8#64 from rfl,
      ← BitVec.add_assoc, f96]), st.data.dmem, hA.gr, hA.used, hA.uok, hA.lt, hA.ext, fun _ => ?_,
    fun h => absurd hcon h, ⟨exit_saved hm4 (r := 0) rfl hF3 hpop (fun p hp => ?_) (fun q hq hn => ?_),
      fun q hq hs => hm4.kept hwf3 q (hk3 q (hA.cf.kept q hq hs)), hm4.df.trans (hC.cf.df.trans hA.cf.df)⟩⟩
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, hC.cf.words (64, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hC.cf.words (72, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hC.cf.words (80, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hC.cf.words (88, reg m .rbp) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact (hC.cs .r12 rfl).trans hA.r12
    · exact (hC.cs .r13 rfl).trans hA.r13
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
  unfold Errd
  rw [hbox]
  have hl4 : ∀ q, live st4.data.dmem q = live st3.data.dmem q := MallocKit.live_eq hf4 fun i hi =>
    not_inRange_of_apart oG.symm b0 hpre.oN hi
  refine ⟨?_, hC.nz, hC.al, ⟨hC.fr.1, hC.fr.2.1, hC.fr.2.2.1.of_kept (hm4.kept hwf3), hC.fr.2.2.2⟩,
    ⟨by rw [hl4]; exact hC.adds.1, fun q hq => (hl4 q).trans (hC.adds.2 q hq), hC.adds.3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (hC.frame.trans hf4).mono fun q hq => ?_⟩
  · have h := match_wordN hm4 hwf3 (r := 1) (o := 0) (w := 1) (sz := 16) (by rw [hrg]; rfl) rfl (by decide)
      (by decide)
    rw [BitVec.add_zero, h0] at h
    exact h.trans (tag1 _)
  · rw [hf4.wordN fun i hi => by have := nb 0 4 (by decide) i hi; rwa [BitVec.add_zero] at this]; exact hB.w0
  · rw [hf4.wordN (nb 4 4 (by decide))]; exact hB.w4
  · rw [hf4.word (nb 8 8 (by decide))]; exact hB.w8
  · rw [hf4.word (nb 16 8 (by decide))]; exact hB.w16
  · rw [hf4.word (nb 24 8 (by decide))]; exact hB.w24
  · rw [hf4.word (nb 32 8 (by decide))]; exact hB.w32
  · rw [hf4.word (nb 40 8 (by decide))]; exact hB.w40
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq

/-- The state test as `w13` reads it. -/
theorem st_eval {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st) (x : BitVec 64)
    {n : Nat} (hn : n < 256) :
    CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 ((E13 k m st).load 1 20 1)))
      (BitVec.ofNat 64 n) = decide (stOf m st.data.dmem = BitVec.ofNat 64 n) := by
  obtain ⟨hcm, -, -, -⟩ := cellOk hpre hA
  have hy : (E13 k m st).load 1 20 1 = stOf m st.data.dmem := load_eqN (r := 1) rfl hcm (by decide)
  have hyl := load1_lt (E13 k m st) 1 20
  rw [hy] at hyl ⊢
  exact cmp8 _ _ hyl n hn

/-- The word test as `w13` reads it. -/
theorem wd_eval {k : Nat} {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st) :
    CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .xor .W64 ((E13 k m st).load 1 8 8)
      ((E13 k m st).regs .r14)) (BinOp.apply .xor .W64 ((E13 k m st).load 1 0 8) ((E13 k m st).regs .r15)))
      (BitVec.ofNat 64 0) = decide (word st.data.dmem (cA m st.data.dmem + BitVec.ofNat 64 8) = vhi m ∧
        word st.data.dmem (cA m st.data.dmem) = vlo m) := by
  obtain ⟨hcm, -, -, -⟩ := cellOk hpre hA
  have h8 : (E13 k m st).load 1 8 8 = word st.data.dmem (cA m st.data.dmem + BitVec.ofNat 64 8) := by
    unfold E13; rw [load_eq (r := 1) rfl hcm (by decide)]
  have h0 : (E13 k m st).load 1 0 8 = word st.data.dmem (cA m st.data.dmem) := by
    unfold E13; rw [load_eq (r := 1) rfl hcm (by decide), BitVec.add_zero]
  rw [h8, h0, show (E13 k m st).regs .r14 = vhi m from hA.r14, show (E13 k m st).regs .r15 = vlo m from hA.r15]
  exact orxor _ _ _ _

theorem stepB {k : Nat} (hp : Placed code k) (hfault : Spec (Labels.label faultL) ExecFault.Pre ExecFault.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (hA : A13 k m st) :
    Eventually (stepX) (Ret m) st := by
  have hwf := env13 hpre hA
  have hm := match13 hA
  have e1 := w13_leaves
  simp only [Bool.and_eq_true] at e1
  obtain ⟨⟨⟨h0, h1⟩, -⟩, -⟩ := e1
  walk_open hp w13 hwf hA.pc hm [] [] as st' hm' hc hpc'
  · refine .done _ (okLeaf hpre hA hwf h0 hm' hpc' fun hcon => ?_)
    have h := hc.1
    simp only [SBool.eval, Sym.eval, st_eval hpre hA _ (show 2 < 256 by decide), hcon.1] at h
    exact absurd h (by decide)
  · refine .done _ (okLeaf hpre hA hwf h1 hm' hpc' fun hcon => ?_)
    have h := hc.1
    simp only [SBool.eval, Sym.eval, wd_eval hpre hA, decide_eq_true_eq] at h
    exact hcon.2 ⟨h.2, h.1⟩
  · have hcon : Conflict m st.data.dmem := by
      have ha := hc.1
      have hb := hc.2.1
      simp only [SBool.eval, Sym.eval, wd_eval hpre hA, decide_eq_false_iff_not] at ha
      simp only [SBool.eval, Sym.eval, st_eval hpre hA _ (show 2 < 256 by decide), Bool.not_eq_false',
        decide_eq_true_eq] at hb
      exact ⟨hb, fun h => ha ⟨h.2, h.1⟩⟩
    exact (errCall hfault hpre hA hwf hm' hpc').bind fun st3 hC => errExit hp hpre hA hwf hcon hC

/-- **`Mem::store`'s contract**, given `at`'s and `fault`'s. -/
theorem spec {k : Nat} (hp : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post)
    (hfault : Spec (Labels.label faultL) ExecFault.Pre ExecFault.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  exact (stepA hp hat hpre).bind fun st hA => stepB hp hfault hpre hA

end

end X86.Pilot.Store
