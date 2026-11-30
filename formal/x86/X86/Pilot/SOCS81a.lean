module

public import X86.Pilot.SOCS77b

/-!
# `stack_open::commit`: the result written, the return (`S81`), the walk

Walk `w81`: the `ProverData` (frame 96 to 160) and the point's header (frame 40 to 64) copied into the result, the
offset 0, `log_n` and `log_inv_rate` at 88, 96 and 104, the callee-saved registers popped, the return (`R81`).
-/

namespace X86.Pilot.SOCS81

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The machine at the return. -/
structure R81 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  fr : SameOutside st.data.dmem d.dmem (InRange (outP m) 112)
  kept : Kept st.data.dmem d.dmem
  df : d.df = st.data.df
  lv : ∀ q, live d.dmem q = live st.data.dmem q
  w : ∀ o, o < 64 → o % 8 = 0 → word d.dmem (at' (outP m) o) = word st.data.dmem (at' (B m) (96 + o))
  p : ∀ o, o < 24 → o % 8 = 0 → word d.dmem (at' (outP m) (64 + o)) = word st.data.dmem (at' (B m) (40 + o))
  w88 : word d.dmem (at' (outP m) 88) = 0
  w96 : word d.dmem (at' (outP m) 96) = reg m .r8
  w104 : word d.dmem (at' (outP m) 104) = reg m .r9
  cs : ∀ r, calleeSaved r = true → d.regs.get64 r = m.regs.get64 r

omit [XHost] [AllocModel] in
theorem ws_mem {m : MachineData} {p : Nat × BitVec 64} (h : p = (176, reg m .rbx) ∨ p = (184, reg m .r12) ∨
    p = (192, reg m .r13) ∨ p = (200, reg m .r14) ∨ p = (208, reg m .r15) ∨ p = (216, reg m .rbp) ∨
    p = (224, word m.dmem (rspOf m))) : p ∈ ws m := by
  unfold ws
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons, true_or, or_true]

/-- **The walk to the return.** -/
theorem walk81 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a81 : A81 K k m st) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ R81 m st st'.data) st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a81.bd
  obtain ⟨fM, fN, fG⟩ := frame_map hpre bd.cf
  obtain ⟨oM, aFO⟩ := SOCS77.out_ok hpre bd
  let E := Env.ofMachine st.data [(B m, 232), (outP m, 112)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨oM, hpre.oN⟩, trivial⟩ (List.pairwise_pair.mpr aFO)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 24 := a81.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 40 := a81.rbp
  have hr15 : st.data.regs.get64 .r15 = outP m := bd.r15
  have hm : Match E SOCWalks.S81 st.data := by
    match_with using [SOCWalks.S81] [hrsp, hrbp, hr15] [hB, h0, h8]
  refine walk_then hp SOCWalks.w81 hwf (by walk_ret) a81.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  ok_split SOCWalks.w81_ok with k0 a0 b0 p0 s0 q12 q13 q14 q15 m88 m104 m96 m24 m16 m8 m0 m56 m48 m40 m32 m72 m64
    m80 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outP m) 112) := by
    have h := hm1.sameOutside_range hwf ww (r := 1) (sz := 112) (lo := 0) (hi := 112) rfl hpre.oN (by decide)
    simp only [add_ofNat_zero, Nat.sub_zero] at h
    exact h
  have hw1 : ∀ o, o + 8 ≤ 112 → word st1.data.dmem (outP m + BitVec.ofNat 64 o) =
      (loadSym SOCWalks.w81.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz := 112) (by rw [rg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 232 → (Sym.load 0 o 8).eval E = word st.data.dmem (at' (B m) o) := fun o ho =>
    load_eq rfl fM ho
  have hwd : ∀ p ∈ ws m, word st.data.dmem (B m + BitVec.ofNat 64 p.1) = p.2 := bd.cf.words
  have hret := hwd (224, word m.dmem (rspOf m)) (ws_mem (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  refine ⟨exit_ret (r := 0) rfl fM (o := 224) (by decide) hret hpc1,
    exit_rsp hm1 rfl s0 (k := 232) (by rw [← b224 m, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]),
    ⟨hf1, hm1.kept hwf, hm1.df, live_eq hf1 fun i hi h => not_both hpre.oG hpre.oN base_nw h (inR hi), ?_, ?_,
      by rw [hw1 88 (by decide), m88]; rfl, by rw [hw1 96 (by decide), m96]; exact bd.r14,
      by rw [hw1 104 (by decide), m104]; exact bd.rbx, fun r hr => ?_⟩⟩
  · intro o h1 h2
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 ∨ o = 48 ∨ o = 56 := by omega
    · rw [hw1 0 (by decide), m0, hL 96 (by decide)]
    · rw [hw1 8 (by decide), m8, hL 104 (by decide)]
    · rw [hw1 16 (by decide), m16, hL 112 (by decide)]
    · rw [hw1 24 (by decide), m24, hL 120 (by decide)]
    · rw [hw1 32 (by decide), m32, hL 128 (by decide)]
    · rw [hw1 40 (by decide), m40, hL 136 (by decide)]
    · rw [hw1 48 (by decide), m48, hL 144 (by decide)]
    · rw [hw1 56 (by decide), m56, hL 152 (by decide)]
  · intro o h1 h2
    obtain rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 := by omega
    · rw [hw1 64 (by decide), m64, hL 40 (by decide)]
    · rw [hw1 72 (by decide), m72, hL 48 (by decide)]
    · rw [hw1 80 (by decide), m80, hL 56 (by decide)]
  · have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [reg_of hm1 b0, hL 176 (by decide)]; exact hwd (176, reg m .rbx) (ws_mem (.inl rfl))
    · rw [reg_of hm1 p0, hL 216 (by decide)]
      exact hwd (216, reg m .rbp) (ws_mem (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    · rw [reg_of hm1 q12, hL 184 (by decide)]; exact hwd (184, reg m .r12) (ws_mem (.inr (.inl rfl)))
    · rw [reg_of hm1 q13, hL 192 (by decide)]; exact hwd (192, reg m .r13) (ws_mem (.inr (.inr (.inl rfl))))
    · rw [reg_of hm1 q14, hL 200 (by decide)]; exact hwd (200, reg m .r14) (ws_mem (.inr (.inr (.inr (.inl rfl)))))
    · rw [reg_of hm1 q15, hL 208 (by decide)]
      exact hwd (208, reg m .r15) (ws_mem (.inr (.inr (.inr (.inr (.inl rfl))))))

end

end

end X86.Pilot.SOCS81
