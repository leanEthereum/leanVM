module

public import X86.Pilot.StackOpenBasis309

/-!
# `stack_open::open`'s basis: back from the claim blocks' `dispatch` (`post309`, `b309`)
-/

namespace X86.Pilot.StackOpenBasis309

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis X86.Pilot.DispatchKit
  X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocRg X86.Code.F.Stack_open_open
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {C : Callees} {K k : Nat} {m : MachineData} {phi : List V} {lam : V}
  {st s0 : MachineState} {d : MachineData}

/-- A frame byte is none of `dispatch`'s writes. -/
theorem frNotAX {D : Nat} (hpre : Pre C K m) (hKD : D + 448 ≤ K) (a : At309 C K k m phi lam st)
    (pv : Prev309 K m phi lam st s0) (c : C309 K m st d) {q : BitVec 64} (hq : InRange (B m) 5424 q) :
    ¬AX D (fam m (word st.data.dmem (at' (B m) 296)) (reg st.data .rax)) d q := by
  have hD := dat309 hpre a pv c
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  have hs : InStk K m q := by
    have := stkR hpre (o := 0) (n := 5424) (by decide) (q := q) (by simpa using hq)
    exact this
  rintro (h | h | h | h)
  · have h1 := inStk_mE hpre hs
    rw [a.fr q ((out0 hD).mp h)] at h1
    exact absurd h1 (by decide)
  · change InRange (stackWin (D + (stack + 488)) d) (D + (stack + 488)) q at h
    have := (win309 hpre hKD c (InRange.mono h (Nat.le_add_right _ 8))).2
    rw [inRange_iff (by rw [hB]; omega_only [h0, h8]), hB] at hq
    omega_only [this, hq, hB]
  · exact inStk_base hpre hs h
  · have h1 := c.cf.kept q (inStk_mE hpre hs)
    rw [h] at h1
    exact absurd h1 (by decide)

theorem inB {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {o j : Nat} (ho : o + 8 ≤ 5424) (hj : j < 8) :
    InRange (B m) 5424 (at' (B m) o + BitVec.ofNat 64 j) := by
  obtain ⟨hB, -, -, -, h0, h8⟩ := geo hpre
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [inRange_iff (by rw [hB]; omega_only [h0, h8]), toNat_add_ofNat _ _ (by rw [hB]; omega_only [h0, h8, ho, hj]), hB]
  omega_only [ho, hj, h0]

/-- **Back from `dispatch`**: cut 331. -/
theorem post309 {D : Nat} (hpre : Pre C K m) (hKD : D + 448 ≤ K) (a : At309 C K k m phi lam st)
    (pv : Prev309 K m phi lam st s0) (c : C309 K m st d) {st' : MachineState}
    (hpc : st'.pc = Host.addrOf (k + 331)) (hsp : rspOf st'.data = rspOf d + 8#64)
    (hq : APost D (fam m (word st.data.dmem (at' (B m) 296)) (reg st.data .rax)) d st'.data)
    (hri : RegInv d.dmem → RegInv st'.data.dmem) (hcf : CallFrame (mE m) (B m) (svWs m) st'.data)
    (hcs : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = d.regs.get64 r) : At331 C K k m phi lam st' := by
  have hD := dat309 hpre a pv c
  obtain ⟨hj, hfA, hrk, hsv⟩ := hq
  have hk2 : Kept d.dmem st'.data.dmem := hsv.2.1
  have hX : ∀ o, o + 8 ≤ 5424 → word st'.data.dmem (at' (B m) o) = word d.dmem (at' (B m) o) := fun o ho =>
    hfA.word fun j hj => frNotAX hpre hKD a pv c (inB hpre ho hj)
  have hf : SameOutside s0.data.dmem st'.data.dmem (WrC K m s0.data.dmem) :=
    ((pv.fr.trans c.fr).trans hfA).mono fun q h => by
      rcases h with ((h | h | h) | h) | h
      · exact .inl (inStk_of hpre h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · exact .inl h
      · rcases h with h | h | h | h
        · exact .inr (.inr (pv.bn q ((out0 hD).mp h)))
        · change InRange (stackWin (D + (stack + 488)) d) (D + (stack + 488)) q at h
          exact .inl (win309 hpre hKD c (InRange.mono h (Nat.le_add_right _ 8))).1
        · exact .inr (.inl h)
        · exact .inr (.inr (WdcKit.none_of_kept (pv.kp.trans c.kp) h))
  have hk : Kept s0.data.dmem st'.data.dmem := pv.kp.trans (c.kp.trans hk2)
  have hsp' : rspOf st'.data = B m := by rw [hsp, c.rsp, BitVec.add_assoc, bG hpre]; rfl
  have hl : ∀ q, (s0.data.dmem.get? q).isSome → live st'.data.dmem q = live s0.data.dmem q := fun q hq => by
    rw [hrk q ((pv.kp.trans c.kp) q hq), c.lv q, pv.lv q hq]
  have hri' : RegInv st'.data.dmem := hri (Reg0Alloc.regInv_same a.fx.bd.ri (fun q => c.lv q) c.kp)
  have hkb : ∀ o ∈ kbO, (o + 8 ≤ 136 ∨ 144 ≤ o) ∧ (o + 8 ≤ 624 ∨ 632 ≤ o) := by decide
  have kw : ∀ o, KeepB o → word st'.data.dmem (at' (B m) o) = word s0.data.dmem (at' (B m) o) := fun o ho => by
    have h1 := keepB_le ho
    have h2 : (o + 8 ≤ 136 ∨ 144 ≤ o) ∧ (o + 8 ≤ 624 ∨ 632 ≤ o) := by
      rcases ho with ho | ho
      · exact hkb o ho
      · omega
    rw [hX o (by omega), c.kw o (by omega) (by omega)]
    exact pv.kw o (by omega) h2.1 h2.2
  obtain ⟨fx2, hps⟩ := Fix281.moveC hpre pv.fx hf hk hsp' hcf hl hri' kw
  -- the powers
  have h24 : ∀ q, InRange (at' (B m) 1128) 24 q → st'.data.dmem.get? q = s0.data.dmem.get? q := fun q hq => by
    obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
    have e := frame_nat' hpre (o := 1128) (by decide)
    have hq' := hq
    rw [inRange_iff (by rw [e]; omega_only [h0, h8]), e] at hq'
    refine (hfA q fun hx => frNotAX hpre hKD a pv c ?_ hx).trans ((c.fb q ?_ ?_).trans (pv.h24 q hq))
    · rw [inRange_iff (by rw [hB]; omega_only [h0, h8]), hB]; omega_only [hq', h0]
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]; omega_only [hG, h0, h8]),
        toNat_add_ofNat _ _ (by omega_only [hG, h0, h8]), hG]
      omega_only [hq', h0]
    · rw [inRange_iff (by rw [frame_nat' hpre (by decide)]; omega_only [h0, h8]), frame_nat' hpre (by decide)]
      omega_only [hq', h0]
  obtain ⟨own2, hel⟩ := OwnV.keepC hpre pv.lamO (by decide) hf hk hl h24
  have hrbx : reg st'.data .rbx = reg st.data .rax := (hcs .rbx rfl).trans c.rbx
  have hb0 : (d.dmem.get? (reg st.data .rax)).isSome := by
    have := (a.mp.of_kept c.kp) 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hp1 : ∀ i < clN m + 1, ptD m d i = ptrAt m.dmem (clE m i) := fun i _ =>
    (ptD_eq hpre a c i).1.trans (ptO_fst i)
  have hp2 : ∀ i < clN m + 1, plD m d i = lenAt m.dmem (clE m i) := fun i _ => by
    have := (ptD_eq hpre a c i).2.trans (ptO_snd i); omega
  have hpt : ∀ i < clN m + 1, ∀ q, InRange (ptrAt m.dmem (clE m i)) (16 * lenAt m.dmem (clE m i)) q →
      d.dmem.get? q = m.dmem.get? q := fun i _ q hq => by
    have hro := ptO_ro hpre (m := m) i
    rw [ptO_fst, ptO_snd] at hro
    exact (c.fr q (roNS hpre hro hq)).trans (ptO_get hpre a.fx.bd (by rw [ptO_fst, ptO_snd]; exact hq))
  have hcbs := cbs309 hD hj c.cf.kept hp1 hp2 (fun i _ => clW hpre a c i (o := 24) (by decide)) hpt
  refine ⟨hpc, fx2, ⟨(vecE_keep pv.lamO.vec h24 hel).trans pv.lams, own2, ?_, ?_,
    (hcs .r14 rfl).trans (c.r14.trans a.lm.r14)⟩, by rw [hrbx, hrk _ hb0, c.lv]; exact a.lv,
    by rw [hrbx]; exact a.fr, by rw [hrbx]; exact a.nz, by rw [hrbx]; exact a.mp.of_kept (c.kp.trans hk2),
    by rw [hrbx]; exact a.nw, by rw [hrbx]; exact a.ag, (hcs .r15 rfl).trans c.r15, (hcs .r12 rfl).trans c.r12,
    (hcs .r13 rfl).trans c.r13, fun i hi => by rw [hrbx]; exact hcbs i hi, by rw [hps, ← pv.ps]; exact a.cont⟩
  · rw [hX 624 (by decide), c.kw 624 (by decide) (by decide)]; exact a.lm.w624
  · rw [hX 136 (by decide), c.kw 136 (by decide) (by decide), a.lm.w136]
    show word st.data.dmem (at' (at' (B m) 1128) 8) = word st'.data.dmem (at' (at' (B m) 1128) 8)
    rw [at2, hX 1136 (by decide), c.kw 1136 (by decide) (by decide)]

/-- **The claims' blocks' pool task.** -/
theorem b309 {D : Nat} (hp : Placed code k) (hKD : D + 448 ≤ K) (hd : ADispatchSpecRg D)
    (h36 : Spec (Labels.label X86.Code.F.New_call_36.sym) NC36Model.Pre
      fun m1 m1' => NC36Model.Post m1 m1' ∧ (RegInv m1.dmem → RegInv m1'.dmem))
    (hz : (Labels.label X86.Code.F.New_call_36.sym).toBitVec.toNat < 2 ^ 32) : B309 C K k := by
  intro m hpre phi lam st a
  obtain ⟨s0, pv⟩ := a.prev
  refine walk309 hp hpre hz a fun st1 c hpc1 => ?_
  refine adispatchRg_step (env := Env.ofMachine st1.data [] (fun _ => 0) 0) hd _ c.cf hpc1
    (apre309 hpre hKD a pv c h36) (fun p hp j hj => ?_) (fun p hp j hj => ?_)
    fun st2 hpc2 hsp2 hq hri hcf2 hcs2 => .done _ (post309 hpre hKD a pv c hpc2 hsp2 hq hri hcf2 hcs2)
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp8 : p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact fun h => frNotAX hpre hKD a pv c (inB hpre hp8 hj) (by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h)))
  · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp8 : p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact c.cf.kept _ (inStk_mE hpre (stkR hpre (o := p.1) (n := 8) hp8
      (inRange_add (frameP hpre hp8 (by decide)).2.1 hj)))

end

end

end X86.Pilot.StackOpenBasis309
