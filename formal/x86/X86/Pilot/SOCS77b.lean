module

public import X86.Pilot.SOCS77a

/-!
# `stack_open::commit`: back from `free`, `A81`, and the step `S77`
-/

namespace X86.Pilot.SOCS77

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.SOCFree X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The sums' block. -/
def F77 (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (ptrAt d (at' (B m) 64)) (capAt d (at' (B m) 64) * 16) q

/-- `free`'s frame. -/
def X77 (m : MachineData) (d : DataMem) (d1 : MachineData) (q : BitVec 64) : Prop :=
  F77 m d q ∨ InRange base size q ∨ InRange (win d1) stack q

/-- **`free`'s writes** with the walk's: below frame word 24, the registry, the sums' block. -/
theorem cls77 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState}
    {d : MachineData} (c : C77 m st d) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X77 m st.data.dmem d q) :
    (InRange (Stack K m).1 (stack + 224 + K) q ∧ q.toNat < (rspOf m).toNat - 200) ∨ InRange base size q ∨
      F77 m st.data.dmem q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  obtain ⟨hw, hw1⟩ := win77 hpre c.rsp
  have low : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat - 200 → InRange b n q →
      InRange (Stack K m).1 (stack + 224 + K) q ∧ q.toNat < (rspOf m).toNat - 200 := fun {b} {n} h1 h2 hq => by
    obtain ⟨-, hn, -⟩ := stackPart hpre (b := b) (n := n) h1 (by omega)
    have := stack_wr hpre (b := b) (n := n) h1 (by omega) hq
    rw [inRange_iff hn] at hq
    exact ⟨this, by omega⟩
  rcases h with h | h | h | h
  · exact .inl (low (by rw [eB 16 (by decide)]; omega) (by rw [eB 16 (by decide)]; omega) h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)
  · exact .inl (low hw1 (by rw [hw]; omega) h)

/-- **What `free` keeps**: the frame from 24 on, and bytes outside the stack, the registry and the sums' block. -/
theorem kp77 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState}
    {d d' : MachineData} (c : C77 m st d)
    (hf : SameOutside d.dmem d'.dmem (X77 m st.data.dmem d)) {q : BitVec 64}
    (h1 : ¬InRange (Stack K m).1 (Stack K m).2 q ∨ (rspOf m).toNat - 200 ≤ q.toNat) (h2 : ¬InRange base size q)
    (h3 : ¬F77 m st.data.dmem q) : d'.dmem.get? q = st.data.dmem.get? q :=
  (c.fr.trans hf) q fun hx => by
    rcases cls77 hpre c hx with ⟨hs, hl⟩ | hg | hF
    · rcases h1 with h1 | h1
      · exact h1 (sw hs)
      · omega
    · exact h2 hg
    · exact h3 hF

/-- **Back from `free`**: `A81`. -/
theorem post77 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a77 : A77 K k m st)
    {st1 : MachineState} (c : C77 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 81)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (X77 m st.data.dmem st1.data))
    (hlvO : ∀ q, q ≠ ptrAt st.data.dmem (at' (B m) 64) → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrameOut st.data (B m) (ws m) (F77 m st.data.dmem) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A81 K k m st2 := by
  have bd := a77.bd
  obtain ⟨hc, hbk⟩ := sm77 a77
  have hV : ∀ q, F77 m st.data.dmem q ↔ VBlk m st.data.dmem 64 q := fun q => by unfold F77 VBlk; rw [hbk]
  have hp0 : F77 m st.data.dmem (ptrAt st.data.dmem (at' (B m) 64)) :=
    inR0 (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide))
  have hlv : ∀ q, ¬F77 m st.data.dmem q → live st2.data.dmem q = live st.data.dmem q := fun q h =>
    (hlvO q fun e => h (e ▸ hp0)).trans (c.lv q)
  have kr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have bd2 := Body.keepF hpre bd (F := F77 m st.data.dmem)
    (fun q h => ⟨by
        have e := add_sub_q (ptrAt st.data.dmem (at' (B m) 64)) q
        have := a77.sm.fresh.2.1 _ ((hV q).mp h)
        rwa [e] at this, a77.smS q ((hV q).mp h), a77.smD q ((hV q).mp h)⟩)
    hcf2 (c.fr.trans hf) (fun q hx => by
      rcases cls77 hpre c hx with ⟨hs, hl⟩ | hg | hF
      · rcases SOCS60.shape60 hpre (st := st) (.inl ⟨hs, .inl hl⟩) with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · have := stk_data hpre bd.cf (sw hs)
          rw [h] at this
          exact absurd this (by decide)
      · exact .inr (.inl hg)
      · exact .inr (.inr hF)) hlv
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  have nP : ∀ q, VBlk m st.data.dmem 40 q → ¬F77 m st.data.dmem q := fun q h hF => a77.smP q ((hV q).mp hF) h
  have h40 : ∀ q, InRange (at' (B m) 40) 24 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨hs, hl⟩ := SOCS70.fr24 hpre (o := 40) (n := 24) (by decide) (by decide) (by decide) hq
    exact kp77 hpre c hf (.inr hl) (stk_notG hpre hs) fun hF =>
      freshO_not a77.sm.fresh ((hV q).mp hF) (stk_m hpre hs) (stk_notB hpre hs)
  have hpb : ∀ q, VBlk m st.data.dmem 40 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kp77 hpre c hf (.inl fun hs => freshO_not a77.pt.fresh hq (stk_m hpre hs) (stk_notB hpre hs))
      (fun hg => not_both a77.pt.fresh.2.2.2 a77.pt.fresh.1 base_nw hq hg) (nP q hq)
  have l7 := hpre.ln7
  have hle := a77.pt.vec.le
  rw [a77.ptN] at hle
  have hc40 : capAt st.data.dmem (at' (B m) 40) ≠ 0 := by omega
  have hb40 : blkAt st.data.dmem (at' (B m) 40) 16 = capAt st.data.dmem (at' (B m) 40) * 16 := by
    unfold blkAt; simp only [hc40, ite_false]
  obtain ⟨pt2, -, -, hl40⟩ := NewV.keep a77.pt h40
    (fun h0 => hlv _ (nP _ (inR0 (by rw [hb40]; omega)))) fun q hq => hcf2.kept q (nP q hq) (newv_data a77.pt hq)
  have hve : vecE st2.data.dmem (at' (B m) 40) = vecE st.data.dmem (at' (B m) 40) :=
    SOCS60.vecE_keep h40 fun q hq2 => hpb q (by
      unfold VBlk; rw [hb40]
      have : (q - ptrAt st.data.dmem (at' (B m) 40)).toNat < 16 * lenAt st.data.dmem (at' (B m) 40) := hq2
      show (q - ptrAt st.data.dmem (at' (B m) 40)).toNat < _
      rw [a77.ptN] at this
      omega)
  have nS : ∀ q, (m.dmem.get? q).isSome → ¬PsBlk m q → ¬InRange (Stack K m).1 (Stack K m).2 q →
      ¬InRange base size q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 h3 h4 =>
    kp77 hpre c hf (.inl h3) h4 fun hF => (SOCKeep.freshO_not a77.sm.fresh ((hV q).mp hF) h1 h2)
  have hps : psOf st2.data.dmem (psA m) = psOf st.data.dmem (psA m) := StackOpenPs.psOf_congr fun q hq => by
    rcases hq with hq | hq | hq | hq
    · obtain ⟨s1, s2, s3, -⟩ := hpre.psR q (.inl hq)
      exact nS q s1 (ps_notB hpre hq) s2 s3
    · obtain ⟨s1, s2, s3⟩ := SOCS60.sb_info hpre bd (SOCS55.el_sb bd hq)
      exact kp77 hpre c hf (.inl s3) s2 fun hF => a77.smS q ((hV q).mp hF) (SOCS55.el_sb bd hq)
    · have hm := (SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq))
      obtain ⟨s1, s2, s3, -⟩ := hpre.psR q (SOCKit.mk_sub hm)
      exact nS q s1 (hpre.mkB q hm) s2 s3
    · have hm := (SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq))
      obtain ⟨s1, s2, s3, -⟩ := hpre.psR q (SOCKit.mk_sub hm)
      exact nS q s1 (hpre.mkB q hm) s2 s3
  exact ⟨hpc2, by rw [hsp2, c.rsp, BitVec.add_assoc]; rfl, bd2, (hcs2 .rbp rfl).trans c.rbp, pt2,
    by rw [hl40]; exact a77.ptN, by rw [hve, hps]; exact a77.run⟩

/-- **The sums freed.** -/
theorem s77 {K k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S77 K k := by
  intro m hpre st a77
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk77 hp hpre a77 fun st1 c hpc1 => ?_
  obtain ⟨hP, hl, hne⟩ := pre77 hpre a77 c
  have hr := c.rdi
  refine CallFrame.free (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 hfree hP
    (X := X77 m st.data.dmem st1.data) (Rf := F77 m st.data.dmem) (fun d' hq => ?_) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inl ?_)
  · obtain ⟨-, -, -, hfr, hso⟩ := hq.2 _ hl hne
    rw [hr] at hfr hso
    exact ⟨hfr, hso⟩
  · intro p hp j hj hx
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hq : InRange (at' (B m) (p.1 + j)) 1 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact SOCFresh.inR0 (by decide)
    obtain ⟨hs, hlo⟩ := SOCS70.fr24 hpre (o := p.1 + j) (n := 1) (by omega) (by omega) (by decide) hq
    rcases cls77 hpre c (.inr hx) with ⟨-, h⟩ | hg | hF
    · omega
    · exact stk_notG hpre hs hg
    · obtain ⟨hc, hbk⟩ := sm77 a77
      exact freshO_not a77.sm.fresh (show VBlk m st.data.dmem 64 _ by unfold VBlk; rw [hbk]; exact hF)
        (stk_m hpre hs) (stk_notB hpre hs)
  · obtain ⟨-, -, hlvO, hfr, -⟩ := hq.2 _ hl hne
    rw [hr] at hfr hlvO
    exact post77 hpre a77 c hpc2 hsp2 hfr hlvO hcf2 hcs2

end

end

end X86.Pilot.SOCS77
