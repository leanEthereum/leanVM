module

public import X86.Pilot.WitPHOwn
public import X86.Pilot.WitPHEqtPre
public import X86.Pilot.PushSiteKit

/-!
# `Witness::prove`'s head: `free` of a block the call owns

From a call site (`CS`) with RDI a block the call allocated (`FreshB`), apart from the transcript (`NPs`): `free`'s
precondition (`hcBase`, `Owned`), and back from it `Body`, `Sep`, the transcript's bytes kept (`hfCall`), the
transcript (`hfTr`), the frame words above the walk's bytes (`hfFw`), the vectors whose blocks lie apart from the
freed one (`hfOwn`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE psOf PSOk PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (PsCap)
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.Prove2Model (Openings)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone cfo_then aG mapped_get none_of_kept
  stkR nb2)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **What `free` of `(p, n)` changes** at the call `d1`: the block, the registry, the window. -/
def FX (p : BitVec 64) (n : Nat) (d1 : MachineData) (q : BitVec 64) : Prop :=
  InRange p n q ∨ InRange base size q ∨ InRange (win d1) stack q

/-- An allocator's precondition at a call site. -/
theorem hcBase {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) : Base st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have eW := cx_w hK hpre (w := stack) (by omega)
  have hwin : win st1.data = G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 stack := by unfold win; rw [h.sp]
  obtain ⟨wM, wN, wG⟩ := bd_stk hpre (by omega) bd (b := win st1.data) (n := stack + 8)
    (by rw [hwin, eW]; omega) (by rw [hwin, eW]; omega)
  refine ⟨by rw [h.sp, toNat_add_ofNat _ _ (by omega)]; omega, wM.of_kept h.k1, wN, wG, ?_⟩
  rw [h.df, bd.cf.df]
  exact hpre.stk.df

omit [XHostV] in
/-- The window of a call site in `CX`'s form. -/
theorem fx_cx {m : MachineData} {st st1 : MachineState} {L : Nat}
    (h : CS m L st st1) {p : BitVec 64} {n : Nat} {q : BitVec 64} (hq : FX p n st1.data q) :
    InRange p n q ∨ CX m 32 0 stack st1.data q := by
  rcases hq with h' | h' | h'
  · exact .inl h'
  · exact .inr (.inr (.inr (.inl h')))
  · unfold win at h'; rw [h.sp] at h'; exact .inr (.inr (.inr (.inr h')))

omit [XHostV] [AllocModel] in
theorem fresh_ne {m : MachineData} {p q : BitVec 64} {n : Nat} (hn : 0 < n) (hF : FreshB m p n)
    (hq : (m.dmem.get? q).isSome) (hb : ¬PsBlocks m q) : q ≠ p := fun e => by
  subst e
  rcases hF 0 hn with h' | h'
  · rw [BitVec.add_zero] at h'; rw [h'] at hq; exact absurd hq (by decide)
  · rw [BitVec.add_zero] at h'; exact hb h'

omit [XHostV] [AllocModel] in
theorem fresh_in {m : MachineData} {p q : BitVec 64} {n : Nat} (hF : FreshB m p n) (hq : InRange p n q) :
    m.dmem.get? q = none ∨ PsBlocks m q := by
  obtain ⟨i, hi, rfl⟩ := PushSiteKit.of_inRange hq
  exact hF i hi

/-- **`free` of a block the call owns** from a call site: the continuation gets `free`'s frame, `Body`, `Sep` and
the transcript's bytes kept. -/
theorem hfCall {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) {L : Nat} (h : CS m L st st1)
    {p : BitVec 64} {n : Nat} (hn : 0 < n) (hdi : reg st1.data .rdi = p) (hp0 : p ≠ 0)
    (hlv : live st.data.dmem p = some n) (hM : Mapped st.data.dmem p n) (hN : NoWrap p n)
    (hG : Apart p n base size) (hF : FreshB m p n) (hP : NPs m st.data.dmem p n) {env : Env} {i : Nat}
    (hpc1 : Stop.Ok env k st1 (.call "free" i)) {Q : MachineState → Prop}
    (cont : ∀ st2, st2.pc = Host.addrOf (k + i) → rspOf st2.data = rspOf st1.data + 8#64 →
      SameOutside st1.data.dmem st2.data.dmem (FX p n st1.data) →
      (∀ q, ¬InRange p n q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome) →
      (∀ q, q ≠ p → live st2.data.dmem q = live st1.data.dmem q) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      Body K m st2 → (∃ dg, Sep K m dg st2.data.dmem) →
      (∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  have hlv1 : live st1.data.dmem p = some n := by rw [hcWalkLive hK hpre h]; exact hlv
  have hstk : ∀ q, InRange p n q → ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    WitPHead.fresh_stk hK hpre (fresh_in hF hq)
  have hA : Apart p n (win st1.data) (stack + 8) := by
    have eW := cx_w hK hpre (w := stack) (by omega)
    have hwin : win st1.data = G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 stack := by unfold win; rw [h.sp]
    rw [hwin]
    exact freshApart hK hpre hn (by omega) hF (by rw [eW]; omega) (by rw [eW]; omega)
  have hpre1 : FreePre st1.data := ⟨hcBase hK hpre bd h, .inr ⟨n, by
    rw [hdi]; exact ⟨hlv1, hM.of_kept h.k1, hN, hG, hA⟩⟩⟩
  refine CallFrame.free (hcCf hK hpre bd h) hpc1 hfree hpre1 (X := FX p n st1.data) (Rf := InRange p n)
    (fun d' hq => by
      obtain ⟨-, h2⟩ := hq
      obtain ⟨-, -, -, hfr, hsv⟩ := h2 n (by rw [hdi]; exact hlv1) (by rw [hdi]; exact hp0)
      rw [hdi] at hfr hsv
      exact ⟨hfr, hsv⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro w hw j hj hc
    rcases fx_cx h hc with h' | h'
    · simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hp48 : w.1 ≤ 48 := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have pb := gm.pb
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h'
      have e : (PB m + BitVec.ofNat 64 (w.1 + j)).toNat = (PB m).toNat + (w.1 + j) :=
        toNat_add_ofNat _ _ (by omega)
      exact hstk _ h' (stack_in hpre (by omega) (b := PB m + BitVec.ofNat 64 (w.1 + j)) (n := 1)
        (by rw [e]; omega) (by rw [e]; omega)
        (by have := StackOpenPs.inR (a := PB m + BitVec.ofNat 64 (w.1 + j)) (o := 0) (n := 1) (by decide)
            rwa [BitVec.add_zero] at this))
    · exact hcWs hK hpre bd h hx w hw j hj h'
  obtain ⟨-, h2⟩ := hq
  obtain ⟨-, hlv2, hlvO, hf, hsv⟩ := h2 n (by rw [hdi]; exact hlv1) (by rw [hdi]; exact hp0)
  rw [hdi] at hf hsv hlv2 hlvO
  have hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    (h.f1.trans hf) q fun hc => by
      rcases hc with h' | h'
      · exact hcPs hK hpre bd sep h hx hq (.inl h')
      · rcases fx_cx h h' with h'' | h''
        · obtain ⟨i, hi, rfl⟩ := PushSiteKit.of_inRange h''
          exact (hP i hi).1 hq
        · exact hcPs hK hpre bd sep h hx hq (.inr h'')
  have cls := hcCls hK hpre h hx
  have bd2 : Body K m st2 := by
    refine ⟨?_, ⟨hcf2.words, hcf2.df.trans bd.cf.df, fun q hq hm => ?_⟩,
      (bd.fr.trans (h.f1.trans hf)).mono fun q hc => ?_, fun q hq1 hb => ?_⟩
    · rw [hsp2, h.sp, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
      exact below_add (B m) 32
    · by_cases hin : InRange p n q
      · rcases fresh_in hF hin with h' | h'
        · rw [h'] at hm; exact absurd hm (by decide)
        · exact absurd h' hq
      · exact hcf2.kept q hin (bd.cf.kept q hq hm)
    · refine hc.elim id fun hc => ?_
      have toWr : ∀ q, (InRange (G m + BitVec.ofNat 64 24) L q ∨ CX m 32 0 stack st1.data q) → Wr K m q :=
        fun q hc => by
          rcases cls q hc with h' | h' | h'
          · exact .inr (.inr (.inl h'))
          · exact .inr (.inr (.inr (.inl h')))
          · rcases bd_gone bd (none_of_kept h.k1 h') with h'' | h''
            · exact .inr (.inr (.inr (.inr (.inl h''))))
            · exact .inr (.inr (.inr (.inr (.inr h''))))
      rcases hc with h' | h'
      · exact toWr q (.inl h')
      · rcases fx_cx h h' with h'' | h''
        · rcases fresh_in hF h'' with h3 | h3
          · exact .inr (.inr (.inr (.inr (.inl h3))))
          · exact .inr (.inr (.inr (.inr (.inr h3))))
        · exact toWr q (.inr h'')
    · rw [hlvO q (fresh_ne hn hF hq1 hb), hcWalkLive hK hpre h q]
      exact bd.lv q hq1 hb
  refine cont st2 hpc2 hsp2 hf hsv.2.1 hlvO hcs2 bd2 ?_ hps
  obtain ⟨dg, hs⟩ := sep
  refine ⟨dg, fun q hq => ?_⟩
  obtain ⟨e, s, ns, nr, np⟩ := hs q hq
  refine ⟨((h.f1.trans hf) q fun hc => ?_).trans e, s, ns, nr, np⟩
  rcases hc with h' | h'
  · rcases cls q (.inl h') with h'' | h'' | h''
    · exact ns h''
    · exact nr h''
    · have := h.k1 q (by rw [e]; exact s); rw [h''] at this; exact absurd this (by decide)
  · rcases fx_cx h h' with h'' | h''
    · obtain ⟨i, hi, rfl⟩ := PushSiteKit.of_inRange h''
      exact (hP i hi).1 (sep_ps hs hq)
    · rcases cls q (.inr h'') with h3 | h3 | h3
      · exact ns h3
      · exact nr h3
      · have := h.k1 q (by rw [e]; exact s); rw [h3] at this; exact absurd this (by decide)

end

end

end X86.Pilot.WitPHead
