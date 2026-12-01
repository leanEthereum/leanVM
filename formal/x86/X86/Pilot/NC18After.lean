module

public import X86.Pilot.NC18Out

/-!
# `build_leaves`' pool task: the row's call's leaves out

`rowE`: the row's alias. `exitOk`: the return's pc, RSP and saved registers from the frame. `after1Step`: the leaves
into `out[r]`, to row `r + 1`'s head or the return.
-/

namespace X86.Pilot.NC18After

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Cfg

@[expose] public section

variable [XHostV]

/-- The row's alias `out + (R14 << 7)` at row `r`. -/
theorem rowE {m : MachineData} {r : Nat} {E : Env} (hl : E.load 0 32 8 = outB m)
    (h14 : E.regs .r14 = BitVec.ofNat 64 r) : rowS.eval E = rowP m r := by
  simp only [rowS, Sym.eval]
  rw [hl, h14, ev_shl7]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

/-- **The return** from the frame: the pc, RSP and the callee-saved registers. -/
theorem exitOk {m : MachineData} (hpre : Pre m) {d : MachineData} (hcf : CallFrame m (B m) (ws m) d)
    {R : List (BitVec 64 × Nat)} (hR : R[0]? = some (B m, 360)) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R (fun _ => 0) 0) S st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 352 8).eval (Env.ofMachine d R (fun _ => 0) 0)))
    (hsp : S.reg .rsp = some (.ptr 0 360)) (hpop : popsOk S 0 pushL = true) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∀ q, calleeSaved q = true → st.data.regs.get64 q = m.regs.get64 q := by
  have bM := (mapB hpre hcf.kept).1
  refine ⟨exit_ret (r := 0) hR bM (o := 352) (by decide) (hcf.word_at (by simp [ws])) hpc,
    exit_rsp hm hR hsp (k := 360) (by rw [← b352 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    exit_saved hm hR bM hpop (fun p hp => ?_) (fun q hq hn => ?_)⟩
  · simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushL]) hn

/-- **The row's call's leaves out**: into `out[r]`, to row `r + 1`'s head or the return. -/
theorem after1Step {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {r : Nat} (st : MachineState)
    (hA : After1 k m r st) : Eventually (stepX) (fun st' => Ret m st' ∨ Row k m (r + 1) st') st := by
  have hfx := hA.fx
  have hk := hfx.cf.kept
  have h1 := hfx.ge
  have h2 := hfx.lt
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨rM, rNw, -, -⟩ := mapRow hpre hk h1 h2
  let E := Env.ofMachine st.data [(B m, 360), (rowP m r, 128)] (fun _ => 0) 0
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨rM, rNw⟩, trivial⟩ (List.pairwise_pair.mpr (apRow hpre h1 h2))
  have hl32 : E.load 0 32 8 = outB m := by
    rw [load_eq (r := 0) rfl bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have hm : Match E S65 st.data := by
    have h0 : Match E (init [360, 128] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := rowP m r) (n := 128) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact rowE hl32 ((eR _).trans hfx.r14)
  have hsrc : ∀ e < 8, ∀ c < 2, (Sym.load 0 (40 + 8 * (2 * e + c)) 8).eval E = rowW m r e c := by
    intro e he c hc
    show E.load 0 (40 + 8 * (2 * e + c)) 8 = _
    rw [load_eq (r := 0) rfl bM (by omega), show 40 + 8 * (2 * e + c) = 40 + 16 * e + 8 * c by omega]
    exact hA.lv e he c hc
  ok_split wB_ok with rg0 kp0 row0 ww0 rr0 sp1 pop1 row1 ww1 rr1
  simp only [regsAre, NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at rg0 kp0
  obtain ⟨r140, sp0⟩ := rg0
  obtain ⟨kbx, k12, k13, k15⟩ := kp0
  have hnext : ∀ (S : SState) (st' : MachineState), Match E S st'.data → writesWithin S [(1, 0, 128)] = true →
      S.regions = [360, 128] → rowOk S 1 (fun i => .load 0 (40 + 8 * i) 8) = true →
      CallFrame m (B m) (ws m) st'.data ∧
      (∀ k', loN m ≤ k' → k' < r + 1 → ∀ e < 8, ∀ c < 2, word st'.data.dmem (rowA m k' e c) = rowW m k' e c) ∧
      SameOutside m.dmem st'.data.dmem (Xk m (r + 1)) := by
    intro S st' hm' hww hrr hrow
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (rowP m r + BitVec.ofNat 64 0) 128) :=
      hm'.sameOutside_range hwf hww (r := 1) (sz := 128) (lo := 0) (hi := 128) rfl rNw (by decide)
    rw [BitVec.add_zero] at hf
    refine ⟨hfx.cf.walk hm' hwf hww (r := 0) (sz := 360) rfl rfl fun q hq hne b sz' hb => ?_,
      fixNext hpre hfx (hf.mono fun q h => .inr h) (rowW_of hwf hm' (by rw [hrr]; rfl) rfl hrow hsrc)⟩
    simp only [List.mem_singleton] at hq
    subst hq
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    rw [← hb.1]
    exact (apRow hpre h1 h2).symm
  have hend : ∀ b : Bool, (endS (.reg .r15)).eval E = b → (b = true ↔ r + 1 ≠ hiN m) := by
    intro b hb
    have hr1 : r + 1 < 2 ^ 64 := by have := hpre.hiLt; omega
    simp only [endS, k1, SBool.eval, CmpOp.apply, low_W64, Sym.eval, eR, hfx.r14, hA.r15, addN] at hb
    rw [← hb]
    constructor
    · intro h he
      rw [he] at h
      simp [hiN] at h
    · intro h
      have : BitVec.ofNat 64 (r + 1) ≠ reg m .rdx := fun he => h (by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr1] at this
        exact this)
      simp [this]
  refine walk_then hp wB hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hne := (hend _ hc.1).mp rfl
    obtain ⟨hcf, hd, hf⟩ := hnext _ st' hm' ww0 rr0 row0
    refine ⟨hpc', ⟨hcf, (hm'.regs .rbx _ kbx).trans hfx.rbx, (hm'.regs .r12 _ k12).trans hfx.r12,
      (hm'.regs .r13 _ k13).trans hfx.r13, (hm'.regs .r14 _ r140).trans ?_,
      (hm'.regs .rsp _ sp0).trans (eval_ptr rfl 8), by omega, by omega, hd, hf⟩, (hm'.regs .r15 _ k15).trans hA.r15⟩
    simp only [k1, Sym.eval, eR, hfx.r14, addN]
  · have heq : r + 1 = hiN m := by
      have := hend _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hcf, hd, hf⟩ := hnext _ st' hm' ww1 rr1 row1
    obtain ⟨e1, e2, e3⟩ := exitOk hpre hfx.cf rfl hm' hpc' sp1 pop1
    refine ⟨e1, e2, post_of (fun k' g1 g2 => hd k' g1 (by omega)) (by rw [← heq]; exact hf) ⟨e3, hcf.kept, ?_⟩⟩
    exact hcf.df.trans rfl

end

end X86.Pilot.NC18After
