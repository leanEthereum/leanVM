module

public import X86.Pilot.NC18Kit

/-!
# `build_leaves`' pool task: the entry

The points: the row head (`Row`), the return (`Ret`). `inK`: a frame byte below the return address is in the stack.
`entry`: the pushes, the columns, `hi` and the output's base stored; the return for an empty range, else row `lo`'s
head.
-/

namespace X86.Pilot.NC18Entry

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit

@[expose] public section

variable [XHostV]

/-- Row `r`'s head. -/
structure Row (k : Nat) (m : MachineData) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  fx : Fix m r st.data
  r15 : reg st.data .r15 = reg m .rdx

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- A frame byte below the return address is in the stack. -/
theorem inK {m : MachineData} (hpre : Pre m) {lo n : Nat} {q : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 lo) n q)
    (hle : lo + n ≤ 352) : InRange (K m) 1456 q := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hb : NoWrap (B m) 360 := (mapB hpre (Kept.refl _)).2
  unfold NoWrap at hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd h (Nat.not_lt_zero _)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- The closure apart from the frame. -/
theorem cB {m : MachineData} (hpre : Pre m) : Apart (cloP m) 40 (B m) 360 := by
  obtain ⟨g1, -, -, -⟩ := geo hpre
  have a : Apart (cloP m) 40 (K m) 1464 := (hpre.rd (cloP m, 40) (by simp)).1
  unfold Apart at a ⊢
  omega

omit [XHostV] in
theorem b352 (m : MachineData) : B m + BitVec.ofNat 64 352 = rspOf m := below_add _ _

/-- **The entry**: the return for an empty range, else row `lo`'s head. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ Row k m (loN m) st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨bM, bW⟩ := mapB hpre (Kept.refl m.dmem)
  let E := Env.ofMachine m [(B m, 360), (cloP m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨hpre.cMap, hpre.cNw⟩, trivial⟩ (List.pairwise_pair.mpr (cB hpre).symm)
  have hm : Match E SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 352).trans (b352 m)).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hsp0 hcs0 hww0 hr0 hrg1 hkp1 hm1 hpush1 hww1 hr1
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ hiN m ≤ loN m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hfr : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st'.data →
      writesWithin S lim = true → lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 352)) = true →
      SameOutside m.dmem st'.data.dmem (InRange (K m) 1456) := fun S st' lim hm' hww hl =>
    (hm'.sameOutside_range hwf hww (r := 0) (lo := 0) (hi := 352) rfl (bW.mono (by omega)) hl).mono
      fun q h => inK hpre h (by omega)
  simp only [regsAre, memIs, pushL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hrg1 hm1 hpush1
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hrg1
  obtain ⟨q1, q2, q3⟩ := hm1
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpush1
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hes := (hcond _ hc.1).mp rfl
    have hf := hfr _ st' _ hm' hww0 (by decide)
    exact ⟨exit_ret (r := 0) rfl bM (o := 352) (by decide) (by rw [b352]) hpc',
      exit_rsp hm' rfl hsp0 (k := 360) (by rw [← b352 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun r h1 h2 => absurd h2 (by omega), hf.mono fun q h => .inr h, hm'.calleeSaved hcs0, hm'.kept hwf, hm'.df⟩
  · have hlt : loN m < hiN m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hW : ∀ o, o + 8 ≤ 360 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym wA.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 360) (by rw [hr1]; rfl) rfl ho
    have hcf : CallFrame m (B m) (ws m) st'.data := by
      refine ⟨fun p hp' => ?_, hm'.df, hm'.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine (hW 16 (by decide)).trans ?_
        rw [q1]
        exact (load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl
      · exact (hW 24 (by decide)).trans (by rw [q2]; rfl)
      · refine (hW 32 (by decide)).trans ?_
        rw [q3]
        exact (load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl
      · exact (hW 304 (by decide)).trans (by rw [p1]; rfl)
      · exact (hW 312 (by decide)).trans (by rw [p2]; rfl)
      · exact (hW 320 (by decide)).trans (by rw [p3]; rfl)
      · exact (hW 328 (by decide)).trans (by rw [p4]; rfl)
      · exact (hW 336 (by decide)).trans (by rw [p5]; rfl)
      · exact (hW 344 (by decide)).trans (by rw [p6]; rfl)
      · refine (hW 352 (by decide)).trans ?_
        show (loadSym wA.S1.mem 0 352 8).eval E = _
        rw [beq_iff_eq.mp wA_r352]
        show E.load 0 352 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl bM (by decide), b352]
    refine ⟨hpc', ⟨hcf, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, hlt, fun r h1 h2 => absurd h2 (by omega), ?_⟩, ?_⟩
    · exact (hm'.regs .rbx _ s1).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl)
    · exact (hm'.regs .r12 _ s3).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl)
    · exact (hm'.regs .r13 _ s4).trans ((load_eq (r := 1) rfl hpre.cMap (by decide)).trans rfl)
    · refine (hm'.regs .r14 _ s5).trans ?_
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (reg m .rsi).isLt).symm)
    · exact (hm'.regs .rsp _ s2).trans (eval_ptr rfl 8)
    · exact (hfr _ st' _ hm' hww1 (by decide)).mono fun q h => .inl h
    · exact hm'.regs .r15 _ s6

end

end X86.Pilot.NC18Entry
