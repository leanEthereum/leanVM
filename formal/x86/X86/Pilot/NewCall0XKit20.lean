module

public import X86.Pilot.NewCall0XKit8
public import X86.Pilot.NewCall0XKit10
public import X86.Code.F.Field_g_pow_4c6df8db

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `g_pow` calls

`gp_call`: from a walk (writing the frame away from `XB`'s words) to a call of `g_pow(e)`: back at the return with
`XB`, the callee-saved registers, every byte outside the callee's stack (below the frame) and the registry kept, RAX
`DigH.gpE` over the entry's tables.
-/

namespace X86.Pilot.NewCall0XKit20

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit8

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `g_pow` call** from a walk's leaf. -/
theorem gp_call {k ret : Nat} {env : Env}
    (hgp : Spec (Labels.label X86.Code.F.Field_g_pow_4c6df8db.sym) GPow.Pre GPow.Post) (hpre : Pre m) (hx : PX m)
    (h0 : NewCall0XComp.M0 m i d0) {st st1 : MachineState} (hB : XB m i d0 st)
    {lim : List (Nat × Nat × Nat)}
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ lim, (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hl : xbLim lim = true) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Field_g_pow_4c6df8db.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → XB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat - 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      live st2.data.dmem = live st1.data.dmem →
      reg st2.data .rax = DigH.gpE m.dmem (reg st1.data .rdi) →
      Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 :=
      fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hF : inF lim = true := List.all_eq_true.mpr fun q hq => by
    have := hl' q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨this.1, this.2.1⟩
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 hF
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => by
    rcases hq with hq | ⟨p, hp, h1, h2⟩
    · exact hq
    · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
  have tb := tbl_st hx hfr1 h0
  obtain ⟨gl, gh, gm, glh⟩ := hx.gT
  have hZ : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n (Z m) (stack + KS + 8) := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hx.imgA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hpre.kNw
      (by show 0 < stack + KS + 8; omega_only [hK])
  have zl : Apart GPow.loT 524288 (Z m) (stack + KS + 8) := hZ loImg (by decide) (by decide)
  have zh : Apart GPow.hiT 524288 (Z m) (stack + KS + 8) := hZ hiImg (by decide) (by decide)
  have zm : Apart GPow.mT 8 (Z m) (stack + KS + 8) := hZ mImg (by decide) (by decide)
  have hF1 : (GPow.F st1.data).toNat = (R m).toNat - 96 := by
    unfold GPow.F
    rw [hsp1, toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
    omega_only [g0, g3, hK]
  have hwin : ∀ {a : BitVec 64} {n : Nat}, Apart a n (Z m) (stack + KS + 8) → Apart a n (GPow.F st1.data) 112 :=
    fun h => by unfold Apart at h ⊢; rw [hF1]; omega_only [h, g0, g2, g3, hK]
  have hpre1 : GPow.Pre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], by rw [hsp1, hR8]; omega_only [g5], ?_, ?_, ?_, gl, ?_, gh,
      name_st (l := GPow.mL) (bs := GPow.mBytes) hx hfr1 h0 mImg (by decide)
        (Loaded.bytesAt (l := GPow.mL) (bs := GPow.mBytes) hx.img (by decide +kernel)) (by decide), gm,
      hwin zl, hwin zh, hwin zm, glh⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hF1]; omega_only [g0, g2, g3, hK])
        (by rw [hF1]; omega_only [g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hF1]; omega_only [g0, g2, g3, hK])
        (by rw [hF1]; omega_only [g0, g2, g3, hK])).2
    · have := Mapped.of_bytesAt tb.1
      rwa [lo_len] at this
    · have := Mapped.of_bytesAt tb.2
      rwa [hi_len] at this
  refine call_leaf hpc hgp hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hrax, hf2, hcs, hk2, hdf2⟩ := hQ
  have hFNW : NoWrap (GPow.F st1.data) 104 := by unfold NoWrap; rw [hF1]; omega_only [g0, g6]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  have hfn : SameOutside st1.data.dmem st2.data.dmem
      (fun q => (R m).toNat - 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hf2.mono fun q hq => by
      rw [inRange_iff hFNW, hF1] at hq
      omega_only [hq, g0, g3, hK]
  have hlv2 : live st2.data.dmem = live st1.data.dmem := live_congr fun j hj => hfn _ fun hq => by
    dsimp only at hq
    rw [toNat_add_ofNat _ _ (by omega_only [hbnw, hj])] at hq
    omega_only [hq, kG, hj, g0, g2, g3, hK]
  have hB2 : XB m i d0 st2 := by
    refine xb_move hpre hB (hf1.trans hfn) (fun q hq => ?_) (fun q hq => ?_) (hk01.trans hk2)
      (hdf2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q _ => by rw [hlv2, hlv1])
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by have := (hl' p hp).2.1; omega_only [h2, this]))
      · exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · intro o' ho'
      have h832 : 832 ≤ o' := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq
      · rcases (hl' p hp).2.2 o' ho' with h | h
        · exact .inl (by omega_only [h2, h])
        · exact .inr (by omega_only [h1, h])
      · exact .inl (by omega_only [hq, h832])
  refine cont st2 hpc2 hB2 hcs hfn hlv2 ?_
  refine hrax.trans ((DigH.gpowM_eq st1.data).trans ?_)
  exact gpE_st hx hfr1 h0 _

end

end X86.Pilot.NewCall0XKit20
