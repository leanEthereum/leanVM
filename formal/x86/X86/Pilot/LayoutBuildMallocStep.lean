module

public import X86.Pilot.LayoutBuildMallocOk

/-!
# `cpu::layout::build`: `MallocOk`, the step

`afterM`: from `malloc`'s return (`afterMalloc`) by `wM` to block 6; `mallocOk`: the entry walk `wE`, its three
leaves (the count's trap, a zero count, `malloc`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildWalks
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem keepR' [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

section
variable [AllocModel] [XHost]

omit [XHost] in
theorem fB {D : Nat} {m : MachineData} (hN : Nums D m) : B0 m + BitVec.ofNat 64 8 = F m :=
  (f_off hN 0 (by decide)).symm.trans (BitVec.add_zero _)

omit [AllocModel] [XHost] in
/-- The frame's words lie in region 0, 8 bytes up at least. -/
theorem wsx_off {m : MachineData} : ∀ p ∈ wsx m, 16 ≤ p.1 ∧ p.1 ≤ 744 := by
  intro p hp
  simp only [wsx, ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp

omit [XHost] in
/-- A frame word's byte: data memory at the entry, off the registry and `malloc`'s window. -/
theorem frameByte {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {o i : Nat}
    (ho : 16 ≤ o ∧ o ≤ 744) (hi : i < 8) :
    (m.dmem.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome ∧
      ¬InRange base size (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬InRange (MallocKit.W 752 m) stack (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have e : F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i = B0 m + BitVec.ofNat 64 (o + i + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, f_off hN (o + i) (by omega)]
  have hj : o + i + 8 < 760 := by omega
  rw [e]
  refine ⟨b0m _ hj, not_inRange_of_apart b0g b0n base_nw hj, fun hx => ?_⟩
  have r0 := hN.r0
  have big := hN.big
  have top := hN.top
  have hb := hN.b0
  have wt : (MallocKit.W 752 m).toNat = (rspOf m).toNat - (stack + 752) := by
    unfold MallocKit.W
    exact toNat_below (by omega_only [r0, big])
  have nw : (MallocKit.W 752 m).toNat + stack ≤ 2 ^ 64 := by rw [wt]; omega_only [r0, big, top]
  have hx' := (inRange_iff nw).mp hx
  rw [wt, toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top, hj]), hb] at hx'
  have h2 := hx'.2
  omega_only [h2, r0, big]

/-- **Past `malloc`** (a nonzero count): `wM` to block 6. -/
theorem afterM {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) {m : MachineData} (h : Pre D TP m)
    (hz : gpn m ≠ 0) {st st3 : MachineState} (hdi : (reg st.data .rdi).toNat = 8 * gpn m)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (gpn m)) (h13 : reg st.data .r13 = layP m)
    (h14 : reg st.data .r14 = execP m) (h15 : reg st.data .r15 = outOf m)
    (hsp2 : rspOf st.data = R 752 m) (hk2 : Kept m.dmem st.data.dmem)
    (hfr2 : SameOutside m.dmem st.data.dmem (InRange (R 752 m) 752)) (hcf2 : CallFrame m (F m) (wsx m) st.data)
    (hpc3 : st3.pc = Host.addrOf (k + 28)) (hsp3 : rspOf st3.data = rspOf st.data + 8#64)
    (hq : NonNull MallocPost st.data st3.data) :
    Eventually stepX (fun st' => ∃ G, At6 D k m G st') st3 := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  obtain ⟨h0, hF, -, hadd, hfrm, hfr1, hsv⟩ := afterMalloc (stk h) hsp2 hk2 hfr2 hq
  rw [hdi] at hF hadd hfrm hfr1
  have hcf3 : CallFrame m (F m) (wsx m) st3.data := hcf2.call hsv hfr1 fun p hp i hi hx => by
    obtain ⟨hs, hg, hw⟩ := frameByte h (wsx_off p hp) hi
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF hs hx
    · exact hg hx
    · exact hw hx
  have hk3 := hcf3.kept
  have hwf3 : (Env.ofMachine st3.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk3, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hd3 : rspOf st3.data = B0 m + BitVec.ofNat 64 8 := hsp3.trans (by rw [hsp2]; rfl)
  have hm3 : Match (Env.ofMachine st3.data [(B0 m, 760)] (fun _ => 0) 0) SM st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hd3.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wM_ok with e_di e_sp e_k e_mem e_rg
  have hcs : ∀ q, calleeSaved q = true → reg st3.data q = reg st.data q := hsv.1
  have g8 : 8 * gpn m ≠ 0 := by omega
  have hG0 : m.dmem.get? (reg st3.data .rax) = none := by
    have := hF.2.1 0 (by omega)
    rwa [BitVec.add_zero] at this
  refine walk_then hp wM hwf3 (by walk_ret) hpc3 hm3
    ⟨fun st4 ⟨hm4, _, hpc4⟩ => .done _ ?_, fun st4 ⟨_, hc4, _⟩ => ?_, trivial⟩
  · have hd4 : st4.data.dmem = st3.data.dmem := Match.dmem_eq hm4 hwf3 e_mem
    have kk : ∀ q ∈ [Reg64.rax, .rbx, .r13, .r14, .r15], reg st4.data q = reg st3.data q :=
      fun q hq => keepR' hm4 e_k hq
    refine ⟨reg st3.data .rax, hpc4, (hm4.regs .rsp _ e_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      kk .rax (by simp), ?_, ((kk .rbx (by simp)).trans (hcs .rbx rfl)).trans hbx,
      ((kk .r13 (by simp)).trans (hcs .r13 rfl)).trans h13, ((kk .r14 (by simp)).trans (hcs .r14 rfl)).trans h14,
      ((kk .r15 (by simp)).trans (hcs .r15 rfl)).trans h15,
      ⟨fun p hp => hd4 ▸ hcf3.words p (List.mem_append_left _ hp), hm4.df.trans hcf3.df, hd4 ▸ hcf3.kept⟩,
      fun p hp => hd4 ▸ hcf3.words p (List.mem_append_right _ hp),
      ⟨fun e => absurd e g8, fun _ => ⟨h0, hd4 ▸ hadd.1, hd4 ▸ hF.2.2.1, hF.1, hF.2.2.2, hF.2.1⟩⟩,
      ⟨hd4 ▸ hfrm.mono fun q hq => ?_, fun q hq => ?_⟩, fun q hq => ?_⟩
    · exact ((hm4.regs .rdi _ e_di).trans (hcs .rbx rfl)).trans hbx
    · rcases hq with hx | hx | hx
      · rcases hs : m.dmem.get? q with _ | b
        · exact .inr (.inr rfl)
        · exact absurd hx (RustAlloc.not_fresh hF (by rw [hs]; rfl))
      · exact .inr (.inl hx)
      · refine .inl ?_
        have r0 := hN.r0
        have big := hN.big
        have top := hN.top
        have hw := hN.w
        have wt : (MallocKit.W 752 m).toNat = (rspOf m).toNat - (stack + 752) := by
          unfold MallocKit.W
          exact toNat_below (by omega_only [r0, big])
        have nw : (MallocKit.W 752 m).toNat + (stack + 752) ≤ 2 ^ 64 := by rw [wt]; omega_only [r0, big, top]
        have hx' := (inRange_iff nw).mp hx
        rw [wt] at hx'
        refine (inRange_iff (h.wNw.mono (by omega))).mpr ?_
        rw [hw]
        have h1 := hx'.1
        have h2 := hx'.2
        omega_only [h1, h2, r0, big]
    · have hne : q ≠ reg st3.data .rax := by
        rintro rfl
        rw [hG0] at hq
        exact absurd hq (by decide)
      rw [hd4]
      exact hadd.2 q hne
    · refine List.mem_singleton.mpr (Classical.byContradiction fun hne => hq ?_)
      rw [hd4]
      exact hadd.2 q hne
  · exfalso
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval
      (Env.ofMachine st3.data [(B0 m, 760)] (fun _ => 0) 0) = false := hc4.1
    simp only [SBool.eval, Sym.eval, andz, Bool.not_eq_false', beq_iff_eq] at h1
    exact h0 h1

end

end

end X86.Pilot.LayoutBuild
