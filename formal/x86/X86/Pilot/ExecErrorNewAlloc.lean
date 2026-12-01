module

public import X86.Pilot.ExecErrorNewTurn

/-!
# `ExecError::new`: the name's copy

From `__rust_alloc(L, 1)` with the name at `src`: the block (nonnull, `MallocKit.NonNull`), `memcpy` of the name into
it, to directive 41 (`At41`).
-/

namespace X86.Pilot.ExecErrorNew

open X86.Sym X86.Code.F.New_d537d7ad X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The name's bytes are a source of the copy. -/
theorem Name.src {m : MachineData} (hpre : Pre m) {src L : BitVec 64} (h : Name m src L) : SrcOk m src L.toNat := by
  rcases h with ⟨J, hJ, -, -, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · exact hpre.names J hJ
  · exact hpre.anon

omit [AllocModel] [XHostV] in
theorem zc_eq (m : MachineData) : R 64 m - BitVec.ofNat 64 40 = Zc m := by
  unfold R Zc
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

/-- **The copy**: `__rust_alloc(L, 1)`, `memcpy` of the name, to directive 41. -/
theorem allocPath {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m)
    (st : MachineState) (hC : CallPt k m st) :
    Eventually (stepX) (fun st' => ∃ src L buf, At41 k m src L buf st') st := by
  obtain ⟨hpc, hret, src, L, hA⟩ := hC
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  obtain ⟨hRm, hRn, hRG, aRp, aRo, aRc⟩ := hpre.geo
  have hs0 := hs.sp
  have w0 := hs.wNw
  have r0 := hRn
  have hz0 := hpre.zLo
  unfold NoWrap at w0 r0
  have hS := hA.name.src hpre
  have hk1 : Kept m.dmem st.data.dmem := hA.cf.kept
  have hpre1 := rustAllocPre hs hA.rsp hk1 hA.cf.df (by unfold RustAlloc.alignOf; rw [hA.rsi]; rfl)
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 34) ⟨hpc, hret⟩ hra hpre1
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, -, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hs hA.rsp hk1 hA.frame hq
  rw [hA.rdi] at hF hadd hfr hfr1
  have hLn : 0 < L.toNat := by
    rcases Nat.eq_zero_or_pos L.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq h) hA.l0
    · exact h
  have hFn := hF.1
  unfold NoWrap at hFn
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 64 m) (ws m) st2.data := hA.cf.call hsv hfr1 fun p hp j hj hx => by
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eqR, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hA.rsp])
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq => hsv.1 q hq
  have hRm2 : Mapped st2.data.dmem (R 64 m) 72 := hRm.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec
  have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok with hbx3 hdi3 hsi3 hdx3 hsp3 hsm3 hww3 hr3
  have hs3 := same_spec hsm3
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_, fun st3 ⟨hm3, _, hpc3⟩ => ?_,
    trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (R 64 m) 8) := by
    have h := hm3.sameOutside_range hwfB hww3 (r := 0) (sz := 72) (lo := 0) (hi := 8) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hcf3 : CallFrame m (R 64 m) (ws m) st3.data :=
    hcf2.walk hm3 hwfB hww3 (r := 0) (sz := 72) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hk3 : Kept m.dmem st3.data.dmem := hcf3.kept
  have hsp3' : rspOf st3.data = R 64 m := (hm3.regs .rsp _ hsp3).trans (ptr0 rfl)
  have hdst : Memcpy.dst st3.data = reg st2.data .rax := hm3.regs .rdi _ hdi3
  have hsrc : Memcpy.src st3.data = src :=
    (hm3.regs .rsi _ hsi3).trans ((hreg .r13 rfl).trans hA.r13)
  have hlen : Memcpy.len st3.data = L.toNat := by
    unfold Memcpy.len
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ hdx3]
    show (reg st2.data .r15).toNat = _
    rw [hreg .r15 rfl, hA.r15]
  have hzone : Memcpy.zone st3.data = Zc m := by unfold Memcpy.zone; rw [hsp3', zc_eq]
  have asp : Apart (reg st2.data .rax) L.toNat src L.toNat := AllocZeroed.fresh_apart hF hLn hS.map hLn hS.nw
  have azp : Apart (reg st2.data .rax) L.toNat (Zc m) 48 :=
    AllocZeroed.fresh_apart hF hLn hpre.zMap (by decide) hpre.zNw
  -- The name's bytes, as at the entry, up to the copy.
  have hsk : ∀ i < L.toNat, st3.data.dmem.get? (src + BitVec.ofNat 64 i) = m.dmem.get? (src + BitVec.ofNat 64 i) :=
    fun i hi => by
      have aSR := hS.frame hpre
      have e1 : ¬InRange (R 64 m) 8 (src + BitVec.ofNat 64 i) := fun hx => by
        unfold Apart at aSR
        have sN := hS.nw
        unfold NoWrap at sN
        revert hx
        range_omega
      have e2 : ¬(InRange (reg st2.data .rax) L.toNat (src + BitVec.ofNat 64 i) ∨ InRange base size
          (src + BitVec.ofNat 64 i) ∨ InRange (WR 64 m) (stack + 32 + 64) (src + BitVec.ofNat 64 i)) := fun hx => by
        rcases hx with hx | hx | hx
        · exact not_inRange_of_apart asp.symm hS.nw hF.1 hi hx
        · exact not_inRange_of_apart hS.g hS.nw base_nw hi hx
        · exact not_inRange_of_apart (hS.w.mono (Nat.le_refl _) (by omega)) hS.nw (hs.wNw.mono (by omega)) hi hx
      rw [hf3 _ e1, hfr _ e2]
  have hpreM : Memcpy.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm3.df.trans (hcf2.df.trans hs.df)⟩
    · rw [hdst, hlen]; exact hF.2.2.1.of_kept (hm3.kept hwfB)
    · rw [hdst, hlen]; exact hF.1
    · rw [hsrc, hlen]; exact hS.map.of_kept hk3
    · rw [hsrc, hlen]; exact hS.nw
    · rw [hdst, hsrc, hlen]; exact asp
    · rw [hzone]; exact hpre.zMap.of_kept hk3
    · rw [hzone]; exact hpre.zNw
    · rw [hdst, hlen, hzone]; exact azp
    · rw [hsrc, hlen, hzone]; exact hS.z
    · rw [hsp3', hR]; have := hpre.al; omega
  refine call_leaf hpc3 hmc hpreM fun st4 hpc4 hsp4 hq4 => .done _ ?_
  obtain ⟨hby, -, hf4, hsv4⟩ := hq4
  rw [hdst, hsrc, hlen] at hby
  rw [hdst, hlen, hzone] at hf4
  have hcf4 : CallFrame m (R 64 m) (ws m) st4.data := hcf3.call hsv4 hf4 fun p hp j hj hx => by
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · have z0 := hpre.zNw
      unfold NoWrap at z0
      have hZ : (Zc m).toNat = (rspOf m).toNat - 104 := toNat_below hz0
      revert hx
      range_omega
  have hr : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st4.data q = reg st.data q := fun q hq => by
    have hcs : calleeSaved q = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv4.1 q hcs).trans ((hm3.regs q _ (hs3 q hq)).trans (hreg q hcs))
  have hk4 : Kept st2.data.dmem st4.data.dmem := (hm3.kept hwfB).trans hsv4.2.1
  have hlv : ∀ a, live st4.data.dmem a = live st2.data.dmem a := by
    intro a
    have b0 := base_nw (self := ‹AllocModel›)
    have g := hRG
    unfold NoWrap at b0
    unfold Apart at g
    rw [live_eq hf4 (fun i hi h => h.elim (not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi)
      (not_inRange_of_apart (hpre.zG.mono (by omega) (Nat.le_refl _)).symm base_nw (hpre.zNw.mono (by omega)) hi)),
      live_eq hf3 (fun i hi h => by revert h; range_omega)]
  refine ⟨src, L, reg st2.data .rax, hpc4, hsp4.trans (by rw [hsp3']), (hsv4.1 .rbx rfl).trans (hm3.regs .rbx _ hbx3),
    (hr .r15 (by simp)).trans hA.r15, (hr .rbp (by simp)).trans hA.rbp, (hr .r12 (by simp)).trans hA.r12,
    (hr .r14 (by simp)).trans hA.r14, hcf4, hA.name, fun h => absurd h hA.l0,
    fun _ => ⟨⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk4, hF.2.2.2⟩, ?_,
      ⟨by rw [hlv]; exact hadd.1, fun a ha => (hlv a).trans (hadd.2 a ha), hadd.3⟩⟩,
    ((hfr.trans hf3).trans hf4).mono fun a ha => ?_⟩
  · rw [hby]
    unfold X86.bytesOf
    exact List.map_congr_left fun i hi => by rw [hsk i (List.mem_range.mp hi)]
  · rcases ha with ((ha | ha | ha) | ha) | (ha | ha)
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ((show InRange (WR 64 m) (stack + 32 + 64) a from ha).mono (by omega))))
    · rw [r_eqR] at ha
      exact .inr (.inr (.inl (ha.widen (by omega) (hs.wNw.mono (by omega)) (by decide))))
    · exact .inl ha
    · exact .inr (.inr (.inr ha))
end

end

end X86.Pilot.ExecErrorNew
