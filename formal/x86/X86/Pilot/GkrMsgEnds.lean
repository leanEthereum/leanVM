module

public import X86.Pilot.GkrMsgCall
public import X86.Pilot.GkrMsgFin
public import X86.Pilot.GkrMsgWalks
public import X86.Pilot.GkrMsgWalks2

/-!
# `gkr::add_message`: the entry and the exit

The entry: the pushes and the alignment (`wE`), to the prologue's start with the frame known (`SP`). The exit: the last
walk (`w424`: the accumulators, the pops, the return), its sums the Rust's by `fin_eq`.
-/

namespace X86.Pilot.GkrMsgEnds

open X86.Sym X86.Code.F.Gkr_add_message X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.GkrMsgCall X86.Pilot.GkrMsgWalks X86.Pilot.GkrMsgWalks2 X86.Pilot.GkrMsgFin

@[expose] public section

theorem rsp_entry {m : MachineData} :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 4064) = G m + BitVec.ofNat 64 736 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

section
variable [Host]

/-- **The entry**: the pushes, the alignment, to the prologue with the frame known. -/
theorem entry {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Start kk m 10 [] st ∧ Match (E kk m st 86) SP st.data)
      ⟨m, Host.addrOf kk⟩ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapS hpre (Kept.refl m.dmem)
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hkr1 b1 b2 b3 b4 b5 b6 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkq : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .r12, .r13, .r14, .r15, .rbx],
      st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr1 q hq))
  have hrsp : rspOf st1.data = G m + BitVec.ofNat 64 736 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 4064) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    exact rsp_entry
  have hrbp : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hfS : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h := hm1.sameOutside_range hwf0 hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by decide))
      (by decide)
    simpa only [BitVec.add_zero, Nat.sub_zero, E0, Env.ofMachine_mem0] using h
  have hW : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E0 :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho
  have hcf : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW 0 (by decide)).trans (by rw [b1]; rfl)
    · exact (hW 8 (by decide)).trans (by rw [b2]; rfl)
    · exact (hW 16 (by decide)).trans (by rw [b3]; rfl)
    · exact (hW 24 (by decide)).trans (by rw [b4]; rfl)
    · exact (hW 32 (by decide)).trans (by rw [b5]; rfl)
    · exact (hW 40 (by decide)).trans (by rw [b6]; rfl)
    · refine (hfS.word fun i hi h => ?_).trans (by rw [sa48])
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  refine ⟨⟨hpc1, hcf, hfS.mono fun p h => .inr h, fun c hc => nomatch hc⟩, ?_⟩
  have h0 : Match (E kk m st1 86) (init [4800, 128, 1024, 1024, 56] [(.rsp, .ptr 0 736), (.rsi, .ptr 1 0),
      (.rdx, .ptr 2 0), (.rdi, .ptr 3 0), (.rbp, .ptr 4 40)]) st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hrsp.trans (eval_ptr rfl 736).symm,
      (hkq .rsi (by simp)).trans (ptr0 rfl).symm, (hkq .rdx (by simp)).trans (ptr0 rfl).symm,
      (hkq .rdi (by simp)).trans (ptr0 rfl).symm, hrbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  refine ((h0.withAlign ?_).withAlign ?_).withAlign ?_
  · rw [Env.base_eq (b := G m) (n := 4800) rfl]; omega
  · rw [Env.base_eq (b := eqP m) (n := 128) rfl]; exact hpre.eAl
  · rw [Env.base_eq (b := accP m) (n := 1024) rfl]; exact hpre.aAl

/-- **The exit**: the accumulators, the pops, the return. -/
theorem exit {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : At kk m 424 (LP 22) (RP 22) st) : Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  have hwf := env_ok hpre hA.start.cf.kept (Host.addrOf (kk + 0)).toBitVec
  have hm := matchSW hpre hA (by decide) 0
  have hok := w424_ok
  unfold finOk at hok
  ok_split hok with hacc hsp hpops hww hreg
  refine walk_then hp w424 hwf (by walk_ret) hA.start.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hcf := hA.start.cf
  have hS := mapS hpre hcf.kept
  refine ⟨exit_ret (r := 4) rfl hS.1 (o := 48) (by decide) (hcf.word_at (by simp [ws])) hpc1,
    exit_rsp hm1 (r := 4) rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc]; rfl), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi e he c hc q hq
    have hv := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hacc i (List.mem_range.mpr hi))
      (2 * (e / 2) + c) (List.mem_range.mpr (by omega))) (2 * (e % 2) + q) (List.mem_range.mpr (by omega))
    rw [show 256 * i + 32 * (2 * (e / 2) + c) + 8 * (2 * (e % 2) + q) = 256 * i + accOff e c q by
      unfold accOff; omega] at hv
    have h := wordAt hpre hA.start hm1 hreg (r := 2) rfl (by unfold accOff; omega) hv
    rw [baseR2] at h
    rw [h]
    exact fin_eq m hi hc hq
  · refine (hA.start.fr.trans (hm1.sameOutside_within hwf hww)).mono fun p h => ?_
    rcases h with h | ⟨q, hq, b, sz, hb, h1, h2⟩
    · exact .inr h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have a0 := hpre.aNw
      unfold NoWrap at a0
      rcases hq with rfl | rfl
      · simp only [Env.ofMachine_regions, R] at hb
        cases hb
        exact .inr (.inl ((inRange_iff (by omega)).mpr (by simp only at h1 h2; omega)))
      · simp only [Env.ofMachine_regions, R] at hb
        cases hb
        exact .inl ((inRange_iff a0).mpr (by simp only at h1 h2; omega))
  · refine exit_saved hm1 (r := 4) rfl hS.1 hpops (fun p hp => ?_) fun q hq hn => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn
  · exact hcf.kept.trans (hm1.kept hwf)
  · exact hm1.df.trans hcf.df

end

end

end X86.Pilot.GkrMsgEnds
