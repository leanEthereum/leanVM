module

public import X86.Pilot.AddScalarDefs
public import X86.Cfg.Tac2
public meta import X86.Code.F.Add_scalar_364b598d
public meta import X86.Sym

/-!
# `ProverState::add_scalar`: the entry and `absorb`

The pushes and the call `absorb(self, c0, c1, 1)` (`wA`, `absPre` its precondition), and the state back from it
(`Hd`: the lanes `laneA`, the count `nA`).
-/

namespace X86.Pilot.AddScalar

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddScalarWalks
  X86.Code.F.Add_scalar_364b598d
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

def absL : Label := X86.Code.F.Absorb_b294ecf2.sym

theorem keep_of [Labels] {E : Env} {S : SState} {d : MachineData} {qs : List Reg64} (hm : Match E S d)
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

variable [AllocModel] [XHostV]

/-- The frame's bytes lie in the stack window. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 48 q) :
    InRange (W 384 m) (stack + 384) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hB, hW, h0, w0, h, this]

omit [AllocModel] [XHostV] in
theorem inRange_le {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hle : n ≤ n') : InRange a n' q := by
  unfold InRange at *
  omega

/-- `self`'s first 232 bytes miss the frame. -/
theorem self_outB {m : MachineData} (hpre : Pre m) :
    ∀ i < 232, ¬InRange (B m) 48 (selfOf m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  intro i hi
  rw [inRange_iff (by omega_only [hB, hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [s0, hi])]
  omega_only [hB, hW, h0, w0, s0, sW, hi]

/-- `absorb`'s precondition at the call, after writes to the frame only. -/
theorem absPre {m d : MachineData} (hpre : Pre m) (hrdi : reg d .rdi = selfOf m) (hsp : rspOf d = B m)
    (hf : SameOutside m.dmem d.dmem (InRange (B m) 48)) (hk : Kept m.dmem d.dmem) : FsAbsorb.Pre d := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  have hs : FsAbsorb.selfOf d = selfOf m := hrdi
  have hw : ∀ o, o + 8 ≤ 232 → word d.dmem (selfOf m + BitVec.ofNat 64 o) =
      word m.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact self_outB hpre _ (by omega)
  have hF : (FsAbsorb.F d).toNat = (rspOf m).toNat - 384 := by
    unfold FsAbsorb.F
    rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
    omega_only [h0]
  have rcW := hpre.rcW
  have rcN := hpre.rcNw
  have rcS := hpre.rcS
  unfold Apart at rcW rcS
  unfold NoWrap at rcN
  obtain ⟨fM, fN⟩ := part_ok hpre.stk.wMap hpre.stk.wNw hk (b := FsAbsorb.F d) (n := 344)
    (by omega_only [hF, hW, h0]) (by omega_only [hF, hW, h0])
  refine ⟨?_, ?_, ?_, ?_, ?_, fM, fN, ?_, ?_, rcN, ?_, ?_⟩
  · have := hw 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [hs, this]
    exact hpre.ground
  · unfold FsAbsorb.nOf
    rw [hs, hw 224 (by decide)]
    exact hpre.n5
  · rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hk
  · rw [hs]; exact hpre.sN.mono (by decide)
  · rw [hsp, hB]; omega_only [h0]
  · rw [hs]; unfold Apart; omega_only [hF, hW, h0, w0, s0, sW]
  · refine hpre.rcAt.of_sameOutside hf fun i hi h => ?_
    rw [rcBytes_length] at hi
    have h' := B_in hpre h
    rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [rcN, hi])] at h'
    omega_only [h', rcW, hi, hW, h0]
  · rw [hs]; unfold Apart; omega_only [rcS]
  · unfold Apart; omega_only [hF, hW, h0, w0, rcW]

theorem F_nat {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) :
    (FsAbsorb.F d).toNat = (rspOf m).toNat - 384 := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -⟩ := geo hpre
  unfold FsAbsorb.F
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB]
  omega_only [h0]

/-- `absorb`'s stack lies in the window. -/
theorem F_in {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) {q : BitVec 64}
    (h : InRange (FsAbsorb.F d) 336 q) : InRange (W 384 m) (stack + 384) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -⟩ := geo hpre
  have hF := F_nat hpre hsp
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hF, hW, h0, w0, h, this]

/-- **The entry and `absorb`**: the pushes, the call, the scalar recorded. -/
theorem entry {k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) FsAbsorb.Pre FsAbsorb.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 11) ∧ Hd m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hrsp : rspOf m = B m + BitVec.ofNat 64 48 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 56)] (fun _ => 0) (Host.addrOf (k + 11)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SA m := by match_auto using [SA] [hrsp]
  ok_split wA_ok with hk hbx hcx h14 h15 hsp hw0 hw16 hw24 hw32 hw40 hw48 hww hr
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hW8 : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hr]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 48) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = selfOf m := keep_of hm1 hk (by simp)
  have hs1 : FsAbsorb.selfOf st1.data = selfOf m := hdi1
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW8 24 (by decide)).trans (by rw [hw24]; rfl)
    · exact (hW8 32 (by decide)).trans (by rw [hw32]; rfl)
    · exact (hW8 40 (by decide)).trans (by rw [hw40]; rfl)
    · refine (hW8 48 (by decide)).trans ?_
      rw [hw48]
      show E.load 0 48 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  have hF := F_nat hpre hsp1
  have hb : ∀ i < 232, st1.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => hf1 _ (self_outB hpre i hi)
  obtain ⟨hla, hna⟩ := laneAfter_eq (m := m) (m1 := st1.data) hdi1 (keep_of hm1 hk (by simp))
    (keep_of hm1 hk (by simp)) (reg_of hm1 hcx) hb
  refine CallFrame.step hcf1 hpc1 hab (absPre hpre hdi1 hsp1 hf1 hk1)
    (X := fun q => InRange (selfOf m + BitVec.ofNat 64 24) 208 q ∨ InRange (FsAbsorb.F st1.data) 336 q)
    (fun d' hq => ⟨by have h := hq.2.2.1; rw [hs1] at h; exact h, hq.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨hpc2, ?_⟩
  · intro p hp j hj
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    have hBj : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hj])]
    rintro (h | h)
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega_only [s0])]; omega_only [s0]),
        toNat_add_ofNat _ _ (by omega_only [s0]), hBj] at h
      omega_only [h, hB, hW, h0, w0, s0, sW, ho, hj]
    · rw [inRange_iff (by omega_only [hF, h0]), hF, hBj] at h
      omega_only [h, hB, h0, ho, hj]
  obtain ⟨hl2, hn2, hfa, -⟩ := hq
  rw [hs1] at hl2 hn2 hfa
  refine ⟨(hcs2 _ rfl).trans (reg_of hm1 hbx), (hcs2 _ rfl).trans (reg_of hm1 h14),
    (hcs2 _ rfl).trans (reg_of hm1 h15), (hcs2 _ rfl).trans (keep_of hm1 hk (by simp)),
    (hcs2 _ rfl).trans (keep_of hm1 hk (by simp)), by rw [hsp2, hsp1], hcf2, ?_, fun j hj => ?_, ?_⟩
  · refine (hf1.trans hfa).mono fun q h => ?_
    rcases h with h | h | h
    · exact .inr (B_in hpre h)
    · exact .inl h
    · exact .inr (F_in hpre hsp1 h)
  · rw [hl2 j hj, hla j hj]
  · rw [hn2, hna]

end

end X86.Pilot.AddScalar
