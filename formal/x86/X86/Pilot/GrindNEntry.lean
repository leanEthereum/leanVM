module

public import X86.Pilot.GrindNDefs
public import X86.Pilot.GrindNWalks
public import X86.Pilot.AddScalarAbs
public import X86.Cfg.Tac2
public meta import X86.Code.F.Grind
public meta import X86.Sym

/-!
# `ProverState::grind`: the entry and `grind_from`

The pushes and the call `grind_from(self, bits, 0)` (`wA`, `gfPre` its precondition), and the state back from it
(`Hd`: the nonce, the state the grind leaves).
-/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrindNWalks
  X86.Code.F.Grind X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.AddScalar (selfOf vOf keep_of inRange_le)

@[expose] public section

/-- `grind_from`'s label. -/
def gfL : Label := X86.Code.F.Grind_from.sym

variable [AllocModel] [XHost]

/-- The frame's bytes lie in the stack window. -/
theorem B_in {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (h : InRange (B m) 32 q) :
    InRange (W (K + 32) m) (stack + K + 32) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega_only [hB, hW, h0, w0, h, this]

/-- `self`'s first 256 bytes miss the frame. -/
theorem self_outB {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < 256, ¬InRange (B m) 40 (selfOf m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, s0, sW, -, -, -, -, -⟩ := geo hpre
  intro i hi
  rw [inRange_iff (by omega_only [hB, hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [s0, hi])]
  omega_only [hB, hW, h0, w0, s0, sW, hi]

/-- `grind_from`'s window is the stack window. -/
theorem wK {K : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = B m) : W K d = W (K + 32) m := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold W
  rw [hsp, toNat_below (by omega_only [hB, h0]), hB, toNat_below (by omega_only [h0])]
  omega_only [h0]

/-- `self`'s words through writes to the frame. -/
theorem selfW {K : Nat} {m : MachineData} (hpre : Pre K m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (B m) 32)) {o : Nat} (ho : o + 8 ≤ 256) :
    word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun i hi h => self_outB hpre (o + i) (by omega) (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact inRange_le h (by decide))

/-- **`grind_from`'s precondition** at the call, after writes to the frame only. -/
theorem gfPre {K : Nat} {m d : MachineData} (hpre : Pre K m) (hrdi : reg d .rdi = selfOf m)
    (hrsi : reg d .rsi = reg m .rsi) (hsp : rspOf d = B m) (hf : SameOutside m.dmem d.dmem (InRange (B m) 32))
    (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df) : GFPre K d := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, -, -, -, kG⟩ := geo hpre
  have hs : selfOf d = selfOf m := hrdi
  have hw := wK hpre hsp
  have hb : bitsOf d = bitsOf m := by unfold bitsOf; rw [hrsi]
  have ht : tIn d = tIn m := by
    unfold tIn
    rw [hs]
    exact tCut_congr fun o ho => selfW hpre hf (by omega)
  have rcW := hpre.rcW
  have rcN := hpre.rcNw
  have rcS := hpre.rcS
  unfold Apart at rcW rcS
  unfold NoWrap at rcN
  have al := hpre.al
  refine ⟨by rw [hb]; exact hpre.bits0, by rw [hb]; exact hpre.bits, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    by rw [ht]; exact hpre.n4, ?_, ?_, ?_, ?_, ?_, rcN, ?_, ?_⟩
  · rw [hsp, hB]; omega_only [h0]
  · rw [hw]; exact (hpre.stk.wMap.mono (by omega_only [])).of_kept hk
  · rw [hw]; exact hpre.stk.wNw.mono (by omega_only [])
  · rw [hw]; unfold Apart; omega_only [wG]
  · exact hdf.trans hpre.stk.df
  · rw [hsp, hB]; omega_only [h0, al]
  · rw [hs, ← BitVec.add_zero (selfOf m), selfW hpre hf (by decide), BitVec.add_zero]; exact hpre.ground
  · rw [hs]; exact (hpre.sM.mono (by decide)).of_kept hk
  · rw [hs]; exact hpre.sN.mono (by decide)
  · rw [hs]; exact hpre.sG.mono (by decide) (Nat.le_refl _)
  · rw [hs, hw]; unfold Apart; omega_only [sW]
  · refine hpre.rcAt.of_sameOutside hf fun i hi h => ?_
    rw [rcBytes_length] at hi
    have h' := B_in hpre h
    rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [rcN, hi])] at h'
    omega_only [h', rcW, hi, hW, h0]
  · rw [hs]; unfold Apart; omega_only [rcS]
  · rw [hw]; unfold Apart; omega_only [rcW]

/-- The registry misses the frame. -/
theorem base_outB {K : Nat} {m : MachineData} (hpre : Pre K m) :
    ∀ i < size, ¬InRange (B m) 32 (base + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, -, -, wG, -, b0, -, -⟩ := geo hpre
  intro i hi h
  rw [inRange_iff (by omega_only [hB, hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
  omega_only [h, hB, hW, h0, wG, hi]

/-- **The entry and `grind_from`**: the pushes, the call, the nonce found. -/
theorem entry {K : Nat} {k : Nat} (hp : Placed code k) (hgf : Spec (Labels.label gfL) (GFPre K) (GFPost K))
    {m : MachineData} (hpre : Pre K m) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 7) ∧ ∃ n, IsNonce (tIn m) (bitsOf m) 0 n ∧
      Hd K m n st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, -, b0, -, kG⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hrsp : rspOf m = B m + BitVec.ofNat 64 32 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 40)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SA m := by match_auto using [SA] [hrsp]
  ok_split wA_ok with hk hbx hdx hsp hw0 hw8 hw16 hw24 hw32 hww hr
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hW8 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [hr]; rfl) rfl ho
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (B m) 32) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 40) (lo := 0) (hi := 32) rfl (hBn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = selfOf m := keep_of hm1 hk (by simp)
  have hs1 : selfOf st1.data = selfOf m := hdi1
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hW8 8 (by decide)).trans (by rw [hw8]; rfl)
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW8 24 (by decide)).trans (by rw [hw24]; rfl)
    · refine (hW8 32 (by decide)).trans ?_
      rw [hw32]
      show E.load 0 32 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  have hwk := wK hpre hsp1
  have hb : bitsOf st1.data = bitsOf m := by
    unfold bitsOf; rw [show reg st1.data .rsi = reg m .rsi from keep_of hm1 hk (by simp)]
  have ht : tIn st1.data = tIn m := by
    unfold tIn
    rw [hs1]
    exact tCut_congr fun o ho => selfW hpre hf1 (by omega)
  have hl1 : ∀ q, live st1.data.dmem q = live m.dmem q := GrowKit.live_of_same hf1 (base_outB hpre)
  refine CallFrame.step hcf1 hpc1 hgf (gfPre hpre hdi1 (keep_of hm1 hk (by simp)) hsp1 hf1 hk1 hm1.df)
    (X := fun q => InRange (selfOf m) 232 q ∨ InRange base size q ∨ InRange (W (K + 32) m) (stack + K) q)
    (fun d' hq => by
      obtain ⟨n, -, -, -, -, hfr, -, hsv⟩ := hq
      rw [hs1, hwk] at hfr
      exact ⟨hfr, hsv⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨hpc2, ?_⟩
  · intro p hp j hj
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 32 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have hBj : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hj])]
    rintro (h | h | h)
    · rw [inRange_iff (by omega_only [s0]), hBj] at h
      omega_only [h, hB, hW, h0, w0, s0, sW, ho, hj]
    · rw [inRange_iff (by omega_only [b0]), hBj] at h
      omega_only [h, hB, hW, h0, w0, wG, ho, hj]
    · rw [inRange_iff (by omega_only [hW, h0, w0]), hW, hBj] at h
      omega_only [h, hB, h0, ho, hj]
  obtain ⟨n, hn, hax, hdx2, hgr, hfr, hlv, -⟩ := hq
  rw [hs1, hwk] at hfr
  rw [hs1, ht] at hgr
  have hd0 : (reg st1.data .rdx).toNat = 0 := by rw [show reg st1.data .rdx = _ from reg_of hm1 hdx]; rfl
  rw [ht, hb, hd0] at hn
  refine ⟨n, hn, (hcs2 _ rfl).trans (reg_of hm1 hbx), hax, hdx2, (hcs2 _ rfl).trans (keep_of hm1 hk (by simp)),
    (hcs2 _ rfl).trans (keep_of hm1 hk (by simp)), (hcs2 _ rfl).trans (keep_of hm1 hk (by simp)),
    by rw [hsp2, hsp1], hcf2, ?_, fun q => (hlv q).trans (hl1 q), hgr⟩
  · refine (hf1.trans hfr).mono fun q h => ?_
    rcases h with h | h | h | h
    · exact .inr (.inr (B_in hpre h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (inRange_le h (by omega_only [])))

end

end X86.Pilot.GrindN
