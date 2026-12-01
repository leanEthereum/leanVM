module

public import X86.Pilot.SweepFCEntry
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: the entry walk

`entry`: `w0` from the entry to the bus loop's head (`At31` at claim 0) or, with no bus claim, to table 0's head
(`At50`); `entryLeaf`: what both leaves keep (the frame's words, `chi`'s spills, `Mem` with nothing pushed).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- The entry's environment: the frame, `bus`, `l`. -/
abbrev E0 (m : MachineData) : Env := Env.ofMachine m [(B m, 192), (busOf m, 48), (lOf m, 96)] (fun _ => 0) 0

theorem E0_wf {m : MachineData} (hpre : Pre m) : (E0 m).WF := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have uW := hpre.uW
  have lW := hpre.lW
  have ul := hpre.ul
  have uN := hpre.uN
  have lN := hpre.lN
  unfold Apart at uW lW ul
  unfold NoWrap at uN lN
  env_with [⟨fM, fN⟩, ⟨hpre.uM, hpre.uN⟩, ⟨hpre.lM.mono (by decide), hpre.lN.mono (by decide)⟩]
    [hW, hB, h0, w0, uW, lW, ul, uN, lN]

omit [AllocModel] in
theorem E0_match (m : MachineData) : Match (E0 m) S0 m := by
  have hrsp : rspOf m = B m + BitVec.ofNat 64 176 := (below_add _ _).symm
  have hdx : m.regs.get64 .rdx = busOf m := rfl
  have hsi : m.regs.get64 .rsi = lOf m := rfl
  match_with using [S0] [hrsp, hdx, hsi] []

/-- **What the entry's leaves keep**: the frame's words, `chi`'s spills, the empty vector. -/
theorem entryLeaf {m : MachineData} (hpre : Pre m) {S : SState} {st1 : MachineState}
    (hm1 : Match (E0 m) S st1.data) (hsy : symsAt S 0 192 wr0 = true) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true) (hl0 : lim.all (fun p => p.1 == 0) = true)
    (hl1 : lim.all (fun q => decide (16 ≤ q.2.1) && decide (q.2.2 ≤ 176)) = true) (hreg : S.regions[0]? = some 192) :
    CallFrame m (B m) (wsC m) st1.data ∧ WordsAt st1.data.dmem (B m) (wsT m) ∧ Mem m [] st1.data.dmem := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have fN' := fN
  unfold NoWrap at fN'
  have fG' := fG
  unfold Apart at fG'
  have hb0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb0
  have hwf := E0_wf hpre
  have hW' := words_walk hm1 hwf (r := 0) (B := B m) hreg rfl hsy
  have hw : ∀ o s, (o, s) ∈ wr0 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = s.eval (E0 m) := fun o s h =>
    hW' (o, s.eval (E0 m)) (List.mem_map.mpr ⟨(o, s), h, rfl⟩)
  have hf : SameOutside m.dmem st1.data.dmem (fun a => (B m).toNat + 16 ≤ a.toNat ∧ a.toNat < (B m).toNat + 176) :=
    (frR hm1 hwf hww (r := 0) rfl hl0).mono fun a h => inLim hl1 h
  have hk := hm1.kept hwf
  have hv0 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (hv m + BitVec.ofNat 64 o) =
      word st1.data.dmem (B m + BitVec.ofNat 64 (24 + o)) := fun o _ => by
    unfold hv
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hc0 : word st1.data.dmem (hv m) = 0 := by
    have := hv0 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, hw 24 (.lit 0) (by decide)]
    rfl
  have hl0' : word st1.data.dmem (hv m + BitVec.ofNat 64 16) = 0 := by
    rw [hv0 16 (by decide), hw 40 (.lit 0) (by decide)]
    rfl
  have hcap : capAt st1.data.dmem (hv m) = 0 := by unfold capAt; rw [hc0]; rfl
  have hlen : lenAt st1.data.dmem (hv m) = 0 := by unfold lenAt; rw [hl0']; rfl
  have hret : word st1.data.dmem (B m + BitVec.ofNat 64 176) = word m.dmem (rspOf m) := by
    rw [hf.word fun i hi h => by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      omega]
    unfold B
    rw [below_add]
  have hvec : VecAt st1.data.dmem (hv m) 32 := by
    refine ⟨by omega, ?_, fun h => absurd hcap h⟩
    rw [hcap]
    decide
  have hok : VecOk m [] st1.data.dmem (hv m) :=
    ⟨hvec, hlen, by simp [elems], fun h => absurd hcap h, fun c hc => absurd hc List.not_mem_nil, List.Pairwise.nil⟩
  have hfr : SameOutside m.dmem st1.data.dmem (Y m) := fun a ha => hf a fun h => ha (.inl (by
    rw [inRange_iff (by omega_only [w0])]
    omega_only [h, hB, hW, h0]))
  have hlv : ∀ a, live st1.data.dmem a = live m.dmem a := MallocKit.live_eq hf fun i hi h => by
    rw [toNat_add_ofNat _ _ (by omega)] at h
    omega
  refine ⟨⟨fun p hp => ?_, hm1.df, hk⟩, fun p hp => ?_, ⟨hok, hfr, fun a _ _ => hlv a⟩⟩
  · simp only [wsC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw 48 (.load 0 184 8) (by decide)]
      show (E0 m).load 0 184 8 = _
      rw [load_eq (r := 0) rfl fM (by decide)]
      exact congrArg _ (sub_add_off (rspOf m) 8)
    · exact hw 56 (.reg .r9) (by decide)
    · exact hw 64 (.reg .rdi) (by decide)
    · exact hw 128 (.reg .rbx) (by decide)
    · exact hw 136 (.reg .r12) (by decide)
    · exact hw 144 (.reg .r13) (by decide)
    · exact hw 152 (.reg .r14) (by decide)
    · exact hw 160 (.reg .r15) (by decide)
    · exact hw 168 (.reg .rbp) (by decide)
    · exact hret
  · simp only [wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hw 16 (.reg .r8) (by decide)
    · exact hw 88 (.reg .rcx) (by decide)

/-- The words of `l` and `bus` the entry reads. -/
theorem E0_load {m : MachineData} (hpre : Pre m) :
    (E0 m).load 1 8 8 = bcOf m ∧ (E0 m).load 1 16 8 = BitVec.ofNat 64 (bnOf m) ∧
      (E0 m).load 2 80 8 = plOf m ∧ (E0 m).load 2 88 8 = plW m ∧ (E0 m).load 1 32 8 = bpOf m ∧
      (E0 m).load 1 40 8 = bplW m := by
  refine ⟨load_eq (r := 1) rfl hpre.uM (by decide), ?_, load_eq (r := 2) rfl (hpre.lM.mono (by decide)) (by decide),
    load_eq (r := 2) rfl (hpre.lM.mono (by decide)) (by decide), load_eq (r := 1) rfl hpre.uM (by decide),
    load_eq (r := 1) rfl hpre.uM (by decide)⟩
  rw [load_eq (r := 1) rfl hpre.uM (by decide)]
  unfold bnOf
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The entry**: to the bus loop's head at claim 0, or table 0's head with no bus claim. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => At31 k m 0 st ∨ At50 k m 0 st) ⟨m, Host.addrOf k⟩ := by
  have hwf := E0_wf hpre
  have hm := E0_match m
  have hbn := hpre.bn
  obtain ⟨lbc, lbn, lpl, lpw, lbp, lbw⟩ := E0_load hpre
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  walk_open hp w0 hwf (show (⟨m, Host.addrOf k⟩ : MachineState).pc = Host.addrOf (k + 0) from rfl) hm [] []
    as st1 hm1 hc1 hpc1
  · have hz := (tz hc1.1).mp rfl
    rw [show (Sym.load 1 16 8).eval (E0 m) = (E0 m).load 1 16 8 from rfl, lbn] at hz
    have hN : bnOf m = 0 := by
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    obtain ⟨hcf, hwt, hM⟩ := entryLeaf hpre hm1 a6 a7 (by decide) (by decide) (by rw [a8]; rfl)
    refine .done _ (.inr ⟨hpc1, (hm1.regs .rsp _ a1).trans (eval_ptr rfl 8), (hm1.regs .r12 _ a2).trans (ptr0 rfl),
      hm1.regs .r13 _ a3, (hm1.regs .r14 _ a4).trans lpl, (hm1.regs .r15 _ a5).trans lpw, by decide, hcf, hwt,
      ⟨[], by simp [busL, tabL, hN], hM⟩⟩)
  · have hnz := hc1.1
    have hN : bnOf m ≠ 0 := fun h0 => by
      have := (tz hnz).mpr (by
        rw [show (Sym.load 1 16 8).eval (E0 m) = (E0 m).load 1 16 8 from rfl, lbn, h0]
        rfl)
      exact absurd this (by decide)
    have b8' : symsAt w0.S1 0 192 wr0 = true := by
      have := b8
      simp only [symsAt, List.all_append, Bool.and_eq_true] at this
      exact this.1
    obtain ⟨hcf, hwt, hM⟩ := entryLeaf hpre hm1 b8' b9 (by decide) (by decide) (by rw [b10]; rfl)
    have hW' := words_walk hm1 hwf (r := 0) (B := B m) (by rw [b10]; rfl) rfl b8
    have hwB : WordsAt st1.data.dmem (B m) (wsB m) := fun p hp => by
      simp only [wsB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact (hW' (72, (Sym.load 1 32 8).eval (E0 m)) (List.mem_map.mpr ⟨(72, .load 1 32 8), by decide, rfl⟩)).trans
          lbp
      · exact (hW' (80, (Sym.load 1 40 8).eval (E0 m)) (List.mem_map.mpr ⟨(80, .load 1 40 8), by decide, rfl⟩)).trans
          lbw
    have hr13 : reg st1.data .r13 = BitVec.ofNat 64 (16 * bnOf m) := by
      rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ b5]
      show BinOp.apply .shl .W64 ((E0 m).load 1 16 8) (BitVec.ofNat 64 4) = _
      rw [lbn, PushSiteKit.shl4 (by omega)]
    refine .done _ (.inl ⟨hpc1, (hm1.regs .rsp _ b1).trans (eval_ptr rfl 8), hm1.regs .rbx _ b2,
      (hm1.regs .rbp _ b3).trans lbc, (hm1.regs .r12 _ b4).trans (ptr0 rfl), hr13, (hm1.regs .r14 _ b6).trans lpl,
      (hm1.regs .r15 _ b7).trans lpw, by omega, hcf, WordsAt.append hwt hwB, ⟨[], by simp [busL], hM⟩⟩)

end

end X86.Pilot.SweepFC
