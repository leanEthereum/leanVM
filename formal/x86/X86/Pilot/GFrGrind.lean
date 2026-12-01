module

public import X86.Pilot.GrindNStore
public import X86.Pilot.GFrDefs
public meta import X86.Code.F.Grind_ce796b59
public meta import X86.Sym

/-!
# `ProverState::grind` with `grind_from`'s contract over `GFr.Pre`

`grind` calls `grind_from(self, bits, 0)`; `GFr.Pre` asks more than `GFPre`: a passing nonce below `2 ^ 64 - 1`
(from `0`, as `grind` calls it), no registry entry at an address that is not data memory, `dispatch`'s stack, the
round constants apart from the registry, `first_nonce`'s mask tables, the single-thread ambient state (`Amb`). `Pre'`
adds them to `Pre` at `grind`'s entry; `gfPre'` carries them through the frame's writes to the call (the FS base by
`walkThenFs`); `entry'` and `spec'` compose.
-/

namespace X86.Pilot.GrindN

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrindNWalks
  X86.Code.F.Grind_ce796b59 X86.Pilot.ProverTr
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.AddScalar (selfOf vOf keep_of inRange_le growL)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`grind`'s precondition with `grind_from`'s extras**: `Pre`; `dispatch`'s `D` bytes within `K`; a passing nonce
below `2 ^ 64 - 1`; no registry entry at an address that is not data memory; the round constants apart from the
registry; `first_nonce`'s mask tables, not wrapping, aligned, apart from the stack, the registry, the round constants
and each other; the single-thread ambient state over the window. -/
structure Pre' (K D : Nat) (m : MachineData) : Prop where
  pre : Pre K m
  kG : D + 3696 ≤ K
  ex : ∃ n, n + 1 < 2 ^ 64 ∧ passes (tIn m) (bitsOf m) n
  reg0 : ∀ q, m.dmem.get? q = none → live m.dmem q = none
  rcG : Apart (tbl rcL) 192 base size
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  m0W : Apart (tbl m0L) 32 (W (K + 32) m) (stack + K + 40)
  m1W : Apart (tbl m1L) 32 (W (K + 32) m) (stack + K + 40)
  m0G : Apart (tbl m0L) 32 base size
  m1G : Apart (tbl m1L) 32 base size
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32
  amb : Amb (stack + (K + 32)) m

/-- A table apart from the stack keeps its bytes through writes to the frame. -/
theorem tabW {K : Nat} {m : MachineData} (hpre : Pre K m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (B m) 32)) {a : BitVec 64} {bs : List UInt8} (hl : bs.length = 32)
    (hn : NoWrap a 32) (ha : Apart a 32 (W (K + 32) m) (stack + K + 40)) (hb : BytesAt m.dmem a bs) :
    BytesAt d a bs := by
  obtain ⟨-, hW, h0, w0, -, -, -, -, -, -, -⟩ := geo hpre
  unfold NoWrap at hn
  unfold Apart at ha
  refine hb.of_sameOutside hf fun i hi h => ?_
  rw [hl] at hi
  have h' := B_in hpre h
  rw [inRange_iff (by omega_only [hW, h0, w0]), toNat_add_ofNat _ _ (by omega_only [hn, hi])] at h'
  omega_only [h', ha, hi, hW, h0]

/-- **`GFr.Pre` at the call**, after writes to the frame only, RDX zero, the FS base kept. -/
theorem gfPre' {K D : Nat} {m d : MachineData} (hp : Pre' K D m) (hrdi : reg d .rdi = selfOf m)
    (hrsi : reg d .rsi = reg m .rsi) (hdx : (reg d .rdx).toNat = 0) (hsp : rspOf d = B m)
    (hf : SameOutside m.dmem d.dmem (InRange (B m) 32)) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hfs : d.regs.fsBase = m.regs.fsBase) :
    GFr.Pre K D d := by
  have hpre := hp.pre
  have hs : selfOf d = selfOf m := hrdi
  have hw := wK hpre hsp
  have hb : bitsOf d = bitsOf m := by unfold bitsOf; rw [hrsi]
  have ht : tIn d = tIn m := by
    unfold tIn
    rw [hs]
    exact tCut_congr fun o ho => selfW hpre hf (by omega)
  have hl : ∀ q, live d.dmem q = live m.dmem q := GrowKit.live_of_same hf (base_outB hpre)
  obtain ⟨n, hn1, hn2⟩ := hp.ex
  refine ⟨gfPre hpre hrdi hrsi hsp hf hk hdf, hp.kG,
    ⟨n, by rw [hdx]; exact Nat.zero_le _, hn1, by rw [ht, hb]; exact hn2⟩, fun q hq => ?_, hp.rcG,
    tabW hpre hf rfl hp.m0Nw hp.m0W hp.m0At, hp.m0Nw, hp.m0Al, tabW hpre hf rfl hp.m1Nw hp.m1W hp.m1At, hp.m1Nw,
    hp.m1Al, by rw [hw]; exact hp.m0W.mono (Nat.le_refl _) (by omega),
    by rw [hw]; exact hp.m1W.mono (Nat.le_refl _) (by omega), hp.m0G, hp.m1G, hp.rcM0, hp.rcM1, hp.m0M1, ?amb⟩
  case amb =>
    obtain ⟨-, hW, h0, w0, -, -, -, -, -, -, -⟩ := geo hpre
    have hW' : (End.stackWin (stack + K) d).toNat = (W (K + 32) m).toNat := by
      show (W K d).toNat = _
      rw [hw]
    have hW0 : (End.stackWin (stack + (K + 32)) m).toNat = (W (K + 32) m).toNat := rfl
    exact hp.amb.frame hfs hf (fun q h => .inl (inRange_mono (B_in hpre h) (by omega)))
      (fun q n hq => .inl (by rw [← hl q]; exact hq)) (by omega_only [hW0, w0]) (by omega_only [hW', hW0])
      (by omega_only [hW', hW0])
  rw [hl q]
  refine hp.reg0 q ?_
  cases hm : m.dmem.get? q with
  | none => rfl
  | some v =>
    have := hk q (by rw [hm]; rfl)
    rw [hq] at this
    exact absurd this (by decide)

/-- **The entry and `grind_from`** (a copy of `entry`), `grind_from`'s contract over `GFr.Pre`: the pushes, the
call, the nonce found. -/
theorem entry' {K D : Nat} {k : Nat} (hp : Placed code k) (hx : ExtFs)
    (hgf : Spec (Labels.label gfL) (GFr.Pre K D) (GFPost K))
    {m : MachineData} (hpre' : Pre' K D m) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 7) ∧ ∃ n, IsNonce (tIn m) (bitsOf m) 0 n ∧
      Hd K m n st) ⟨m, Host.addrOf k⟩ := by
  have hpre := hpre'.pre
  obtain ⟨hB, hW, h0, w0, s0, sW, wG, -, b0, -, kG⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hrsp : rspOf m = B m + BitVec.ofNat 64 32 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 40)] (fun _ => 0) (Host.addrOf (k + 7)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SA m := by match_auto using [SA] [hrsp]
  ok_split wA_ok with hk hbx hdx hsp hw0 hw8 hw16 hw24 hw32 hww hr
  refine walkThenFs hx hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ hfs1 => ?_, trivial⟩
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
  have hd0 : (reg st1.data .rdx).toNat = 0 := by rw [show reg st1.data .rdx = _ from reg_of hm1 hdx]; rfl
  refine CallFrame.step hcf1 hpc1 hgf (gfPre' hpre' hdi1 (keep_of hm1 hk (by simp)) hd0 hsp1 hf1 hk1 hm1.df hfs1)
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


/-- **The contract with `grind_from`'s over `GFr.Pre`** for `0 < bits < 64`: as `spec`, under `Pre'`. -/
theorem spec' {K D k : Nat} (hp : Placed code k) (hx : ExtFs)
    (hgf : Spec (Labels.label gfL) (GFr.Pre K D) (GFPost K))
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) :
    Spec (Host.addrOf k) (Pre' K D) (Post K) := by
  intro m hpre'
  refine Eventually.bind (entry' hp hx hgf hpre') fun st0 ⟨hpc0, n, hn, hH0⟩ => ?_
  exact Eventually.bind (full hp hg hpre'.pre hpc0 hH0) fun st1 ⟨hpc1, hS⟩ => store hp hpre'.pre hn hpc1 hS

end

end X86.Pilot.GrindN
