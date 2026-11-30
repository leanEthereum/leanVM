module

public import X86.Pilot.NodeAggPlan12

/-!
# `Node::__aggregate_with`: the children's vectors (474 to 564 or 691), the kit

`BadB`: the frame offsets the step writes (inside `MKFree`). `EB`: the walks' environment (the frame, a return
address). `byte6`: the no-child test. `after_ra`: `__rust_alloc(N, 8)` returned (`RA`: the fresh block, `Body`, the
change, `SafeG`). `A544`: the state at 544, the deferred claims' vector built.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

/-- The frame offsets the children's vectors' step writes. -/
def BadB (o : Nat) : Prop :=
  (16 ≤ o ∧ o < 24) ∨ (40 ≤ o ∧ o < 48) ∨ (64 ≤ o ∧ o < 80) ∨ (168 ≤ o ∧ o < 176) ∨ (192 ≤ o ∧ o < 216) ∨
    (256 ≤ o ∧ o < 304)

theorem badB_free : ∀ o, BadB o → MKFree o := fun o h => by unfold BadB at h; unfold MKFree; omega

/-- `80 n` as the code computes it. -/
theorem shl80 : ∀ n < 17, BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 4)) =
    BitVec.ofNat 64 (80 * n) := by
  decide +kernel

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The walks' environment from 474 on: the frame, the return address `k + r`. -/
abbrev EB (k : Nat) (m : MachineData) (st : MachineState) (r : Nat) : Env :=
  Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + r)).toBitVec

theorem envB (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) (r : Nat) : (EB k m st r).WF := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  env_with [hR] [h1, h2, h3, hw, hr, h8]

/-- A frame word in the walks' environment. -/
theorem ldB (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) (r : Nat) (o x : Nat) (hx : x = o + 32)
    (ho : o + 40 ≤ 1424) : (EB k m st r).load 0 x 8 = word st.data.dmem (fa m o) := by
  have hR := r0_map hpre hB.ko
  rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]

/-- **The no-child test**: frame byte 6 is zero iff there is no child. -/
theorem byte6 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {L P S : BitVec 64}
    (hM : MK F m st.data.dmem L P S) (r : Nat) :
    SBool.eval (EB k m st r) (.cmp .eq .W8 (.load 0 38 1) (.lit 0)) = decide (nCh m = 0) := by
  have hR := r0_map hpre hB.ko
  have hT : (EB k m st r).load 0 38 1 = BitVec.ofNat 64 (if nCh m = 0 then 0 else 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [load_eqN (r := 0) rfl hR.1 (by decide), byte1 (hR.1.shift (by decide)), r0_fa, hM.ne]
    split <;> rfl
  simp only [SBool.eval, Sym.eval]
  rw [hT]
  by_cases h : nCh m = 0
  · rw [ite_eq_left h, decide_eq_true h]; rfl
  · rw [ite_eq_right h, decide_eq_false h]; rfl

/-! ## `__rust_alloc` -/

/-- **`__rust_alloc(N, 8)` returned** (called from `d1`): the fresh block in RAX, `Body`, the change. -/
structure RA (K : Nat) (m : MachineData) (d1 : MachineData) (N : Nat) (st2 : MachineState) : Prop where
  bd : Body K m st2
  blk : Blk m st2.data.dmem (st2.data.regs.get64 .rax) N
  fr1 : ∀ i < N, d1.dmem.get? (st2.data.regs.get64 .rax + BitVec.ofNat 64 i) = none
  f : SameOutside d1.dmem st2.data.dmem (fun q => InRange (st2.data.regs.get64 .rax) N q ∨ InRange base size q ∨
    InRange (RustAlloc.W d1) (stack + 32) q)
  sv : Saved d1 st2.data
  lv : ∀ q, (d1.dmem.get? q).isSome → live st2.data.dmem q = live d1.dmem q

/-- `__rust_alloc`'s change is safe for any `B`. -/
theorem ra_safe (hpre : Pre K Kc F m) {d1 : MachineData} (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24)
    {p : BitVec 64} {N : Nat} (hfr : ∀ i < N, d1.dmem.get? (p + BitVec.ofNat 64 i) = none) (B : Nat → Prop) :
    SafeG B m d1.dmem (fun q => InRange p N q ∨ InRange base size q ∨ InRange (RustAlloc.W d1) (stack + 32) q) := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hW1 : (RustAlloc.W d1).toNat = (R0 m).toNat + 24 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega), hsp1,
      toNat_add_ofNat _ _ (by omega)]
  intro q h
  rcases h with h | h | h
  · exact .inr (.inr (in_blk (P := fun q => d1.dmem.get? q = none) hfr h))
  · exact .inr (.inl h)
  · rw [inRange_iff (by rw [hW1]; omega), hW1] at h
    exact .inl ⟨win_some hpre (by omega) (by omega), .inl (by omega)⟩

/-- **`__rust_alloc(N, 8)`**, called at `G - 8` after a walk below the saves. -/
theorem after_ra (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState} (hB : Body K m st) {env : Env}
    {r : Nat} (hpc : Stop.Ok env k st1 (.call X86.Code.F.Rustc_rust_alloc.sym r)) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1352)) = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24) {N : Nat}
    (hN0 : 0 < N) (hN : N < 2 ^ 63) (hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 N)
    (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 8) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + r) → RA K m st1.data N st2 → Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  have hW1 : (RustAlloc.W st1.data).toNat = (R0 m).toNat + 24 - (stack + 32) := by
    unfold RustAlloc.W; rw [toNat_below (by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega), hsp1,
      toNat_add_ofNat _ _ (by omega)]
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk01 (b := RustAlloc.W st1.data) (n := stack + 40) (by rw [hW1]; omega)
    (by rw [hW1]; omega)
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨?_, ?_, wM, wN, wG, hdf1.trans (hB.df.trans hpre.df)⟩
    · unfold RustAlloc.alignOf; rw [show reg st1.data .rsi = _ from hsi]; decide
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf hpc hc.ra hP fun st2 hpc2 hsp2 hq => cont st2 hpc2 ?_
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hq
  obtain ⟨hfresh, -, hadds, hf2⟩ := hok hnz
  have hsz : RustAlloc.sizeOf st1.data = N := by
    unfold RustAlloc.sizeOf; rw [show reg st1.data .rdi = _ from hdi, BitVec.toNat_ofNat]; omega
  rw [hsz] at hfresh hadds hf2
  obtain ⟨fnw, fnone, fmap, fag⟩ := hfresh
  have hfr0 : ∀ i < N, m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none := fun i hi => by
    rcases h : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | b
    · rfl
    · have := hk01 _ (by rw [h]; rfl); rw [fnone i hi] at this; exact absurd this (by decide)
  have hsp2' : rspOf st2.data = G m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hlv2 : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq => by
    have hne : q ≠ reg st2.data .rax := fun e => by
      have := fnone 0 (by omega); rw [BitVec.add_zero, ← e] at this; rw [this] at hq; exact absurd hq (by decide)
    exact hadds.2 q hne
  have hlv1 := live_lim hpre hf1 (lim := lim) (by
    refine List.all_eq_true.mpr fun p hp => ?_
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    omega)
  refine ⟨?_, ⟨hnz, hadds.1, fmap, fnw, fag, hfr0⟩, fnone, hf2, hsv, hlv2⟩
  refine body_frame hpre hB (hf1.trans hf2) (fun q h => ?_) (hk1.trans hsv.2.1) (hsv.2.2.trans hdf1) hsp2' ?_
  · rcases h with h | h | h | h
    · have := inLim_le (lo := 0) (hi := 1352) hl h; exact .inl ⟨by omega, by omega⟩
    · refine .inr (.inr ?_)
      rcases hs : st.data.dmem.get? q with _ | b
      · rfl
      · have := hk1 q (by rw [hs]; rfl)
        rw [in_blk (P := fun q => st1.data.dmem.get? q = none) fnone h] at this; exact absurd this (by decide)
    · exact .inr (.inl h)
    · rw [inRange_iff (by rw [hW1]; omega), hW1] at h; exact .inl ⟨by omega, by omega⟩
  · intro q hq
    exact (hlv2 q (hk01 q hq)).trans (hlv1 q)

/-! ## At 544 -/

/-- **At 544** (the deferred claims' vector at 256 built, `{2 n, block, 0}`, its block in RAX; the sums' at 280
`{0, 8, 0}`): the raw headers in RBX and R14, the count in RCX, `da_pick` in R12; the words at 8, 16 and 56; `MK`; the
block fresh and apart from `MK`'s. -/
structure A544 (F : Fns) (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  bd : Body K m st
  rax : st.data.regs.get64 .rax = ptrAt st.data.dmem (fa m 256)
  rbx : st.data.regs.get64 .rbx = rxH m
  rcx : st.data.regs.get64 .rcx = reg m .rcx
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r14 : st.data.regs.get64 .r14 = rsH m
  w8 : word st.data.dmem (fa m 8) = word st.data.dmem (fa m 312)
  w16 : word st.data.dmem (fa m 16) = reg m .rcx
  w56 : word st.data.dmem (fa m 56) = BitVec.ofNat 64 (160 * nCh m)
  w24 : word st.data.dmem (fa m 24) = BitVec.ofNat 64 (32 * nCh m)
  c0 : word st.data.dmem (fa m 256) = BitVec.ofNat 64 (2 * nCh m)
  c16 : word st.data.dmem (fa m 272) = 0
  s0 : word st.data.dmem (fa m 280) = 0
  s8 : word st.data.dmem (fa m 288) = 8
  s16 : word st.data.dmem (fa m 296) = 0
  km : MK F m st.data.dmem (word st.data.dmem (fa m 312)) (word st.data.dmem (fa m 560))
    (word st.data.dmem (fa m 104))
  cblk : nCh m ≠ 0 → Blk m st.data.dmem (ptrAt st.data.dmem (fa m 256)) (80 * nCh m)
  csep : ∀ r ∈ mkBlks m st.data.dmem (word st.data.dmem (fa m 312)) (word st.data.dmem (fa m 560))
    (word st.data.dmem (fa m 104)), nCh m ≠ 0 → r.2 ≠ 0 → Apart (ptrAt st.data.dmem (fa m 256)) (80 * nCh m) r.1 r.2

end

end X86.Pilot.NodeAggPlan
