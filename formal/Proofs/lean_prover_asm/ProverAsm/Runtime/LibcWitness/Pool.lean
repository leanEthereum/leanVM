module

public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Runtime.LibcWitness.PoolBlocks
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The thread pool's setup and dispatch meet their contracts

`topologyInit_spec`: `TOPOLOGY`'s setup writes one performance worker and no efficiency worker,
initialized; the runtime's invariant then says so (`ExtInv.topoVal`). With it, `num_threads()` is
`1` wherever `TOPOLOGY` is initialized (`topologyAt_one`).

`poolInit_spec`: `POOL`'s setup lays the pool out in the area the runtime keeps for it while `POOL`
is not initialized (`areaW`): both locks free, no panic pending, one worker whose thread never
started; then `POOL` holds the pool, initialized, and the runtime gives the area up.

`drain_spec`: with the counter `c` below the task count `n`, `drain` makes the one claim of
`[c, n)` by the running worker, a tail call of the trampoline (`jmp_reg`, stepped by Kraken's
semantics), and the trampoline's contract gives the rest; else it makes none.

`wordAt_of_write`: the word a block's write leaves.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

theorem byte_digit (a n i : Nat) (hi : i < n) :
    UInt8.ofNat (a / 256 ^ i) = UInt8.ofNat (a % 256 ^ n / 256 ^ i) := by
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  have e : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_trans ⟨1, rfl⟩
    (Nat.pow_dvd_pow 256 (show 1 ≤ n - i by omega)))]

/-- **The word a write leaves**: where the newest write covering the `n` bytes at `o` of region
`r` is `v`'s, they hold `v`'s low `n` bytes. -/
theorem wordAt_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i))
    {x : Nat} (hx : (v.eval env).toNat % 256 ^ n = x) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x := by
  have h := hm.bytesAt_write hb hle hw
  refine wordAt_of_digits (v := x) (n := n) (by rw [← hx]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
    fun i hi => ?_
  have := h i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at this
  rw [addr_add, ← addr_add, this, byteOf_eq, ← hx, byte_digit _ n i hi]

/-- Two words at one place are one. -/
theorem WordAt.eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' := h.2.symm.trans h'.2

/-- Steps a block's `findWrite` past writes that do not cover the byte to the one that does. -/
macro "find_write" : tactic => `(tactic| (
  intro i hi
  simp only [findWrite, true_and]
  repeat' split
  all_goals first | (simp; done) | omega | (simp; omega)))

/-- An address of the `n` bytes from `a` that do not wrap. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    p = a + BitVec.ofNat 64 (p - a).toNat ∧ (p - a).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- The heap's state survives a change of the reserved bytes alone, the runtime keeping its bytes
outside them, that keeps them as `ExtInv` says. -/
theorem HeapInv.ofExt {σ σ' : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (hx : ExtInv σ' d') (hown : ∀ p, ¬ Rsv p → σ.own p → σ'.own p) (hl : σ'.live = σ.live)
    (he : ∀ p, ¬ Rsv p → d'.get? p = d.get? p) : HeapInv σ' d' h := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  have hb : bumpW.toNat = 0x10000000 := rfl
  have hbr : ∀ i < 8, ¬ Rsv (bumpW + BitVec.ofNat 64 i) := fun i hi' => by
    unfold Rsv
    rw [toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
    omega
  refine ⟨hi.bump.of_agree fun i hi' => he _ (hbr i hi'), hi.lo, hi.hi, hi.al,
    fun i hi' => hown _ (hbr i hi') (hi.ownBump i hi'), fun p h1 h2 => ?_, fun b hb' => ?_, hx⟩
  · have hr : ¬ Rsv p := by unfold Rsv; omega
    obtain ⟨ho, hm⟩ := hi.free p h1 h2
    exact ⟨hown p hr ho, by rw [he p hr]; exact hm⟩
  · rw [hl] at hb'
    obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb'
    have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
    have hr : ∀ i < 8, ¬ Rsv (b.1 - 8#64 + BitVec.ofNat 64 i) := fun i hi' => by
      unfold Rsv
      rw [BitVec.toNat_add, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    exact ⟨a1, a2, a3.of_agree fun i hi' => he _ (hr i hi'), fun i hi' => hown _ (hr i hi') (a4 i hi')⟩

section
variable [Host] {k S : Nat}

/-- `num_threads()` is `1` wherever the runtime's invariant holds and `TOPOLOGY` is
initialized. -/
theorem topologyAt_one {σ : RtState} {d : DataMem} {T : Nat} (hi : wrt.Inv σ d)
    (htopo : addrOf topologyLabel = topoW) (h : TopologyAt T d) : T = 1 := by
  obtain ⟨_, hi⟩ := hi
  obtain ⟨perf, eff, h1, h2, h3, rfl, -⟩ := h
  rw [htopo] at h1 h2 h3
  rcases hi.ext.topoVal with ⟨s, hs, hs0⟩ | ⟨g1, g2⟩
  · exact absurd (WordAt.eq hs h3) hs0
  · rw [WordAt.eq h1 g1, WordAt.eq h2 g2]

/-- **`TOPOLOGY`'s setup meets its contract**, for the witness's runtime, with `TOPOLOGY` at
`topoW`. -/
theorem topologyInit_spec (hp : Placed libc k) (htopo : addrOf topologyLabel = topoW) :
    TopologyInitSpec wrt S := by
  intro σ m ⟨hpre, -, -, -, hga⟩
  rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + off 20) from lbl hp rfl]
  obtain ⟨h, hi⟩ := hpre.2.1
  have hmap : Mapped m.dmem topoW 24 := fun i hi' => (hi.ext.topo i hi').2
  let env := Env.ofMachine m [(topoW, 24)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, by unfold NoWrap; decide⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sTopo m := match_ofMachine ⟨rfl, trivial⟩ trivial
    ⟨by simp only [Env.base_ofMachine_eq]; exact htopo.symm, trivial⟩ trivial trivial
  refine exec_then (blk hp rfl (by simp [topo])) e_topo hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [nxt (i := 20) rfl] at hpc1
  have w1 : WordAt st1.data.dmem topoW 8 1 := by
    have := wordAt_of_write hm1 (r := 0) (o := 0) (n := 8) (v := .lit 1) rfl (by decide)
      (by find_write) (x := 1) (by simp [Sym.eval])
    simpa using this
  have w2 : WordAt st1.data.dmem (topoW + 8#64) 8 0 :=
    wordAt_of_write hm1 (r := 0) (o := 8) (n := 8) (v := .lit 0) rfl (by decide) (by find_write) (by simp [Sym.eval])
  have w3 : WordAt st1.data.dmem (topoW + 16#64) 4 0 :=
    wordAt_of_write hm1 (r := 0) (o := 16) (n := 4) (v := .lit 0) rfl (by decide) (by find_write) (by simp [Sym.eval])
  have hout : ∀ p, ¬ InRange topoW 24 p → st1.data.dmem.get? p = m.dmem.get? p := by
    intro p hp'
    rw [hm1.get?_mem0 hwf, Env.ofMachine_mem0]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> cases hb <;>
      exact hp' ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hrsv : ∀ p, InRange topoW 24 p → σ.own p := fun p hp' => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hp'
    rw [e]
    exact (hi.ext.topo _ hl).1
  have hslot : ∀ i < 8, st1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hout _ fun hr => slot_not_own hpre i hi' (hrsv _ hr)
  refine Eventually.mono (ret1 hp (i := 21) rfl (by simp [topor]) e_topor rfl rfl rfl (by decide)
    hpc1 (stackOk_zero hpre.1) (Match.reg_eq hm hm1 rfl rfl) hslot)
    fun st2 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, σ, 1, ?_, fun _ h => .inl h, fun _ h => h, ?_⟩
  · have hntopo : ∀ p, Rsv p → ¬ InRange topoW 24 p → st2.data.dmem.get? p = m.dmem.get? p :=
      fun p _ hn => by rw [h3, hout p hn]
    have hx : ExtInv σ st2.data.dmem := by
      have rp8 : ∀ i < 4, poolW + 8#64 + BitVec.ofNat 64 i = poolW + BitVec.ofNat 64 (8 + i) :=
        fun i _ => addr_add _ 8 i
      have hnp : ∀ i < 16, ¬ InRange topoW 24 (poolW + BitVec.ofNat 64 i) := fun i hi' => by
        rw [inRange_iff (by decide), toNat_add_ofNat _ _ (by simp; omega)]
        simp
        omega
      have hna : ∀ i < areaBytes, ¬ InRange topoW 24 (areaW + BitVec.ofNat 64 i) := fun i hi' => by
        have : i < 664 := hi'
        rw [inRange_iff (by decide), toNat_add_ofNat _ _ (by simp; omega)]
        simp
        omega
      refine ⟨fun i hi' => ⟨(hi.ext.topo i hi').1, by rw [h3]; exact hk1 _ (hi.ext.topo i hi').2⟩,
        .inr ⟨by rw [h3]; exact w1, by rw [h3]; exact w2⟩, fun i hi' => ?_, fun hu i hi' => ?_⟩
      · obtain ⟨o1, o2⟩ := hi.ext.pool i hi'
        exact ⟨o1, by rw [h3, hout _ (hnp i hi')]; exact o2⟩
      · obtain ⟨o1, o2⟩ := hi.ext.area (uninit_congr (fun j hj => by
          rw [rp8 j hj, h3, hout _ (hnp _ (by omega))]) hu) i hi'
        exact ⟨o1, by rw [h3, hout _ (hna i hi')]; exact o2⟩
    refine ⟨(Match.saved hm hm1 hwf rfl (by decide)).trans h5, ⟨h, hi.ofExt hx (fun _ _ h => h) rfl fun p hp' => ?_⟩,
      LiveApart.kept hpre.2.2.1 fun p hp' => by rw [h3]; exact hk1 p hp', fun p hp' => ?_,
      fun _ h => .inl h, GotSlots.frame hpre.2.2.2.2.1 fun l hl i hi' => by
        rw [h3]; exact hout _ (by rw [← htopo]; exact hga l hl i hi')⟩
    · rw [h3]
      refine hout p fun hr => hp' ?_
      rw [inRange_iff (by decide)] at hr
      unfold Rsv
      simp at hr
      omega
    · rw [h3]
      exact hout p fun hr => hp' (.inr (.inr (.inl (by rw [htopo]; exact hr))))
  · unfold TopologyAt
    rw [htopo]
    refine ⟨1, 0, ?_, ?_, ?_, rfl, Nat.le_refl _⟩ <;> rw [h3]
    · exact w1
    · exact w2
    · exact w3

omit [Host] in
theorem inRange_area {q : BitVec 64} (h : InRange areaW 640 q ∨ InRange (areaW + 640#64) 24 q) :
    InRange areaW areaBytes q := by
  rcases h with h | h
  · unfold InRange at h ⊢
    show _ < 664
    omega
  · rw [inRange_iff (by decide)] at h
    rw [inRange_iff (by decide)]
    simp only [areaBytes]
    simp at h ⊢
    omega

set_option maxHeartbeats 1000000 in
/-- **`POOL`'s setup meets its contract**, for the witness's runtime, with `TOPOLOGY` at `topoW`
and `POOL` at `poolW`. -/
theorem poolInit_spec {dtpoff : Nat} (hp : Placed libc k) (htopo : addrOf topologyLabel = topoW)
    (hpool : addrOf poolLabel = poolW) (hpanic : addrOf globalPanicCountLabel = panicW) :
    PoolInitSpec wrt S dtpoff := by
  intro σ T m ⟨hpre, htop, hun, hnp, -, -, -, hga⟩
  have hT : T = 1 := topologyAt_one hpre.2.1 htopo htop
  subst hT
  obtain ⟨h, hi⟩ := hpre.2.1
  have harea := hi.ext.area (by unfold PoolUninit at hun; rw [hpool] at hun; exact hun)
  have hown : ∀ q, InRange areaW areaBytes q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (harea _ hl).1
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + off 48) from lbl hp rfl]
  refine run0 hp rfl (by simp [pl]) e_pl (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  let env := Env.ofMachine st1.data [(poolW, 16), (areaW, areaBytes)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact (hi.ext.pool i hi').2,
      by unfold NoWrap; decide⟩, ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact (harea i hi').2,
      by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_pair.mpr (by unfold Apart; decide))
  have hm : Match env sPool st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨by
      show st1.data.regs.get64 .rcx = _
      rw [hm1.regs .rcx _ rfl]
      simp only [Sym.eval, Env.base_ofMachine_eq]
      exact hpool,
     by
      show st1.data.regs.get64 .rax = _
      rw [hm1.regs .rax _ rfl]
      simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pl1])) e_pl1 hwf (fun _ h => nomatch h) hpc1 hm
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 49) rfl] at hpc2
  have bp : WordAt st2.data.dmem poolW 8 areaW.toNat := by
    have := wordAt_of_write hm2 (r := 0) (o := 0) (n := 8) (v := .ptr 1 0) rfl (by decide)
      (by find_write) (x := areaW.toNat) (by simp [Sym.eval, env, Env.base_ofMachine_eq])
    simpa using this
  have bo : WordAt st2.data.dmem (poolW + 8#64) 4 0 :=
    wordAt_of_write hm2 (r := 0) (o := 8) (n := 4) (v := .lit 0) rfl (by decide) (by find_write)
      (by simp [Sym.eval])
  have b536 : WordAt st2.data.dmem (areaW + BitVec.ofNat 64 536) 5 0 :=
    wordAt_of_write hm2 (r := 1) (o := 536) (n := 5) (v := .lit 0) rfl (by decide) (by find_write)
      (by simp [Sym.eval])
  have b544 : WordAt st2.data.dmem (areaW + BitVec.ofNat 64 544) 5 0 :=
    wordAt_of_write hm2 (r := 1) (o := 544) (n := 5) (v := .lit 0) rfl (by decide) (by find_write)
      (by simp [Sym.eval])
  have b552 : WordAt st2.data.dmem (areaW + BitVec.ofNat 64 552) 8 0 :=
    wordAt_of_write hm2 (r := 1) (o := 552) (n := 8) (v := .lit 0) rfl (by decide) (by find_write)
      (by simp [Sym.eval])
  have b576 : WordAt st2.data.dmem (areaW + BitVec.ofNat 64 576) 8 (areaW + 640#64).toNat :=
    wordAt_of_write hm2 (r := 1) (o := 576) (n := 8) (v := .ptr 1 640) rfl (by decide)
      (by find_write) (by simp [Sym.eval, env, Env.base_ofMachine_eq])
  have b584 : WordAt st2.data.dmem (areaW + BitVec.ofNat 64 584) 8 1 :=
    wordAt_of_write hm2 (r := 1) (o := 584) (n := 8) (v := .lit 1) rfl (by decide) (by find_write)
      (by simp [Sym.eval])
  have b648 : WordAt st2.data.dmem (areaW + BitVec.ofNat 64 648) 4 1 :=
    wordAt_of_write hm2 (r := 1) (o := 648) (n := 4) (v := .lit 1) rfl (by decide) (by find_write)
      (by simp [Sym.eval])
  have hout : ∀ q, ¬ InRange poolW 16 q → ¬ InRange areaW areaBytes q →
      st2.data.dmem.get? q = m.dmem.get? q := by
    intro q h1 h2
    rw [hm2.get?_mem0 hwf, Env.ofMachine_mem0, hd1]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb
    · exact h1 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
    · exact h1 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
    all_goals
      dsimp only at hb1 hb2
      exact h2 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega,
        by simp only [areaBytes]; simp at hb2 ⊢; omega⟩)
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => hm2.kept hwf q (by rw [Env.ofMachine_mem0, hd1]; exact hq)
  have hpown : ∀ q, InRange poolW 16 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (hi.ext.pool _ hl).1
  have hslot : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hout _ (fun hr => slot_not_own hpre i hi' (hpown _ hr))
      (fun hr => slot_not_own hpre i hi' (hown _ hr))
  refine Eventually.mono (ret1 hp (i := 50) rfl (by simp [plr]) e_plr rfl rfl rfl (by decide) hpc2
    (stackOk_zero hpre.1) ((Match.reg_eq hm hm2 rfl rfl).trans
      (Match.reg_eq (match_nil _) hm1 rfl rfl)) hslot) fun st3 ⟨h1, h2, h3, _, h5⟩ => .inl ⟨h1, h2, ?_⟩
  have hs3 : Saved m st3.data := hs1.trans ((Match.saved hm hm2 hwf rfl (by decide)).trans h5)
  have hR : ∀ q, InRange poolW 16 q ∨ InRange areaW areaBytes q → Rsv q := fun q hq => by
    unfold Rsv
    have e1 : poolW.toNat = 0x8800 := rfl
    have e2 : areaW.toNat = 0x9000 := rfl
    rcases hq with hq | hq <;> rw [inRange_iff (by decide)] at hq
    · omega
    · have : q.toNat < areaW.toNat + 664 := hq.2
      omega
  have hnotA : ∀ q, q.toNat < 0x9000 → ¬ InRange areaW areaBytes q := fun q hq hr => by
    rw [inRange_iff (by decide)] at hr
    simp at hr
    omega
  have hnotP : ∀ q, q.toNat < 0x8800 → ¬ InRange poolW 16 q := fun q hq hr => by
    rw [inRange_iff (by decide)] at hr
    simp at hr
    omega
  have htopoA : ∀ i < 24, (topoW + BitVec.ofNat 64 i).toNat < 0x8800 := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by simp; omega)]
    simp
    omega
  have htopoS : ∀ i < 24, st3.data.dmem.get? (topoW + BitVec.ofNat 64 i) =
      m.dmem.get? (topoW + BitVec.ofNat 64 i) := fun i hi' => by
    rw [h3, hout _ (hnotP _ (htopoA i hi')) (hnotA _ (by have := htopoA i hi'; omega))]
  have hpoolA : ∀ i < 16, (poolW + BitVec.ofNat 64 i).toNat < 0x9000 := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by simp; omega)]
    simp
    omega
  -- `GLOBAL_PANIC_COUNT` is outside `POOL` and the pool's area.
  have hpanicS : ∀ i < 8, st3.data.dmem.get? (panicW + BitVec.ofNat 64 i) =
      m.dmem.get? (panicW + BitVec.ofNat 64 i) := fun i hi' => by
    have e : (panicW + BitVec.ofNat 64 i).toNat = 0x9800 + i := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]
      simp
    rw [h3]
    exact hout _ (fun hr => by rw [inRange_iff (by decide), e] at hr; simp at hr; omega)
      (fun hr => by rw [inRange_iff (by decide), e] at hr; simp [areaBytes] at hr; omega)
  let σ' : RtState := ⟨fun x => σ.own x ∧ ¬ InRange areaW areaBytes x, σ.live⟩
  have hx : ExtInv σ' st3.data.dmem := by
    refine ⟨fun i hi' => ⟨⟨(hi.ext.topo i hi').1, hnotA _ (by have := htopoA i hi'; omega)⟩,
      by rw [htopoS i hi']; exact (hi.ext.topo i hi').2⟩, ?_,
      fun i hi' => ⟨⟨(hi.ext.pool i hi').1, hnotA _ (hpoolA i hi')⟩,
        by rw [h3]; exact hk2 _ (hi.ext.pool i hi').2⟩, fun hu => ?_⟩
    · rcases hi.ext.topoVal with ⟨s0, hs0, hs00⟩ | ⟨g1, g2⟩
      · exact .inl ⟨s0, hs0.of_agree fun i hi' => by
          rw [addr_add, htopoS _ (by omega)], hs00⟩
      · exact .inr ⟨g1.of_agree fun i hi' => htopoS _ (by omega),
          g2.of_agree fun i hi' => by rw [addr_add, htopoS _ (by omega)]⟩
    · obtain ⟨s0, hs0, hs00⟩ := hu
      exact absurd (WordAt.eq hs0 (by rw [h3]; exact bo)) hs00
  have hin : ∀ q, PoolMem areaW (areaW + 640#64) 1 st3.data.dmem q → InRange areaW areaBytes q := by
    intro q hq
    rcases hq with hq | hq | ⟨i, hi', hw0, -⟩
    · exact inRange_area (.inl hq)
    · exact inRange_area (.inr hq)
    · obtain rfl : i = 0 := by omega
      have e : areaW + 640#64 + BitVec.ofNat 64 (workerBytes * 0 + workerOnce) =
          areaW + BitVec.ofNat 64 648 := by decide
      rw [e, h3] at hw0
      exact absurd (WordAt.eq hw0 b648) (by decide)
  -- The GOT slots are neither `POOL` (`hga`) nor the pool's area (the runtime's).
  have hgot : GotSlots σ' st3.data.dmem := by
    obtain ⟨hg1, hg2⟩ := hpre.2.2.2.2.1
    refine GotSlots.frame ⟨fun l hl => ⟨(hg1 l hl).1, (hg1 l hl).2.1,
      fun i hi' ho => (hg1 l hl).2.2 i hi' ho.1⟩, hg2⟩ fun l hl i hi' => ?_
    rw [h3]
    exact hout _ (by rw [← hpool]; exact hga l hl i hi')
      fun hr => (hg1 l hl).2.2 i hi' (hown _ hr)
  refine ⟨σ', areaW, areaW + 640#64, fun _ => 0, ⟨hs3, ⟨h, hi.ofExt hx (fun p hp' ho => ⟨ho, fun hr => hp' (hR p (.inr hr))⟩)
    rfl fun p hp' => by rw [h3]; exact hout p (fun hr => hp' (hR p (.inl hr))) (fun hr => hp' (hR p (.inr hr)))⟩,
    LiveApart.kept (σ := σ') ⟨fun b hb i hi' ⟨ho, _⟩ => hpre.2.2.1.1 b hb i hi' ho,
      hpre.2.2.1.2.1, hpre.2.2.1.2.2⟩ (fun p hp' => by rw [h3]; exact hk2 p hp'), fun p hp' => ?_,
    fun _ h => .inl h.1, hgot⟩,
    fun _ h => .inl h.1, fun _ h => h, ?_, fun q hq => ?_, fun _ h1 h2 => absurd h2 (by omega)⟩
  · have hno : ¬ σ.own p := fun h => hp' (.inl h)
    rw [h3]
    exact hout p (fun hr => hp' (.inr (.inr (.inl (by rw [hpool]; exact hr)))))
      (fun hr => hno (hown p hr))
  · unfold PoolAt
    rw [hpool]
    refine ⟨by rw [h3]; exact bp, by rw [h3]; exact bo, fun i hi' => ?_, by unfold NoWrap; decide,
      by rw [h3]; exact b536, by rw [h3]; exact b544, by rw [h3]; exact b552,
      by rw [h3]; exact b576, by rw [h3]; exact b584, fun i hi' => ?_, by unfold NoWrap; decide,
      fun q hq => by rw [h3]; exact hk2 _ (by
        obtain ⟨e, hl⟩ := eq_add_of_inRange (hin q (by rw [h3] at hq ⊢; exact hq))
        rw [e]
        exact (harea _ hl).2),
      by unfold NoPanic at hnp ⊢; rw [hpanic] at hnp ⊢; exact hnp.of_agree hpanicS⟩
    · have : i < 640 := hi'
      rw [h3]
      exact hk2 _ (harea i (by show i < 664; omega)).2
    · have : i < 24 := hi'
      rw [h3, addr_add]
      exact hk2 _ (harea _ (by show 640 + i < 664; omega)).2
  · have hq' := hin q hq
    exact ⟨.inl (hown q hq'), fun h => h.2 hq', fun hs => hpre.2.2.2.1 q hs (hown q hq')⟩

end

end

end ProverAsm.Runtime.LibcWitness
