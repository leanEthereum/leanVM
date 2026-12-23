module

public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Runtime.LibcWitness.PoolBlocks
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The thread pool's setup and dispatch meet their contracts

`topologyInit_spec`: `TOPOLOGY`'s setup writes one performance worker and no efficiency worker,
initialized. `TOPOLOGY` is the program's static, not the runtime's memory: the setup's
precondition maps it and keeps it off the stack.

`poolInit_spec`: `POOL`'s setup aborts unless `TOPOLOGY` says one worker and the area the runtime
keeps for the pool (`areaW`) is unused (its flag `flagW` is `0`). Else it lays the pool out in the
area: both locks free, no panic pending, one worker whose thread never started; then it sets the
flag, `POOL` holds the pool, initialized, and the runtime gives the area up.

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

/-- The heap's state survives a change below the bump word alone, the runtime keeping its bytes
from the bump word on, if the reserved bytes are as `ExtInv` says. -/
theorem HeapInv.ofExt {σ σ' : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (hx : ExtInv σ' d') (hown : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → σ.own p → σ'.own p)
    (hl : σ'.live = σ.live) (he : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → d'.get? p = d.get? p) :
    HeapInv σ' d' h := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  have hb : bumpW.toNat = 0x10000000 := rfl
  have hbr : ∀ i < 8, 0x10000000 ≤ (bumpW + BitVec.ofNat 64 i).toNat := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by rw [hb]; omega), hb]
    omega
  refine ⟨hi.bump.of_agree fun i hi' => he _ (hbr i hi'), hi.lo, hi.hi, hi.al,
    fun i hi' => hown _ (hbr i hi') (hi.ownBump i hi'), fun p h1 h2 => ?_, fun b hb' => ?_, hx⟩
  · have hr : 0x10000000 ≤ p.toNat := by omega
    obtain ⟨ho, hm⟩ := hi.free p h1 h2
    exact ⟨hown p hr ho, by rw [he p hr]; exact hm⟩
  · rw [hl] at hb'
    obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb'
    have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
    have hr : ∀ i < 8, 0x10000000 ≤ (b.1 - 8#64 + BitVec.ofNat 64 i).toNat := fun i hi' => by
      rw [BitVec.toNat_add, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    exact ⟨a1, a2, a3.of_agree fun i hi' => he _ (hr i hi'), fun i hi' => hown _ (hr i hi') (a4 i hi')⟩

/-- A word of 8 bytes is below `2 ^ 64`. -/
theorem WordAt.lt64 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.reducePow]
  have hb := fun i => UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 i)).getD 0)
  have := hb 0; have := hb 1; have := hb 2; have := hb 3
  have := hb 4; have := hb 5; have := hb 6; have := hb 7
  omega

theorem eq_of_ofNat64 {v c : Nat} (hv : v < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : BitVec.ofNat 64 v = BitVec.ofNat 64 c) : v = c := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc] at this

/-- `POOL`'s setup's test: `perf - 1`, `eff` and the flag or'ed together are `0` exactly when
`perf` is `1` and the others `0`. -/
theorem or3_eq_zero (a b c : BitVec 64) :
    ((a - 1#64 ||| b) ||| c) = 0#64 ↔ a = 1#64 ∧ b = 0#64 ∧ c = 0#64 := by
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by bv_omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by bv_omega, h2⟩, h3⟩

/-- The reserved bytes are none of the `n` bytes from `a`, below `0x9000`. -/
theorem not_inRange_rsv {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 0x9000) (hr : Rsv p) :
    ¬ InRange a n p := fun hin => by
  rw [inRange_iff (by omega)] at hin
  unfold Rsv at hr
  omega

/-- Bytes from the bump word on are none of the `n` bytes from `a`, below it. -/
theorem not_inRange_heap {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 0x10000000)
    (hp : 0x10000000 ≤ p.toNat) : ¬ InRange a n p := fun hin => by
  rw [inRange_iff (by omega)] at hin
  omega

section
variable [Host] {k S : Nat}

/-- **`TOPOLOGY`'s setup meets its contract**, for the witness's runtime, with `TOPOLOGY` at
`topoW`. -/
theorem topologyInit_spec (hp : Placed libc k) (htopo : addrOf topologyLabel = topoW) :
    TopologyInitSpec wrt S := by
  rintro σ m ⟨hpre, hmap, -, hstk, hga⟩
  rw [htopo] at hmap hstk hga
  rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + off 20) from lbl hp rfl]
  obtain ⟨h, hi⟩ := hpre.2.1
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
  have hslot : ∀ i < 8, st1.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hout _ fun hr => hstk _ hr (slot_scratchRet hpre.1 hi')
  refine Eventually.mono (ret1 hp (i := 21) rfl (by simp [topor]) e_topor rfl rfl rfl (by decide)
    hpc1 (stackOk_zero hpre.1) (Match.reg_eq hm hm1 rfl rfl) hslot)
    fun st2 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, σ, 1, ?_, fun _ h => .inl h, fun _ h => h, ?_,
      fun p _ hu => by rw [h3, hout p (not_inRange_of_unm hmap hu)]; exact hu⟩
  · have hx : ExtInv σ st2.data.dmem := hi.ext.mono (fun _ _ h => h) fun p hr => by
      rw [h3, hout p (not_inRange_rsv (by decide) hr)]
    refine ⟨(Match.saved hm hm1 hwf rfl (by decide)).trans h5,
      ⟨h, hi.ofExt hx (fun _ _ h => h) rfl fun p hp' => by
        rw [h3, hout p (not_inRange_heap (by decide) hp')]⟩,
      LiveApart.kept hpre.2.2.1 fun p hp' => by rw [h3]; exact hk1 p hp', fun p hp' => ?_,
      fun _ h => .inl h, GotSlots.frame hpre.2.2.2.2.1 fun l hl i hi' => by
        rw [h3]; exact hout _ (hga l hl i hi')⟩
    rw [h3]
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

/-- `POOL`'s setup's test, when `TOPOLOGY` holds `perf` and `eff` and the area's flag `fl`: it
aborts unless `perf` is `1` and `eff` and `fl` are `0`; else it reaches its stores with RCX `POOL`,
RAX the area and RDX the flag, memory unchanged. -/
theorem poolTest (hp : Placed libc k) (htopo : addrOf topologyLabel = topoW)
    (hpool : addrOf poolLabel = poolW) {m : MachineData} {perf eff fl : Nat}
    (hperf : WordAt m.dmem topoW 8 perf) (heff : WordAt m.dmem (topoW + 8#64) 8 eff)
    (hfl : WordAt m.dmem flagW 8 fl) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → R st)
    (cont : ∀ st, st.pc = Host.addrOf (k + off 49) → perf = 1 → eff = 0 → fl = 0 →
      st.data.dmem = m.dmem → Saved m st.data → reg st.data .rsp = reg m .rsp →
      reg st.data .rcx = poolW → reg st.data .rax = areaW → reg st.data .rdx = flagW →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + off 48)⟩ := by
  have hmapT : Mapped m.dmem topoW 16 := fun i hi' => by
    by_cases h8 : i < 8
    · exact hperf.1 i h8
    · have := heff.1 (i - 8) (by omega)
      rwa [addr_add, show 8 + (i - 8) = i by omega] at this
  let env := Env.ofMachine m [(topoW, 16), (flagW, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmapT, by unfold NoWrap; decide⟩,
      ⟨hfl.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_pair.mpr (by unfold Apart; decide))
  have hm : Match env sPl m := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial
    ⟨by simp only [Env.base_ofMachine_eq]; exact htopo.symm, trivial⟩ trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_then (blk hp rfl (by simp [pl])) e_pl hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  have lp : env.load 0 0 8 = BitVec.ofNat 64 perf := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hperf)
  have le : env.load 0 8 8 = BitVec.ofNat 64 eff := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0]; exact heff)
  have lf : env.load 1 0 8 = BitVec.ofNat 64 fl := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hfl)
  have hpc1 := pc_cond (P := ¬ (BitVec.ofNat 64 perf = 1#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧
    BitVec.ofNat 64 fl = 0#64)) hpc1 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
        lp, le, lf]
      by_cases hz : (BitVec.ofNat 64 perf - 1#64 ||| BitVec.ofNat 64 eff ||| BitVec.ofNat 64 fl) = 0#64
      · have := (or3_eq_zero _ _ _).mp hz
        simp [this]
      · have : ¬ (BitVec.ofNat 64 perf = 1#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧
            BitVec.ofNat 64 fl = 0#64) := fun h => hz ((or3_eq_zero _ _ _).mpr h)
        simp [hz, this])
  by_cases hab : ¬ (BitVec.ofNat 64 perf = 1#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧
    BitVec.ofNat 64 fl = 0#64)
  · rw [ite_eq_left hab] at hpc1
    exact .done _ (hstop _ ⟨"abort", by simp [stopEntries], hpc1⟩)
  rw [ite_eq_right hab, nxt (i := 48) rfl] at hpc1
  obtain ⟨h1, h2, h3⟩ := Classical.not_not.mp hab
  refine cont st1 hpc1 (eq_of_ofNat64 (WordAt.lt64 hperf) (by decide) h1)
    (eq_of_ofNat64 (WordAt.lt64 heff) (by decide) h2) (eq_of_ofNat64 (WordAt.lt64 hfl) (by decide) h3)
    (hm1.dmem_eq hwf rfl) (Match.saved hm hm1 hwf rfl (by decide)) (Match.reg_eq hm hm1 rfl rfl)
    ?_ ?_ ?_
  · show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    simp only [Sym.eval]
    exact hpool
  · show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp [Sym.eval]
  · show st1.data.regs.get64 .rdx = _
    rw [hm1.regs .rdx _ rfl]
    simp [Sym.eval]

set_option maxHeartbeats 1000000 in
/-- **`POOL`'s setup meets its contract**, for the witness's runtime, with `TOPOLOGY` at `topoW`
and `POOL` at `poolW`. -/
theorem poolInit_spec {dtpoff : Nat} (hp : Placed libc k) (htopo : addrOf topologyLabel = topoW)
    (hpool : addrOf poolLabel = poolW) (hpanic : addrOf globalPanicCountLabel = panicW) :
    PoolInitSpec wrt S dtpoff := by
  rintro σ T m ⟨hpre, htop, -, hnp, hmapP, -, hstkP, hga⟩
  rw [hpool] at hmapP hstkP
  obtain ⟨perf, eff, hperf, heff, -, hT, -⟩ := htop
  rw [htopo] at hperf heff
  obtain ⟨h, hi⟩ := hpre.2.1
  have hfm : Mapped m.dmem flagW 8 := fun i hi' => (hi.ext.flag i hi').2
  have hfown : ∀ q, InRange flagW 8 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (hi.ext.flag _ hl).1
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + off 48) from lbl hp rfl]
  refine poolTest hp htopo hpool hperf heff ⟨hfm, rfl⟩ (fun _ h => .inr h)
    fun st1 hpc1 hp1 he0 hf0 hd1 hs1 hsp1 hrcx hrax hrdx => ?_
  subst hp1 he0
  obtain rfl : T = 1 := hT
  have harea := hi.ext.area ⟨hfm, hf0⟩
  have hown : ∀ q, InRange areaW areaBytes q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (harea _ hl).1
  let env := Env.ofMachine st1.data [(poolW, 16), (areaW, areaBytes), (flagW, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hmapP i hi',
      by unfold NoWrap; decide⟩, ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact (harea i hi').2,
      by unfold NoWrap; decide⟩, ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hfm i hi',
      by unfold NoWrap; decide⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> (unfold Apart; decide),
      List.pairwise_pair.mpr (by unfold Apart; decide)⟩)
  have hm : Match env sPool st1.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨by simpa [Sym.eval, Env.base_ofMachine_eq] using hrcx,
     by simpa [Sym.eval, Env.base_ofMachine_eq] using hrax,
     by simpa [Sym.eval, Env.base_ofMachine_eq] using hrdx, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pl1])) e_pl1 hwf (fun _ h => nomatch h) hpc1 hm
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 49) rfl] at hpc2
  have bf : WordAt st2.data.dmem flagW 8 1 := by
    have := wordAt_of_write hm2 (r := 2) (o := 0) (n := 8) (v := .lit 1) rfl (by decide)
      (by find_write) (x := 1) (by simp [Sym.eval])
    simpa using this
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
  -- Memory changes only in `POOL`, the area and the flag.
  have hout : ∀ q, ¬ InRange poolW 16 q → ¬ InRange areaW areaBytes q → ¬ InRange flagW 8 q →
      st2.data.dmem.get? q = m.dmem.get? q := by
    intro q h1 h2 h3
    rw [hm2.get?_mem0 hwf, Env.ofMachine_mem0, hd1]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;>
      dsimp only at hb1 hb2
    all_goals first
      | exact h1 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
      | exact h2 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega,
          by simp only [areaBytes]; simp at hb2 ⊢; omega⟩)
      | exact h3 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq =>
    hm2.kept hwf q (by rw [Env.ofMachine_mem0, hd1]; exact hq)
  -- What the setup writes is neither the return address nor a GOT slot.
  have hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      st2.data.dmem.get? q = m.dmem.get? q := by
    intro q hq
    have hno : ¬ σ.own q := by
      rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact hpre.2.2.2.1 q hq
      · exact (hpre.2.2.2.2.1.1 l hl).2.2 i hi'
    refine hout q (fun hr => ?_) (fun hr => hno (hown q hr)) (fun hr => hno (hfown q hr))
    rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
    · exact hstkP q hr hq
    · exact hga l hl i hi' (by rw [hpool]; exact hr)
  have hslot : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hnotW _ (.inl (slot_scratchRet hpre.1 hi'))
  refine Eventually.mono (ret1 hp (i := 50) rfl (by simp [plr]) e_plr rfl rfl rfl (by decide) hpc2
    (stackOk_zero hpre.1) ((Match.reg_eq hm hm2 rfl rfl).trans hsp1) hslot)
    fun st3 ⟨h1, h2, h3, _, h5⟩ => .inl ⟨h1, h2, ?_⟩
  have hs3 : Saved m st3.data := hs1.trans ((Match.saved hm hm2 hwf rfl (by decide)).trans h5)
  have hnotA : ∀ q : BitVec 64, (q.toNat < 0x9000 ∨ 0x9298 ≤ q.toNat) →
      ¬ InRange areaW areaBytes q := fun q hq hr => by
    rw [inRange_iff (by decide)] at hr
    simp [areaBytes] at hr
    omega
  -- `GLOBAL_PANIC_COUNT` is outside `POOL`, the pool's area and the flag.
  have hpanicS : ∀ i < 8, st3.data.dmem.get? (panicW + BitVec.ofNat 64 i) =
      m.dmem.get? (panicW + BitVec.ofNat 64 i) := fun i hi' => by
    have e : (panicW + BitVec.ofNat 64 i).toNat = 0x9800 + i := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]
      simp
    rw [h3]
    exact hout _ (fun hr => by rw [inRange_iff (by decide), e] at hr; simp at hr; omega)
      (hnotA _ (by omega)) (fun hr => by rw [inRange_iff (by decide), e] at hr; simp at hr; omega)
  let σ' : RtState := ⟨fun x => σ.own x ∧ ¬ InRange areaW areaBytes x, σ.live⟩
  have hx : ExtInv σ' st3.data.dmem := by
    refine ⟨fun i hi' => ⟨⟨(hi.ext.flag i hi').1, hnotA _ (by
      rw [toNat_add_ofNat _ _ (by simp; omega)]; simp; omega)⟩,
      by rw [h3]; exact hk2 _ (hfm i hi')⟩, fun hu => ?_⟩
    exact absurd (WordAt.eq hu (by rw [h3]; exact bf)) (by decide)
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
  have hgot : GotSlots σ' st3.data.dmem := by
    obtain ⟨hg1, hg2⟩ := hpre.2.2.2.2.1
    refine GotSlots.frame ⟨fun l hl => ⟨(hg1 l hl).1, (hg1 l hl).2.1,
      fun i hi' ho => (hg1 l hl).2.2 i hi' ho.1⟩, hg2⟩ fun l hl i hi' => ?_
    rw [h3]
    exact hnotW _ (.inr ⟨l, hl, i, hi', rfl⟩)
  have hheap : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → st3.data.dmem.get? p = m.dmem.get? p :=
    fun p hp' => by
      rw [h3]
      exact hout p (not_inRange_heap (by decide) hp') (not_inRange_heap (by decide) hp')
        (not_inRange_heap (by decide) hp')
  refine ⟨σ', areaW, areaW + 640#64, fun _ => 0, ⟨hs3, ⟨h, hi.ofExt hx
      (fun p hp' ho => ⟨ho, not_inRange_heap (by decide) hp'⟩) rfl hheap⟩,
    LiveApart.kept (σ := σ') ⟨fun b hb i hi' ⟨ho, _⟩ => hpre.2.2.1.1 b hb i hi' ho,
      hpre.2.2.1.2.1, hpre.2.2.1.2.2⟩ (fun p hp' => by rw [h3]; exact hk2 p hp'), fun p hp' => ?_,
    fun _ h => .inl h.1, hgot⟩,
    fun _ h => .inl h.1, fun _ h => h, ?_, fun q hq => ?_, fun q hq b hb hqb => ?_,
    fun _ h1 h2 => absurd h2 (by omega),
    fun p _ hu => by
      rw [h3, hout p (not_inRange_of_unm hmapP hu) (not_inRange_of_unm (fun i hi' => (harea i hi').2) hu)
        (not_inRange_of_unm hfm hu)]
      exact hu⟩
  · have hno : ¬ σ.own p := fun h => hp' (.inl h)
    rw [h3]
    exact hout p (fun hr => hp' (.inr (.inr (.inl (by rw [hpool]; exact hr)))))
      (fun hr => hno (hown p hr)) (fun hr => hno (hfown p hr))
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
  · -- The pool's area is below the heap, where every live block lies.
    obtain ⟨a1, -⟩ := hi.live b hb
    have hnw := (hpre.2.2.1.2.2 b hb).2.1
    have hq' := hin q hq
    rw [inRange_iff (by decide)] at hq'
    rw [inRange_iff hnw] at hqb
    simp only [areaBytes] at hq'
    have : (areaW).toNat = 0x9000 := rfl
    have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
    omega

end

end

end ProverAsm.Runtime.LibcWitness
