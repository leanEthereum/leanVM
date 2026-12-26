module

public import ProverAsm.Runtime.LibcWitness.Alloc
public import ProverAsm.Runtime.LibcWitness.PoolBlocks
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The thread pool's setup and dispatch meet their contracts

`pool1_run`: `POOL`'s setup when `TOPOLOGY` says one worker and the heap has room for the pool. It allocates the `Pool` and its one
worker's array from the bump word, as `malloc` does (each block's size in the 8 bytes before it), and lays the pool out: both locks
free, no panic pending, one worker whose thread never started; then `POOL` holds the pool, initialized, and both
blocks are live (`PoolLive`). The setup with two workers, and both setups' contracts, are in `Setup.lean`.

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

/-- The write that covers each of at most 8 bytes, byte by byte. -/
macro "find_at" : tactic => `(tactic| (
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;> first | rfl | omega))

/-- An address of the `n` bytes from `a` that do not wrap. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    p = a + BitVec.ofNat 64 (p - a).toNat ∧ (p - a).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- What the runtime owns is in the heap. -/
theorem HeapInv.own_heap {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {p : BitVec 64}
    (hp : σ.own p) : 0x10000000 ≤ p.toNat ∧ p.toNat < 0x20000000 := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  obtain ⟨hs, xs, v, w, -, ht, ho⟩ := hi.owns
  rcases (ho p).1 hp with hp | ⟨h1, h2⟩ | hp
  · rw [inRange_iff (by decide)] at hp
    have : bumpW.toNat = 0x10000000 := rfl
    omega
  · have : p.toNat < 0x20000000 := h2
    omega
  · have := hp.addr (all_bounds w ht) (by omega)
    have h3 : heapStart = 0x10000010 := rfl
    omega

/-- The heap's state survives a change below the bump word alone. -/
theorem HeapInv.ofKept {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h)
    (he : ∀ p : BitVec 64, 0x10000000 ≤ p.toNat → d'.get? p = d.get? p) : HeapInv σ d' h :=
  hi.frame fun p hp => he p (hi.own_heap hp).1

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

/-- Bytes from the bump word on are none of the `n` bytes from `a`, below it. -/
theorem not_inRange_heap {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 0x10000000)
    (hp : 0x10000000 ≤ p.toNat) : ¬ InRange a n p := fun hin => by
  rw [inRange_iff (by omega)] at hin
  omega

section
variable [Host] {k B S : Nat}

omit [Host] in
/-- A literal offset added in two steps is added at once. -/
theorem add_lits {x : BitVec 64} {a b c : Nat} (h : a + b = c) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  subst h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- The room test: the sign of `0x1ffffd40 - h` is clear exactly when `h ≤ 0x1ffffd40`, for `h < 2 ^ 63`. -/
theorem room_eq_zero {h : Nat} (hh : h < 2 ^ 63) :
    (BitVec.ofNat 64 0x1ffffd40 - BitVec.ofNat 64 h) >>> 63 = 0#64 ↔ h ≤ 0x1ffffd40 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `POOL`'s setup's test, when `TOPOLOGY` holds `perf` and `eff` and the bump word `h`: it goes to `pt2`
unless `perf` is `1`, `eff` is `0` and `h ≤ 0x1ffffd40` (the heap has `704` bytes from `h`); else it
reaches its stores with RCX `POOL`, RAX `h` and RDX the bump word, memory unchanged. -/
theorem poolTest (hp : Placed libc k) (htopo : addrOf topologyLabel = topoW)
    (hpool : addrOf poolLabel = poolW) {m : MachineData} {perf eff h : Nat}
    (hperf : WordAt m.dmem topoW 8 perf) (heff : WordAt m.dmem (topoW + 8#64) 8 eff)
    (hbump : WordAt m.dmem bumpW 8 h) (hh : h < 2 ^ 63) {R : MachineState → Prop}
    (next : ∀ st, st.pc = Host.addrOf (k + off 68) → st.data.dmem = m.dmem → Saved m st.data →
      reg st.data .rsp = reg m .rsp → Eventually (step1 Host.exe) R st)
    (cont : ∀ st, st.pc = Host.addrOf (k + off 49) → perf = 1 → eff = 0 → h ≤ 0x1ffffd40 →
      st.data.dmem = m.dmem → Saved m st.data → reg st.data .rsp = reg m .rsp →
      reg st.data .rcx = poolW → reg st.data .rax = BitVec.ofNat 64 h → reg st.data .rdx = bumpW →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + off 48)⟩ := by
  have hmapT : Mapped m.dmem topoW 16 := fun i hi' => by
    by_cases h8 : i < 8
    · exact hperf.1 i h8
    · have := heff.1 (i - 8) (by omega)
      rwa [addr_add, show 8 + (i - 8) = i by omega] at this
  let env := Env.ofMachine m [(topoW, 16), (bumpW, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmapT, by unfold NoWrap; decide⟩,
      ⟨hbump.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_pair.mpr (by unfold Apart; decide))
  have hm : Match env sPl m := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial
    ⟨by simp only [Env.base_ofMachine_eq]; exact htopo.symm, trivial⟩ trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_then (blk hp rfl (by simp [pl])) e_pl hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  have lp : env.load 0 0 8 = BitVec.ofNat 64 perf := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hperf)
  have le : env.load 0 8 8 = BitVec.ofNat 64 eff := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0]; exact heff)
  have lb : env.load 1 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hbump)
  have hpc1 := pc_cond (P := ¬ (BitVec.ofNat 64 perf = 1#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧
    h ≤ 0x1ffffd40)) hpc1 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
        lp, le, lb, show shiftCount Width.W64 63#64 = 63 from rfl]
      by_cases hz : (BitVec.ofNat 64 perf - 1#64 ||| BitVec.ofNat 64 eff |||
          (BitVec.ofNat 64 0x1ffffd40 - BitVec.ofNat 64 h) >>> 63) = 0#64
      · have := (or3_eq_zero _ _ _).mp hz
        have hr := (room_eq_zero hh).mp this.2.2
        simp [this, hr]
      · have : ¬ (BitVec.ofNat 64 perf = 1#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h ≤ 0x1ffffd40) :=
          fun h' => hz ((or3_eq_zero _ _ _).mpr ⟨h'.1, h'.2.1, (room_eq_zero hh).mpr h'.2.2⟩)
        simp [hz, this])
  by_cases hab : ¬ (BitVec.ofNat 64 perf = 1#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h ≤ 0x1ffffd40)
  · rw [ite_eq_left hab] at hpc1
    exact next st1 (hpc1.trans (lbl hp rfl)) (hm1.dmem_eq hwf rfl) (Match.saved hm hm1 hwf rfl (by decide)) (Match.reg_eq hm hm1 rfl rfl)
  rw [ite_eq_right hab, nxt (i := 48) rfl] at hpc1
  obtain ⟨h1, h2, h3⟩ := Classical.not_not.mp hab
  refine cont st1 hpc1 (eq_of_ofNat64 (WordAt.lt64 hperf) (by decide) h1)
    (eq_of_ofNat64 (WordAt.lt64 heff) (by decide) h2) h3
    (hm1.dmem_eq hwf rfl) (Match.saved hm hm1 hwf rfl (by decide)) (Match.reg_eq hm hm1 rfl rfl)
    ?_ ?_ ?_
  · show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    simp only [Sym.eval]
    exact hpool
  · show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp [Sym.eval, lb]
  · show st1.data.regs.get64 .rdx = _
    rw [hm1.regs .rdx _ rfl]
    simp [Sym.eval]

omit [Host] in
/-- The runtime after `POOL`'s setup from the bump value `h`: the `Pool` at `h + 16` (640 bytes) and its worker's
array at `h + 672` (24 bytes) live and no longer the runtime's: two allocations (`grant`). -/
def poolσ (σ : RtState) (h : Nat) : RtState :=
  ⟨(grant (grant σ (BitVec.ofNat 64 h + 16#64) 640) (BitVec.ofNat 64 h + 672#64) 24).own,
    (BitVec.ofNat 64 h + 16#64, 640) :: (BitVec.ofNat 64 h + 672#64, 24) :: σ.live, σ.tls, σ.thr, σ.arg⟩

omit [Host] in
/-- What the runtime owns after `POOL`'s setup, by address. -/
theorem own_poolσ {σ : RtState} {h : Nat} {hs : List Nat} (hlo : heapStart ≤ h) (hal : h % 16 = 0)
    (hroom : h ≤ 0x1ffffd40) (hb : ∀ a ∈ hs, heapStart + 8 ≤ a ∧ a + 8 ≤ h)
    (ho : ∀ p, σ.own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr hs p) (p : BitVec 64) :
    (poolσ σ h).own p ↔ InRange bumpW 16 p ∨ (h + 704 ≤ p.toNat ∧ p.toNat < heapEnd) ∨
      InHdr (hs ++ [h + 8] ++ [h + 664]) p := by
  have e1 : bumpNext h 640 = h + 656 := by unfold bumpNext; omega
  have e2 : bumpNext (h + 656) 24 = h + 704 := by unfold bumpNext; omega
  have h1 := own_grant (n := 640) hlo hal (by rw [e1]; show _ ≤ 0x20000000; omega) hb ho
  rw [e1] at h1
  have h2 := own_grant (n := 24) (h := h + 656) (hs := hs ++ [h + 8]) (by omega) (by omega)
    (by rw [e2]; show _ ≤ 0x20000000; omega)
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · have := hb a ha; omega
      · obtain rfl := List.mem_singleton.mp ha; omega) h1 p
  rw [e2] at h2
  rw [← h2]
  unfold poolσ grant
  rw [show BitVec.ofNat 64 h + 16#64 = BitVec.ofNat 64 (h + 16) from (BitVec.ofNat_add _ _).symm,
    show BitVec.ofNat 64 h + 672#64 = BitVec.ofNat 64 (h + 656 + 16) from (BitVec.ofNat_add h 672).symm]

/-- `POOL`'s setup's store of the `Pool`'s header. -/
theorem pool_store_h1 {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 640 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 8) (n := 8) (v := .lit 640) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the worker's array's header. -/
theorem pool_store_h2 {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 664) 8 24 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 664) (n := 8) (v := .lit 24) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of `Pool::entry`, closed. -/
theorem pool_store_en {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 272) 8 (2 ^ 64 - 1) := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 272) (n := 8) (v := .lit 18446744073709551615) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the dispatch lock. -/
theorem pool_store_l1 {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 552) 5 0 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 552) (n := 5) (v := .lit 0) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the panic lock. -/
theorem pool_store_l2 {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 560) 5 0 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 560) (n := 5) (v := .lit 0) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the panic payload. -/
theorem pool_store_pl {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 568) 8 0 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 568) (n := 8) (v := .lit 0) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the workers' array. -/
theorem pool_store_wk {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 592) 8 (BitVec.ofNat 64 h + 672#64).toNat := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 592) (n := 8) (v := .ptr 1 672) rfl (by decide) (by find_at)
    (by simp [Sym.eval, Env.base_ofMachine_eq])

/-- `POOL`'s setup's store of the workers' count. -/
theorem pool_store_wl {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 600) 8 1 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 600) (n := 8) (v := .lit 1) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the worker's `Once` word. -/
theorem pool_store_on {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 680) 4 1 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 1) (o := 680) (n := 4) (v := .lit 1) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of `POOL`'s `Once` word. -/
theorem pool_store_po {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem (poolW + 8#64) 4 0 := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact wordAt_of_write hm (r := 0) (o := 8) (n := 4) (v := .lit 0) rfl (by decide) (by find_at)
    (by simp [Sym.eval])

/-- `POOL`'s setup's store of the bump word, `h + 704`. -/
theorem pool_store_bump {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) (hh : h + 704 < 2 ^ 64) :
    WordAt m.dmem bumpW 8 (h + 704) := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have := wordAt_of_write hm (r := 2) (o := 0) (n := 8) (v := .ptr 1 704) rfl (by decide)
    (by find_at) (x := (BitVec.ofNat 64 h + 704#64).toNat) (by simp [Sym.eval, Env.base_ofMachine_eq])
  rwa [BitVec.add_zero, toNat_add_ofNat _ _ (by rw [hhw]; omega), hhw] at this

/-- `POOL`'s setup's store of the pool's address, `h + 16`. -/
theorem pool_store_pool {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) :
    WordAt m.dmem poolW 8 (BitVec.ofNat 64 h + 16#64).toNat := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have := wordAt_of_write hm (r := 0) (o := 0) (n := 8) (v := .ptr 1 16) rfl (by decide)
    (fun i hi => by have h8 : ¬ 8 ≤ i := by omega
                    simp [findWrite, h8, hi])
    (x := (BitVec.ofNat 64 h + 16#64).toNat) (by simp [Sym.eval, Env.base_ofMachine_eq])
  rwa [BitVec.add_zero] at this

/-- **`POOL`'s setup's writes**: memory changes only in `POOL`, the heap's 688 bytes from `h` and the bump
word. -/
theorem pool_store_out {d : MachineData} {h : Nat} {S' : SState} {x : Exit}
    (hx : exec pl1 sPool = some (S', x)) {m : MachineData}
    (hm : Match (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]) S' m) (hh : h + 704 < 2 ^ 64)
    (hwf : (Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 688), (bumpW, 8)]).WF) :
    ∀ q, ¬ InRange poolW 16 q → ¬ InRange (BitVec.ofNat 64 h) 688 q → ¬ InRange bumpW 8 q →
      m.dmem.get? q = d.dmem.get? q := by
  rw [e_pl1] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  intro q h1 h2 h3
  rw [hm.get?_mem0 hwf, Env.ofMachine_mem0]
  rintro ⟨w, hw', b, sz, hb', hb1, hb2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb' <;>
    dsimp only at hb1 hb2
  all_goals first
    | exact h1 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
    | exact h2 ((inRange_iff (by rw [hhw]; omega)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)
    | exact h3 ((inRange_iff (by decide)).mpr ⟨by simp at hb1 ⊢; omega, by simp at hb2 ⊢; omega⟩)

omit [Host] in
/-- A block live before the setup ends below `h`: its byte at `h` would be the runtime's. -/
theorem below_of_heap {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) (hla : LiveApart σ d)
    (hroom : h ≤ 0x1ffffd40) : ∀ b ∈ σ.live, b.1.toNat + b.2 ≤ h := fun b hb' => by
  obtain ⟨-, a2, -, -⟩ := hi.live b hb'
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  have hnw := (hla.2.2 b hb').2.1
  unfold NoWrap at hnw
  refine Classical.byContradiction fun hc => hla.1 b hb' (h - b.1.toNat) (by omega) ?_
  have e : b.1 + BitVec.ofNat 64 (h - b.1.toNat) = BitVec.ofNat 64 h := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_ofNat]
    omega
  rw [e]
  exact (hi.free _ (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; show _ < 0x20000000; omega)).1

omit [Host] in
/-- **The heap's invariant after `POOL`'s setup**, at `h + 704`. -/
theorem pool_heapInv {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h) (hla : LiveApart σ d)
    (hroom : h ≤ 0x1ffffd40) (hk : Kept d d')
    (wH1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 640)
    (wH2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 664) 8 24) (wB : WordAt d' bumpW 8 (h + 704))
    (hout : ∀ q, ¬ InRange poolW 16 q → ¬ InRange (BitVec.ofNat 64 h) 688 q → ¬ InRange bumpW 8 q →
      d'.get? q = d.get? q) :
    HeapInv (poolσ σ h) d' (h + 704) := by
  have hlo : 0x10000010 ≤ h := hi.lo
  let hb : BitVec 64 := BitVec.ofNat 64 h
  have hhw : hb.toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hhx : ∀ i, h + i < 2 ^ 64 → (hb + BitVec.ofNat 64 i).toNat = h + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hhw]
  have hpT : (hb + 16#64).toNat = h + 16 := hhx 16 (by omega)
  have hwT : (hb + 672#64).toNat = h + 672 := hhx 672 (by omega)
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hfree : ∀ i < 704, σ.own (hb + BitVec.ofNat 64 i) := fun i hi' =>
    (hi.free _ (by rw [hhx i (by omega)]; omega) (by rw [hhx i (by omega)]; show h + i < 0x20000000; omega)).1
  obtain ⟨hs, xs, v, w, hv, ht, ho⟩ := hi.owns
  have hog := own_poolσ hi.lo hi.al hroom (all_bounds w ht) ho
  have hnew : ∀ k, k = 8 ∨ k = 664 → ∀ i < 8, (poolσ σ h).own (hb + BitVec.ofNat 64 (k + i)) := fun k hk i hi' => by
    refine (hog _).2 (.inr (.inr ⟨h + k, by rcases hk with rfl | rfl <;> simp, ?_⟩))
    have e : (BitVec.ofNat 64 (h + k)).toNat = h + k := by rw [BitVec.toNat_ofNat]; omega
    rw [inRange_iff (by rw [e]; omega), e, hhx _ (by omega)]
    omega
  have hhdr : ∀ x : BitVec 64, ∀ i < 8, 8 ≤ x.toNat →
      (x - 8#64 + BitVec.ofNat 64 i).toNat = x.toNat - 8 + i := by
    intro x i hi' hx
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hbelow := below_of_heap hi hla hroom
  -- The two new blocks extend the walk of the old ones.
  have hwalk : Walk d' (h + 704) heapStart (hs ++ [h + 8] ++ [h + 664]) := by
    have e1 : bumpNext h 640 = h + 656 := by unfold bumpNext; have := hi.al; omega
    have e2 : bumpNext (h + 656) 24 = h + 704 := by unfold bumpNext; have := hi.al; omega
    have w1 := w.snoc (d' := d') (n := 640) (fun p hp => by
      have := hp.addr w.bounds (by omega)
      have h3 : heapStart = 0x10000010 := rfl
      refine hout p (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
      · rw [inRange_iff (by decide)] at hr; simp at hr; omega
      · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr; omega
      · rw [inRange_iff (by decide), hbw] at hr; omega) (by rw [BitVec.ofNat_add]; exact wH1)
    rw [e1] at w1
    have w2 := w1.snoc (n := 24) (fun _ _ => rfl) (by
      rw [show h + 656 + 8 = h + 664 by omega, BitVec.ofNat_add]; exact wH2)
    rwa [e2] at w2
  have hv' : WordAt d' thrW 8 v := hv.of_agree fun i hi' => by
    have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := by
      rw [toNat_add_ofNat _ _ (by simp; omega)]; simp
    refine hout _ (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
    · rw [inRange_iff (by decide), e] at hr; simp at hr; omega
    · rw [inRange_iff (by rw [hhw]; omega), e, hhw] at hr; omega
    · rw [inRange_iff (by decide), e, hbw] at hr; omega
  have ht' : Thr (poolσ σ h) d' (h + 704) v (hs ++ [h + 8] ++ [h + 664]) xs := by
    refine Thr.mono (σ := σ) (h := h) (Thr.mono (σ' := σ) (ht.frame (d' := d') (by omega) fun p hp => ?_) (Nat.le_refl _) (by omega) rfl rfl rfl
      fun b hb => .inl hb) (by omega) (by omega) rfl rfl rfl fun b hb' => ?_
    · have := hp.addr (all_bounds w ht) (by omega)
      have h3 : heapStart = 0x10000010 := rfl
      refine hout p (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
      · rw [inRange_iff (by decide)] at hr; simp at hr; omega
      · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr; omega
      · rw [inRange_iff (by decide), hbw] at hr; omega
    · simp only [poolσ, List.mem_cons] at hb'
      rcases hb' with rfl | rfl | hb'
      · exact .inr (Nat.le_of_eq hpT.symm)
      · exact .inr (by rw [hwT]; omega)
      · exact .inl hb'
  refine ⟨wB, by show 0x10000010 ≤ h + 704; omega, by show h + 704 ≤ 0x20000000; omega, by have := hi.al; omega,
    fun i hi' => (hog _).2 (.inl ?_), fun q q1 q2 => ?_, fun b hb' => ?_, ⟨_, xs, v, hwalk, hv', ht', fun p => by rw [show xs ++ (hs ++ [h + 8] ++ [h + 664]) = xs ++ hs ++ [h + 8] ++ [h + 664] by simp only [List.append_assoc]]; exact hog p⟩⟩
  · exact inRange_ofNat hi' (by decide)
  · have hf := hi.free q (by omega) q2
    exact ⟨(hog q).2 (.inr (.inl ⟨q1, q2⟩)), hk _ hf.2⟩
  · simp only [poolσ, List.mem_cons] at hb'
    rcases hb' with rfl | rfl | hb'
    · refine ⟨by rw [hpT]; show 0x10000010 + 16 ≤ h + 16; omega, by rw [hpT]; omega, ?_, fun i hi' => ?_⟩
      · have e : hb + 16#64 - 8#64 = hb + BitVec.ofNat 64 8 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, hpT, hhx 8 (by omega)]
          simp only [BitVec.toNat_ofNat]
          omega
        rw [e]
        exact wH1
      · have e := hhdr (hb + 16#64) i hi' (by rw [hpT]; omega)
        rw [hpT] at e
        have e' : hb + 16#64 - 8#64 + BitVec.ofNat 64 i = hb + BitVec.ofNat 64 (8 + i) := by
          apply BitVec.eq_of_toNat_eq
          rw [e, hhx _ (by omega)]
          omega
        rw [e']
        exact hnew 8 (.inl rfl) i hi'
    · refine ⟨by rw [hwT]; show 0x10000010 + 16 ≤ h + 672; omega, by rw [hwT]; omega, ?_, fun i hi' => ?_⟩
      · have e : hb + 672#64 - 8#64 = hb + BitVec.ofNat 64 664 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, hwT, hhx 664 (by omega)]
          simp only [BitVec.toNat_ofNat]
          omega
        rw [e]
        exact wH2
      · have e := hhdr (hb + 672#64) i hi' (by rw [hwT]; omega)
        rw [hwT] at e
        have e' : hb + 672#64 - 8#64 + BitVec.ofNat 64 i = hb + BitVec.ofNat 64 (664 + i) := by
          apply BitVec.eq_of_toNat_eq
          rw [e, hhx _ (by omega)]
          omega
        rw [e']
        exact hnew 664 (.inr rfl) i hi'
    · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb'
      have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
      have hbl := hbelow b hb'
      have hpos := (hla.2.2 b hb').2.2.2.2.1
      refine ⟨a1, by omega, a3.of_agree fun i hi' => ?_, fun i hi' => ?_⟩
      · have e := hhdr b.1 i hi' (by omega)
        refine hout _ (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
        · rw [inRange_iff (by decide), e] at hr; simp at hr; omega
        · rw [inRange_iff (by rw [hhw]; omega), e, hhw] at hr; omega
        · rw [inRange_iff (by decide), e] at hr; simp [bumpAddr] at hr; omega
      · have e := hhdr b.1 i hi' (by omega)
        rcases (ho _).1 (a4 i hi') with hr | hr | ⟨a, ha, hr⟩
        · exact (hog _).2 (.inl hr)
        · rw [e] at hr; omega
        · exact (hog _).2 (.inr (.inr ⟨a, List.mem_append_left _ (List.mem_append_left _ ha), hr⟩))

omit [Host] in
/-- **The live blocks after `POOL`'s setup** are apart, mapped and none of the runtime's. -/
theorem pool_liveApart {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h) (hla : LiveApart σ d)
    (hroom : h ≤ 0x1ffffd40) (hk : Kept d d') : LiveApart (poolσ σ h) d' := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hhx : ∀ i, h + i < 2 ^ 64 → (BitVec.ofNat 64 h + BitVec.ofNat 64 i).toNat = h + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hhw]
  have hmap : ∀ i < 704, (d'.get? (BitVec.ofNat 64 h + BitVec.ofNat 64 i)).isSome := fun i hi' =>
    hk _ (hi.free _ (by rw [hhx i (by omega)]; omega) (by rw [hhx i (by omega)]; show h + i < 0x20000000; omega)).2
  have hbelow := below_of_heap hi hla hroom
  -- A new block `o` bytes from `h`, of `n` bytes: its bytes are in it, and it is mapped, below `2 ^ 64`, not `0`.
  have hin : ∀ o n i, o + n ≤ 704 → i < n →
      InRange (BitVec.ofNat 64 h + BitVec.ofNat 64 o) n (BitVec.ofNat 64 h + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o n i hon hi' => by
      rw [inRange_iff (by rw [hhx o (by omega)]; omega), add_lits rfl, hhx o (by omega), hhx (o + i) (by omega)]
      omega
  have hnew : ∀ o n, o + n ≤ 704 → 0 < n → n < 2 ^ 63 →
      Mapped d' (BitVec.ofNat 64 h + BitVec.ofNat 64 o) n ∧ NoWrap (BitVec.ofNat 64 h + BitVec.ofNat 64 o) n ∧
        BitVec.ofNat 64 h + BitVec.ofNat 64 o ≠ 0 ∧ n < 2 ^ 63 ∧ 0 < n ∧
        (BitVec.ofNat 64 h + BitVec.ofNat 64 o).toNat + n < 2 ^ 64 := fun o n hon hn hn' => by
    refine ⟨fun i hi' => by rw [add_lits rfl]; exact hmap _ (by omega), by unfold NoWrap; rw [hhx o (by omega)]; omega,
      fun h0 => ?_, hn', hn, by rw [hhx o (by omega)]; omega⟩
    have := hhx o (by omega)
    rw [h0] at this
    simp at this
    omega
  refine ⟨fun b hb' i hi' ho => ?_, ?_, fun b hb' => ?_⟩
  · simp only [poolσ, List.mem_cons] at hb'
    rcases hb' with rfl | rfl | hb'
    · exact ho.1.2.1 (hin 16 640 i (by omega) hi')
    · exact ho.2.1 (hin 672 24 i (by omega) hi')
    · exact hla.1 b hb' i hi' ho.1.1
  · refine List.pairwise_cons.mpr ⟨fun b hb' => ?_, List.pairwise_cons.mpr ⟨fun b hb' => ?_, hla.2.1⟩⟩
    · simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · left
        show (BitVec.ofNat 64 h + BitVec.ofNat 64 16).toNat + 640 ≤ (BitVec.ofNat 64 h + BitVec.ofNat 64 672).toNat
        rw [hhx 16 (by omega), hhx 672 (by omega)]
        omega
      · right
        have := hbelow b hb'
        show b.1.toNat + b.2 ≤ (BitVec.ofNat 64 h + BitVec.ofNat 64 16).toNat
        rw [hhx 16 (by omega)]
        omega
    · right
      have := hbelow b hb'
      show b.1.toNat + b.2 ≤ (BitVec.ofNat 64 h + BitVec.ofNat 64 672).toNat
      rw [hhx 672 (by omega)]
      omega
  · simp only [poolσ, List.mem_cons] at hb'
    rcases hb' with rfl | rfl | hb'
    · exact hnew 16 640 (by omega) (by omega) (by omega)
    · exact hnew 672 24 (by omega) (by omega) (by omega)
    · obtain ⟨hm', hrest⟩ := hla.2.2 b hb'
      exact ⟨fun i hi' => hk _ (hm' i hi'), hrest⟩

/-- **The post of `POOL`'s setup** (`PoolInitSpec`), for the runtime `σ'` after it, the pool at `p` and the workers' array at `wp`. -/
@[expose] def PoolPost (rt : Runtime) (S off : Nat) (σ : RtState) (T : Nat) (m m' : MachineData) (σ' : RtState) (p wp : BitVec 64) :
    Prop :=
  RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ'
      (fun p ↦ InRange (addrOf poolLabel) 16 p ∨ (2 ≤ T ∧ InStatics (spawnStatics (σ.tls 0)) p)) m m' ∧
    σ'.tls 0 = σ.tls 0 ∧ NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧ p.toNat % 128 = 0 ∧
    (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v) ∧ (2 ≤ T → StdUsable (σ.tls 0) m'.dmem) ∧
    (∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
    PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T σ'.tls off m m' ∧
    (StartApart σ' T σ'.tls ∧ ∀ i, 0 < i → i < T → σ'.tls i ≠ 0) ∧ HoleKept m m' ∧ NewFromRt σ σ' m

/-- The host's `startStatics` are off the dispatcher's `WORKER_ID` word. -/
@[expose] def StartOff : Prop :=
  ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → ¬ InRange (BitVec.ofNat 64 tlsBase + addrOf workerIdDtpoffLabel) 8 q

/-- **`POOL`'s setup's post**, from its stores into the heap at `h` (`pool_store_h1` to `pool_store_out`): the runtime at `poolσ σ h`,
the pool between two dispatches at `h + 16` with its worker's array at `h + 672`, both blocks live. -/
theorem pool_post {dtpoff : Nat} {σ : RtState} {m m' : MachineData} {h : Nat} (hpre : RtPre (wrt B) S σ m)
    (hi : HeapInv σ m.dmem h) (hroom : h ≤ 0x1ffffd40) (ha : (h + 16) % 128 = 0) (hnp : NoPanic m.dmem)
    (hpanic : addrOf globalPanicCountLabel = panicW) (hpool : addrOf poolLabel = poolW)
    (hapart : StartOff) (hmapP : Mapped m.dmem poolW 16) (hs : Saved m m')
    (hk : Kept m.dmem m'.dmem)
    (hout : ∀ q, ¬ InRange poolW 16 q → ¬ InRange (BitVec.ofNat 64 h) 688 q → ¬ InRange bumpW 8 q →
      m'.dmem.get? q = m.dmem.get? q)
    (hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      m'.dmem.get? q = m.dmem.get? q)
    (wH1 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 640)
    (wH2 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 664) 8 24)
    (wE : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 272) 8 (2 ^ 64 - 1))
    (w552 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 552) 5 0)
    (w560 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 560) 5 0)
    (w568 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 568) 8 0)
    (w592 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 592) 8 (BitVec.ofNat 64 h + 672#64).toNat)
    (w600 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 600) 8 1)
    (w680 : WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 680) 4 1)
    (wB : WordAt m'.dmem bumpW 8 (h + 704)) (wP : WordAt m'.dmem poolW 8 (BitVec.ofNat 64 h + 16#64).toNat)
    (wO : WordAt m'.dmem (poolW + 8#64) 4 0) :
    ∃ σ' p wp, PoolPost (wrt B) S dtpoff σ 1 m m' σ' p wp := by
  have hlo : 0x10000010 ≤ h := hi.lo
  let hb : BitVec 64 := BitVec.ofNat 64 h
  have hhw : hb.toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hhx : ∀ i, h + i < 2 ^ 64 → (hb + BitVec.ofNat 64 i).toNat = h + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hhw]
  have hpT : (hb + 16#64).toNat = h + 16 := hhx 16 (by omega)
  have hwT : (hb + 672#64).toNat = h + 672 := hhx 672 (by omega)
  have hfree : ∀ i < 704, σ.own (hb + BitVec.ofNat 64 i) ∧ (m.dmem.get? (hb + BitVec.ofNat 64 i)).isSome :=
    fun i hi' => hi.free _ (by rw [hhx i (by omega)]; omega)
      (by rw [hhx i (by omega)]; show h + i < 0x20000000; omega)
  have hmapB : ∀ i < 704, (m'.dmem.get? (hb + BitVec.ofNat 64 i)).isSome := fun i hi' => hk _ (hfree i hi').2
  have hheap : ∀ q, InRange hb 688 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (hfree _ (by omega)).1
  have hbown : ∀ q, InRange bumpW 8 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact hi.ownBump _ (by omega)
  have hown704 : ∀ q, InRange hb 704 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (hfree _ hl).1
  have hinP : ∀ q, InRange (hb + 16#64) 640 q → InRange hb 704 q := fun q hq => by
    rw [inRange_iff (by rw [hpT]; omega), hpT] at hq
    rw [inRange_iff (by rw [hhw]; omega), hhw]
    omega
  have hinW : ∀ q, InRange (hb + 672#64) 24 q → InRange hb 704 q := fun q hq => by
    rw [inRange_iff (by rw [hwT]; omega), hwT] at hq
    rw [inRange_iff (by rw [hhw]; omega), hhw]
    omega
  -- The worker's thread never started: its `Once` word is `1`.
  have honce : ¬ WordAt m'.dmem (onceAddr (hb + 672#64) 0) 4 0 := fun ho => by
    unfold onceAddr at ho
    rw [add_lits rfl] at ho
    exact absurd (WordAt.eq w680 ho) (by decide)
  have hpm : ∀ q, PoolMem (hb + 16#64) (hb + 672#64) 1 m'.dmem q →
      InRange (hb + 16#64) 640 q ∨ InRange (hb + 672#64) 24 q := fun _ hq => absurd hq.1 (by decide)
  refine ⟨poolσ σ h, hb + 16#64, hb + 672#64,
    ⟨savedOff_of_saved hs, ⟨h + 704, pool_heapInv hi hpre.2.2.1 hroom hk wH1 wH2 wB hout⟩,
      pool_liveApart hi hpre.2.2.1 hroom hk, fun q hq => ?_, fun _ h' => .inl h'.1.1, ?_, rfl, rfl⟩, rfl,
    fun _ h' => .inl h'.1.1, fun b hb' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'), ?_, by rw [hpT]; exact ha,
    ⟨2 ^ 64 - 1, by unfold entryClosed; decide, by rw [add_lits rfl]; exact wE⟩, fun h2 => absurd h2 (by decide),
    fun q hq => ?_, ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun i hi' ho => ?_,
      fun _ h1 h2 => absurd h2 (by omega)⟩,
    fun _ h1 h2 => absurd h2 (by omega), ⟨⟨fun q hq w hw => ?_, fun _ h1 h2 => absurd h2 (by omega)⟩, fun _ h1 h2 => absurd h2 (by omega)⟩, fun q _ hu => by
      rw [hout q (not_inRange_of_unm hmapP hu) (not_inRange_of_unm (fun i hi' => (hfree i (by omega)).2) hu)
        (not_inRange_of_unm hi.bump.1 hu)]
      exact hu, fun b hb' hn q hq => .inl ?_⟩
  · -- Memory changed only in the runtime's memory and `POOL`.
    refine hout q (fun hr => hq (.inr (.inr (.inl (.inl (by rw [hpool]; exact hr))))))
      (fun hr => hq (.inl (hheap q hr))) (fun hr => hq (.inl (hbown q hr)))
  · -- The GOT slots, apart from the new blocks (the runtime's bytes before).
    obtain ⟨hg1, hg2, hg3⟩ := hpre.2.2.2.2.1
    refine ⟨fun l hl => ⟨(hg1 l hl).1.of_agree fun i hi' => hnotW _ (.inr ⟨l, hl, i, hi', rfl⟩), (hg1 l hl).2.1,
      fun i hi' ho => (hg1 l hl).2.2 i hi' ho.1.1⟩, fun b hb' => ?_, hg3⟩
    simp only [poolσ, List.mem_cons] at hb'
    rcases hb' with rfl | rfl | hb'
    · exact gotApart_of_own hpre.2.2.2.2.1 fun i hi' => by
        rw [add_lits rfl]; exact (hfree _ (by omega)).1
    · exact gotApart_of_own hpre.2.2.2.2.1 fun i hi' => by
        rw [add_lits rfl]; exact (hfree _ (by omega)).1
    · exact hg2 b hb'
  · -- The pool between two dispatches.
    unfold PoolAt
    rw [hpool]
    refine ⟨wP, wO, fun i hi' => by rw [add_lits rfl]; exact hmapB _ (by simp only [poolBytes] at hi'; omega),
      by unfold NoWrap poolBytes; rw [hpT]; omega, by rw [add_lits rfl]; exact w552,
      by rw [add_lits rfl]; exact w560, by rw [add_lits rfl]; exact w568,
      by rw [add_lits rfl]; exact w592, by rw [add_lits rfl]; exact w600,
      fun i hi' => by rw [add_lits rfl]; exact hmapB _ (by simp only [workerBytes] at hi'; omega),
      by unfold NoWrap workerBytes; rw [hwT]; omega, fun q hq => ?_, ?_⟩
    · rcases hpm q hq with hq | hq
      · obtain ⟨e, hl⟩ := eq_add_of_inRange hq
        rw [e, add_lits rfl]; exact hmapB _ (by omega)
      · obtain ⟨e, hl⟩ := eq_add_of_inRange hq
        rw [e, add_lits rfl]; exact hmapB _ (by omega)
    · unfold NoPanic at hnp ⊢
      rw [hpanic] at hnp ⊢
      refine hnp.of_agree fun i hi' => ?_
      have e : (panicW + BitVec.ofNat 64 i).toNat = 0x9800 + i := by
        rw [toNat_add_ofNat _ _ (by simp; omega)]
        simp
      exact hout _ (fun hr => by rw [inRange_iff (by decide), e] at hr; simp at hr; omega)
        (fun hr => by rw [inRange_iff (by rw [hhw]; omega), e, hhw] at hr; omega)
        (fun hr => by rw [inRange_iff (by decide), e] at hr; simp [bumpAddr] at hr; omega)
  · -- The pool's memory was the runtime's, is no more, and is off the scratch stack.
    have hnb := hpm q (hq.resolve_right fun ⟨i, h1, h2, _⟩ => by omega)
    have hq' : InRange hb 704 q := hnb.elim (hinP q) (hinW q)
    exact ⟨.inl (hown704 q hq'), fun h' => hnb.elim h'.1.2.1 h'.2.1,
      fun hs' => hpre.2.2.2.1 q hs' (hown704 q hq')⟩
  · obtain rfl : i = 0 := by omega
    exact absurd ho honce
  · obtain rfl : w = 0 := by omega
    obtain ⟨l, hl, hq⟩ := hq.resolve_left fun ⟨i, h1, h2, _⟩ => by omega
    rw [show (poolσ σ h).tls 0 = BitVec.ofNat 64 tlsBase from hi.tls0]
    exact hapart l hl q hq
  · simp only [poolσ, List.mem_cons] at hb'
    rcases hb' with rfl | rfl | hb'
    · exact hown704 q (hinP q hq)
    · exact hown704 q (hinW q hq)
    · exact absurd hb' hn

set_option maxHeartbeats 1000000 in
/-- **`POOL`'s setup with one thread**, from its stores on (block 49): it returns with its post. The `Pool` and its worker's array are the
two blocks it allocates from the bump word `h`, at `h + 16` and `h + 672`, live after it (`poolσ`). -/
theorem pool1_run {dtpoff : Nat} (hp : Placed libc k) (hpool : addrOf poolLabel = poolW)
    (hpanic : addrOf globalPanicCountLabel = panicW) (hapart : StartOff) {σ : RtState} {m : MachineData} {h : Nat}
    (hpre : RtPre (wrt B) S σ m) (hi : HeapInv σ m.dmem h) (hnp : NoPanic m.dmem) (hmapP : Mapped m.dmem poolW 16)
    (hstkP : ∀ p, InRange poolW 16 p → ¬ scratchRet m S p) (hga : GotApart (addrOf poolLabel) 16) (hroom : h ≤ 0x1ffffd40)
    (ha : (h + 16) % 128 = 0)
    {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (k + off 49)) (hd1 : st1.data.dmem = m.dmem) (hs1 : Saved m st1.data)
    (hsp1 : reg st1.data .rsp = reg m .rsp) (hrcx : reg st1.data .rcx = poolW) (hrax : reg st1.data .rax = BitVec.ofNat 64 h)
    (hrdx : reg st1.data .rdx = bumpW) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ' p wp, PoolPost (wrt B) S dtpoff σ 1 m st.data σ' p wp) st1 := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  let hb : BitVec 64 := BitVec.ofNat 64 h
  have hhw : hb.toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hhx : ∀ i, h + i < 2 ^ 64 → (hb + BitVec.ofNat 64 i).toNat = h + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hhw]
  have hfree : ∀ i < 704, σ.own (hb + BitVec.ofNat 64 i) ∧ (m.dmem.get? (hb + BitVec.ofNat 64 i)).isSome :=
    fun i hi' => hi.free _ (by rw [hhx i (by omega)]; omega)
      (by rw [hhx i (by omega)]; show h + i < 0x20000000; omega)
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hwf : (Env.ofMachine st1.data [(poolW, 16), (hb, 688), (bumpW, 8)]).WF := by
    refine Env.wf_of ⟨⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hmapP i hi',
      by unfold NoWrap; decide⟩, ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact (hfree i (by
        simp only at hi'; omega)).2, by unfold NoWrap; rw [hhw]; omega⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hi.bump.1 i hi', by unfold NoWrap; decide⟩,
      trivial⟩ (List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr ?_⟩)
    · intro b hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · show poolW.toNat + 16 ≤ hb.toNat ∨ _
        left; rw [hhw]; show 0x8800 + 16 ≤ h; omega
      · unfold Apart; decide
    · show hb.toNat + 688 ≤ bumpW.toNat ∨ bumpW.toNat + 8 ≤ hb.toNat
      right; rw [hhw, hbw]; omega
  have hm : Match (Env.ofMachine st1.data [(poolW, 16), (hb, 688), (bumpW, 8)]) sPool st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨by simpa [Sym.eval, Env.base_ofMachine_eq] using hrcx,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hrax,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hrdx, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pl1])) e_pl1 hwf (fun _ h => nomatch h) hpc1 hm
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 49) rfl] at hpc2
  have wH1 := pool_store_h1 e_pl1 hm2
  have wH2 := pool_store_h2 e_pl1 hm2
  have wE := pool_store_en e_pl1 hm2
  have w552 := pool_store_l1 e_pl1 hm2
  have w560 := pool_store_l2 e_pl1 hm2
  have w568 := pool_store_pl e_pl1 hm2
  have w592 := pool_store_wk e_pl1 hm2
  have w600 := pool_store_wl e_pl1 hm2
  have w680 := pool_store_on e_pl1 hm2
  have wB := pool_store_bump e_pl1 hm2 (by omega)
  have wP := pool_store_pool e_pl1 hm2
  have wO := pool_store_po e_pl1 hm2
  have hout := pool_store_out e_pl1 hm2 (by omega) hwf
  rw [hd1] at hout
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq =>
    hm2.kept hwf q (by rw [Env.ofMachine_mem0, hd1]; exact hq)
  -- What the setup writes is the runtime's or `POOL`: never the return address nor a GOT slot.
  have hheap : ∀ q, InRange hb 688 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact (hfree _ (by omega)).1
  have hbown : ∀ q, InRange bumpW 8 q → σ.own q := fun q hq => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e]
    exact hi.ownBump _ (by omega)
  have hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      st2.data.dmem.get? q = m.dmem.get? q := by
    intro q hq
    have hno : ¬ σ.own q := by
      rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact hpre.2.2.2.1 q hq
      · exact (hpre.2.2.2.2.1.1 l hl).2.2 i hi'
    refine hout q (fun hr => ?_) (fun hr => hno (hheap q hr)) (fun hr => hno (hbown q hr))
    rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
    · exact hstkP q hr hq
    · exact hga l hl i hi' (by rw [hpool]; exact hr)
  have hslot : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hnotW _ (.inl (slot_scratchRet hpre.1 hi'))
  refine Eventually.mono (ret1 hp (i := 50) rfl (by simp [plr]) e_plr rfl rfl rfl (by decide) hpc2
    (stackOk_zero hpre.1) ((Match.reg_eq hm hm2 rfl rfl).trans hsp1) hslot)
    fun st3 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, ?_⟩
  have hs3 : Saved m st3.data := hs1.trans ((Match.saved hm hm2 hwf rfl (by decide)).trans h5)
  rw [← h3] at wH1 wH2 wE w552 w560 w568 w592 w600 w680 wB wP wO hout hk2 hnotW
  exact pool_post hpre hi hroom ha hnp hpanic hpool hapart hmapP hs3 hk2 hout hnotW wH1 wH2 wE w552 w560 w568 w592 w600
    w680 wB wP wO

end

end

end ProverAsm.Runtime.LibcWitness
