module

public import ProverAsm.Runtime.LibcWitness.Host
public import ProverAsm.Runtime.LibcWitness.Steps
public import ProverAsm.Runtime.Hole

/-!
# The two setups on the witness host

`topologyInit_spec`: `TOPOLOGY`'s setup writes two performance workers and no efficiency worker, and returns.

`pool2_run`: `POOL`'s setup, when `TOPOLOGY` says two workers, `0` of them efficiency workers, and the heap has 1104 bytes, RETURNS with its
post: it takes four blocks from the runtime: the `Pool`, the two workers' array, the late worker's record and its block of thread-local
storage. The first three are live; the last is nobody's: the runtime no longer owns it, and no live block holds it. So the late
worker's memory is as `WorkersFresh`, `PoolLive` and `StartApart` say, and `ThreadId`'s `COUNTER` has gone up by one.

`poolInit_spec`: `POOL`'s setup meets its contract, for the `SCRATCH` at `@DTPOFF` `0`, where the code puts the late worker's.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

/-- A word among `n` bytes that did not change. -/
theorem word_kept {d d' : DataMem} {A n v : Nat} (hA : A + n < 2 ^ 64)
    (he : ∀ p : BitVec 64, A ≤ p.toNat → p.toNat < A + n → d'.get? p = d.get? p) (h : WordAt d (BitVec.ofNat 64 A) n v) :
    WordAt d' (BitVec.ofNat 64 A) n v := h.of_agree fun i hi => by
  have e : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  exact he _ (by omega) (by omega)

/-- The bytes of std's statics whose values the setups count on. -/
def StdByte (p : BitVec 64) : Prop := (0x9300 ≤ p.toNat ∧ p.toNat < 0x9400) ∨ (0x300000C8 ≤ p.toNat ∧ p.toNat < 0x300000D8)

/-- The statics' values survive a change elsewhere. -/
theorem stdUsable_frame {tb : BitVec 64} {d d' : DataMem} (ht : tb = BitVec.ofNat 64 tlsBase) (h : StdUsable tb d)
    (he : ∀ p, StdByte p → d'.get? p = d.get? p) : StdUsable tb d' := by
  subst ht
  unfold StdByte at he
  unfold StdUsable spawnHooksCell at h ⊢
  rw [host_envLock, host_dlsym, host_spawnHooks, host_spawnMin,
    show BitVec.ofNat 64 tlsBase + 0xC8#64 = BitVec.ofNat 64 0x300000C8 by decide,
    show BitVec.ofNat 64 0x300000C8 + 8#64 = BitVec.ofNat 64 0x300000D0 by decide] at h ⊢
  obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h
  have f8 : ∀ {v : Nat}, WordAt d 0x9308#64 8 v → WordAt d' 0x9308#64 8 v := fun h =>
    word_kept (A := 0x9308) (by decide) (fun p _ _ => he p (.inl (by omega))) h
  have f0 : ∀ {v : Nat}, WordAt d 0x9300#64 8 v → WordAt d' 0x9300#64 8 v := fun h =>
    word_kept (A := 0x9300) (by decide) (fun p _ _ => he p (.inl (by omega))) h
  exact ⟨word_kept (A := 0x9310) (by decide) (fun p _ _ => he p (.inl (by omega))) h1, h2.imp f8 (Or.imp f8 f8),
    word_kept (by decide) (fun p _ _ => he p (.inr (by omega))) h3,
    ⟨b, hb, word_kept (by decide) (fun p _ _ => he p (.inr (by omega))) h4⟩, h5.imp f0 f0⟩

theorem randomStatics_frame {d d' : DataMem} (h : RandomStatics d) (he : ∀ p, StdByte p → d'.get? p = d.get? p) : RandomStatics d' := by
  unfold StdByte at he
  have e1 : (Kraken.label! hrkAvail).toBitVec = 0x9338#64 := host_avail
  have e2 : (Kraken.label! hrkInsecure).toBitVec = 0x9339#64 := host_insecure
  have e3 : (Kraken.label! hrkDevice).toBitVec = 0x9330#64 := host_device
  unfold RandomStatics at h ⊢
  rw [e1, e2, e3] at h ⊢
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := h
  have f : ∀ {v : Nat}, WordAt d 0x9330#64 4 v → WordAt d' 0x9330#64 4 v := fun h =>
    word_kept (A := 0x9330) (by decide) (fun p _ _ => he p (.inl (by omega))) h
  exact ⟨⟨a, ha, word_kept (A := 0x9338) (by decide) (fun p _ _ => he p (.inl (by omega))) h1⟩,
    ⟨b, hb, word_kept (A := 0x9339) (by decide) (fun p _ _ => he p (.inl (by omega))) h2⟩, h3.imp f f⟩

section
variable {k B S : Nat}

/-- std's statics are off `TOPOLOGY`. -/
theorem std_topo {p : BitVec 64} (h : StdByte p) : ¬ InRange topoW 24 p := fun hr => by
  rw [inRange_iff (by decide)] at hr
  simp only [BitVec.toNat_ofNat] at hr
  unfold StdByte at h
  omega

/-- **`TOPOLOGY`'s setup meets its contract**, for the witness's runtime, with `TOPOLOGY` at
`topoW`: it writes two performance workers. -/
theorem topologyInit_spec (hp : NativeRustcX64.Placed libc k) {tb : BitVec 64} : TopologyInitSpec (wrt B) S tb := by
  have htopo := host_topo
  rintro σ m ⟨hpre, -, hmap, -, hstk, hga, -, -, -, hstd, -, hrnd, -⟩
  replace hstk := fun p hp => (hstk p hp).1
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
  have w1 : WordAt st1.data.dmem topoW 8 2 := by
    have := wordAt_of_write hm1 (r := 0) (o := 0) (n := 8) (v := .lit 2) rfl (by decide)
      (by find_write) (x := 2) (by simp [Sym.eval])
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
    fun st2 ⟨h1, h2, h3, _, h5⟩ => .inl ⟨h1, h2, σ, 2, ?_, fun _ h => .inl h, fun _ h => h, ?_, by decide,
      fun p _ hu => by rw [h3, hout p (not_inRange_of_unm hmap hu)]; exact hu, fun _ hb hn => absurd hb hn, stdUsable_frame hi.tls0 hstd (fun p hp => by rw [h3]; exact hout p (std_topo hp)),
        randomStatics_frame hrnd.1 fun p hp => by rw [h3]; exact hout p (std_topo hp)⟩
  · refine ⟨savedOff_of_saved ((Match.saved hm hm1 hwf rfl (by decide)).trans h5),
      ⟨h, hi.ofKept fun p hp' => by
        rw [h3, hout p (not_inRange_heap (by decide) hp')]⟩,
      LiveApart.kept hpre.2.2.1 fun p hp' => by rw [h3]; exact hk1 p hp', fun p hp' => ?_,
      fun _ h => .inl h, GotSlots.frame hpre.2.2.2.2.1 fun l hl i hi' => by
        rw [h3]; exact hout _ (hga l hl i hi'), rfl, rfl⟩
    rw [h3]
    exact hout p fun hr => hp' (.inr (.inr (.inl (.inl (by rw [htopo]; exact hr)))))
  · unfold TopologyAt
    rw [htopo]
    refine ⟨2, 0, ?_, ?_, ?_, rfl, by decide⟩ <;> rw [h3]
    · exact w1
    · exact w2
    · exact w3


/-! ## One block more -/

/-- `HeapInv` without the bump word and the threads: what each allocation keeps while the bump word is not written yet. -/
structure HeapCore (σ : RtState) (d : DataMem) (h : Nat) (xs hs : List Nat) : Prop where
  lo : heapStart ≤ h
  hi : h ≤ heapEnd
  al : h % 16 = 0
  ownBump : ∀ i < 16, σ.own (bumpW + BitVec.ofNat 64 i)
  free : ∀ p : BitVec 64, h ≤ p.toNat → p.toNat < heapEnd → σ.own p ∧ (d.get? p).isSome
  live : ∀ b ∈ σ.live, heapStart + 16 ≤ b.1.toNat ∧ b.1.toNat ≤ h ∧
    WordAt d (b.1 - 8#64) 8 b.2 ∧ ∀ i < 8, σ.own (b.1 - 8#64 + BitVec.ofNat 64 i)
  walk : Walk d h heapStart hs
  bnd : ∀ a ∈ xs, heapStart + 8 ≤ a ∧ a + 8 ≤ h
  owns : ∀ p, σ.own p ↔ InRange bumpW 16 p ∨ (h ≤ p.toNat ∧ p.toNat < heapEnd) ∨ InHdr (xs ++ hs) p

/-- The 8 bytes below an address above 8. -/
theorem below8 (x : BitVec 64) {i : Nat} (hi : i < 8) (hx : 8 ≤ x.toNat) :
    (x - 8#64 + BitVec.ofNat 64 i).toNat = x.toNat - 8 + i := by
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The heap after an allocation** of `n` bytes at `h`, its header written. -/
theorem HeapCore.step {σ : RtState} {d : DataMem} {h n : Nat} {xs hs : List Nat} (c : HeapCore σ d h xs hs)
    (hw : WordAt d (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 n) (hn : bumpNext h n ≤ heapEnd) :
    HeapCore (grant σ (BitVec.ofNat 64 (h + 16)) n) d (bumpNext h n) xs (hs ++ [h + 8]) := by
  have w := c.walk
  have ho := c.owns
  have hb' : ∀ a ∈ xs ++ hs, heapStart + 8 ≤ a ∧ a + 8 ≤ h := fun a ha => (List.mem_append.mp ha).elim (c.bnd a) (w.bounds a)
  have hlt := lt_bumpNext h n
  have hE : heapEnd = 0x20000000 := rfl
  have hS : heapStart = 0x10000010 := rfl
  have hlo := c.lo
  rw [← BitVec.ofNat_add] at hw
  have hog := own_grant c.lo c.al hn hb' ho
  have hq : (BitVec.ofNat 64 (h + 16)).toNat = h + 16 := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨by omega, hn, by unfold bumpNext; omega, fun i hi => (hog _).2 (.inl (inRange_ofNat hi (by decide))),
    fun p h1 h2 => ⟨(hog p).2 (.inr (.inl ⟨h1, h2⟩)), (c.free p (by omega) h2).2⟩, fun b hb => ?_,
    w.snoc (fun _ _ => rfl) hw, fun a ha => by have := c.bnd a ha; omega, fun p => by rw [← List.append_assoc]; exact hog p⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · have e : BitVec.ofNat 64 (h + 16) - 8#64 = BitVec.ofNat 64 (h + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, hq]
      simp only [BitVec.toNat_ofNat]
      omega
    refine ⟨by rw [hq]; omega, by rw [hq]; omega, by rw [e]; exact hw, fun i hi => ?_⟩
    rw [e]
    exact (hog _).2 (.inr (.inr ⟨h + 8, by simp, inRange_ofNat hi (by decide)⟩))
  · obtain ⟨a1, a2, a3, a4⟩ := c.live b hb
    refine ⟨a1, by omega, a3, fun i hi => ?_⟩
    have e := below8 b.1 hi (by omega)
    rcases (ho _).1 (a4 i hi) with hr | hr | ⟨a, ha, hr⟩
    · exact (hog _).2 (.inl hr)
    · rw [e] at hr; omega
    · exact (hog _).2 (.inr (.inr ⟨a, List.mem_append_left _ ha, hr⟩))

/-- The heap's state without its bump word and its threads. -/
theorem HeapInv.core {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) : ∃ xs hs, HeapCore σ d h xs hs :=
  let ⟨hs, xs, _, w, _, t, ho⟩ := hi.owns
  ⟨xs, hs, hi.lo, hi.hi, hi.al, hi.ownBump, hi.free, hi.live, w, t.bounds, ho⟩

/-- A live block ends below `h`. -/
theorem HeapCore.below {σ : RtState} {d : DataMem} {h : Nat} {xs hs : List Nat} (c : HeapCore σ d h xs hs) (hla : LiveApart σ d) (hh : h < heapEnd) :
    ∀ b ∈ σ.live, b.1.toNat + b.2 ≤ h := fun b hb => by
  obtain ⟨-, a2, -, -⟩ := c.live b hb
  have hE : heapEnd = 0x20000000 := rfl
  have hnw := (hla.2.2 b hb).2.1
  unfold NoWrap at hnw
  refine Classical.byContradiction fun hc => hla.1 b hb (h - b.1.toNat) (by omega) ?_
  have e : (b.1 + BitVec.ofNat 64 (h - b.1.toNat)).toNat = h := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  exact (c.free _ (by rw [e]) (by rw [e]; exact hh)).1

/-- **The live blocks after an allocation** are apart, mapped and none of the runtime's. -/
theorem LiveApart.step {σ : RtState} {d : DataMem} {h n : Nat} {xs hs : List Nat} (hla : LiveApart σ d) (c : HeapCore σ d h xs hs)
    (hn : bumpNext h n ≤ heapEnd) (h0 : 0 < n) : LiveApart (grant σ (BitVec.ofNat 64 (h + 16)) n) d := by
  have hlt := lt_bumpNext h n
  have hE : heapEnd = 0x20000000 := rfl
  have hlo : 0x10000010 ≤ h := c.lo
  have hbn : h + 16 + n ≤ bumpNext h n := by unfold bumpNext; omega
  have hq : (BitVec.ofNat 64 (h + 16)).toNat = h + 16 := by rw [BitVec.toNat_ofNat]; omega
  have hbl := c.below hla (by omega)
  refine ⟨fun b hb i hi ho => ?_, List.pairwise_cons.mpr ⟨fun b hb => .inr ?_, hla.2.1⟩, fun b hb => ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact ho.2.1 (inRange_ofNat hi (by omega))
    · exact hla.1 b hb i hi ho.1
  · have := hbl b hb
    show b.1.toNat + b.2 ≤ (BitVec.ofNat 64 (h + 16)).toNat
    omega
  · rcases List.mem_cons.mp hb with rfl | hb
    · have e : ∀ i < n, (BitVec.ofNat 64 (h + 16) + BitVec.ofNat 64 i).toNat = h + 16 + i := fun i hi => by
        rw [toNat_add_ofNat _ _ (by omega), hq]
      refine ⟨fun i hi => (c.free _ ?_ ?_).2, by unfold NoWrap; dsimp only; omega, fun h => ?_, by dsimp only; omega, h0,
        by dsimp only; omega⟩
      · rw [e i hi]; omega
      · rw [e i hi]; have : i < n := hi; omega
      · have := congrArg BitVec.toNat h
        dsimp only at this
        rw [hq] at this
        simp at this
    · exact hla.2.2 b hb

/-! ## `POOL`'s setup with two threads: its stores -/

/-- The words that `POOL`'s setup leaves, with the bump value `h` before it. -/
structure Stores (h : Nat) (d' : DataMem) : Prop where
  h1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 640
  en : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 272) 8 (2 ^ 64 - 1)
  l1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 552) 5 0
  l2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 560) 5 0
  pl : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 568) 8 0
  wk : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 592) 8 (BitVec.ofNat 64 h + 672#64).toNat
  wl : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 600) 8 2
  h2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 664) 8 48
  o0 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 680) 4 3
  o1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 704) 4 3
  h3 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 728) 8 48
  h4 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 792) 8 256
  s0 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 800) 8 0
  s1 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 808) 8 0
  s2 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 816) 8 64
  s3 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 824) 8 0
  s4 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 832) 1 1
  cu : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 952) 8 0
  h5 : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 1064) 8 32
  sb : WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 1072) 8 (BitVec.ofNat 64 h + 736#64).toNat
  rc : WordAt d' (bumpW + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 h + 736#64).toNat
  bu : WordAt d' (bumpW + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 h + 1104#64).toNat
  po : WordAt d' (poolW + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 h + 16#64).toNat
  on : WordAt d' (poolW + BitVec.ofNat 64 8) 4 0

/-- What the setup's block writes. -/
abbrev outS (h : Nat) (d d' : DataMem) : Prop :=
  ∀ q, ¬ InRange poolW 16 q → ¬ InRange (BitVec.ofNat 64 h) 1104 q → ¬ InRange bumpW 16 q → ¬ InRange ctrW 8 q →
    d'.get? q = d.get? q

abbrev env2 (d : MachineData) (h : Nat) : Env :=
  Env.ofMachine d [(poolW, 16), (BitVec.ofNat 64 h, 1104), (bumpW, 16), (ctrW, 8)]

theorem stores_of {d : MachineData} {h : Nat} {S' : SState} {x : Exit} (hx : exec pl2 sPool2 = some (S', x)) {m : MachineData}
    (hm : Match (env2 d h) S' m) : Stores h m.dmem := by
  rw [e_pl2] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  exact {
    h1 := wordAt_of_write hm (r := 1) (o := 8) (n := 8) (v := .lit 640) rfl (by decide) (by find_at) (by simp [Sym.eval])
    en := wordAt_of_write hm (r := 1) (o := 272) (n := 8) (v := .lit 18446744073709551615) rfl (by decide) (by find_at) (by simp [Sym.eval])
    l1 := wordAt_of_write hm (r := 1) (o := 552) (n := 5) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    l2 := wordAt_of_write hm (r := 1) (o := 560) (n := 5) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    pl := wordAt_of_write hm (r := 1) (o := 568) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    wk := wordAt_of_write hm (r := 1) (o := 592) (n := 8) (v := .ptr 1 672) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    wl := wordAt_of_write hm (r := 1) (o := 600) (n := 8) (v := .lit 2) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h2 := wordAt_of_write hm (r := 1) (o := 664) (n := 8) (v := .lit 48) rfl (by decide) (by find_at) (by simp [Sym.eval])
    o0 := wordAt_of_write hm (r := 1) (o := 680) (n := 4) (v := .lit 3) rfl (by decide) (by find_at) (by simp [Sym.eval])
    o1 := wordAt_of_write hm (r := 1) (o := 704) (n := 4) (v := .lit 3) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h3 := wordAt_of_write hm (r := 1) (o := 728) (n := 8) (v := .lit 48) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h4 := wordAt_of_write hm (r := 1) (o := 792) (n := 8) (v := .lit 256) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s0 := wordAt_of_write hm (r := 1) (o := 800) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s1 := wordAt_of_write hm (r := 1) (o := 808) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s2 := wordAt_of_write hm (r := 1) (o := 816) (n := 8) (v := .lit 64) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s3 := wordAt_of_write hm (r := 1) (o := 824) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    s4 := wordAt_of_write hm (r := 1) (o := 832) (n := 1) (v := .lit 1) rfl (by decide) (by find_at) (by simp [Sym.eval])
    cu := wordAt_of_write hm (r := 1) (o := 952) (n := 8) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval])
    h5 := wordAt_of_write hm (r := 1) (o := 1064) (n := 8) (v := .lit 32) rfl (by decide) (by find_at) (by simp [Sym.eval])
    sb := wordAt_of_write hm (r := 1) (o := 1072) (n := 8) (v := .ptr 1 736) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    rc := wordAt_of_write hm (r := 2) (o := 8) (n := 8) (v := .ptr 1 736) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    bu := wordAt_of_write hm (r := 2) (o := 0) (n := 8) (v := .ptr 1 1104) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    po := wordAt_of_write hm (r := 0) (o := 0) (n := 8) (v := .ptr 1 16) rfl (by decide) (by find_at) (by simp [Sym.eval, Env.base_ofMachine_eq])
    on := wordAt_of_write hm (r := 0) (o := 8) (n := 4) (v := .lit 0) rfl (by decide) (by find_at) (by simp [Sym.eval]) }

/-- `ThreadId`'s `COUNTER` goes up by one. -/
theorem counter_of {d : MachineData} {h : Nat} {S' : SState} {x : Exit} (hx : exec pl2 sPool2 = some (S', x)) {m : MachineData}
    (hm : Match (env2 d h) S' m) {v : Nat} (hv : WordAt d.dmem ctrW 8 v) : WordAt m.dmem ctrW 8 ((v + 1) % 2 ^ 64) := by
  rw [e_pl2] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have l : (env2 d h).load 3 0 8 = BitVec.ofNat 64 v := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hv)
  have hb := hm.bytesAt_write (r := 3) (o := 0) (n := 8) (b := ctrW) (sz := 8) rfl (by omega) (by find_at)
  rw [BitVec.add_zero] at hb
  refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
  simp [Sym.eval, BinOp.apply, low_W64, ext_W64, l, BitVec.toNat_add, Nat.add_comm 1 v]

theorem outS_of {d : MachineData} {h : Nat} {S' : SState} {x : Exit} (hx : exec pl2 sPool2 = some (S', x)) {m : MachineData}
    (hm : Match (env2 d h) S' m) (hh : h + 1104 < 2 ^ 64) (hwf : (env2 d h).WF) : outS h d.dmem m.dmem := by
  rw [e_pl2] at hx
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  intro q h1 h2 h3 h4
  rw [hm.get?_mem0 hwf, Env.ofMachine_mem0]
  rintro ⟨w, hw', b, sz, hb', hb1, hb2⟩
  rw [inRange_iff (by decide)] at h1 h3 h4
  rw [inRange_iff (by rw [hhw]; omega), hhw] at h2
  simp only [BitVec.toNat_ofNat] at h1 h3 h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
  rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb' <;>
    dsimp only at hb1 hb2 <;> simp only [BitVec.toNat_ofNat] at hb1 hb2 <;> omega

/-! ## The state after it -/

/-- The runtime after `POOL`'s setup with two threads from the bump value `h`: five allocations. The last two, the late worker's thread-local storage and
its start block, are not among the live ones, and of them its `CURRENT` and the start block are the runtime's. -/
@[expose] def pool2σ (σ : RtState) (h : Nat) : RtState :=
  ⟨fun p ↦ (grant (grant (grant (grant (grant σ (BitVec.ofNat 64 (h + 16)) 640) (BitVec.ofNat 64 (h + 672)) 48) (BitVec.ofNat 64 (h + 736)) 48)
      (BitVec.ofNat 64 (h + 800)) 256) (BitVec.ofNat 64 (h + 1072)) 32).own p ∨ InHdr (pieces (h + 736) 32) p,
    (BitVec.ofNat 64 (h + 736), 48) :: (BitVec.ofNat 64 (h + 672), 48) :: (BitVec.ofNat 64 (h + 16), 640) :: σ.live,
    wtls (h + 736), wthr (h + 736), fun _ ↦ BitVec.ofNat 64 (h + 1072)⟩

/-- **The heap and the live blocks after the setup.** -/
theorem pool2_inv {σ : RtState} {d d' : DataMem} {h : Nat} (hi : HeapInv σ d h) (hla : LiveApart σ d) (hroom : h ≤ 0x1ffffbb0) (hnt : σ.tls 1 = 0)
    (hk : Kept d d') (st : Stores h d') (hout : outS h d d') :
    HeapInv (pool2σ σ h) d' (h + 1104) ∧ LiveApart (pool2σ σ h) d' := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hal := hi.al
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hE : heapEnd = 0x20000000 := rfl
  have hbA : bumpAddr = 0x10000000 := rfl
  -- A byte between the runtime's 16 bytes and `h` is as before.
  have hold : ∀ p : BitVec 64, 0x10000010 ≤ p.toNat → p.toNat < h → d'.get? p = d.get? p := fun p h1 h2 => by
    refine hout p (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr; omega
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
  obtain ⟨hs, xs, v0, w, -, ht0, ho⟩ := hi.owns
  obtain ⟨rfl, rfl⟩ := ht0.none (by omega) hnt
  have c0 : HeapCore σ d' h [] hs := by
    refine ⟨hi.lo, hi.hi, hi.al, hi.ownBump, fun p h1 h2 => ⟨(hi.free p h1 h2).1, hk _ (hi.free p h1 h2).2⟩, fun b hb => ?_,
      w.frame fun p hp => ?_, (fun _ ha => nomatch ha), ho⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
      have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
      refine ⟨a1, a2, a3.of_agree fun i hi' => ?_, a4⟩
      have e := below8 b.1 hi' (by omega)
      exact hold _ (by omega) (by omega)
    · have := hp.addr w.bounds (by omega)
      have h3 : heapStart = 0x10000010 := rfl
      exact hold p (by omega) (by omega)
  have e1 : bumpNext h 640 = h + 656 := by unfold bumpNext; omega
  have e2 : bumpNext (h + 656) 48 = h + 720 := by unfold bumpNext; omega
  have e3 : bumpNext (h + 720) 48 = h + 784 := by unfold bumpNext; omega
  have e4 : bumpNext (h + 784) 256 = h + 1056 := by unfold bumpNext; omega
  have e5 : bumpNext (h + 1056) 32 = h + 1104 := by unfold bumpNext; omega
  have hd : ∀ {a o n : Nat}, WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 (a + o)) 8 n →
      WordAt d' (BitVec.ofNat 64 (h + a) + BitVec.ofNat 64 o) 8 n := fun {a o n} hw => by
    rwa [← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add]
  have l0 : LiveApart σ d' := LiveApart.kept hla hk
  have c1 := c0.step st.h1 (by omega)
  have l1 := LiveApart.step l0 c0 (n := 640) (by omega) (by decide)
  rw [e1] at c1
  have c2 := c1.step (hd (a := 656) (o := 8) st.h2) (by omega)
  have l2 := LiveApart.step l1 c1 (n := 48) (by omega) (by decide)
  rw [e2] at c2
  have c3 := c2.step (hd (a := 720) (o := 8) st.h3) (by omega)
  have l3 := LiveApart.step l2 c2 (n := 48) (by omega) (by decide)
  rw [e3] at c3
  have c4 := c3.step (hd (a := 784) (o := 8) st.h4) (by omega)
  have l4 := LiveApart.step l3 c3 (n := 256) (by omega) (by decide)
  rw [e4] at c4
  have c5 := c4.step (hd (a := 1056) (o := 8) st.h5) (by omega)
  have l5 := LiveApart.step l4 c4 (n := 32) (by omega) (by decide)
  rw [e5] at c5
  have hT : ∀ i, h + i < 2 ^ 64 → (BitVec.ofNat 64 h + BitVec.ofNat 64 i).toNat = h + i := fun i hi' => by
    rw [toNat_add_ofNat _ _ (by omega), hhw]
  have hbu := st.bu
  have hrc := st.rc
  rw [show (BitVec.ofNat 64 h + 1104#64).toNat = h + 1104 from hT 1104 (by omega), BitVec.add_zero] at hbu
  rw [show (BitVec.ofNat 64 h + 736#64).toNat = h + 736 from hT 736 (by omega),
    show bumpW + BitVec.ofNat 64 8 = thrW by decide] at hrc
  have hsb := st.sb
  rw [show (BitVec.ofNat 64 h + 736#64).toNat = h + 736 from hT 736 (by omega)] at hsb
  have dr : ∀ {b : BitVec 64 × Nat}, b ∈ (pool2σ σ h).live → b ∈ (BitVec.ofNat 64 (h + 1072), 32) :: (BitVec.ofNat 64 (h + 800), 256) :: (pool2σ σ h).live :=
    fun hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hbl := c0.below l0 (show h < 0x20000000 by omega)
  have hlow : ∀ b ∈ (pool2σ σ h).live, b.1.toNat + b.2 ≤ h + 784 := fun b hb => by
    have n1 : ∀ o ≤ 1104, (BitVec.ofNat 64 (h + o)).toNat = h + o := fun o _ => by rw [BitVec.toNat_ofNat]; omega
    simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · dsimp only; rw [n1 _ (by decide)]
    · dsimp only; rw [n1 _ (by decide)]; omega
    · dsimp only; rw [n1 _ (by decide)]; omega
    · have := hbl b hb; omega
  have num : ∀ {o n : Nat}, WordAt d' (BitVec.ofNat 64 h + BitVec.ofNat 64 o) 8 n → WordAt d' (BitVec.ofNat 64 (h + o)) 8 n := fun hw => by
    rwa [← BitVec.ofNat_add] at hw
  refine ⟨⟨hbu, c5.lo, c5.hi, c5.al, fun i hi' => .inl (c5.ownBump i hi'), fun p h1 h2 => ⟨.inl (c5.free p h1 h2).1, (c5.free p h1 h2).2⟩, fun b hb => ?_,
      _, pieces (h + 736) 32, h + 736, c5.walk, hrc, ⟨rfl, rfl, .inr ⟨by show 0x10000010 ≤ _; omega, by omega, by omega, by simp, fun a ha => ?_, 0, 32,
        num (o := 952) st.cu, num (o := 1064) st.h5, .inl rfl, fun _ => ⟨rfl, num (o := 1072) hsb, rfl⟩, fun _ => ⟨fun i hi' => ?_, fun b hb => ?_⟩, rfl⟩⟩, fun p => ?_⟩,
    fun b hb i hi' ho' => ?_, (List.pairwise_cons.mp (List.pairwise_cons.mp l5.2.1).2).2, fun b hb => l5.2.2 b (dr hb)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c5.live b (dr hb)
    exact ⟨a1, a2, a3, fun i hi' => .inl (a4 i hi')⟩
  · simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ((((ha | rfl) | rfl) | rfl) | rfl) | rfl
    · have := w.bounds a ha; omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · have e : (BitVec.ofNat 64 (h + 736 + 336) + BitVec.ofNat 64 i).toNat = h + 1072 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    exact hk _ (hi.free _ (by rw [e]; omega) (by rw [e, hE]; omega)).2
  · have := hlow b hb; omega
  · rw [InHdr.append]
    exact (or_congr_left (c5.owns p)).trans ⟨fun h' => h'.elim (fun h' => h'.imp_right (Or.imp_right .inr)) fun h' => .inr (.inr (.inl h')),
      fun h' => h'.elim (fun h' => .inl (.inl h')) fun h' => h'.elim (fun h' => .inl (.inr (.inl h'))) fun h' => h'.elim .inr fun h' => .inl (.inr (.inr h'))⟩
  · rcases ho' with ho' | ho'
    · exact l5.1 b (dr hb) i hi' ho'
    · have h1 := hlow b hb
      rw [pieces_iff (by omega), toNat_add_ofNat _ _ (by omega)] at ho'
      omega

/-- **The post of `POOL`'s setup with two threads**, from its stores: the runtime at `pool2σ σ h`, the pool at `h + 16`, the workers'
array at `h + 672`; and the runtime owns none of the memory that the threads use (`WorkerMem`). -/
theorem pool2_post {σ : RtState} {m m' : MachineData} {h : Nat} (hpre : RtPre (wrt B) S σ m)
    (hi : HeapInv σ m.dmem h) (hroom : h ≤ 0x1ffffbb0) (ha : (h + 16) % 128 = 0) (hstd : StdUsable (σ.tls 0) m.dmem) (hnt : σ.tls 1 = 0) (hnp : NoPanic m.dmem)
    (hmapP : Mapped m.dmem poolW 16) (hmapC : Mapped m.dmem ctrW 8) (hs : Saved m m') (hk : Kept m.dmem m'.dmem) (hout : outS h m.dmem m'.dmem)
    (hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      m'.dmem.get? q = m.dmem.get? q) (st : Stores h m'.dmem) :
    PoolPost (wrt B) S 0 σ 2 m m' (pool2σ σ h) (BitVec.ofNat 64 (h + 16)) (BitVec.ofNat 64 (h + 672)) ∧
      ∀ q, WorkerMem (pool2σ σ h) (BitVec.ofNat 64 (h + 672)) 2 (pool2σ σ h).tls m'.dmem q → ¬ (pool2σ σ h).own q := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨hI, hL⟩ := pool2_inv hi hpre.2.2.1 hroom hnt hk st hout
  have at_ : ∀ {a o n v : Nat}, WordAt m'.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 (a + o)) n v →
      WordAt m'.dmem (BitVec.ofNat 64 (h + a) + BitVec.ofNat 64 o) n v := fun {a o n v} hw => by
    rwa [← BitVec.ofNat_add, Nat.add_assoc, BitVec.ofNat_add]
  have hfree : ∀ q : BitVec 64, h ≤ q.toNat → q.toNat < h + 1104 → σ.own q ∧ (m.dmem.get? q).isSome := fun q h1 h2 =>
    hi.free q h1 (by show _ < 0x20000000; omega)
  -- What the runtime gives up: the pool, the workers' array, the record, and the late worker's block.
  have hgone : ∀ q : BitVec 64, (h + 16 ≤ q.toNat ∧ q.toNat < h + 656) ∨ (h + 672 ≤ q.toNat ∧ q.toNat < h + 720) ∨
      (h + 736 ≤ q.toNat ∧ q.toNat < h + 784) ∨ (h + 800 ≤ q.toNat ∧ q.toNat < h + 952) ∨ (h + 960 ≤ q.toNat ∧ q.toNat < h + 1056) → ¬ (pool2σ σ h).own q := by
    rintro q hq (ho | ho)
    · rcases hq with hq | hq | hq | hq
      · exact ho.1.1.1.1.2.1 (rgN' (by omega) (by omega))
      · exact ho.1.1.1.2.1 (rgN' (by omega) (by omega))
      · exact ho.1.1.2.1 (rgN' (by omega) (by omega))
      · exact ho.1.2.1 (rgN' (by omega) (by omega))
    · rw [pieces_iff (by omega)] at ho
      omega
  have hstk : ∀ q : BitVec 64, h ≤ q.toNat → q.toNat < h + 1104 → ¬ scratchRet m S q := fun q h1 h2 hs' =>
    hpre.2.2.2.1 q hs' (hfree q h1 h2).1
  have htake : ∀ p, (pool2σ σ h).own p → σ.own p := fun p h' => h'.elim (fun h' => h'.1.1.1.1.1) fun h' => by
    rw [pieces_iff (by omega)] at h'
    exact (hfree p (by omega) (by omega)).1
  -- Both workers' `Once` words are `3`: no thread has started.
  have honce : ∀ i < 2, ¬ WordAt m'.dmem (onceAddr (BitVec.ofNat 64 (h + 672)) i) 4 0 := fun i hi' ho => by
    unfold onceAddr at ho
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact absurd (WordAt.eq (at_ (a := 672) (o := 8) st.o0) ho) (by decide)
    · exact absurd (WordAt.eq (at_ (a := 672) (o := 32) st.o1) ho) (by decide)
  have hpm : ∀ q, PoolMem (BitVec.ofNat 64 (h + 16)) (BitVec.ofNat 64 (h + 672)) 2 m'.dmem q →
      (h + 16 ≤ q.toNat ∧ q.toNat < h + 656) ∨ (h + 672 ≤ q.toNat ∧ q.toNat < h + 720) := fun q hq => by
    rcases hq.2 with hq | hq | ⟨i, hi', ho, -⟩
    · have := rgN (A := h + 16) (n := 640) hq (by omega); omega
    · have := rgN (A := h + 672) (n := 48) hq (by omega); omega
    · exact absurd ho (honce i hi')
  have hthr : (pool2σ σ h).thr 1 = BitVec.ofNat 64 (h + 736) := by simp [pool2σ, wthr]
  have htls : (pool2σ σ h).tls 1 = BitVec.ofNat 64 (h + 800) := by simp [pool2σ, wtls, Nat.add_assoc]
  have htls0 : (pool2σ σ h).tls 0 = BitVec.ofNat 64 tlsBase := by simp [pool2σ, wtls]
  have hrec : ∀ q, InRange ((pool2σ σ h).thr 1) threadBytes q → h + 736 ≤ q.toNat ∧ q.toNat < h + 784 := fun q hq => by
    rw [hthr] at hq
    have := rgN (n := 48) hq (by omega); omega
  have hcell : scratchCell ((pool2σ σ h).tls 1) 0 = BitVec.ofNat 64 (h + 800) := by
    rw [htls, scratchCell, BitVec.add_zero]
  have hcellR : ∀ q, InRange (scratchCell ((pool2σ σ h).tls 1) 0) scratchCellBytes q → h + 800 ≤ q.toNat ∧ q.toNat < h + 840 :=
    fun q hq => by
      rw [hcell] at hq
      have := rgN (n := 40) hq (by omega); omega
  have hoff : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ 0x100 → InRange ((pool2σ σ h).tls 1 + BitVec.ofNat 64 o) n q →
      h + 800 + o ≤ q.toNat ∧ q.toNat < h + 800 + o + n := fun {o n q} ho hq => by
    rw [htls, ← BitVec.ofNat_add] at hq
    exact rgN hq (by omega)
  have hloc : ∀ l ∈ startLocals, ∀ q, InRange ((pool2σ σ h).tls 1 + addrOf l.1) l.2 q →
      h + 800 + 0x90 ≤ q.toNat ∧ q.toNat < h + 1056 ∧ (q.toNat < h + 952 ∨ h + 960 ≤ q.toNat) := fun l hl q hq => by
    obtain ⟨o, h1, h2, h4, h3⟩ := host_startLocals l hl
    rw [h3] at hq
    have := hoff h2 hq
    omega
  have hid1 : ∀ q, InRange ((pool2σ σ h).tls 1 + addrOf workerIdDtpoffLabel) 8 q →
      h + 800 + 0x80 ≤ q.toNat ∧ q.toNat < h + 800 + 0x88 := fun q hq => by
    rw [host_wid] at hq
    have := hoff (o := 0x80) (by decide) hq
    omega
  have hid0 : ∀ q, InRange ((pool2σ σ h).tls 0 + addrOf workerIdDtpoffLabel) 8 q →
      0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088 := fun q hq => by
    rw [host_wid, htls0, show BitVec.ofNat 64 tlsBase + 0x80#64 = BitVec.ofNat 64 0x30000080 by decide] at hq
    exact rgN hq (by decide)
  have hword : ∀ q, ThreadWord (pool2σ σ h).tls 1 q → h + 800 + 0x80 ≤ q.toNat ∧ q.toNat < h + 1056 ∧ (q.toNat < h + 952 ∨ h + 960 ≤ q.toNat) := fun q hq => by
    rcases hq with hq | ⟨-, l, hl, hq⟩
    · have := hid1 q hq; omega
    · have := hloc l hl q hq; omega
  have hstat : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → 0x9200 ≤ q.toNat ∧ q.toNat < 0x9300 := fun l hl q hq => by
    obtain ⟨a, h1, h2, h3⟩ := host_startStatics l hl
    rw [h3] at hq
    have := rgN hq (by omega)
    omega
  have hstart : ∀ q, StartMem (pool2σ σ h) 2 (pool2σ σ h).tls q → (h + 736 ≤ q.toNat ∧ q.toNat < h + 784) ∨
      (h + 800 + 0x90 ≤ q.toNat ∧ q.toNat < h + 1056 ∧ (q.toNat < h + 952 ∨ h + 960 ≤ q.toNat)) ∨ (0x9200 ≤ q.toNat ∧ q.toNat < 0x9300) := by
    rintro q (⟨i, h1, h2, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩)
    · obtain rfl : i = 1 := by omega
      exact .inl (hrec q hq)
    · obtain rfl : i = 1 := by omega
      exact .inr (.inl (hloc l hl q hq))
    · exact .inr (.inr (hstat l hl q hq))
  obtain ⟨_, _, hcore⟩ := hi.core
  have hbelow := hcore.below hpre.2.2.1
    (show h < 0x20000000 by omega)
  have hlive : ∀ b ∈ (pool2σ σ h).live, ∀ q, InRange b.1 b.2 q → q.toNat < h + 784 := fun b hb q hq => by
    simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · have := rgN hq (by omega); omega
    · have := rgN hq (by omega); omega
    · have := rgN hq (by omega); omega
    · have := hbelow b hb
      rw [inRange_iff (by omega)] at hq
      omega
  have hmapB : ∀ q : BitVec 64, h ≤ q.toNat → q.toNat < h + 1104 → (m'.dmem.get? q).isSome := fun q h1 h2 =>
    hk _ (hfree q h1 h2).2
  have hmapN : ∀ {o n : Nat}, o + n ≤ 1104 → Mapped m'.dmem (BitVec.ofNat 64 (h + o)) n := fun {o n} hon i hi' => by
    have e : (BitVec.ofNat 64 (h + o) + BitVec.ofNat 64 i).toNat = h + o + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    exact hmapB _ (by omega) (by omega)
  have hnw : ∀ {o n : Nat}, o + n ≤ 1104 → NoWrap (BitVec.ofNat 64 (h + o)) n := fun {o n} hon => by
    unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
  have hunm : ∀ q, (m.dmem.get? q).isNone → m'.dmem.get? q = m.dmem.get? q := fun q hu => by
    refine hout q (not_inRange_of_unm hmapP hu) (fun hr => ?_) (fun hr => ?_) (not_inRange_of_unm hmapC hu)
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr
      have := (hfree q hr.1 hr.2).2
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · obtain ⟨v, hwv, -⟩ := hi.threads
      obtain ⟨e, hl⟩ := eq_add_of_inRange hr
      have : (m.dmem.get? q).isSome := by
        rw [e]
        by_cases h8 : (q - bumpW).toNat < 8
        · exact hi.bump.1 _ h8
        · have := hwv.1 ((q - bumpW).toNat - 8) (by omega)
          rwa [show thrW + BitVec.ofNat 64 ((q - bumpW).toNat - 8) = bumpW + BitVec.ofNat 64 (q - bumpW).toNat by
            rw [show thrW = bumpW + BitVec.ofNat 64 8 by decide, addr_add]; congr 2; omega] at this
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  have hctr : InRange ctrW 8 = InRange (addrOf threadCounterLabel) 8 := by rw [host_counter]
  refine ⟨⟨⟨savedOff_of_saved hs, ⟨h + 1104, hI⟩, hL, fun q hq => ?_, fun _ h' => .inl (htake _ h'), ?_, rfl, rfl⟩,
    htls0.trans hi.tls0.symm, fun _ h' => .inl (htake _ h'),
    fun b hb => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), ?_, by rw [BitVec.toNat_ofNat]; omega,
    ⟨2 ^ 64 - 1, by unfold entryClosed; decide, at_ (a := 16) (o := 256) st.en⟩, fun _ => ?_, fun q hq => ?_,
    ⟨by simp [pool2σ, poolBytes], by simp [pool2σ, workerBytes], fun i hi' ho => absurd ho (honce i hi'), fun i h1 h2 => ?_⟩,
    fun i h1 h2 => ?_, ⟨⟨fun q hq w hw hin => ?_, fun w h1 h2 => ?_⟩, fun i h1 h2 h3 => ?_⟩, fun q _ hu => by rw [hunm q hu]; exact hu, fun b hb hn q hq => .inl ?_⟩,
    fun q hq ho => ?_⟩
  · -- Memory changed only in the runtime's memory, `POOL` and `COUNTER`.
    refine hout q (fun hr => hq (.inr (.inr (.inl (.inl (by rw [host_pool]; exact hr)))))) (fun hr => ?_) (fun hr => ?_)
      fun hr => hq (.inr (.inr (.inl (.inr ⟨by decide, _, counter_mem _, by rw [host_counter]; exact hr⟩))))
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr
      exact hq (.inl (hfree q hr.1 hr.2).1)
    · obtain ⟨e, hl⟩ := eq_add_of_inRange hr
      exact hq (.inl (by rw [e]; exact hi.ownBump _ hl))
  · -- The GOT slots, apart from the new blocks (the runtime's bytes before).
    obtain ⟨hg1, hg2, hg3⟩ := hpre.2.2.2.2.1
    refine ⟨fun l hl => ⟨(hg1 l hl).1.of_agree fun i hi' => hnotW _ (.inr ⟨l, hl, i, hi', rfl⟩), (hg1 l hl).2.1,
      fun i hi' ho => (hg1 l hl).2.2 i hi' (htake _ ho)⟩, fun b hb => ?_, hg3⟩
    have hnew : ∀ o n, o + n ≤ 1104 → GotApart (BitVec.ofNat 64 (h + o)) n := fun o n hon =>
      gotApart_of_own hpre.2.2.2.2.1 fun i hi' => by
        have e : (BitVec.ofNat 64 (h + o) + BitVec.ofNat 64 i).toNat = h + o + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
        exact (hfree _ (by omega) (by omega)).1
    simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · exact hnew 736 48 (by decide)
    · exact hnew 672 48 (by decide)
    · exact hnew 16 640 (by decide)
    · exact hg2 b hb
  · -- The pool between two dispatches.
    unfold PoolAt
    rw [host_pool]
    have hpo := st.po
    have hwk := st.wk
    rw [show BitVec.ofNat 64 h + 16#64 = BitVec.ofNat 64 (h + 16) from (BitVec.ofNat_add h 16).symm] at hpo
    rw [show BitVec.ofNat 64 h + 672#64 = BitVec.ofNat 64 (h + 672) from (BitVec.ofNat_add h 672).symm] at hwk
    rw [show poolDispatchLock = 536 from rfl, show poolPanicLock = 544 from rfl, show poolPanicPayload = 552 from rfl,
      show poolWorkers = 576 from rfl, show poolWorkersLen = 584 from rfl]
    have w1 := at_ (a := 16) (o := 536) st.l1
    have w2 := at_ (a := 16) (o := 544) st.l2
    have w3 := at_ (a := 16) (o := 552) st.pl
    have w4 := at_ (a := 16) (o := 576) hwk
    have w5 := at_ (a := 16) (o := 584) st.wl
    have hP : Mapped m'.dmem (BitVec.ofNat 64 (h + 16)) 640 := hmapN (by omega)
    have hP' : NoWrap (BitVec.ofNat 64 (h + 16)) 640 := hnw (by omega)
    have hW : Mapped m'.dmem (BitVec.ofNat 64 (h + 672)) 48 := hmapN (by omega)
    have hW' : NoWrap (BitVec.ofNat 64 (h + 672)) 48 := hnw (by omega)
    rw [BitVec.add_zero] at hpo
    refine ⟨hpo, st.on, hP, hP', w1, w2, w3, w4, w5, hW, hW', fun q hq => ?_, ?_⟩
    · have := hpm q hq
      exact hmapB q (by omega) (by omega)
    · unfold NoPanic at hnp ⊢
      rw [host_panic] at hnp ⊢
      refine hnp.of_agree fun i hi' => ?_
      have e : (panicW + BitVec.ofNat 64 i).toNat = 0x9800 + i := by
        rw [toNat_add_ofNat _ _ (by simp; omega)]
        simp
      refine hout _ (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
      · rw [inRange_iff (by decide), e] at hr; simp at hr; omega
      · rw [inRange_iff (by rw [hhw]; omega), e, hhw] at hr; omega
      · rw [inRange_iff (by decide), e] at hr; simp [bumpAddr] at hr; omega
      · rw [inRange_iff (by decide), e] at hr; simp at hr; omega
  · -- std's statics are where the setup writes nothing.
    refine stdUsable_frame hi.tls0 hstd fun p hp => hout p (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) (fun hr => ?_) <;>
      unfold StdByte at hp
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
    · rw [inRange_iff (by rw [hhw]; omega), hhw] at hr; omega
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat, bumpAddr] at hr; omega
    · rw [inRange_iff (by decide)] at hr; simp only [BitVec.toNat_ofNat] at hr; omega
  · -- The pool's memory and the record were the runtime's, are no more, and are off the scratch stack.
    have hq' : (h + 16 ≤ q.toNat ∧ q.toNat < h + 656) ∨ (h + 672 ≤ q.toNat ∧ q.toNat < h + 720) ∨
        (h + 736 ≤ q.toNat ∧ q.toNat < h + 784) := by
      rcases hq with hq | ⟨i, h1, h2, hq⟩
      · have := hpm q hq; omega
      · obtain rfl : i = 1 := by omega
        exact .inr (.inr (hrec q hq))
    exact ⟨.inl (hfree q (by omega) (by omega)).1, hgone q (by omega), hstk q (by omega) (by omega)⟩
  · -- The late worker's record is live.
    obtain rfl : i = 1 := by omega
    rw [hthr]
    refine ⟨by simp [pool2σ, threadBytes], fun he => ?_, fun ho => absurd ho (honce 1 (by decide))⟩
    have := congrArg BitVec.toNat (congrArg Prod.fst he)
    dsimp only at this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · -- The late worker's scratch and words.
    obtain rfl : i = 1 := by omega
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_, fun q hq b hb hin => ?_⟩
    · rw [hcell]
      have hs0 : WordAt m'.dmem (BitVec.ofNat 64 (h + 800)) 8 0 := by
        have := at_ (a := 800) (o := 0) st.s0
        rwa [BitVec.add_zero] at this
      exact ⟨hs0, at_ (a := 800) (o := 8) st.s1, at_ (a := 800) (o := 16) st.s2,
        ⟨0, at_ (a := 800) (o := 24) st.s3, Nat.le_refl _⟩, ⟨1, at_ (a := 800) (o := 32) st.s4, .inr rfl⟩, by decide,
        by unfold NoWrap; decide, fun _ h' => absurd h' (Nat.not_lt_zero _), hmapN (by decide), hnw (by decide)⟩
    · have hq' := hcellR q hq
      refine ⟨.inl (hfree q (by omega) (by omega)).1, hgone q (by omega), hstk q (by omega) (by omega), fun hp => ?_,
        fun j h3 h4 h5 => absurd h5 (by omega)⟩
      have := hpm q hp; omega
    · have hq' := hword q hq
      refine ⟨.inl (hfree q (by omega) (by omega)).1, hmapB q (by omega) (by omega), hgone q (by omega), hstk q (by omega) (by omega),
        fun hp => ?_, fun j h3 h4 hc => ?_⟩
      · have := hpm q hp; omega
      · obtain rfl : j = 1 := by omega
        have := hcellR q hc; omega
    · have := hlive b hb q hin
      rcases hq with hq | hq
      · have := hcellR q hq; omega
      · have := hword q hq; omega
  · -- What a start writes is off both `WORKER_ID` words.
    have := hstart q hq
    have : w = 0 ∨ w = 1 := by omega
    rcases this with rfl | rfl
    · have := hid0 q hin; omega
    · have := hid1 q hin; omega
  · -- The late worker's `WORKER_ID` word does not wrap around.
    obtain rfl : w = 1 := by omega
    rw [host_wid, htls, show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl, ← BitVec.ofNat_add]
    unfold NoWrap
    rw [BitVec.toNat_ofNat]
    omega
  · obtain rfl : i = 1 := by omega
    have := congrArg BitVec.toNat (htls.symm.trans h3)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
  · simp only [pool2σ, List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | hb
    · have := rgN hq (by omega); exact (hfree q (by omega) (by omega)).1
    · have := rgN hq (by omega); exact (hfree q (by omega) (by omega)).1
    · have := rgN hq (by omega); exact (hfree q (by omega) (by omega)).1
    · exact absurd hb hn
  · -- The runtime owns none of the threads' memory.
    have hh := hI.own_heap ho
    rcases hq with ⟨i, hi', ⟨-, -, hw, -⟩ | hq⟩ | ⟨-, hq⟩
    · exact honce i hi' hw
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · have := hid0 q hq; omega
      · have := hid1 q hq; exact hgone q (by omega) ho
    · have := hstart q hq
      by_cases h9 : q.toNat < 0x9300
      · omega
      · exact hgone q (by omega) ho

/-! ## The setup's test with two threads -/

/-- `POOL`'s setup's test for two threads, with room in the heap: it reaches its stores with RCX `POOL`, RAX `h`, RDX the bump word and
R8 `COUNTER`, memory unchanged; else it aborts. -/
theorem poolTest2 (hp : NativeRustcX64.Placed libc k) {m : MachineData} {perf eff h : Nat}
    (hperf : WordAt m.dmem topoW 8 perf) (heff : WordAt m.dmem (topoW + 8#64) 8 eff)
    (hbump : WordAt m.dmem bumpW 8 h) (hh : h < 2 ^ 63) {R : MachineState → Prop}
    (hstop : ¬ (perf = 2 ∧ eff = 0 ∧ h ≤ 0x1ffffbb0) → ∀ st, AtStop st → R st)
    (cont : ∀ st, st.pc = Host.addrOf (k + off 69) → perf = 2 → eff = 0 → h ≤ 0x1ffffbb0 →
      st.data.dmem = m.dmem → Saved m st.data → reg st.data .rsp = reg m .rsp →
      reg st.data .rcx = poolW → reg st.data .rax = BitVec.ofNat 64 h → reg st.data .rdx = bumpW → reg st.data .r8 = ctrW →
      Eventually (step1 Host.exe) R st) {st0 : MachineState} (hpc0 : st0.pc = Host.addrOf (k + off 68)) (hd0 : st0.data = m) :
    Eventually (step1 Host.exe) R st0 := by
  subst hd0
  have hmapT : Mapped st0.data.dmem topoW 16 := fun i hi' => by
    by_cases h8 : i < 8
    · exact hperf.1 i h8
    · have := heff.1 (i - 8) (by omega)
      rwa [addr_add, show 8 + (i - 8) = i by omega] at this
  let env := Env.ofMachine st0.data [(topoW, 16), (bumpW, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmapT, by unfold NoWrap; decide⟩,
      ⟨hbump.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_pair.mpr (by unfold Apart; decide))
  have hm : Match env sPl st0.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial
    ⟨by simp only [Env.base_ofMachine_eq]; exact host_topo.symm, trivial⟩ trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_at (blk hp rfl (by simp [pt2])) e_pt2 hwf (fun _ h => nomatch h) hpc0 hm
    fun st1 hm1 hpc1 => ?_
  have lp : env.load 0 0 8 = BitVec.ofNat 64 perf := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hperf)
  have le : env.load 0 8 8 = BitVec.ofNat 64 eff := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0]; exact heff)
  have lb : env.load 1 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hbump)
  have or3 : ∀ a b c : BitVec 64, ((a - 2#64 ||| b) ||| c) = 0#64 ↔ a = 2#64 ∧ b = 0#64 ∧ c = 0#64 := fun a b c => by
    rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by bv_omega, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by bv_omega, h2⟩, h3⟩
  have room : (BitVec.ofNat 64 0x1ffffbb0 - BitVec.ofNat 64 h) >>> 63 = 0#64 ↔ h ≤ 0x1ffffbb0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hpc1 := pc_cond (P := ¬ (BitVec.ofNat 64 perf = 2#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧
    h ≤ 0x1ffffbb0)) hpc1 (by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
        lp, le, lb, show shiftCount Width.W64 63#64 = 63 from rfl]
      by_cases hz : (BitVec.ofNat 64 perf - 2#64 ||| BitVec.ofNat 64 eff |||
          (BitVec.ofNat 64 0x1ffffbb0 - BitVec.ofNat 64 h) >>> 63) = 0#64
      · have := (or3 _ _ _).mp hz
        have hr := room.mp this.2.2
        simp [this, hr]
      · have : ¬ (BitVec.ofNat 64 perf = 2#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h ≤ 0x1ffffbb0) :=
          fun h' => hz ((or3 _ _ _).mpr ⟨h'.1, h'.2.1, room.mpr h'.2.2⟩)
        simp [hz, this])
  by_cases hab : ¬ (BitVec.ofNat 64 perf = 2#64 ∧ BitVec.ofNat 64 eff = 0#64 ∧ h ≤ 0x1ffffbb0)
  · rw [ite_eq_left hab] at hpc1
    exact .done _ (hstop (fun ⟨h1, h2, h3⟩ => hab ⟨by rw [h1], by rw [h2], h3⟩) _ ⟨"abort", by simp [stopEntries], hpc1⟩)
  rw [ite_eq_right hab, nxt (i := 68) rfl] at hpc1
  obtain ⟨h1, h2, h3⟩ := Classical.not_not.mp hab
  refine cont st1 hpc1 (eq_of_ofNat64 (WordAt.lt64 hperf) (by decide) h1)
    (eq_of_ofNat64 (WordAt.lt64 heff) (by decide) h2) h3
    (hm1.dmem_eq hwf rfl) (Match.saved hm hm1 hwf rfl (by decide)) (Match.reg_eq hm hm1 rfl rfl)
    ?_ ?_ ?_ ?_
  · show st1.data.regs.get64 .rcx = _
    rw [hm1.regs .rcx _ rfl]
    simp only [Sym.eval]
    exact host_pool
  · show st1.data.regs.get64 .rax = _
    rw [hm1.regs .rax _ rfl]
    simp [Sym.eval, lb]
  · show st1.data.regs.get64 .rdx = _
    rw [hm1.regs .rdx _ rfl]
    simp [Sym.eval]
  · show st1.data.regs.get64 .r8 = _
    rw [hm1.regs .r8 _ rfl]
    simp only [Sym.eval]
    exact host_counter

/-- What the setup with two threads leaves, for the runtime `σ` at `m`, the `Pool` at `P`: its post, for some state of the runtime; none
of the threads' memory the runtime's; and `COUNTER` one more. -/
@[expose] def Pool2At (P : DataMem → RtState → BitVec 64 → BitVec 64 → DataMem → Prop) (B S : Nat) (σ : RtState) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    (∃ σ' p wp, P m.dmem σ' p wp st.data.dmem ∧ PoolPost (wrt B) S 0 σ 2 m st.data σ' p wp ∧ ∀ q, WorkerMem σ' wp 2 σ'.tls st.data.dmem q → ¬ σ'.own q) ∧
    ∀ v, WordAt m.dmem ctrW 8 v → WordAt st.data.dmem ctrW 8 ((v + 1) % 2 ^ 64)

/-- The runtime, the `Pool`, the workers' array and the words (`Stores`) after the setup proper from the bump value `h` in the memory `d`; off
the heap only `POOL` and `COUNTER` change. -/
@[expose] def At2 (σ : RtState) (h : Nat) (d : DataMem) (σ' : RtState) (p wp : BitVec 64) (d' : DataMem) : Prop :=
  σ' = pool2σ σ h ∧ p = BitVec.ofNat 64 (h + 16) ∧ wp = BitVec.ofNat 64 (h + 672) ∧ Stores h d' ∧ Kept d d' ∧
    ∀ q : BitVec 64, q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat → ¬ InRange poolW 16 q → ¬ InRange ctrW 8 q → d'.get? q = d.get? q

/-- The bump value after the filler: the block after it starts at a multiple of 128. -/
@[expose] def alignUp (h : Nat) : Nat := (h + 159) / 128 * 128 - 16

/-- The runtime after the filler from `h`: a block taken that is not among the live ones. -/
@[expose] def fillσ (σ : RtState) (h : Nat) : RtState :=
  ⟨(grant σ (BitVec.ofNat 64 (h + 16)) (alignUp h - h - 16)).own, σ.live, σ.tls, σ.thr, σ.arg⟩

/-- What the whole setup with two threads leaves: the `Pool` at a multiple of 128, and the rest where `At2` says. -/
abbrev Pool2End (B S : Nat) (σ : RtState) (m : MachineData) (st : MachineState) : Prop := Pool2At (fun d σ' p wp d' ↦
  p.toNat % 128 = 0 ∧ ∃ h, WordAt d bumpW 8 h ∧ At2 (fillσ σ h) (alignUp h) d σ' p wp d') B S σ m st

/-- **`POOL`'s setup with two threads**, from its stores on (block 69): it returns, with no stop. -/
theorem pool2_run (hp : NativeRustcX64.Placed libc k) {σ : RtState} {m : MachineData} {h : Nat} {R : BitVec 64 → Prop}
    (hpre : RtPre (wrt B) S σ m) (hi : HeapInv σ m.dmem h) (hnp : NoPanic m.dmem) (hmapP : Mapped m.dmem poolW 16)
    (hstkP : ∀ p, InRange poolW 16 p → ¬ scratchRet m S p) (hga : GotApart (addrOf poolLabel) 16)
    (hstat : StaticsReady S σ (spawnStatics (σ.tls 0)) R m) (hroom : h ≤ 0x1ffffbb0)
    (ha : (h + 16) % 128 = 0) (hstd : StdUsable (σ.tls 0) m.dmem) (hnt : σ.tls 1 = 0)
    {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (k + off 69)) (hd1 : st1.data.dmem = m.dmem) (hs1 : Saved m st1.data)
    (hsp1 : reg st1.data .rsp = reg m .rsp) (hrcx : reg st1.data .rcx = poolW) (hrax : reg st1.data .rax = BitVec.ofNat 64 h)
    (hrdx : reg st1.data .rdx = bumpW) (hr8 : reg st1.data .r8 = ctrW) :
    Eventually (step1 Host.exe) (Pool2At (At2 σ h) B S σ m) st1 := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  have hbw : bumpW.toNat = 0x10000000 := rfl
  have hcs := hstat.1 _ (counter_mem _)
  have hcn := hstat.2.2 _ (counter_mem _)
  dsimp only at hcs hcn
  rw [host_counter] at hcs hcn
  obtain ⟨vt, hwt, -⟩ := hi.threads
  have hmapB : Mapped m.dmem bumpW 16 := fun i hi' => by
    by_cases h8 : i < 8
    · exact hi.bump.1 i h8
    · have := hwt.1 (i - 8) (by omega)
      rwa [show thrW = bumpW + BitVec.ofNat 64 8 by decide, addr_add, show 8 + (i - 8) = i by omega] at this
  have hfree : ∀ q, InRange (BitVec.ofNat 64 h) 1104 q → σ.own q ∧ (m.dmem.get? q).isSome := fun q hq => by
    rw [inRange_iff (by rw [hhw]; omega), hhw] at hq
    exact hi.free q hq.1 (by show _ < 0x20000000; omega)
  have hwf : (env2 st1.data h).WF := by
    refine Env.wf_of ⟨⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hmapP i hi', by unfold NoWrap; decide⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact (hfree _ (inRange_ofNat hi' (by decide))).2,
        by unfold NoWrap; dsimp only; rw [hhw]; omega⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hmapB i hi', by unfold NoWrap; decide⟩,
      ⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hcs.1 i hi', by unfold NoWrap; decide⟩, trivial⟩
      (List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_pair.mpr ?_⟩⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · left; show 0x8800 + 16 ≤ (BitVec.ofNat 64 h).toNat; omega
      · unfold Apart; decide
      · unfold Apart; decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · right; show 0x10000000 + 16 ≤ (BitVec.ofNat 64 h).toNat; omega
      · right; show 0x9200 + 8 ≤ (BitVec.ofNat 64 h).toNat; omega
    · unfold Apart; decide
  have hm : Match (env2 st1.data h) sPool2 st1.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨by simpa [Sym.eval, Env.base_ofMachine_eq] using hrcx,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hrax,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hrdx,
       by simpa [Sym.eval, Env.base_ofMachine_eq] using hr8, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pl2])) e_pl2 hwf (fun _ h => nomatch h) hpc1 hm
    fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [nxt (i := 69) rfl] at hpc2
  have hst := stores_of e_pl2 hm2
  have hc : ∀ v, WordAt m.dmem ctrW 8 v → WordAt st2.data.dmem ctrW 8 ((v + 1) % 2 ^ 64) := fun v hv =>
    counter_of e_pl2 hm2 (by rw [hd1]; exact hv)
  have hout : outS h m.dmem st2.data.dmem := by
    have := outS_of e_pl2 hm2 (by omega) hwf
    rwa [hd1] at this
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq =>
    hm2.kept hwf q (by rw [Env.ofMachine_mem0, hd1]; exact hq)
  -- What the setup writes is the runtime's, `POOL` or `COUNTER`: never the return address nor a GOT slot.
  have hnotW : ∀ q, (scratchRet m S q ∨ ∃ l ∈ runtimeSyms, ∃ i < 8, q = gotAddr l + BitVec.ofNat 64 i) →
      st2.data.dmem.get? q = m.dmem.get? q := by
    intro q hq
    have hno : ¬ σ.own q := by
      rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact hpre.2.2.2.1 q hq
      · exact (hpre.2.2.2.2.1.1 l hl).2.2 i hi'
    refine hout q (fun hr => ?_) (fun hr => hno (hfree q hr).1) (fun hr => hno ?_) (fun hr => ?_)
    · rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact hstkP q hr hq
      · exact hga l hl i hi' (by rw [host_pool]; exact hr)
    · obtain ⟨e, hl⟩ := eq_add_of_inRange hr
      rw [e]
      exact hi.ownBump _ hl
    · rcases hq with hq | ⟨l, hl, i, hi', rfl⟩
      · exact (hcn q hr).1 hq
      · exact hcs.2.2 l hl i hi' hr
  have hslot : ∀ i < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi' =>
    hnotW _ (.inl (slot_scratchRet hpre.1 hi'))
  refine Eventually.mono (ret1 hp (i := 70) rfl (by simp [plr]) e_plr rfl rfl rfl (by decide) hpc2
    (stackOk_zero hpre.1) ((Match.reg_eq hm hm2 rfl rfl).trans hsp1) hslot)
    fun st3 ⟨h1, h2, h3, _, h5⟩ => ⟨h1, h2, ?_, by rw [h3]; exact hc⟩
  have hs3 : Saved m st3.data := hs1.trans ((Match.saved hm hm2 hwf rfl (by decide)).trans h5)
  rw [← h3] at hst hout hk2 hnotW
  refine ⟨_, _, _, ⟨rfl, rfl, rfl, hst, hk2, fun q hq h1 h2 => hout q h1 (fun hr => ?_) (fun hr => ?_) h2⟩, pool2_post hpre hi hroom ha hstd hnt hnp hmapP hcs.1 hs3 hk2 hout hnotW hst⟩
  · have := rgN hr (by omega)
    omega
  · rw [inRange_iff (by decide)] at hr
    simp only [BitVec.toNat_ofNat, bumpAddr] at hr
    omega

theorem host_startOff : StartOff := fun l hl q h1 h2 => by
  obtain ⟨a, ha1, ha2, ha⟩ := host_startStatics l hl
  rw [ha] at h1
  rw [host_wid, show BitVec.ofNat 64 tlsBase + 0x80#64 = BitVec.ofNat 64 0x30000080 by decide] at h2
  have := rgN h1 (by omega)
  have := rgN h2 (by decide)
  omega

/-- What `POOL`'s setup asks of its entry `m` (`PoolInitSpec`). -/
@[expose] def PoolInitPre (rt : Runtime) (S : Nat) (tb : BitVec 64) (σ : RtState) (T : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ σ.tls 0 = tb ∧ (∀ i, 0 < i → σ.tls i = 0) ∧
    (∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q) ∧
    TopologyAt T m.dmem ∧ T < 2 ^ 64 ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧ PoolInitSep S σ m ∧
    OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m ∧
    Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
    (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧
    GotApart (addrOf poolLabel) 16 ∧
    (2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff 0 ∧ StdUsable (σ.tls 0) m.dmem ∧ StaticsReady S σ (spawnStatics (σ.tls 0)) (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
      InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
        InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m ∧
      SpawnHooksIndex S σ (σ.tls 0) m ∧ PoolSlots S σ (σ.tls 0) m ∧ PoolImage S σ (σ.tls 0) m ∧ WorkerImage S σ (σ.tls 0) m) ∧
    OnceErrnoSlot S m ∧ Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8

/-- **The filler**: from the setup's entry `m`, with room in the heap, the code reaches the setup proper with RSP and the callee-saved
registers kept, in a memory where only the runtime's bytes changed, the runtime at `fillσ σ h`; without room it aborts. -/
theorem fill_run (hp : NativeRustcX64.Placed libc k) {σ : RtState} {m : MachineData} {h : Nat} (hi : HeapInv σ m.dmem h) (hla : LiveApart σ m.dmem)
    {R : MachineState → Prop} (hstop : ¬ h ≤ 0x1ffffa00 → ∀ st, AtStop st → R st)
    (cont : h ≤ 0x1ffffa00 → ∀ ma : MachineData, HeapInv (fillσ σ h) ma.dmem (alignUp h) → LiveApart (fillσ σ h) ma.dmem →
      SameOutside m.dmem ma.dmem σ.own → Saved m ma → rspOf ma = rspOf m →
      Eventually (step1 Host.exe) R ⟨ma, Host.addrOf (k + off 48)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Kraken.label! poolInitLabel⟩ := by
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  have hal := hi.al
  have hhw : (BitVec.ofNat 64 h).toNat = h := by rw [BitVec.toNat_ofNat]; omega
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + off 71) from lbl hp rfl]
  let env0 := Env.ofMachine m [(bumpW, 8)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hi.bump.1, by unfold NoWrap; decide⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sPa m := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq], trivial⟩
  refine exec_then (blk hp rfl (by simp [pa])) e_pa hwf0 (fun _ h => nomatch h) hm0 fun st1 hm1 hpc1 => ?_
  have lb : env0.load 0 0 8 = BitVec.ofNat 64 h := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]; exact hi.bump)
  have room : (BitVec.ofNat 64 0x1ffffa00 - BitVec.ofNat 64 h) >>> 63 = 0#64 ↔ h ≤ 0x1ffffa00 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, BitVec.toNat_sub, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have hpc1 := pc_cond (P := ¬ h ≤ 0x1ffffa00) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, lb,
      show shiftCount Width.W64 63#64 = 63 from rfl]
    by_cases hz : (BitVec.ofNat 64 0x1ffffa00 - BitVec.ofNat 64 h) >>> 63 = 0#64
    · simp [hz, room.mp hz]
    · have h2 : ((BitVec.ofNat 64 0x1ffffa00 - BitVec.ofNat 64 h) >>> 63 == 0#64) = false := beq_eq_false_iff_ne.mpr hz
      simp [h2, Nat.lt_of_not_le fun h' => hz (room.mpr h')])
  by_cases hr : h ≤ 0x1ffffa00
  rotate_left
  · rw [ite_eq_left hr] at hpc1
    exact .done _ (hstop hr _ ⟨"abort", by simp [stopEntries], hpc1⟩)
  rw [ite_eq_right (not_not_intro hr), nxt (i := 71) rfl] at hpc1
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf0 rfl
  have hs1 : Saved m st1.data := Match.saved hm0 hm1 hwf0 rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm0 hm1 rfl rfl
  have hrdx : st1.data.regs.get64 .rdx = bumpW := by rw [hm1.regs .rdx _ rfl]; simp [Sym.eval]
  have hrax : st1.data.regs.get64 .rax = BitVec.ofNat 64 h := by rw [hm1.regs .rax _ rfl]; simp [Sym.eval, lb]
  have hbw : bumpW.toNat = 0x10000000 := rfl
  let env1 := Env.ofMachine st1.data [(bumpW, 8), (BitVec.ofNat 64 h, 16)]
  have hwf1 : env1.WF := by
    refine Env.wf_of ⟨⟨fun i hi' => by rw [Env.ofMachine_mem0, hd1]; exact hi.bump.1 i hi', by unfold NoWrap; decide⟩,
      ⟨fun i hi' => ?_, by unfold NoWrap; dsimp only; rw [hhw]; omega⟩, trivial⟩ (List.pairwise_pair.mpr (.inl ?_))
    · have hi'' : i < 16 := hi'
      rw [Env.ofMachine_mem0, hd1]
      have e : (BitVec.ofNat 64 h + BitVec.ofNat 64 i).toNat = h + i := by rw [toNat_add_ofNat _ _ (by omega), hhw]
      exact (hi.free (BitVec.ofNat 64 h + BitVec.ofNat 64 i) (by rw [e]; omega) (by rw [e]; show h + i < 0x20000000; omega)).2
    · show 0x10000000 + 8 ≤ (BitVec.ofNat 64 h).toNat
      omega
  have hm1' : Match env1 sPb st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨by simpa [Sym.eval, Env.base_ofMachine_eq] using hrdx, by simpa [Sym.eval, Env.base_ofMachine_eq] using hrax, trivial⟩
    trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pb])) e_pb hwf1 (fun _ h => nomatch h) hpc1 hm1' fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [lbl hp (i := 48) rfl] at hpc2
  have hA : alignUp h = (h + 159) / 128 * 128 - 16 := rfl
  have hA1 : h + 16 ≤ alignUp h := by omega
  have hA2 : alignUp h ≤ h + 143 := by omega
  -- The rounded value.
  have hrnd : (((BitVec.ofNat 64 h + 159#64) >>> 7) <<< 7 - 16#64).toNat = alignUp h := by
    have e1 : (BitVec.ofNat 64 h + 159#64).toNat = h + 159 := by rw [toNat_add_ofNat _ _ (by omega), hhw]
    have e2 : (((BitVec.ofNat 64 h + 159#64) >>> 7) <<< 7).toNat = (h + 159) / 128 * 128 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    rw [BitVec.toNat_sub, e2]
    simp only [BitVec.toNat_ofNat]
    omega
  have hw0 : WordAt st2.data.dmem bumpW 8 (alignUp h) := by
    have := wordAt_of_write hm2 (r := 0) (o := 0) (n := 8) (b := bumpW) rfl (by decide) (by find_at) (x := alignUp h) (by
      rw [← hrnd]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_ofMachine_eq, env1, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      rw [show shiftCount Width.W64 7#64 = 7 from rfl]
      refine (Nat.mod_eq_of_lt (BitVec.isLt _)).trans (congrArg BitVec.toNat ?_)
      rfl)
    rwa [BitVec.add_zero] at this
  have hwH : WordAt st2.data.dmem (BitVec.ofNat 64 h + BitVec.ofNat 64 8) 8 (alignUp h - h - 16) :=
    wordAt_of_write hm2 (r := 1) (o := 8) (n := 8) (b := BitVec.ofNat 64 h) rfl (by decide) (by find_at) (by
      have e : ((((BitVec.ofNat 64 h + 159#64) >>> 7) <<< 7 - 16#64) - BitVec.ofNat 64 h - 16#64).toNat = alignUp h - h - 16 := by
        rw [BitVec.toNat_sub, BitVec.toNat_sub, hrnd, hhw]
        simp only [BitVec.toNat_ofNat]
        omega
      rw [← e]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.base_ofMachine_eq, env1, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      rw [show shiftCount Width.W64 7#64 = 7 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine (Nat.mod_eq_of_lt (BitVec.isLt _)).trans (congrArg BitVec.toNat ?_)
      rfl)
  have hout : ∀ p : BitVec 64, ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008) → ¬ (h + 8 ≤ p.toNat ∧ p.toNat < h + 16) →
      st2.data.dmem.get? p = m.dmem.get? p := by
    intro p h1 h2
    rw [hm2.get?_mem0 hwf1, Env.ofMachine_mem0, hd1]
    rintro ⟨w, hw, b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hb <;> dsimp only at hb1 hb2
    · rw [hbw] at hb1 hb2; exact h1 ⟨by omega, by omega⟩
    · rw [hhw] at hb1 hb2; exact h2 ⟨by omega, by omega⟩
  have hk : Kept m.dmem st2.data.dmem := fun p hp' => hm2.kept hwf1 p (by rw [Env.ofMachine_mem0, hd1]; exact hp')
  have hso : SameOutside m.dmem st2.data.dmem σ.own := fun p hp' => by
    refine hout p (fun ⟨h1, h2⟩ => hp' ?_) fun ⟨h1, h2⟩ => hp' (hi.free p (by omega) (by show _ < 0x20000000; omega)).1
    have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [hbw]; omega), hbw]
      omega
    rw [e]
    exact hi.ownBump _ (by omega)
  have hE : heapEnd = 0x20000000 := rfl
  obtain ⟨hs, xs, v, w, hv, ht, ho⟩ := hi.owns
  have hfr : ∀ p, InHdr (xs ++ hs) p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp => by
    have := hp.addr (all_bounds w ht) (by omega)
    have h3 : heapStart = 0x10000010 := rfl
    exact hout p (by omega) (by omega)
  have c0 : HeapCore σ st2.data.dmem h xs hs := by
    refine ⟨hi.lo, hi.hi, hi.al, hi.ownBump, fun p h1 h2 => ⟨(hi.free p h1 h2).1, hk _ (hi.free p h1 h2).2⟩, fun b hb => ?_,
      w.frame fun p hp => hfr p (InHdr.append.2 (.inr hp)), ht.bounds, ho⟩
    obtain ⟨a1, a2, a3, a4⟩ := hi.live b hb
    have a1' : 0x10000010 + 16 ≤ b.1.toNat := a1
    refine ⟨a1, a2, a3.of_agree fun i hi' => ?_, a4⟩
    have e := below8 b.1 hi' (by omega)
    exact hout _ (by omega) (by omega)
  have hbn : bumpNext h (alignUp h - h - 16) = alignUp h := by unfold bumpNext; omega
  have c1 := c0.step hwH (by omega)
  rw [hbn] at c1
  have hI : HeapInv (fillσ σ h) st2.data.dmem (alignUp h) := ⟨hw0, c1.lo, c1.hi, c1.al, c1.ownBump, c1.free,
    fun b hb => c1.live b (List.mem_cons_of_mem _ hb), _, xs, v, c1.walk, hv.of_agree (fun i hi' => by
      have e : (thrW + BitVec.ofNat 64 i).toNat = 0x10000008 + i := by
        rw [toNat_add_ofNat _ _ (by simp; omega)]; simp
      exact hout _ (by rw [e]; omega) (by rw [e]; omega)), (ht.frame (by omega) hfr).mono (by omega) (by omega) rfl rfl rfl fun _ hb => .inl hb, c1.owns⟩
  have hL : LiveApart (fillσ σ h) st2.data.dmem := ⟨fun b hb i hi' ho => hla.1 b hb i hi' ho.1, hla.2.1,
    fun b hb => ⟨fun i hi' => hk _ ((hla.2.2 b hb).1 i hi'), (hla.2.2 b hb).2⟩⟩
  obtain ⟨d, pc⟩ := st2
  dsimp only at hpc2
  subst hpc2
  exact cont hr d hI hL hso (hs1.trans (Match.saved hm1' hm2 hwf1 rfl (by decide))) ((Match.reg_eq hm1' hm2 rfl rfl).trans hsp1)

/-- **The post from after the filler is the post from the entry.** -/
theorem PoolPost.ofFill {σ σa : RtState} {T : Nat} {m ma m' : MachineData} {σ' : RtState} {p wp : BitVec 64}
    (ht : σa.tls 0 = σ.tls 0) (hl : σa.live = σ.live) (ho : ∀ q, σa.own q → σ.own q) (hso : SameOutside m.dmem ma.dmem σ.own)
    (hsv : Saved m ma) (hr : rspOf ma = rspOf m) (hi : ∀ q, σ.own q → (m.dmem.get? q).isSome)
    (h : PoolPost (wrt B) S 0 σa T ma m' σ' p wp) : PoolPost (wrt B) S 0 σ T m m' σ' p wp := by
  have hsc : ∀ q, scratchRet ma S q ↔ scratchRet m S q := fun q => by unfold scratchRet; rw [hr]
  have hsc' : ∀ q, scratch ma S q ↔ scratch m S q := fun q => by unfold scratch; rw [hr]
  have hn : ∀ q, (ma.dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq => by
    cases e : m.dmem.get? q with
    | none => rfl
    | some v =>
      have := hsv.2 q (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this
  have hn' : ∀ q, (m.dmem.get? q).isNone → ma.dmem.get? q = m.dmem.get? q := fun q hq => hso q fun h => by
    have := hi q h
    rw [Option.isNone_iff_eq_none.mp hq] at this
    cases this
  have hsrc : ∀ q, σa.own q ∨ (ma.dmem.get? q).isNone → σ.own q ∨ (m.dmem.get? q).isNone := fun q hq => hq.imp (ho q) (hn q)
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b, c, d, e, al, cl, su, f, g, w, s, hh, n⟩ := h
  refine ⟨⟨⟨fun g hg => (a1.1 g hg).trans (hsv.1 g hg), fun p hp h => a1.2 p (fun h' => hp (h'.imp_left (ho p))) (hsv.2 p h)⟩, a2, a3, fun q hq => ?_, fun q hq => ?_, a6, a7⟩, b.trans ht,
    fun q hq => hsrc q (c q hq), fun x hx => d x (hl ▸ hx), e, al, cl, fun h2 => ht ▸ su h2, fun q hq => ?_, g, fun i h1 h2 => ?_, s, fun q h1 h2 => ?_,
    fun x hx hx' q hq => hsrc q (n x hx (by rw [hl]; exact hx') q hq)⟩
  · refine (a4 q ?_).trans (hso q fun h => hq (.inl h))
    rw [ht]
    rintro (h | h | h | h)
    · exact hq (.inl (ho q h))
    · exact hq (.inr (.inl ((hsc' q).1 h)))
    · exact hq (.inr (.inr (.inl h)))
    · exact hq (.inr (.inr (.inr (hn q h))))
  · rcases a5 q hq with h | h | h
    · exact .inl (ho q h)
    · exact .inr (.inl (hn q h))
    · exact .inr (.inr (by rwa [ht] at h))
  · obtain ⟨x, y, z⟩ := f q hq
    exact ⟨hsrc q x, y, fun h => z ((hsc q).2 h)⟩
  · obtain ⟨x, y, z, u⟩ := w i h1 h2
    refine ⟨x, fun q hq => ?_, fun q hq => ?_, u⟩
    · obtain ⟨y1, y2, y3, y4⟩ := y q hq
      exact ⟨hsrc q y1, y2, fun h => y3 ((hsc q).2 h), y4⟩
    · obtain ⟨z1, z2, z3, z4, z5⟩ := z q hq
      exact ⟨hsrc q z1, z2, z3, fun h => z4 ((hsc q).2 h), z5⟩
  · exact hh q h1 (by rw [hn' q h2]; exact h2)

/-- The setup proper, from after the filler at the bump value `h`: with one worker it returns with its post or stops; with two
performance workers and room in the heap it returns, with no stop; else it stops. -/
theorem pool_run' (hp : NativeRustcX64.Placed libc k) {σ : RtState} {T h : Nat} {m : MachineData} {R : BitVec 64 → Prop} (hpre : RtPre (wrt B) S σ m)
    (hi : HeapInv σ m.dmem h) (htop : TopologyAt T m.dmem) (hnp : NoPanic m.dmem) (hmapP : Mapped m.dmem (addrOf poolLabel) 16)
    (hstkP : ∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p) (hga : GotApart (addrOf poolLabel) 16)
    (ha : (h + 16) % 128 = 0) (hnt : σ.tls 1 = 0) (h2 : 2 ≤ T → StdUsable (σ.tls 0) m.dmem ∧ StaticsReady S σ (spawnStatics (σ.tls 0)) R m) :
    Eventually (step1 Host.exe) (fun st ↦
      (T = 1 ∧ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' p wp, PoolPost (wrt B) S 0 σ 1 m st.data σ' p wp) ∨
      (T = 2 ∧ Pool2At (At2 σ h) B S σ m st) ∨
      (AtStop st ∧ ¬ (WordAt m.dmem topoW 8 2 ∧ T = 2 ∧ h ≤ 0x1ffffbb0)))
      ⟨m, Host.addrOf (k + off 48)⟩ := by
  rw [host_pool] at hmapP hstkP
  obtain ⟨perf, eff, hperf, heff, -, hT, -⟩ := htop
  rw [host_topo] at hperf heff
  have hlo : 0x10000010 ≤ h := hi.lo
  have hhi : h ≤ 0x20000000 := hi.hi
  refine poolTest hp host_topo host_pool hperf heff hi.bump (by omega) (fun st hpc hd hs hsp => ?_)
    fun st1 hpc1 hp1 he0 hroom hd1 hs1 hsp1 hrcx hrax hrdx => ?_
  · refine poolTest2 hp (m := st.data) (by rw [hd]; exact hperf) (by rw [hd]; exact heff) (by rw [hd]; exact hi.bump) (by omega)
      (fun hno st' hs' => .inr (.inr ⟨hs', fun ⟨h1, h3, h4⟩ => hno (by
        have := WordAt.eq hperf h1
        omega)⟩))
      (fun st1 hpc1 hp1 he0 hroom hd1 hs1 hsp1 hrcx hrax hrdx hr8 => ?_) hpc rfl
    · subst hp1 he0
      obtain rfl : T = 2 := hT
      exact (pool2_run hp hpre hi hnp hmapP hstkP hga (h2 (by decide)).2 hroom ha (h2 (by decide)).1 hnt hpc1 (hd1.trans hd) (hs.trans hs1) (hsp1.trans hsp)
        hrcx hrax hrdx hr8).mono fun _ h' => .inr (.inl ⟨rfl, h'⟩)
  · subst hp1 he0
    obtain rfl : T = 1 := hT
    exact (pool1_run hp host_pool host_panic host_startOff hpre hi hnp hmapP hstkP hga hroom ha hpc1 hd1 hs1 hsp1 hrcx hrax
      hrdx).mono fun _ h' => .inl ⟨rfl, h'⟩

/-- Each header of a walk is data memory. -/
theorem Walk.mapped {d : DataMem} {h a : Nat} {hs : List Nat} (w : Walk d h a hs) : ∀ p, InHdr hs p → (d.get? p).isSome := by
  induction w with
  | nil => exact fun _ ⟨_, hb, _⟩ => nomatch hb
  | cons hw _ _ ih =>
    rintro p ⟨b, hb, hp⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨e, hl⟩ := eq_add_of_inRange hp
      rw [e]
      exact hw.1 _ hl
    · exact ih p ⟨b, hb, hp⟩

/-- What the runtime owns is data memory. -/
theorem HeapInv.own_mapped {σ : RtState} {d : DataMem} {h : Nat} (hi : HeapInv σ d h) {q : BitVec 64} (hq : σ.own q) : (d.get? q).isSome := by
  obtain ⟨hs, xs, v, w, hwv, ⟨-, -, t⟩, ho⟩ := hi.owns
  have hhi : h ≤ 0x20000000 := hi.hi
  rcases (ho q).1 hq with hr | ⟨h1, h2⟩ | hr
  · obtain ⟨e, hl⟩ := eq_add_of_inRange hr
    rw [e]
    by_cases h8 : (q - bumpW).toNat < 8
    · exact hi.bump.1 _ h8
    · have := hwv.1 ((q - bumpW).toNat - 8) (by omega)
      rwa [show thrW + BitVec.ofNat 64 ((q - bumpW).toNat - 8) = bumpW + BitVec.ofNat 64 (q - bumpW).toNat by
        rw [show thrW = bumpW + BitVec.ofNat 64 8 by decide, addr_add]; congr 2; omega] at this
  · exact (hi.free q h1 h2).2
  · rcases InHdr.append.1 hr with hr | hr
    · rcases t with ⟨-, rfl⟩ | ⟨-, m2, -, -, -, c, n, w1, -, -, -, m8, rfl⟩
      · obtain ⟨_, hb, _⟩ := hr
        cases hb
      · by_cases hn : n = 32
        · subst hn
          rcases (pieces_iff (by omega)).1 hr with hr | hr
          · exact w1.1.isSome_of_inRange (rgN' hr (by omega))
          · exact Mapped.isSome_of_inRange (m8 rfl).1 (rgN' hr (by omega))
        · exact w1.1.isSome_of_inRange (rgN' ((pieces_ne hn (by omega)).1 hr) (by omega))
    · exact w.mapped q hr

/-- **`POOL`'s setup, run from its entry**: with one worker it returns with its post or stops; with two performance workers and room in
the heap it returns, with no stop (`Pool2End`); else it stops. -/
theorem pool_run (hp : NativeRustcX64.Placed libc k) {tb : BitVec 64} {σ : RtState} {T : Nat} {m : MachineData} (hpre : PoolInitPre (wrt B) S tb σ T m) :
    Eventually (step1 Host.exe) (fun st ↦
      (T = 1 ∧ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' p wp, PoolPost (wrt B) S 0 σ 1 m st.data σ' p wp) ∨
      (T = 2 ∧ Pool2End B S σ m st) ∨
      (AtStop st ∧ ¬ (WordAt m.dmem topoW 8 2 ∧ T = 2 ∧ ∃ h ≤ 0x1ffffa00, WordAt m.dmem bumpW 8 h)))
      ⟨m, Kraken.label! poolInitLabel⟩ := by
  obtain ⟨hpre, -, hnt, -, htop, -, -, hnp, -, -, hmapP, -, hstkP, hga, h2, -⟩ := hpre
  obtain ⟨h, hi⟩ := hpre.2.1
  have hlo : 0x10000010 ≤ h := hi.lo
  have hal := hi.al
  refine fill_run hp hi hpre.2.2.1 (fun hno st hs => .inr (.inr ⟨hs, fun ⟨_, _, h', h4, h5⟩ => hno (by
    have := WordAt.eq hi.bump h5
    omega)⟩)) fun hroom ma hIa hLa hso hsv hr => ?_
  -- A word off the heap is as at the entry.
  have fw : ∀ {a : BitVec 64} {n v : Nat}, a.toNat + n ≤ 0x10000000 → WordAt m.dmem a n v → WordAt ma.dmem a n v := fun {a n v} ha hw =>
    hw.of_agree fun i hi' => hso _ fun ho => by
      have := (hi.own_heap ho).1
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
  have hA : alignUp h = (h + 159) / 128 * 128 - 16 := rfl
  have hsc : ∀ q, scratchRet ma S q ↔ scratchRet m S q := fun q => by unfold scratchRet; rw [hr]
  have ho : ∀ q, (fillσ σ h).own q → σ.own q := fun _ h' => h'.1
  obtain ⟨⟨s1, s2, s3⟩, -, -, hst, hg, hgo⟩ := id hpre
  have hprea : RtPre (wrt B) S (fillσ σ h) ma := ⟨⟨by rw [hr]; exact s1, by rw [hr]; exact s2, fun i hi' => by rw [hr]; exact hsv.2 _ (s3 i hi')⟩,
    ⟨_, hIa⟩, hLa, fun q hq h' => hst q ((hsc q).1 hq) (ho q h'),
    ⟨fun l hl => ⟨(hg.1 l hl).1.of_agree fun i hi' => hso _ ((hg.1 l hl).2.2 i hi'), (hg.1 l hl).2.1, fun i hi' h' => (hg.1 l hl).2.2 i hi' (ho _ h')⟩,
      hg.2.1, hg.2.2⟩, fun l hl i hi' h' => hgo l hl i hi' ((hsc _).1 h')⟩
  have htopa : TopologyAt T ma.dmem := by
    obtain ⟨perf, eff, w1, w2, w3, r⟩ := htop
    rw [host_topo] at w1 w2 w3
    refine ⟨perf, eff, ?_, ?_, ?_, r⟩ <;> rw [host_topo]
    · exact fw (by decide) w1
    · exact fw (by decide) w2
    · exact fw (by decide) w3
  have hnpa : NoPanic ma.dmem := by
    unfold NoPanic at hnp ⊢
    rw [host_panic] at hnp ⊢
    exact fw (by decide) hnp
  have hret : retOf ma = retOf m := retOf_congr hr fun q hq => hso q fun h' => by
    obtain ⟨e, hl⟩ := eq_add_of_inRange hq
    rw [e] at h'
    exact hst _ (slot_scratchRet ⟨s1, s2, s3⟩ hl) h'
  have post : ∀ {T : Nat} {m' σ' p wp}, PoolPost (wrt B) S 0 (fillσ σ h) T ma m' σ' p wp → PoolPost (wrt B) S 0 σ T m m' σ' p wp :=
    fun h' => PoolPost.ofFill (σa := fillσ σ h) rfl rfl ho hso hsv hr (fun _ hq => hi.own_mapped hq) h'
  refine (pool_run' (R := fun p ↦ InRange (addrOf poolLabel) 16 p ∨ InRange (addrOf topologyLabel) 24 p ∨
    InRange (addrOf globalPanicCountLabel) 8 p ∨ InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) hp hprea hIa htopa hnpa (fun i hi' => hsv.2 _ (hmapP i hi')) (fun q hq h' => (hstkP q hq).1 ((hsc q).1 h')) hga (by omega) (hnt 1 (by decide))
    fun hT => ?_).mono fun st h' => ?_
  · obtain ⟨-, -, r0, ⟨r1, r2, r3⟩, -⟩ := h2 hT
    refine ⟨stdUsable_frame hi.tls0 r0 fun p hp => hso p fun ho => ?_, fun r hr' => ⟨fun i hi' => hsv.2 _ ((r1 r hr').1 i hi'), (r1 r hr').2⟩, r2,
      fun r hr' q hq => ⟨fun h' => (r3 r hr' q hq).1 ((hsc q).1 h'), fun h' => (r3 r hr' q hq).2.1 (ho q h'), (r3 r hr' q hq).2.2⟩⟩
    have := hi.own_heap ho
    unfold StdByte at hp
    omega
  rcases h' with ⟨rfl, h1, h3, σ', p, wp, h4⟩ | ⟨rfl, h1, h3, ⟨σ', p, wp, ⟨r1, rfl, r3, r4, r5, r6⟩, h4, h5⟩, h6⟩ | ⟨h1, h3⟩
  · exact .inl ⟨rfl, h1.trans hret, by rw [h3, hr], σ', p, wp, post h4⟩
  · refine .inr (.inl ⟨rfl, h1.trans hret, by rw [h3, hr], ⟨σ', _, wp, ⟨?_, h, hi.bump, r1, rfl, r3, r4, fun q hq => r5 q (hsv.2 q hq), fun q hq a b => (r6 q hq a b).trans (hso q fun h' => by
      have := hi.own_heap h'
      omega)⟩, post h4, h5⟩, fun v hv => h6 v (fw (by decide) hv)⟩)
    show (BitVec.ofNat 64 (alignUp h + 16)).toNat % 128 = 0
    rw [BitVec.toNat_ofNat]
    omega
  · exact .inr (.inr ⟨h1, fun ⟨h4, h5, _⟩ => h3 ⟨fw (by decide) h4, h5, by omega⟩⟩)

/-- **`POOL`'s setup meets its contract**, for the witness's runtime. -/
theorem poolInit_spec (hp : NativeRustcX64.Placed libc k) {tb : BitVec 64} : PoolInitSpec (wrt B) S tb 0 := fun σ T m hpre =>
  (pool_run hp (T := T) (σ := σ) hpre).mono fun st h => by
    rcases h with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, ⟨σ', p, wp, -, h3, -⟩, -⟩ | ⟨h, -⟩
    · exact .inl ⟨h1, h2, h3⟩
    · exact .inl ⟨h1, h2, σ', p, wp, h3⟩
    · exact .inr h

/-- **With two performance workers and room in the heap, the setup returns.** -/
theorem pool2_returns (hp : NativeRustcX64.Placed libc k) {tb : BitVec 64} {σ : RtState} {m : MachineData} {h : Nat} (hpre : PoolInitPre (wrt B) S tb σ 2 m)
    (hperf : WordAt m.dmem topoW 8 2) (hb : WordAt m.dmem bumpW 8 h) (hroom : h ≤ 0x1ffffa00) :
    Eventually (step1 Host.exe) (Pool2End B S σ m) ⟨m, Kraken.label! poolInitLabel⟩ :=
  (pool_run hp hpre).mono fun st h' => by
    rcases h' with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
    · exact absurd h' (by decide)
    · exact h'
    · exact absurd ⟨hperf, rfl, h, hroom, hb⟩ h'

end

end

end ProverAsm.Runtime.LibcWitness
