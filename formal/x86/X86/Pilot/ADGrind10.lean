module

public import X86.Pilot.ADGrind9

/-!
# `aggregate_deferred_claims`'s grind: the kit for the vectors after the messages'

`from_elem` into the frame (`fe_pre`); `Heap` through a walk that keeps the headers' capacities and pointers
(`heap_walk`); a vector's block apart from the fixed ranges (`heap_fix`); a walk's frame over three regions (`fr3`);
`Heap` through the walk to `from_elem` and through it (`heap_w230`, `heap_fe`); the point after `from_elem` (`A245`).
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel

@[expose] public section

/-- A walk's writes over three regions. -/
theorem fr3 [Labels] {d : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {m : MachineData}
    {b0 b1 b2 : BitVec 64} {s0 s1 s2 : Nat} (hm : Match (Env.ofMachine d [(b0, s0), (b1, s1), (b2, s2)] vars ret) S m)
    (hwf : (Env.ofMachine d [(b0, s0), (b1, s1), (b2, s2)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) :
    SameOutside d.dmem m.dmem fun q => ∃ p ∈ lim, (p.1 = 0 ∧ b0.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b0.toNat + p.2.2) ∨
      (p.1 = 1 ∧ b1.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b1.toNat + p.2.2) ∨
      (p.1 = 2 ∧ b2.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b2.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ⟨p, hp, by
    obtain ⟨r, lo, hi⟩ := p
    simp only [Env.ofMachine_regions] at hb
    rcases r with _ | _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb; exact .inl ⟨rfl, h1, h2⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb; exact .inr (.inl ⟨rfl, h1, h2⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb; exact .inr (.inr ⟨rfl, h1, h2⟩)
    · simp at hb⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`from_elem` into the frame at `o`.** -/
theorem fe_pre (hpre : Pre K Kc m) {d : MachineData} (hwin : Mapped d.dmem (W K m) (stack + K + 8))
    (hdf : d.df = false) (hsp : rspOf d = R0 m) {o : Nat}
    (ho : o + 24 ≤ 1000) (hdi : reg d .rdi = fa m o) (hn : 16 * (reg d .rsi).toNat ≤ 9223372036854775800) :
    FromElemF128.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (FromElemF128.W d).toNat = (R0 m).toNat - (stack + 296) := by
    unfold FromElemF128.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have hO : FromElemF128.outOf d = fa m o := hdi
  have g := hpre.stk.wG
  unfold Apart at g
  have hWp := win_part hpre hwin (b := FromElemF128.W d) (n := stack + 304)
    (by omega_only [hW, hw4, hw, h1, h2, hr0, h4])
    (by omega_only [hW, hr0, h1, h2, h3, h4])
  refine ⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], by rw [hsp]; exact hal, hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], ?_, ?_, ?_, ?_, hn, hdf⟩
  · rw [hO]; exact (win_part hpre hwin f1 f2).1
  · rw [hO]; exact (win_part hpre hwin f1 f2).2
  · rw [hO]; unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · rw [hO]; unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]

omit [XHostV] in
/-- **`Heap` through a walk** that keeps the headers' capacities, pointers, the registry and data memory. -/
theorem heap_walk {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d hs ex)
    (hk : Kept d d') (hlv : ∀ q, live d' q = live d q)
    (hcp : ∀ v ∈ hs, word d' v = word d v ∧ ptrAt d' v = ptrAt d v ∧ lenAt d' v ≤ capAt d v) : Heap K m d' hs ex := by
  have hblk : ∀ v ∈ hs, blkR d' v 16 = blkR d v 16 := fun v hv => by
    unfold blkR blkAt capAt; rw [(hcp v hv).1, (hcp v hv).2.1]
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left hblk
  refine ⟨fun v hv => ?_, by rw [hmap]; exact hH.sep, by rw [hmap]; exact hH.new,
    fun r hr h0 => by rw [hlv]; exact hH.exLive r hr h0⟩
  have h := hH.vec v hv
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [(hcp v hv).1]
  refine ⟨by rw [hc]; exact (hcp v hv).2.2, by rw [hc]; exact h.capOk, fun hc0 => ?_⟩
  rw [hc] at hc0 ⊢
  obtain ⟨a, b, c, e, f, g⟩ := h.own hc0
  rw [(hcp v hv).2.1, hlv]
  exact ⟨a, b, c.of_kept hk, e, f, g⟩

omit [XHostV] in
/-- A vector's block is apart from the fixed ranges. -/
theorem heap_fix {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d hs ex)
    {v : BitVec 64} (hv : v ∈ hs) {r : BitVec 64 × Nat} (hr : r ∈ fixL K m) :
    (blkR d v 16).2 ≠ 0 → r.2 ≠ 0 → Apart (blkR d v 16).1 (blkR d v 16).2 r.1 r.2 :=
  (List.pairwise_append.mp hH.sep).2.2 _ (List.mem_append_left _ (List.mem_map_of_mem (f := (blkR d · 16)) hv)) r hr

/-- **`Heap` through the walk to `from_elem`**: the messages' length set, the challenges' empty vector added. -/
theorem heap_w230 (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d [sv m, fa m 232] [])
    (hko : KeptOut m.dmem d' (InRange (sBlk m).1 (sBlk m).2)) (hk : Kept d d') (hlv : ∀ q, live d' q = live d q)
    (hsv : ∀ o, o ≤ 16 → word d' (sv m + BitVec.ofNat 64 o) = word d (sv m + BitVec.ofNat 64 o))
    (h232 : word d' (fa m 232) = word d (fa m 232)) (h240 : word d' (fa m 240) = word d (fa m 240))
    (hl1 : lenAt d' (fa m 232) ≤ capAt d (fa m 232)) (h56 : word d' (fa m 56) = 0) (h72 : word d' (fa m 72) = 0) :
    Heap K m d' [sv m, fa m 232, fa m 56] [] := by
  have hH1 : Heap K m d' [sv m, fa m 232] [] := by
    refine heap_walk hH hk hlv fun v hv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · refine ⟨by have := hsv 0 (by decide); rwa [BitVec.add_zero] at this, hsv 8 (by decide), ?_⟩
      have hl : lenAt d' (sv m) = lenAt d (sv m) := by unfold lenAt; rw [hsv 16 (by decide)]
      rw [hl]; exact (hH.vec (sv m) (by simp)).le
    · refine ⟨h232, ?_, hl1⟩
      show word d' (fa m 232 + BitVec.ofNat 64 8) = word d (fa m 232 + BitVec.ofNat 64 8)
      rw [fa_off]; exact h240
  have hc : capAt d' (fa m 56) = 0 := by unfold capAt; rw [h56]; rfl
  have hv : VecAt d' (fa m 56) 16 := by
    refine ⟨?_, by rw [hc]; decide, fun h0 => absurd hc h0⟩
    unfold lenAt; rw [hc, fa_off]; exact Nat.le_of_eq (by rw [h72]; rfl)
  exact heap_snoc hpre hH1 hko (fun u hu => ⟨hH1.vec u hu, rfl⟩) hv fun i hi => by
    exfalso
    have : (blkR d' (fa m 56) 16).2 = 0 := by show blkAt d' (fa m 56) 16 = 0; unfold blkAt; rw [ite_eq_left hc]
    omega

/-- **`Heap` through `from_elem`**: its vector added, the others' headers and blocks' registry entries kept. -/
theorem heap_fe (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d [sv m, fa m 232, fa m 56] [])
    (hko : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2)) (hk : Kept d d')
    (hw : ∀ u ∈ [sv m, fa m 232, fa m 56], ∀ o, o ≤ 16 →
      word d' (u + BitVec.ofNat 64 o) = word d (u + BitVec.ofNat 64 o))
    {p : BitVec 64} (hlv : ∀ q, (d.get? q).isSome → (blkAt d' (fa m 104) 16 ≠ 0 → q ≠ p) → live d' q = live d q)
    (hv : VecAt d' (fa m 104) 16) (hp : ptrAt d' (fa m 104) = p)
    (hfr : ∀ i < blkAt d' (fa m 104) 16, d.get? (p + BitVec.ofNat 64 i) = none) :
    Heap K m d' [sv m, fa m 232, fa m 56, fa m 104] [] := by
  refine heap_snoc (hs := [sv m, fa m 232, fa m 56]) hpre hH hko (fun u hu => ?_) hv (by
    show ∀ i < blkAt d' (fa m 104) 16, d.get? (ptrAt d' (fa m 104) + BitVec.ofNat 64 i) = none
    rw [hp]; exact hfr)
  have hu1 := hH.vec u hu
  refine vec_keep hu1 (hw u hu) (fun hc0 => hlv _ ?_ fun hb he => ?_) hk
  · exact (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega) |> fun h => by rwa [BitVec.add_zero] at h
  · have h1 := (hu1.own hc0).2.2.1 0 (by have := hu1.capOk; omega)
    have h2 := hfr 0 (by omega)
    rw [BitVec.add_zero] at h1 h2
    rw [he, h2] at h1
    exact absurd h1 (by decide)

/-- After `from_elem` (245): the messages' vector the nonce, the challenges' empty, the low weights `1024 nc`
zeros. -/
structure A245 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 245)
  bd : Body K m st
  ws : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsT m)
  hp : Heap K m st.data.dmem [sv m, fa m 232, fa m 56, fa m 104] []
  sm : SumsAt m st.data.dmem
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  r13 : st.data.regs.get64 .r13 = (lane (permN (f1 (inOf m)) n) 0).toBitVec
  rbx : st.data.regs.get64 .rbx = (lane (permN (f1 (inOf m)) n) 1).toBitVec
  r14 : st.data.regs.get64 .r14 = fa m 232
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lwl : lenAt st.data.dmem (fa m 104) = 1024 * nc m
  lw0 : ∀ t < 1024 * nc m, word128 st.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16 * t)) = 0

end

end

end X86.Pilot.ADGrind
