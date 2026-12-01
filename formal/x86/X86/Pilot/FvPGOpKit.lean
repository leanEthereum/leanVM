module

public import X86.Pilot.FvPGKit
public import X86.Pilot.FvPGOpWalks

/-!
# `leanvm_fv_prove`'s guest: the instructions' loop's kit

`LS`: what the loop's points share (the model read to instruction `i`, the header, the vector and its block not data
memory at the entry). `FW`: a walk's writes in region 0 as numbers (`fw_of`); `bodyX`, `bodyFW`: `Body` through
writes of the window; `LS.keep`, `RdAt.keep`: through frame writes off their words. `own_ls`: the error path's
pending `free`, from the vector. The model: `nOp_of`, `ls_of`, `opsAll_of`.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut

@[expose] public section

/-! ## The model -/

section
variable {m : MachineData} {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}

theorem nOp_of (h : (opsPre i).run (guestOf m) = some ((hd, ops), rest)) : nOp m = hd.getD 1 0 := by
  unfold opsPre at h
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  cases e
  unfold nOp
  rw [h1]

theorem ops_len (h : (opsPre i).run (guestOf m) = some ((hd, ops), rest)) : ops.length = i := by
  unfold opsPre at h
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  cases e
  simpa using FvPHd.loopR_len opR i [] g1 ops g2 h3

theorem hd_lt32 (h : (opsPre i).run (guestOf m) = some ((hd, ops), rest)) (j : Nat) : hd.getD j 0 < 2 ^ 32 := by
  unfold opsPre at h
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  cases e
  exact FvPHd.getD_lt (FvPHd.wordsR_lt h1) j

/-- The last instruction read: every instruction read. -/
theorem opsAll_of (h : (opsPre i).run (guestOf m) = some ((hd, ops), rest)) (hi : i = hd.getD 1 0) :
    opsAll.run (guestOf m) = some ((hd, ops), rest) := by
  unfold opsPre at h
  obtain ⟨hd', g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops', g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  cases e
  subst he
  unfold opsAll
  refine FvPHd.run_bind.mpr ⟨hd, g1, h1, FvPHd.run_bind.mpr ⟨ops, g2, ?_, FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩⟩
  rw [← hi]
  exact h3

end

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-! ## The loop's shared facts -/

/-- **What the instructions' loop's points share**, at instruction `i`: the model read to it (the header `hd`,
the instructions `ops`, the bytes left `rest`), the header's words, the vector, its block not data memory at the
entry. -/
structure LS (m : MachineData) (i : Nat) (hd : List Nat) (ops : List (List Nat)) (rest : List UInt8)
    (d : MachineData) : Prop where
  run : (opsPre i).run (guestOf m) = some ((hd, ops), rest)
  lt : i < hd.getD 1 0
  hd : HdAt m d.dmem hd
  ops : OpsAt d.dmem (fa m 480) ops
  fr : capAt d.dmem (fa m 480) ≠ 0 → ∀ j < capAt d.dmem (fa m 480) * 40,
    m.dmem.get? (ptrAt d.dmem (fa m 480) + BitVec.ofNat 64 j) = none

omit [XHostV] in
/-- `IOp`'s facts as `LS` and the reader. -/
theorem ls_of {i : Nat} {d : MachineData} (h : IOp K m i d) :
    ∃ hd ops rest, LS m i hd ops rest d ∧ RdAt m d.dmem rest := by
  obtain ⟨hlt, ⟨⟨hd, ops⟩, rest, hrun, hrd, hhd, hops⟩, -, -, -, hown⟩ := h
  exact ⟨hd, ops, rest, ⟨hrun, by rw [← nOp_of hrun]; exact hlt, hhd, hops,
    ops_fresh hops fun p hp => hown.ok p hp⟩, hrd⟩

/-- **The error path's pending `free`**, from the vector. -/
theorem own_ls (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {d : MachineData} (h : LS m i hd ops rest d) (hk : Kept m.dmem d.dmem) (hdf : d.df = false) :
    Own K m d (opsDrop m d.dmem) := by
  unfold opsDrop
  by_cases hc : word d.dmem (fa m 480) = 0
  · rw [hc]; exact Own.nil K m d
  · have hc' : capAt d.dmem (fa m 480) ≠ 0 := fun e => hc (by
      unfold capAt at e; exact BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have hp : ptrAt d.dmem (fa m 480) = word d.dmem (fa m 488) := by
      unfold ptrAt; rw [FvPNode.fa_add]
    obtain ⟨o1, o2, o3, o4, o5, -⟩ := h.ops.vec.own hc'
    have hpos : 0 < capAt d.dmem (fa m 480) * 40 := Nat.mul_pos (Nat.pos_of_ne_zero hc') (by decide)
    rw [hp] at o1 o2 o3 o4 o5
    have hfr := h.fr hc'
    rw [hp] at hfr
    have hpd := FvPHd.frP_ok hpre hk hdf o1 o2 hpos hfr o3 o4 o5
    show Own K m d (if word d.dmem (fa m 480) = 0 then [] else [frP (word d.dmem (fa m 488))])
    simp only [hc, ↓reduceIte]
    exact ⟨fun p hp => by rw [List.mem_singleton.mp hp]; exact hpd, List.pairwise_singleton _ _⟩

/-! ## Writes in region 0 -/

/-- Region 0's base as a number. -/
theorem g16_nat (hpre : Pre K Kn M m) : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  rw [toNat_below (by rw [n5]; omega), n5]; omega

/-- A walk's writes in region 0's ranges `lim`, as numbers. -/
def FW (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (G m - 16#64).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m - 16#64).toNat + p.2.2

omit [AllocModel] in
theorem fw_of {env : Sym.Env} {S : SState} {d d' : MachineData} (hm : Match env S d') (hwf : env.WF)
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (h0 : env.regions[0]? = some (G m - 16#64, 19680)) (hl : ∀ p ∈ lim, p.1 = 0) (hmem : env.mem0 = d.dmem) :
    SameOutside d.dmem d'.dmem (FW m lim) := by
  have h := hm.sameOutside_within hwf hww
  rw [hmem] at h
  refine h.mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ⟨p, hp, ?_⟩
  rw [hl p hp, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact ⟨h1, h2⟩

omit [XHostV] in
/-- **`Body` through writes** of the writable ranges or bytes not data memory at the entry, off the caller's
words. -/
theorem bodyX {st : MachineState} (hB : Body K m st) {d' : MachineData} (pc : Int64) (hsp : rspOf d' = G m)
    (hdf : d'.df = st.data.df) {X : BitVec 64 → Prop} (hs : SameOutside st.data.dmem d'.dmem X)
    (hX : ∀ q, X q → (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j)
    (hk : Kept st.data.dmem d'.dmem) : Body K m ⟨d', pc⟩ := by
  refine ⟨hsp, hB.saves.keep hs fun w hw j hj hq => (hX _ hq).2 (w.1 + j) ?_ (by rw [add_ofNat_add]),
    hdf.trans hB.df, fun q hq => (hs q fun h => hq (hX q h).1).trans (hB.fr q hq), hB.kept.trans hk⟩
  have hx : w.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  omega

/-- A byte between the call slot and the caller's words: in the window, off the caller's words. -/
theorem win_q (hpre : Pre K Kn M m) {q : BitVec 64} (h1 : (rspOf m).toNat - 19664 ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat - 48) :
    (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  refine ⟨.inl ⟨(W K m, stack + K), by simp [wrL], ?_⟩, fun j hj e => ?_⟩
  · rw [inRange_iff (by rw [n4]; omega), n4]; omega
  · have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    rw [e, this] at h2
    omega

/-- **`Body` through a walk's writes** in region 0 from the call slot to the caller's words. -/
theorem bodyFW (hpre : Pre K Kn M m) {st : MachineState} (hB : Body K m st) {d' : MachineData} (pc : Int64)
    (hsp : rspOf d' = G m) (hdf : d'.df = st.data.df) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside st.data.dmem d'.dmem (FW m lim)) (hl : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624)
    (hk : Kept st.data.dmem d'.dmem) : Body K m ⟨d', pc⟩ := by
  have g := g16_nat hpre
  obtain ⟨n1, n2, -⟩ := nums hpre
  refine bodyX hB pc hsp hdf hs (fun q ⟨p, hp, h1, h2⟩ => win_q hpre ?_ ?_) hk
  · have := (hl p hp).1; omega
  · have := (hl p hp).2; omega

/-- The frame's words the loop keeps, as region 0's ranges `[lo, hi)`. -/
def prot : List (Nat × Nat) :=
  [(48, 56), (64, 72), (104, 112), (120, 124), (128, 132), (272, 280), (280, 288), (496, 520)]

/-- Ranges of region 0 from the call slot to the caller's words, off `ps`. -/
def offL (ps : List (Nat × Nat)) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 19624) &&
    ps.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

omit [XHostV] [AllocModel] in
theorem offL_spec {ps : List (Nat × Nat)} {lim : List (Nat × Nat × Nat)} (h : offL ps lim = true) :
    ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 ∧ ∀ r ∈ ps, p.2.2 ≤ r.1 ∨ r.2 ≤ p.2.1 := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- An `FW` byte is off a frame range `[o, o + n)` whose region range `[o + 16, o + 16 + n)` it avoids. -/
theorem fw_off (hpre : Pre K Kn M m) {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (hq : FW m lim q)
    (hl : ∀ p ∈ lim, p.2.2 ≤ 19680) {o n : Nat} (hon : o + n ≤ 19608)
    (hoff : ∀ p ∈ lim, p.2.2 ≤ o + 16 ∨ o + 16 + n ≤ p.2.1) : ¬InRange (fa m o) n q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  have g := g16_nat hpre
  obtain ⟨n1, n2, n3, -⟩ := nums hpre
  have f := FvPNode.fa_nat hpre (o := o) (by omega)
  have := hoff p hp
  have := hl p hp
  intro h
  rw [inRange_iff (by rw [f]; omega), f] at h
  omega

/-- An `FW` byte is data memory at the entry, off the registry. -/
theorem fw_data (hpre : Pre K Kn M m) {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (hq : FW m lim q)
    (hl : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624) :
    (m.dmem.get? q).isSome ∧ ∀ j < size, q ≠ base + BitVec.ofNat 64 j := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  have g := g16_nat hpre
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have := hl p hp
  refine ⟨win_data hpre (by rw [n4]; omega), fun j hj e => ?_⟩
  have e' : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
  rw [e, e'] at h1 h2
  omega

omit [XHostV] [AllocModel] in
theorem fa_eq (m : MachineData) (o j : Nat) : G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j = fa m (o + j) := by
  unfold fa; rw [add_ofNat_add]

omit [AllocModel] in
/-- A register a walk keeps. -/
theorem keepR_reg {env : Sym.Env} {S : SState} {d : MachineData} (hm : Match env S d) {rs : List Reg64}
    (h : FvPGOpWalks.keepR S rs = true) {r : Reg64} (hr : r ∈ rs) : d.regs.get64 r = env.regs r :=
  (hm.regs r _ (by simpa using List.all_eq_true.mp h r hr)).trans rfl

omit [XHostV] [AllocModel] in
/-- A frame word of a table. -/
theorem wAt {d : DataMem} {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) {o : Nat} {v : BitVec 64}
    (hp : (o, v) ∈ ws) : word d (fa m o) = v := h _ hp

/-- An `FW` byte is not frame byte `j` of a range of `ps` the ranges avoid. -/
theorem fw_ne (hpre : Pre K Kn M m) {ps : List (Nat × Nat)} {lim : List (Nat × Nat × Nat)} {q : BitVec 64}
    (hq : FW m lim q) (hl : offL ps lim = true) {r : Nat × Nat} (hr : r ∈ ps) {j : Nat} (h1 : r.1 ≤ j + 16)
    (h2 : j + 16 < r.2) (hj : j < 19664) : q ≠ fa m j := by
  obtain ⟨p, hp, a, b⟩ := hq
  have hs := offL_spec hl p hp
  have g := g16_nat hpre
  obtain ⟨n1, n2, -⟩ := nums hpre
  have f := FvPNode.fa_nat hpre hj
  have := hs.2.2 r hr
  intro e
  rw [e, f] at a b
  omega

/-- A word at frame offset `o`, in a range of `ps` the ranges avoid, kept. -/
theorem fw_word (hpre : Pre K Kn M m) {ps : List (Nat × Nat)} {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hs : SameOutside d d' (FW m lim)) (hl : offL ps lim = true) {r : Nat × Nat} (hr : r ∈ ps) {o : Nat}
    (h1 : r.1 ≤ o + 16) (h2 : o + 16 + 8 ≤ r.2) (ho : o + 8 ≤ 19664) : word d' (fa m o) = word d (fa m o) :=
  hs.word fun j hj hq => fw_ne hpre hq hl hr (j := o + j) (by omega) (by omega) (by omega) (FvPNode.fa_add m o j)

/-- A `u32` at frame offset `o`, likewise. -/
theorem fw_wordN (hpre : Pre K Kn M m) {ps : List (Nat × Nat)} {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hs : SameOutside d d' (FW m lim)) (hl : offL ps lim = true) {r : Nat × Nat} (hr : r ∈ ps) {o : Nat}
    (h1 : r.1 ≤ o + 16) (h2 : o + 16 + 4 ≤ r.2) (ho : o + 4 ≤ 19664) :
    wordN d' (fa m o) 4 = wordN d (fa m o) 4 :=
  wordN_congr fun j hj => hs _ fun hq => fw_ne hpre hq hl hr (j := o + j) (by omega) (by omega) (by omega)
    (FvPNode.fa_add m o j)

/-- **`LS` through writes** in region 0 off the loop's words. -/
theorem LS.keep (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {d d' : MachineData} (h : LS m i hd ops rest d) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside d.dmem d'.dmem (FW m lim)) (hl : offL prot lim = true) (hk : Kept d.dmem d'.dmem) :
    LS m i hd ops rest d' := by
  have hl8 : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := fun p hp =>
    ⟨(offL_spec hl p hp).1, (offL_spec hl p hp).2.1⟩
  have m1 : ((48, 56) : Nat × Nat) ∈ prot := by simp [prot]
  have m2 : ((64, 72) : Nat × Nat) ∈ prot := by simp [prot]
  have m3 : ((104, 112) : Nat × Nat) ∈ prot := by simp [prot]
  have m4 : ((120, 124) : Nat × Nat) ∈ prot := by simp [prot]
  have m5 : ((128, 132) : Nat × Nat) ∈ prot := by simp [prot]
  have m6 : ((272, 280) : Nat × Nat) ∈ prot := by simp [prot]
  have m7 : ((280, 288) : Nat × Nat) ∈ prot := by simp [prot]
  have m8 : ((496, 520) : Nat × Nat) ∈ prot := by simp [prot]
  obtain ⟨hw, h112, h104⟩ := h.hd
  have hcap := fw_word hpre hs hl m8 (o := 480) (by decide) (by decide) (by decide)
  have hptr := fw_word hpre hs hl m8 (o := 488) (by decide) (by decide) (by decide)
  have hc : capAt d'.dmem (fa m 480) = capAt d.dmem (fa m 480) := by unfold capAt; rw [hcap]
  have hp : ptrAt d'.dmem (fa m 480) = ptrAt d.dmem (fa m 480) := by
    unfold ptrAt; rw [FvPNode.fa_add]; exact hptr
  refine ⟨h.run, h.lt, ⟨hw.keep hs fun p hp' j hj hq => ?_, ?_, ?_⟩,
    OpsAt.keep h.ops hs (fun j hj hq => ?_) (fun hc0 j hj hq => ?_)
    (congrFun (live_congr fun j hj => hs (base + BitVec.ofNat 64 j) fun hq => (fw_data hpre hq hl8).2 j hj rfl)) hk,
    ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact fw_ne hpre hq hl m1 (j := 32 + j) (by omega) (by omega) (by omega) (fa_eq m 32 j)
    · exact fw_ne hpre hq hl m2 (j := 48 + j) (by omega) (by omega) (by omega) (fa_eq m 48 j)
    · exact fw_ne hpre hq hl m3 (j := 88 + j) (by omega) (by omega) (by omega) (fa_eq m 88 j)
    · exact fw_ne hpre hq hl m6 (j := 256 + j) (by omega) (by omega) (by omega) (fa_eq m 256 j)
    · exact fw_ne hpre hq hl m7 (j := 264 + j) (by omega) (by omega) (by omega) (fa_eq m 264 j)
  · exact (fw_wordN hpre hs hl m5 (o := 112) (by decide) (by decide) (by decide)).trans h112
  · exact (fw_wordN hpre hs hl m4 (o := 104) (by decide) (by decide) (by decide)).trans h104
  · exact fw_ne hpre hq hl m8 (j := 480 + j) (by omega) (by omega) (by omega) (FvPNode.fa_add m 480 j)
  · have := h.fr hc0 j hj
    have hd0 := (fw_data hpre hq hl8).1
    rw [this] at hd0
    cases hd0
  · rw [hc, hp]
    exact h.fr

/-- **The reader through writes** in region 0 off it. -/
theorem RdAt.keep (hpre : Pre K Kn M m) {rest : List UInt8} {d d' : DataMem} (h : RdAt m d rest)
    {lim : List (Nat × Nat × Nat)} (hs : SameOutside d d' (FW m lim)) (hl : offL [(10624, 10640)] lim = true) :
    RdAt m d' rest := by
  have m1 : ((10624, 10640) : Nat × Nat) ∈ [((10624, 10640) : Nat × Nat)] := List.mem_singleton_self _
  refine ⟨h.ws.keep hs fun p hp j hj hq => ?_, h.le, h.sfx⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact fw_ne hpre hq hl m1 (j := 10608 + j) (by omega) (by omega) (by omega) (fa_eq m 10608 j)
  · exact fw_ne hpre hq hl m1 (j := 10616 + j) (by omega) (by omega) (by omega) (fa_eq m 10616 j)

end

end

end X86.Pilot.FvPG
