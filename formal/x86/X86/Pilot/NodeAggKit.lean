module

public import X86.Pilot.NodeAggCuts
public import X86.Cfg.Tac2
public import X86.Pilot.NodeAggFacts

/-!
# `Node::__aggregate_with`: the steps' kit

The frame's numbers (`geo`), region 0 of the walks (`R0`, the stack from `G m - 32` to the stack argument's end,
1424 bytes: `fa m o` is its offset `o + 32`), the raw blocks apart from the stack (`raw_ap`), region 0 mapped at
every cut (`r0_map`), and what every cut keeps carried through a walk writing region 0 below the saves (`body_r0`)
or a callee writing the window (`body_lo`).
-/

namespace X86.Pilot.NodeAggKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts

@[expose] public section

/-- Two ranges of a separated list. -/
theorem sep_ap {l : List (BitVec 64 × Nat)} (h : Sep l) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    l[i].2 ≠ 0 → l[j].2 ≠ 0 → Apart l[i].1 l[i].2 l[j].1 l[j].2 :=
  List.pairwise_iff_getElem.mp h i j (by omega) hj hij

/-- Region 0's base. -/
def R0 (m : MachineData) : BitVec 64 := G m - 32#64

theorem r0_fa (m : MachineData) (o : Nat) : R0 m + BitVec.ofNat 64 (o + 32) = fa m o := by
  unfold R0 fa
  rw [show o + 32 = 32 + o from Nat.add_comm _ _, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem r0_g (m : MachineData) : R0 m + BitVec.ofNat 64 32 = G m := BitVec.sub_add_cancel _ _

theorem nC_eq [XHostV] (m : MachineData) : nC m = nCh m := by
  simp [nC, inOf]

/-! ## The entry's numbers -/

/-- `tzcnt` of `2 ^ d`. -/
theorem tz_pow : ∀ d : Fin 64, UnOp.apply .tzcnt .W64 (BitVec.ofNat 64 (2 ^ d.val)) = BitVec.ofNat 64 d.val := by
  decide +kernel

/-- The count's shifts: `n << 5` and `5 (n << 5)`. -/
theorem shl5 : ∀ n < 17, BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * n) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 (32 * n)) (BinOp.apply .mul .W64 (BitVec.ofNat 64 (32 * n))
      (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (160 * n) := by
  decide +kernel

/-- The count of bytes left, one child fewer. -/
theorem sub160 : ∀ a < 17, 1 ≤ a → BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551456)
    (BitVec.ofNat 64 (160 * a)) = BitVec.ofNat 64 (160 * (a - 1)) := by
  decide +kernel

/-- Byte `o` of region `r` after a walk. -/
theorem byte_walk [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF) {r o sz : Nat}
    {b : BitVec 64} (hb : E.regions[r]? = some (b, sz)) (hle : o + 1 ≤ sz) :
    (d.dmem.get? (b + BitVec.ofNat 64 o)).getD 0 = byteOf ((loadSym S.mem r o 1).eval E) 0 := by
  have h1 := hm.bytesOf hwf hb hle (n := 1)
  have h2 := hm.byteOf_loadSym hwf hb hle (n := 1) (by decide) (t := 0) (by decide)
  simp only [X86.bytesOf, List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    Nat.add_zero] at h1
  rw [BitVec.add_zero] at h1
  rw [h1, h2, Nat.add_zero]

theorem rcx_eq (m : MachineData) : reg m .rcx = BitVec.ofNat 64 (nCh m) := by
  unfold nCh
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem vars_lt [XHostV] (m : MachineData) : vars (inOf m) < 64 := by
  show Nat.log2 (nTbl m) < 64
  by_cases h : nTbl m = 0
  · rw [h]; decide
  · exact (Nat.log2_lt h).mpr (by unfold nTbl; exact BitVec.isLt _)

section
variable [XHostV] [AllocModel] {K Kc : Nat} {F : Fns} {m : MachineData}

theorem nch_le (hpre : Pre K Kc F m) : nCh m ≤ 16 := by
  have := ok_count hpre.ok
  simpa [inOf] using this

theorem rate_ok (hpre : Pre K Kc F m) : 1 ≤ rate m ∧ rate m ≤ 4 := ok_rate hpre.ok

theorem tbl_pow (hpre : Pre K Kc F m) : nTblW m = BitVec.ofNat 64 (2 ^ vars (inOf m)) := by
  have h := hpre.pow2
  unfold nTbl at h
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem tz_vars (hpre : Pre K Kc F m) : UnOp.apply .tzcnt .W64 (nTblW m) = BitVec.ofNat 64 (vars (inOf m)) := by
  rw [tbl_pow hpre]
  exact tz_pow ⟨_, vars_lt m⟩

/-- **The frame's numbers.** -/
theorem geo (hpre : Pre K Kc F m) :
    stack + K ≤ (rspOf m).toNat ∧ 1424 + Kc ≤ K ∧ (rspOf m).toNat + 24 ≤ 18446744073709551616 ∧
    (W K m).toNat = (rspOf m).toNat - (stack + K) ∧ (G m).toNat = (rspOf m).toNat - 1368 ∧
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (R0 m).toNat = (rspOf m).toNat - 1400 ∧
    (rspOf m + 8#64).toNat = (rspOf m).toNat + 8 := by
  have h1 := hpre.stk.sp
  have h2 := hpre.kLo
  have h3 : (rspOf m).toNat + 24 ≤ 18446744073709551616 := hpre.aLt
  have hg : (G m).toNat = (rspOf m).toNat - 1368 := toNat_below (by omega)
  refine ⟨h1, h2, h3, toNat_below h1, hg, toNat_below (by omega), ?_, toNat_add_ofNat _ _ (by omega)⟩
  unfold R0
  rw [toNat_below (by rw [hg]; omega), hg]
  omega

theorem rsp_r0 (hpre : Pre K Kc F m) : rspOf m = R0 m + BitVec.ofNat 64 1400 := by
  obtain ⟨h1, h2, h3, -, -, -, hr, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), hr]
  omega

theorem fa_nat (hpre : Pre K Kc F m) {o : Nat} (ho : o ≤ 1384) : (fa m o).toNat = (G m).toNat + o := by
  obtain ⟨h1, h2, h3, -, hg, -⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega_only [h1, h2, h3, hg, ho])

/-- A raw vector's block does not wrap. -/
theorem raw_nw (hpre : Pre K Kc F m) : ∀ r ∈ rawBlks m, NoWrap r.1 r.2 := by
  have hv : ∀ {v : BitVec 64} {e : Nat}, VecAt m.dmem v e → NoWrap (blkR m.dmem v e).1 (blkR m.dmem v e).2 :=
    fun {v e} h => by
      show NoWrap (ptrAt m.dmem v) (blkAt m.dmem v e)
      unfold blkAt
      by_cases h0 : capAt m.dmem v = 0
      · rw [ite_eq_left h0]; unfold NoWrap; have := (ptrAt m.dmem v).isLt; omega
      · rw [ite_eq_right h0]; exact (h.own h0).2.2.2.1
  intro r hr
  simp only [rawBlks, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact hv hpre.vecs.1
  · exact hv hpre.vecs.2.1

/-- A raw vector's block, apart from the slot, the window and the stack argument. -/
theorem raw_ap (hpre : Pre K Kc F m) : ∀ r ∈ rawBlks m, r.2 ≠ 0 → Apart (outOf m) 232 r.1 r.2 ∧
    Apart (W K m) (stack + K + 8) r.1 r.2 ∧ Apart (rspOf m + 8#64) 16 r.1 r.2 := by
  intro r hr h0
  have hw : stack + K + 8 ≠ 0 := by omega
  simp only [rawBlks, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨sep_ap hpre.wSep (i := 0) (j := 3) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) h0,
      sep_ap hpre.wSep (i := 1) (j := 3) (by decide) (by simp [wrL, rawBlks]) hw h0,
      sep_ap hpre.wSep (i := 2) (j := 3) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) h0⟩
  · exact ⟨sep_ap hpre.wSep (i := 0) (j := 4) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) h0,
      sep_ap hpre.wSep (i := 1) (j := 4) (by decide) (by simp [wrL, rawBlks]) hw h0,
      sep_ap hpre.wSep (i := 2) (j := 4) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) h0⟩

/-- The slot, apart from the window and the stack argument. -/
theorem out_ap (hpre : Pre K Kc F m) : Apart (outOf m) 232 (W K m) (stack + K + 8) ∧
    Apart (outOf m) 232 (rspOf m + 8#64) 16 := by
  have hw : stack + K + 8 ≠ 0 := by omega
  exact ⟨sep_ap hpre.wSep (i := 0) (j := 1) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) hw,
    sep_ap hpre.wSep (i := 0) (j := 2) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) (by simp [wrL])⟩

/-- A read-only range, apart from the slot, the window and the stack argument. -/
theorem ro_ap (hpre : Pre K Kc F m) {r : BitVec 64 × Nat} (hr : r ∈ roL m) (h0 : r.2 ≠ 0) :
    Apart r.1 r.2 (outOf m) 232 ∧ Apart r.1 r.2 (W K m) (stack + K + 8) ∧ Apart r.1 r.2 (rspOf m + 8#64) 16 :=
  ⟨hpre.roSep r hr (outOf m, 232) (by simp [wrL]) h0 (by simp),
    hpre.roSep r hr (W K m, stack + K + 8) (by simp [wrL]) h0 (by simp),
    hpre.roSep r hr (rspOf m + 8#64, 16) (by simp [wrL]) h0 (by simp)⟩

/-- A byte between the window's start and the stack argument's end is in no raw block. -/
theorem stk_not_raw (hpre : Pre K Kc F m) {q : BitVec 64} (h1 : (W K m).toNat ≤ q.toNat)
    (h2 : q.toNat < (rspOf m).toNat + 24) : ¬InAny (rawBlks m) q := by
  obtain ⟨-, -, h3, hw, -, -, -, h8⟩ := geo hpre
  rintro ⟨r, hr, hin⟩
  have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  obtain ⟨-, a1, a2⟩ := raw_ap hpre r hr h0
  have hn := raw_nw hpre r hr
  unfold Apart at a1 a2
  unfold NoWrap at hn
  rw [inRange_iff hn] at hin
  omega

/-- **Region 0 at a cut**: mapped, not wrapping. -/
theorem r0_map (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R0 m) 1424 ∧ NoWrap (R0 m) 1424 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega⟩
  have hq : (R0 m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 1400 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hr]
  refine hk _ ?_
  by_cases hl : i < 1408
  · have e : R0 m + BitVec.ofNat 64 i = W K m + BitVec.ofNat 64 (stack + K - 1400 + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [hq, toNat_add_ofNat _ _ (by omega), hw]
      omega
    rw [e]
    exact hpre.stk.wMap _ (by omega)
  · have e : R0 m + BitVec.ofNat 64 i = rspOf m + 8#64 + BitVec.ofNat 64 (i - 1408) := by
      apply BitVec.eq_of_toNat_eq
      rw [hq, toNat_add_ofNat _ _ (by omega), h8]
      omega
    rw [e]
    exact hpre.aMap.1 _ (by omega)

/-- A byte of region 0 below `SA`'s end is in the window. -/
theorem r0_win (hpre : Pre K Kc F m) {q : BitVec 64} (h1 : (R0 m).toNat ≤ q.toNat)
    (h2 : q.toNat < (R0 m).toNat + 1408) : InAny (wrL K m) q := by
  obtain ⟨h1', h2', h3, hw, -, -, hr, -⟩ := geo hpre
  refine ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
  show InRange (W K m) (stack + K + 8) q
  rw [inRange_iff (by omega)]
  omega

/-- A walk's frame in region 0, as numbers. -/
def InLim (m : MachineData) (lim : List (Nat × Nat × Nat)) (q : BitVec 64) : Prop :=
  ∃ p ∈ lim, (R0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + p.2.2

omit [XHostV] [AllocModel] in
theorem inLim_le {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun p => decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) {q : BitVec 64}
    (h : InLim m lim q) : (R0 m).toNat + lo ≤ q.toNat ∧ q.toNat < (R0 m).toNat + hi := inLim hl h

/-- A window byte is not the registry's. -/
theorem win_reg (hpre : Pre K Kc F m) {q : BitVec 64} (hq : (W K m).toNat ≤ q.toNat)
    (hq' : q.toNat < (rspOf m).toNat + 8) : ∀ i < size, base + BitVec.ofNat 64 i ≠ q := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  have wG := hpre.stk.wG
  have bnw := AllocModel.base_nw
  unfold Apart at wG
  unfold NoWrap at bnw
  intro i hi he
  rw [← he, toNat_add_ofNat _ _ (by omega)] at hq hq'
  omega

/-- **What every cut keeps, through writes in the window below the saves** (a callee's, a walk's), RSP back at `G`.
-/
theorem body_lo (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X)
    (hX : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, -, h3, hw, -, hs, -, h8⟩ := geo hpre
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ?_, hdf.trans hB.df, ?_, hB.ko.trans hk,
    fun q hq => (hf q fun hx => stk_not_raw hpre (hX q hx).1 (by have := (hX q hx).2; omega) hq).trans (hB.raw q hq),
    fun q hq => (live_eq hf (fun i hi hx => win_reg hpre (hX _ hx).1 (by have := (hX _ hx).2; omega) i hi rfl) q).trans
      (hB.lv q hq)⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := (hX _ hx).2
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · rw [hf.word fun i hi hx => by
      have := (hX _ hx).2
      rw [toNat_add_ofNat _ _ (by omega), h8] at this
      omega]
    exact hB.arg
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
    obtain ⟨a, b⟩ := hX q hx
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega

/-- **What every cut keeps, through a walk writing region 0 below the saves.** -/
theorem body_r0 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d'.dmem (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1352)) = true)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, -, hs, hr, -⟩ := geo hpre
  exact body_lo hpre hB hf (fun q h => by have := inLim_le hl h; omega) hk hdf hsp

/-- **What every cut keeps, at the first cut**: the saves written, the walk's writes in the window. -/
theorem body_entry (hpre : Pre K Kc F m) {d' : MachineData} {pc : Int64} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d'.dmem X) (hX : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat)
    (hsv : ∀ p ∈ svWs m, p.1 < 48 → word d'.dmem (SA m + BitVec.ofNat 64 p.1) = p.2)
    (hk : Kept m.dmem d'.dmem) (hdf : d'.df = m.df) (hsp : rspOf d' = G m) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  refine ⟨hsp, fun p hp => ?_, ?_, hdf, hf.mono fun q hq => .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩,
    hk, fun q hq => hf q fun hx => stk_not_raw hpre (hX q hx).1 (by have := (hX q hx).2; omega) hq,
    fun q _ => live_eq hf (fun i hi hx => win_reg hpre (hX _ hx).1 (by have := (hX _ hx).2; omega) i hi rfl) q⟩
  · by_cases h48 : p.1 < 48
    · exact hsv p hp h48
    · have hp' : p = (48, word m.dmem (rspOf m)) := by
        simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp at h48)
      subst hp'
      show word d'.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
      rw [show SA m + BitVec.ofNat 64 48 = rspOf m from BitVec.sub_add_cancel _ _]
      exact keepW hf (by omega) fun q h => .inl (by have := (hX q h).2; omega)
  · exact keepW hf (by rw [h8]; omega) fun q h => .inl (by rw [h8]; have := (hX q h).2; omega)
  · obtain ⟨a, b⟩ := hX q hq
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega

theorem sa_r0 (hpre : Pre K Kc F m) (o : Nat) : SA m + BitVec.ofNat 64 o = R0 m + BitVec.ofNat 64 (1352 + o) := by
  obtain ⟨h1, h2, h3, -, -, hs, hr, -⟩ := geo hpre
  have e : SA m = R0 m + BitVec.ofNat 64 1352 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), hs, hr]
    omega
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The read-only ranges at a cut -/

/-- The writable ranges do not wrap. -/
theorem wr_nw (hpre : Pre K Kc F m) : ∀ w ∈ wrL K m, NoWrap w.1 w.2 := by
  intro w hw
  simp only [wrL, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | hw | rfl
  · exact hpre.oMap.2
  · exact hpre.stk.wNw
  · exact hpre.aMap.2
  · exact raw_nw hpre w (by simpa using hw)
  · exact AllocModel.base_nw

/-- A byte of a range apart from the writable ones is in none of them. -/
theorem not_wr (hpre : Pre K Kc F m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hap : ∀ w ∈ wrL K m, w.2 ≠ 0 → Apart a n w.1 w.2) {i : Nat} (hi : i < n) :
    ¬InAny (wrL K m) (a + BitVec.ofNat 64 i) := by
  rintro ⟨w, hw, hin⟩
  have h0 : w.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  have hA := hap w hw h0
  have hN := wr_nw hpre w hw
  unfold Apart at hA
  unfold NoWrap at hnw hN
  rw [inRange_iff hN, toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **A read-only byte at a cut** is the entry's. -/
theorem ro_same (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {i : Nat} (hi : i < r.2) : st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
  hB.fr _ fun h => h.elim (not_wr hpre (hpre.roMap r hr).2 (fun w hw h0 => hpre.roSep r hr w hw (by omega) h0) hi)
    fun hn => by have := (hpre.roMap r hr).1 i hi; rw [hn] at this; simp at this

/-- A read-only range at a cut: mapped. -/
theorem ro_kept (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) : Mapped st.data.dmem r.1 r.2 := fun i hi => by
  rw [ro_same hpre hB hr hi]; exact (hpre.roMap r hr).1 i hi

/-- A word of child `i` at a cut is the entry's. -/
theorem child_word (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {i : Nat} (hi : i < nCh m) {o : Nat}
    (ho : o + 8 ≤ 160) : word st.data.dmem (chA m i + BitVec.ofNat 64 o) = word m.dmem (chA m i + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    have h := ro_same hpre hB (r := (chP m, 160 * nCh m)) (by simp [roL]) (i := 160 * i + o + j) (by dsimp only; omega)
    dsimp only at h
    rwa [chA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]

/-- Child `i`'s point has `vars` coordinates: the length word at 104. -/
theorem pt_len (hpre : Pre K Kc F m) {i : Nat} (hi : i < nCh m) :
    word m.dmem (chA m i + BitVec.ofNat 64 104) = BitVec.ofNat 64 (vars (inOf m)) := by
  have h := ok_points hpre.ok (childOf m i) (by simp only [inOf, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩)
  simp only [childOf, vecV, elV, List.length_map, List.length_range, lenAt] at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

/-- The slot at a cut: mapped. -/
theorem out_kept (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) : Mapped st.data.dmem (outOf m) 232 :=
  hpre.oMap.1.of_kept hB.ko

/-- Every child's point has `vars` coordinates. -/
theorem pts_all (hpre : Pre K Kc F m) : ∀ j < nC m, (childOf m j).point.length = vars (inOf m) := fun j hj =>
  ok_points hpre.ok (childOf m j) (by
    rw [nC_eq] at hj
    simp only [inOf, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩)

/-- **Frame words, through writes outside `[G + a, G + b)`.** -/
theorem ws_keep (hpre : Pre K Kc F m) {d d' : DataMem} {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a b : Nat}
    (hX : ∀ q, X q → q.toNat < (G m).toNat + a ∨ (G m).toNat + b ≤ q.toNat)
    (hws : ws.all (fun p => decide (a ≤ p.1 ∧ p.1 + 8 ≤ b ∧ p.1 ≤ 1384)) = true) : WordsAt d' (G m) ws := by
  obtain ⟨-, -, h3, -, hg, -⟩ := geo hpre
  refine h.keep hf fun p hp i hi hx => ?_
  have hq := of_decide_eq_true (List.all_eq_true.mp hws p hp)
  have := hX _ hx
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

end

end

end X86.Pilot.NodeAggKit
