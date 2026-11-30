module

public import X86.Pilot.NodeAggSortEnd2
import all X86.Pilot.NodeAggWalksSort
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: no raw leanXMSS claim (257 to 273)

The raw header's words at a cut (`rx_word`), `64 nX` as the code computes it (`shl6`, `z_iff`), the frame writes of
the walks to 273 (`safe_lim`, `live_lim`, `w32_keep`); `from257`: with `nX = 0`, walk `wT257` (the empty vector, the
words at 48 and 80) to `reserve`'s call, then 273.
-/

namespace X86.Pilot.NodeAggSortEnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggWalks
open X86.Code.F.Node_aggregate_with

@[expose] public section

theorem shl6 (x : BitVec 64) (hx : x.toNat < 2 ^ 57) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, sc6, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem z_iff (n : Nat) (hn : 64 * n < 2 ^ 63) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 (64 * n)) (BitVec.ofNat 64 0) = decide (n = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] in
theorem m174_of {j : Nat} {d : MachineData} (h : L174 m j d) : M174 m d.dmem := ⟨h.ws, h.ne, h.da, h.ls, h.blk⟩

/-- A word of the raw leanXMSS header at a cut is the entry's. -/
theorem rx_word (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {o : Nat} (ho : o + 8 ≤ 24) :
    word st.data.dmem (rxH m + BitVec.ofNat 64 o) = word m.dmem (rxH m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    have h := ro_same hpre hB (r := (rxH m, 24)) (by simp [roL]) (i := o + j) (by dsimp only; omega)
    dsimp only at h
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rx_n (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) :
    word st.data.dmem (rxH m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nRx m) := by
  rw [rx_word hpre hB (by omega)]
  unfold nRx PushKit.lenAt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem rx_p (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) :
    word st.data.dmem (rxH m + BitVec.ofNat 64 8) = PushKit.ptrAt m.dmem (rxH m) :=
  rx_word hpre hB (by omega)

/-- The frame a walk to 273 writes is safe. -/
theorem safe_lim (hpre : Pre K Kc F m) {d : DataMem} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => (decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 32)) || (decide (64 ≤ p.2.1) &&
      decide (p.2.2 ≤ 72)) || (decide (80 ≤ p.2.1) && decide (p.2.2 ≤ 88)) || (decide (112 ≤ p.2.1) &&
      decide (p.2.2 ≤ 120)) || (decide (960 ≤ p.2.1) && decide (p.2.2 ≤ 1408))) = true) :
    Safe m d (InLim m lim) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro q hx
  obtain ⟨p, hp, a, b⟩ := hx
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
  unfold OkW
  omega

theorem live_lim (hpre : Pre K Kc F m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d' (InLim m lim)) (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) :
    ∀ q, live d' q = live d q := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  exact live_eq hf fun i hi hx =>
    win_reg hpre (by have := (inLim_le hl hx).1; omega) (by have := (inLim_le hl hx).2; omega) i hi rfl

theorem w32_keep (hpre : Pre K Kc F m) {d d' : DataMem} (hf : SameOutside d d' (InLim m limR))
    (h : word d (fa m 32) = rxH m) : word d' (fa m 32) = rxH m := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  refine (keepW hf (by rw [fa_nat hpre (by omega)]; omega) fun q hx => ?_).trans h
  obtain ⟨p, hp, a, b⟩ := hx
  simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [fa_nat hpre (by omega)]
  rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only at a b; omega)

/-- **No raw leanXMSS claim** (257): walk `wT257` (the vector `{0, 1, 0}`), `reserve`, to 273. -/
theorem from257 (hp : Placed code k) (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 257)) (hB : Body K m st)
    (hs : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) (hM : M174 m st.data.dmem)
    (w32 : word st.data.dmem (fa m 32) = rxH m) (hn0 : nRx m = 0)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (nRx m))
    (h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)) (h13 : st.data.regs.get64 .r13 = outOf m)
    (h14 : st.data.regs.get64 .r14 = rsH m) (h15 : st.data.regs.get64 .r15 = PushKit.ptrAt m.dmem (rxH m)) :
    Eventually stepX (At k K m 273 (IResX m)) st := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hB.ko
  have hal := hpre.al
  let E := Env.ofMachine st.data [(R0 m, 1424)] (fun _ => 0) (Host.addrOf (k + 273)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match E T257 st.data := by match_with using [T257] [hrsp] [hr, hal, h1, h2]
  ok_split wT257_ok with k0 ax0 bx0 cx0 si0 di0 sp0 r130 r140 l24 l976 l968 l960 l80 l112 ww0 rg0
  walk_open hp wT257 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (InLim m limR) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hw1 : ∀ o, o + 40 ≤ 1424 → word st1.data.dmem (fa m o) = (loadSym wT257.S0.mem 0 (o + 32) 8).eval E :=
    fun o ho => by
      rw [← r0_fa m o]
      exact hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega)
  refine after_reserve hc hpre (toRes hpre hB hs hM hf (hm1.kept hwf) ((reg_of hm1 sp0).trans (eval_ptr rfl 24))
    hm1.df ((reg_of hm1 di0).trans ((eval_ptr rfl 960).trans (r0_fa m 928))) ((reg_of hm1 si0).trans hdx)
    ((reg_of hm1 bx0).trans hdx) ((reg_all hm1 k0 (q := .r12) (by simp)).trans h12) (by rw [reg_of hm1 r130]; rfl)
    ((reg_of hm1 r140).trans ((eval_ptr rfl 960).trans (r0_fa m 928)))
    ((reg_all hm1 k0 (q := .r15) (by simp)).trans h15) (q := 1)
    (by rw [hw1 928 (by omega), l960, hn0]; rfl) (by rw [hw1 936 (by omega), l968]; rfl)
    (by rw [hw1 944 (by omega), l976]; rfl) (w32_keep hpre hf w32) (by rw [hw1 48 (by omega), l80]; exact h14)
    (by rw [hw1 80 (by omega), l112]; exact h13) (fun h => absurd hn0 h) (fun h => absurd hn0 h)) hpc1

end

end

end X86.Pilot.NodeAggSortEnd
