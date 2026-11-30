module

public import X86.Pilot.ADRows3
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the low `eq` table as scalars (349 to 356)

`from_iter` of the table's 1024 elements (`to_scalar` keeps the bytes) into frame offset 208: `B356`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`from_iter` of an extra block's first `L` bytes** (a vector's elements) into the frame at `o`. -/
theorem fi_pre (hpre : Pre K Kc m) {d : MachineData} (hwin : Mapped d.dmem (W K m) (stack + K + 8))
    (hdf : d.df = false) (hsp : rspOf d = R0 m) {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d.dmem hs ex) {x : BitVec 64 × Nat} (hx : x ∈ ex) (hxM : Mapped d.dmem x.1 x.2)
    (hxB : Apart x.1 x.2 base size) {L : Nat} (hL : L ≤ x.2) (hL0 : L ≠ 0)
    (hL63 : L < 2 ^ 63) (hL16 : L % 16 = 0) (hend : x.1.toNat + L < 2 ^ 64) {o : Nat} (ho : o + 24 ≤ 1000)
    (hdi : reg d .rdi = fa m o)
    (hsi : reg d .rsi = x.1) (hdx : reg d .rdx = x.1 + BitVec.ofNat 64 L) : FromIter4.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := o) (n := 24) ho
  have hW : (FromIter4.W d).toNat = (R0 m).toNat - (stack + 296) := by
    unfold FromIter4.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have g := hpre.stk.wG
  unfold Apart at g
  have aXW := ex_fix hH hx (r := (W K m, stack + K + 8)) (by simp [fixL]) (by omega) (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aXW
  unfold Apart at aXW hxB
  have hlen : FromIter4.lenOf d = L := by
    unfold FromIter4.lenOf; rw [hdx, hsi, BitVec.add_comm x.1, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsrc : FromIter4.srcOf d = x.1 := hsi
  have hO : FromIter4.outOf d = fa m o := hdi
  have e1 : (W K m).toNat ≤ (FromIter4.W d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (FromIter4.W d).toNat + (stack + 304) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre hwin e1 e2
  refine ⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], by rw [hsp]; exact hal, hWp.1, hWp.2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf⟩ <;> simp -failIfUnchanged only [hlen, hsrc, hO]
  · unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g]
  · rw [hdx, toNat_add_ofNat _ _ hend]; omega
  · exact hL63
  · exact hL16
  · exact fun i hi => hxM i (by omega)
  · unfold Apart; omega_only [aXW, hW, hw4, hw, h1, h2, h3, h4, hr0, hL]
  · unfold Apart; omega_only [hxB, hL]
  · unfold Apart; omega_only [aXW, f0, f1, f2, hw, hL]
  · exact (win_part hpre hwin f1 f2).1
  · exact (win_part hpre hwin f1 f2).2
  · unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]

/-- **The low `eq` table as scalars** (356): the table still an extra block, its copy at 208. -/
structure B356 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 356)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs3 m ++ [fa m 128] ++ [fa m 208]) [blkR st.data.dmem (fa m 256) 16]
  tv : VecAt st.data.dmem (fa m 256) 16
  tl : lenAt st.data.dmem (fa m 256) = 1024
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 256
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256)

omit [XHost] [AllocModel] in
/-- The headers before the low `eq` copy, apart from it. -/
theorem hs4_208 : ∀ v ∈ hs3 m ++ [fa m 128], v = sv m ∨ ∃ o', v = fa m o' ∧ o' + 24 ≤ 488 ∧
    (o' + 24 ≤ 208 ∨ 208 + 24 ≤ o') := fun v hv => by
  simp only [hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide⟩

/-- **The vectors through a walk writing the return slot.** -/
theorem walk_vecs (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) (hhs : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256)
    (hf : SameOutside d d' (InLim m [(0, 0, 8)])) : ∀ v ∈ hs, vecV d' v = vecV d v := fun v hv => by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  refine vecV_keep hf (fun i hi hx => ?_) fun i hi hx => ?_
  · have := hlim _ hx
    rcases hhs v hv with rfl | ⟨o, rfl, ho⟩
    · have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      have hvn := hpre.sNw
      unfold Apart at aSW
      unfold NoWrap at hvn
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
    · rw [faI_nat hpre (by omega)] at this; omega
  · obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
    have := hlim _ hx
    omega

/-- The table's block ends below the top of the address space: `from_iter`'s contract reads the slice's end pointer
as a number above its start (`FromIter4.Pre.le`), which fails only for a block of exactly 1024 elements ending at
`2^64`. -/
def EndBelow (k K Kc : Nat) : Prop :=
  ∀ m n st, Pre K Kc m → B349 k K m n st → (ptrAt st.data.dmem (fa m 256)).toNat + 16384 < 2 ^ 64

/-- **The copy** (349 to 356): the walk, `from_iter`. -/
theorem step349 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B349 k K m n st) (hEB : (ptrAt st.data.dmem (fa m 256)).toNat + 16384 < 2 ^ 64) :
    Eventually stepX (B356 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 356)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 264 := hA.r14.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 112 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S349 st.data := by match_with using [S349] [hrsp, hbx, h13, h14] []
  ok_split w349_ok with k0 bx0 dx0 si0 di0 sp0 r130 r140 ra0 ww0 rg0
  walk_open hp w349 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 208 := (reg_of hm1 di0).trans ((eval_ptr rfl 216).trans (r0_fa m rfl))
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.rc.bd.ko.trans hk1
  -- The table's header and block.
  have hfw : ∀ o, o + 8 ≤ 1000 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    hf1.word fun i hi hx => by have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have hl272 : E.load 0 272 8 = ptrAt st.data.dmem (fa m 256) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 264) rfl]; unfold ptrAt; rw [fa_off]
  have hl280 : E.load 0 280 8 = BitVec.ofNat 64 1024 := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 272) rfl]
    have := hA.tl
    unfold lenAt at this
    rw [fa_off] at this
    exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  have hsi1 : reg st1.data .rsi = ptrAt st.data.dmem (fa m 256) := (reg_of hm1 si0).trans hl272
  have hdx1 : reg st1.data .rdx = ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 16384 := by
    refine (reg_of hm1 dx0).trans ?_
    show BinOp.apply .add .W64 (E.load 0 272 8) (BinOp.apply .shl .W64 (E.load 0 280 8) (BitVec.ofNat 64 4)) = _
    have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 1024) (BitVec.ofNat 64 4) = BitVec.ofNat 64 16384 := by
      decide
    rw [hl272, hl280, hsh]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hTV := hA.tv
  have hcap0 : capAt st.data.dmem (fa m 256) ≠ 0 := by have := hTV.le; rw [hA.tl] at this; omega
  obtain ⟨-, -, hbM, hbN, hbB, -⟩ := hTV.own hcap0
  have hblk : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) :=
    by unfold blkR blkAt; rw [ite_eq_right hcap0]
  have hcl := hTV.le
  rw [hA.tl] at hcl
  have hH1 : Heap K m st1.data.dmem (hs3 m ++ [fa m 128]) [blkR st.data.dmem (fa m 256) 16] :=
    heap_lo hpre hA.hp hf1 (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩)
      (fun v hv i hi hx => by
        have := hlim _ hx
        rcases hs4_hdr v hv with rfl | ⟨o, rfl, ho⟩
        · have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
            (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
          have hvn := hpre.sNw
          unfold Apart at aSW
          unfold NoWrap at hvn
          rw [toNat_add_ofNat _ _ (by omega)] at this
          omega
        · rw [faI_nat hpre (by omega)] at this; omega) hk1
  have hxin : blkR st.data.dmem (fa m 256) 16 ∈ [blkR st.data.dmem (fa m 256) 16] := List.mem_singleton_self _
  have hexb : ∀ i < capAt st.data.dmem (fa m 256) * 16, st1.data.dmem.get? (ptrAt st.data.dmem (fa m 256) +
      BitVec.ofNat 64 i) = st.data.dmem.get? (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 i) := fun i hi =>
    hf1 _ fun hx => by
      have := hlim _ hx
      have hok := ex_ok hpre hA.hp hxin (by rw [hblk]; exact hbN) (i := i) (by rw [hblk]; exact hi)
      rw [hblk] at hok
      dsimp only at hok
      obtain ⟨-, hout⟩ := hok
      omega
  have hxM1 : Mapped st1.data.dmem (ptrAt st.data.dmem (fa m 256)) (capAt st.data.dmem (fa m 256) * 16) :=
    fun i hi => by rw [hexb i hi]; exact hbM i hi
  refine call_leaf hpc1 hc.fi (fi_pre hpre (win_map hpre hko1) (by rw [hm1.df]; exact hA.rc.bd.df.trans hpre.df)
    hsp1 hH1 hxin (by rw [hblk]; exact hxM1) (by rw [hblk]; exact hbB) (L := 16384)
    (by rw [hblk]; dsimp only; omega) (by decide) (by decide) (by decide) (by rw [hblk]; exact hEB) (o := 208)
    (by decide) hdi1 (by
      rw [hblk]; exact hsi1) (by rw [hblk]; exact hdx1)) fun st2 hpc2 hsp2 hq => .done _ ?_
  have hP1 := fi_pre hpre (win_map hpre hko1) (by rw [hm1.df]; exact hA.rc.bd.df.trans hpre.df)
    hsp1 hH1 hxin (by rw [hblk]; exact hxM1) (by rw [hblk]; exact hbB) (L := 16384)
    (by rw [hblk]; dsimp only; omega) (by decide) (by decide) (by decide) (by rw [hblk]; exact hEB) (o := 208)
    (by decide) hdi1 (by
      rw [hblk]; exact hsi1) (by rw [hblk]; exact hdx1)
  have hlen1 : FromIter4.lenOf st1.data = 16384 := by
    unfold FromIter4.lenOf; rw [hdx1, hsi1, BitVec.add_comm (ptrAt _ _), BitVec.add_sub_cancel]; rfl
  obtain ⟨hB2, hH2, hlen2, hmv, hvk, hexk, hfrk, hcs2, -⟩ := fi_gen hpre hA.rc.bd (o := 208) (by decide)
    (hs := hs3 m ++ [fa m 128]) hs4_208 hH1 (fun r hr h0 => by
      rw [List.mem_singleton] at hr; subst hr; rw [hblk]; exact ⟨hxM1, hbN⟩) hf1 hk1 hm1.df hsp1 hdi1 hP1
    (by rw [hlen1]; decide) hsp2 hq
  have hcnt : FromIter4.cntOf st1.data = 1024 := by unfold FromIter4.cntOf; rw [hlen1]
  rw [hcnt] at hlen2 hmv
  have hv1 := walk_vecs hpre hA.hp hs4_hdr hf1
  -- The frame's words outside the copy's header.
  have hw2 : ∀ o, o + 8 ≤ 1000 → (o + 8 ≤ 208 ∨ 232 ≤ o) → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho ho' => (word_congr fun j hj => hfrk _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)).trans (hfw o ho)
  have hp2 : ptrAt st2.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
    unfold ptrAt; rw [fa_off]; exact hw2 264 (by decide) (by decide)
  have hc2 : capAt st2.data.dmem (fa m 256) = capAt st.data.dmem (fa m 256) := by
    unfold capAt; rw [hw2 256 (by decide) (by decide)]
  have hl2 : lenAt st2.data.dmem (fa m 256) = lenAt st.data.dmem (fa m 256) := by
    unfold lenAt; rw [fa_off, hw2 (256 + 16) (by decide) (by decide)]
  have hb2 : blkR st2.data.dmem (fa m 256) 16 = blkR st.data.dmem (fa m 256) 16 := by
    unfold blkR blkAt; rw [hp2, hc2]
  have hlv2 : live st2.data.dmem (ptrAt st.data.dmem (fa m 256)) = live st.data.dmem (ptrAt st.data.dmem (fa m 256)) :=
    by
    have a := hH2.exLive _ hxin (by rw [hblk]; dsimp only; omega)
    have b := hA.hp.exLive _ hxin (by rw [hblk]; dsimp only; omega)
    rw [hblk] at a b
    rw [a, b]
  have hTV2 : VecAt st2.data.dmem (fa m 256) 16 := by
    refine (vec_keep hTV (fun o ho => ?_) (fun _ => hlv2) (hk1.trans hq.2.2.2.2.2.2.1)).1
    rw [fa_off]; exact hw2 (256 + o) (by omega) (by omega)
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2
    (fun v hv => (hvk v (List.mem_append_left _ hv)).trans (hv1 v (List.mem_append_left _ hv))) fun q hq => by
      unfold InFr at hq
      rw [hfrk q (by omega) (by omega) (by omega)]
      exact hf1 q fun hx => by have := hlim q hx; omega
  have hm128 : fa m 128 ∈ hs3 m ++ [fa m 128] := List.mem_append_right _ (List.mem_singleton_self _)
  refine ⟨hpc2, hrc, by rw [hb2]; exact hH2, hTV2, by rw [hl2]; exact hA.tl, ?_,
    (hvk _ hm128).trans ((hv1 _ hm128).trans hA.rw), ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : elV st2.data.dmem (ptrAt st2.data.dmem (fa m 208)) 1024 =
        elV st1.data.dmem (ptrAt st.data.dmem (fa m 256)) 1024 :=
      List.map_congr_left fun t ht => by
        rw [List.mem_range] at ht
        rw [hmv t ht]
        show word128 st1.data.dmem (reg st1.data .rsi + _) = _
        rw [hsi1]
    have e2 : elV st1.data.dmem (ptrAt st.data.dmem (fa m 256)) 1024 =
        elV st.data.dmem (ptrAt st.data.dmem (fa m 256)) 1024 :=
      List.map_congr_left fun t ht => word128_congr fun j hj => by
        rw [List.mem_range] at ht
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hexb _ (by omega)
    show elV st2.data.dmem (ptrAt st2.data.dmem (fa m 208)) (lenAt st2.data.dmem (fa m 208)) = _
    rw [hlen2, e1, e2, ← hA.tl, ← hA.tq]
    rfl
  · exact (hcs2 .rbp rfl).trans ((reg_all hm1 k0 (by simp)).trans hA.rbp)
  · exact (hcs2 .r12 rfl).trans ((reg_all hm1 k0 (by simp)).trans hA.r12)
  · exact (hcs2 .r13 rfl).trans ((reg_of hm1 r130).trans ((eval_ptr rfl 112).trans (r0_fa m rfl)))
  · exact (hcs2 .r14 rfl).trans ((reg_of hm1 r140).trans ((eval_ptr rfl 264).trans (r0_fa m rfl)))
  · exact (hcs2 .rbx rfl).trans ((reg_of hm1 bx0).trans (hl272.trans hp2.symm))

end

end

end X86.Pilot.ADRows
