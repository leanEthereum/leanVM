module

public import X86.Pilot.PSumElem3
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: an element (64 to 64, 62 or 142)
-/

namespace X86.Pilot.PSumElem

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR InAny)
open X86.Pilot.LayerMulAdd (tV_val)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The sums' end**: the length copy rewritten with the point's length, the rest of `Rd` and `Tr` kept. -/
theorem endRd {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat} {st st' : MachineState}
    (hA : At64 k m g c j st) (hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8))
    (hk : Kept st.data.dmem st'.data.dmem)
    (hw : word st'.data.dmem (B m) = word st.data.dmem (B m + BitVec.ofNat 64 24))
    (hsp : rspOf st'.data = B m) (hdf : st'.data.df = m.df) (h14 : reg st'.data .r14 = BitVec.ofNat 64 (16 * wOf m)) :
    Rd m g st' ∧ Tr m st'.data.dmem (restG m g) (2 * g.pt.length) := by
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hBN : NoWrap (B m) 8 := by unfold NoWrap; rw [hb0]; omega
  have hBS : ∀ q, InRange (B m) 8 q → InRange (Stack m).1 (Stack m).2 q := fun q h => by
    rw [inRange_iff hBN, hb0] at h; rw [stack_iff hpre]; omega
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hl2 : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi h => by
    rw [inRange_iff hBN, hb0, toNat_add_ofNat base i (by omega)] at h; omega
  have o : NewOut m (B m, 8) st.data.dmem st'.data.dmem (vs0 m) (0, 0) := by
    refine afterNew (ol := []) hpre bd.fr bd.ko bd.lv bd.ws (by rw [List.append_nil]; exact hA.rd.mem)
      (fun v hv => List.mem_append_left _ hv) (hf.mono fun q h => .inr (.inl h))
      (fun q h => ⟨0, by decide, Stack m, rfl, hBS q h⟩)
      (fun o ho h => by rw [inRange_iff hBN, fa_nat hpre (by omega), hb0] at h; omega) (fun v hv i hi h => ?_)
      (fun q _ _ _ => hl2 q) (KeptOut.of_kept hk _) (fun i hi => absurd hi (by simp)) (fun h => absurd rfl h)
    have hs := hBS _ h
    simp only [vs0, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact wrT_out hpre (r := (aV m, 24)) (by simp [wrT]) hi hs
    · exact wrT_out hpre (r := (bV m, 24)) (by simp [wrT]) hi hs
    · rw [sV, at_add] at hs; exact ps_out hpre (by omega) hs
    · rw [pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff hBN, fa_nat hpre (by omega), hb0] at h
      omega
  have psK := o.psKeep hpre bd.fr (fun i hi h => ps_out hpre hi (hBS _ h)) (by simp [vs0])
    (hA.rd.mem.vec (sV m) (by simp [vs0]))
  have mem' := memKeep o ⟨(o.vec (sV m) (by simp [vs0])).1, o.mkv⟩ (psK.2.1.trans hA.rd.mem.ground)
    (by rw [psK.2.2]; exact hA.rd.mem.n4)
  have hlp : word st.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 g.pt.length := by
    rw [← hA.rd.ep, vecP_len]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, pV, fa, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨⟨hsp, o.ws, hdf, o.fr, o.ko, o.lv⟩, mem', hA.rd.gk, (o.vec _ (by simp [vs0])).2.1.trans hA.rd.ea,
    (o.vec _ (by simp [vs0])).2.1.trans hA.rd.eb, (o.vec _ (by simp [vs0])).2.1.trans hA.rd.ep, hw.trans hlp,
    by unfold capAt; rw [(o.hdr (pV m) (by simp [vs0])).1]; exact hA.rd.pcap, h14⟩,
    ⟨by rw [(o.hdr (sV m) (by simp [vs0])).2.2]; exact hA.tr.slen, fun r s' h => hA.tr.cont r s' (psK.1 ▸ h)⟩⟩

/-- What every leaf of the element turn reads, as numbers. -/
structure ElN (k : Nat) (m : MachineData) (g : G) (c j : Nat) (st : MachineState) : Prop where
  e96 : (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 112 8 = BitVec.ofNat 64 (nch m g)
  e88 : (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 (88 + 16) 8 =
    BitVec.ofNat 64 (32 * wOf m)
  e40 : (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 (24 + 16) 8 =
    word st.data.dmem (B m + BitVec.ofNat 64 24)
  j16 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r11) = BitVec.ofNat 64 (16 * (j + 1))
  jw : (reg st.data .r14 = BitVec.ofNat 64 (16 * (j + 1))) ↔ j + 1 = wOf m
  c1 : BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c + 1)
  cn : (BitVec.ofNat 64 (c + 1) = BitVec.ofNat 64 (nch m g)) ↔ c + 1 = nch m g
  sp : ∀ st' : MachineState, rspOf st'.data = (Sym.ptr 0 16).eval
      (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec) → rspOf st'.data = B m

theorem elN {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat} {st : MachineState}
    (hA : At64 k m g c j st) : ElN k m g c j st := by
  have bd := hA.rd.bd
  have hw32 := hpre.w32
  have hlt := hA.lt
  have hjlt := hA.jlt
  have hnla : nch m g ≤ lenAt st.data.dmem (aV m) := by
    rw [← vecP_len, hA.rd.ea]; unfold nch
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.div_le_self _ _)
  have hla : lenAt st.data.dmem (aV m) < 2 ^ 64 := by unfold lenAt; exact BitVec.isLt _
  have hE0 : ∀ o, o + 16 + 8 ≤ 232 →
      (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 (o + 16) 8 =
        word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (m := st.data) (vars := fun _ => 0) (ret := (Host.addrOf (k + 64)).toBitVec) (r := 0) rfl
      (r0_ok hpre bd).1 ho).trans (by rw [r0_add])
  refine ⟨(hE0 96 (by decide)).trans hA.w96,
    (hE0 88 (by decide)).trans (bd.ws (88, BitVec.ofNat 64 (32 * wOf m)) (by simp [svWs, rWs])), hE0 24 (by decide),
    by rw [PSumHead.add_ev, hA.r11, ← BitVec.ofNat_add]; congr 1; omega, ?_,
    by rw [PSumHead.add_ev, hA.rax, ← BitVec.ofNat_add], ?_,
    fun st' h => h.trans ((eval_ptr rfl 16).trans (b_r0 m).symm)⟩
  · rw [hA.rd.r14]
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · intro h; rw [← h]
  · constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h; rw [h]

/-- The next element. -/
theorem nextElem {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat}
    {st st' : MachineState} (hA : At64 k m g c j st)
    (hm' : Match (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec) w64.S0 st'.data)
    (hpc' : st'.pc = Host.addrOf (k + 64))
    (h : (!CmpOp.apply .eq .W64 (reg st.data .r14)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r11))) = true) : At64 k m g c (j + 1) st' := by
  have hn := elN hpre hA
  have hwf := el_wf hpre hA (Host.addrOf (k + 64)).toBitVec
  ok_split w64_ok with p0 k0 me0 p1 cu1 ax1 me1 p2 ms2 ww2
  simp only [prods, PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, and_assoc] at p0 k0
  obtain ⟨dx0, cx0, r120, bx0, v70, sp0, r140, r110, -⟩ := p0
  obtain ⟨hax0, hsi0, hdi0, h80, h90⟩ := k0
  obtain ⟨c1, c2, c3, c4⟩ := hA.curs
  rw [hn.j16] at h
  have hne : j + 1 ≠ wOf m := fun e => by
    rw [← hn.jw] at e; simp only [CmpOp.apply, low_W64, e, beq_self_eq_true, Bool.not_true] at h; cases h
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf me0
  have hsp2 := hn.sp st' (hm'.regs .rsp _ sp0)
  have hjlt := hA.jlt
  exact ⟨hpc', hA.rd.congr hd (hsp2.trans hA.rd.bd.rsp.symm) hm'.df (hm'.regs .r14 _ r140), hd ▸ hA.tr, hA.lt,
    by omega, (hm'.regs .rax _ hax0).trans hA.rax, (hm'.regs .r11 _ r110).trans hn.j16,
    ⟨by rw [hd]; exact (hm'.regs .rdi _ hdi0).trans c1, by rw [hd]; exact (hm'.regs .r8 _ h80).trans c2,
      by rw [hd]; exact (hm'.regs .r9 _ h90).trans c3, by rw [hd]; exact (hm'.regs .rsi _ hsi0).trans c4⟩,
    el_acc hA hm' dx0 cx0 r120 bx0, by rw [hd]; exact hA.w96, (hm'.vregs .mm7 _ v70).trans (tV_val _)⟩

/-- The next chunk. -/
theorem nextChunk {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat}
    {st st' : MachineState} (hA : At64 k m g c j st)
    (hm' : Match (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec) w64.S1 st'.data)
    (hpc' : st'.pc = Host.addrOf (k + 62))
    (h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1))
        ((EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 112 8)) = true)
    (h2 : (!CmpOp.apply .eq .W64 (reg st.data .r14)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r11))) = false) : At62 k m g (c + 1) st' := by
  have hn := elN hpre hA
  have hwf := el_wf hpre hA (Host.addrOf (k + 64)).toBitVec
  ok_split w64_ok with p0 k0 me0 p1 cu1 ax1 me1 p2 ms2 ww2
  simp only [prods, curs, Bool.and_eq_true, beq_iff_eq, and_assoc] at p1 cu1
  obtain ⟨dx1, cx1, r121, bx1, v71, sp1, r141, r111, -⟩ := p1
  obtain ⟨di1, r81, r91, si1⟩ := cu1
  obtain ⟨c1, c2, c3, c4⟩ := hA.curs
  rw [hn.c1, hn.e96] at h1
  rw [hn.j16] at h2
  have hne : c + 1 ≠ nch m g := fun e => by
    rw [← hn.cn] at e; simp only [CmpOp.apply, low_W64, e, beq_self_eq_true, Bool.not_true] at h1; cases h1
  have heq : j + 1 = wOf m := by rw [← hn.jw]; simpa [CmpOp.apply, low_W64] using h2
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf me1
  have hsp2 := hn.sp st' (hm'.regs .rsp _ sp1)
  have hlt := hA.lt
  have e : (c + 1) * wOf m = c * wOf m + j + 1 := by rw [Nat.succ_mul]; omega
  have hld : ∀ (q : Reg64) (p : BitVec 64) (x x' : Nat), x' = x + 32 * wOf m → reg st.data q = p + BitVec.ofNat 64 x →
      w64.S1.reg q = some (.bin .add .W64 (.load 0 104 8) (.reg q)) →
      reg st'.data q = p + BitVec.ofNat 64 x' := fun q p x x' hx hq hs => by
    refine (hm'.regs q _ hs).trans ?_
    show BinOp.apply .add .W64 ((EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 (88 + 16) 8)
      (reg st.data q) = _
    rw [PSumHead.add_ev, hn.e88, hq, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, ← hx]
  exact ⟨hpc', hA.rd.congr hd (hsp2.trans hA.rd.bd.rsp.symm) hm'.df (hm'.regs .r14 _ r141),
    hd ▸ hA.tr, by omega, (hm'.regs .rax _ ax1).trans hn.c1,
    ⟨by rw [hd]; exact hld _ _ _ _ (by rw [Nat.mul_succ]; omega) c1 di1,
      by rw [hd]; exact hld _ _ _ _ (by rw [Nat.mul_succ]; omega) c2 r81,
      by rw [hd]; exact hld _ _ _ _ (by rw [Nat.mul_succ]; omega) c3 r91,
      by rw [hd]; exact hld _ _ _ _ (by rw [Nat.mul_succ]; omega) c4 si1⟩,
    by rw [e]; exact el_acc hA hm' dx1 cx1 r121 bx1, by rw [hd]; exact hA.w96,
    (hm'.vregs .mm7 _ v71).trans (tV_val _)⟩

/-- The sums' end. -/
theorem sumsEnd {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {c j : Nat}
    {st st' : MachineState} (hA : At64 k m g c j st)
    (hm' : Match (EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec) w64.S2 st'.data)
    (hpc' : st'.pc = Host.addrOf (k + 142))
    (h1 : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 1))
        ((EL m st (ix (wOf m) c j) (Host.addrOf (k + 64)).toBitVec).load 0 112 8)) = false)
    (h2 : (!CmpOp.apply .eq .W64 (reg st.data .r14)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r11))) = false) : At142 k m g st' := by
  have hn := elN hpre hA
  have hwf := el_wf hpre hA (Host.addrOf (k + 64)).toBitVec
  have bd := hA.rd.bd
  ok_split w64_ok with p0 k0 me0 p1 cu1 ax1 me1 p2 ms2 ww2
  simp only [prods, Bool.and_eq_true, beq_iff_eq, and_assoc] at p2
  obtain ⟨dx2, cx2, r122, bx2, -, sp2, r142, -, rg2⟩ := p2
  rw [hn.c1, hn.e96] at h1
  rw [hn.j16] at h2
  have hceq : c + 1 = nch m g := by rw [← hn.cn]; simpa [CmpOp.apply, low_W64] using h1
  have heq : j + 1 = wOf m := by rw [← hn.jw]; simpa [CmpOp.apply, low_W64] using h2
  have hf2 : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) :=
    (hm'.sameOutside_range hwf ww2 (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl
      ((r0_ok hpre bd).2.mono (by decide)) (by simp [List.all_cons])).mono fun q hq => by
      rwa [show r0 m + BitVec.ofNat 64 16 = B m by rw [b_r0]] at hq
  have hw : word st'.data.dmem (B m) = word st.data.dmem (B m + BitVec.ofNat 64 24) := by
    have h := Sym.Match.word hm' hwf (r := 0) (sz := 232) (o := 16) (by rw [rg2]; rfl) rfl (by decide)
    rw [ms2, show r0 m + BitVec.ofNat 64 16 = B m by rw [b_r0]] at h
    exact h.trans hn.e40
  obtain ⟨hrd, htr⟩ := endRd hpre hA hf2 (hm'.kept hwf) hw (hn.sp st' (hm'.regs .rsp _ sp2)) (hm'.df.trans bd.df)
    ((hm'.regs .r14 _ r142).trans hA.rd.r14)
  have e : nch m g * wOf m = c * wOf m + j + 1 := by rw [← hceq, Nat.succ_mul]; omega
  refine ⟨hpc', hrd, htr, ?_⟩
  rw [← psums_all, e]
  exact el_acc hA hm' dx2 cx2 r122 bx2

/-- **An element.** -/
theorem elemOk {k : Nat} (hp : Placed code k) : ElemOk k := by
  intro m g c j st hpre hA
  refine walk_then hp w64 (el_wf hpre hA _) (by walk_ret) hA.pc (el_match hpre hA _)
    ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl (nextElem hpre hA hm' hpc' hc'.1)),
      fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inl (nextChunk hpre hA hm' hpc' hc'.1 hc'.2.1))),
      fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inr (.inr (sumsEnd hpre hA hm' hpc' hc'.1 hc'.2.1))), trivial⟩

end

end

end X86.Pilot.PSumElem
