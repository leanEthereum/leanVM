module

public import X86.Pilot.OSWStep78
public import X86.Code.F.Field_mul_34eb0621
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: the inner head

`step100`: walk `v100` (the hoisted bound checks refuted) to `field::mul(segments[segment], weights[j])`, its
contract, `A110`: the product in RDX:RAX.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.OSWWalks X86.Pilot.OSWWalksL X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

def mulL : Label := X86.Code.F.Field_mul_34eb0621.sym

/-- The loop's words live from 16. -/
theorem lwl_ge (m : MachineData) (blk : BitVec 64) (s : Nat) :
    (lw78 m blk ++ lw100 m s).all (fun p => decide (16 ≤ p.1) && decide (p.1 + 8 ≤ 152)) = true := rfl

section
variable [XHostV] [AllocModel]

/-- **The inner head**: walk `v100` to `field::mul`, its contract, `A110`. -/
theorem step100 {k D : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) FieldMul.Pre FieldMul.Post)
    {m : MachineData} (hpre : Pre D m) {blk p : BitVec 64} {s j : Nat} {st : MachineState}
    (hH : H100 k D m blk p s j st) : Eventually stepX (A110 k D m blk p s j) st := by
  have hs := hpre.stk
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have h := hH.h
  have hM := h.mem
  have hk0 : Kept m.dmem st.data.dmem := hM.cf.kept
  have hBm : Mapped st.data.dmem (B m) 152 ∧ NoWrap (B m) 152 := win_part hs hk0
    (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])
  have hBm0 : Mapped m.dmem (B m) 152 := (win_part hs (Kept.refl _) (b := B m) (n := 152)
    (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])).1
  have hlt := h.lt
  have hjl := h.jl
  have hcE := hpre.cE
  have hn58 := hpre.n58
  have hsn : s < 2 ^ nE m := by omega_only [hlt, hcE]
  have hbN := hM.bF.1
  have hwN := hpre.wN
  unfold NoWrap at hbN hwN
  have hb1 : (blk + BitVec.ofNat 64 (16 * s)).toNat = blk.toNat + 16 * s :=
    toNat_add_ofNat _ _ (by omega_only [hbN, hsn])
  have hw1 : (wP m + BitVec.ofNat 64 (16 * j)).toNat = (wP m).toNat + 16 * j :=
    toNat_add_ofNat _ _ (by omega_only [hwN, hjl])
  have r1 : Mapped st.data.dmem (blk + BitVec.ofNat 64 (16 * s)) 16 ∧ NoWrap (blk + BitVec.ofNat 64 (16 * s)) 16 :=
    ⟨hM.bF.2.2.1.shift (by omega_only [hsn]), hM.bF.1.shift (by omega_only [hsn]) (by decide)⟩
  have r2 : Mapped st.data.dmem (wP m + BitVec.ofNat 64 (16 * j)) 16 ∧ NoWrap (wP m + BitVec.ofNat 64 (16 * j)) 16 :=
    ⟨(hpre.wM.of_kept hk0).shift (by omega_only [hjl]), hpre.wN.shift (by omega_only [hjl]) (by decide)⟩
  have hE0 : 0 < 16 * 2 ^ nE m := by have := Nat.one_le_two_pow (n := nE m); omega
  have aB1 : Apart blk (16 * 2 ^ nE m) (B m) 152 := AllocZeroed.fresh_apart hM.bF hE0 hBm0 (by decide) hBm.2
  have a1w : Apart blk (16 * 2 ^ nE m) (wP m) 25600 := AllocZeroed.fresh_apart hM.bF hE0 hpre.wM (by decide) hpre.wN
  have aW := hpre.wW
  unfold Apart at aB1 a1w aW
  let E := Env.ofMachine st.data [(B m, 152), (blk + BitVec.ofNat 64 (16 * s), 16),
    (wP m + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) (Host.addrOf (k + 110)).toBitVec
  have hwf : E.WF := by
    env_with [hBm, r1, r2] [hB, hW, hsp0, hr8, e, hb1, hw1, aB1, aW, a1w, hbN, hwN, hsn, hjl]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 8 := h.rsp
  have hm : Match E T100 st.data := by
    match_with using [T100] [hrsp] []
    all_goals first
      | (show st.data.regs.get64 .rbp = (Sym.ptr 1 0).eval E; rw [h.rbp]; exact (ptr0 rfl).symm)
      | (show (Sym.bin .add .W64 (.reg .r12) (.reg .rbx)).eval E = (Sym.ptr 2 8).eval E
         refine Eq.trans ?_ (eval_ptr (env := E) rfl 8).symm
         show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (st.data.regs.get64 .rbx) = _
         rw [h.r12, h.rbx]
         simp only [BinOp.apply, low_W64, ext_W64]
         rw [BitVec.add_assoc, ← BitVec.ofNat_add])
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 (wL m) := (load_eq (r := 0) rfl hBm.1 (by decide)).trans
    (h.lw (16, BitVec.ofNat 64 (wL m)) (by simp [lw78]))
  have h13 : E.regs .r13 = BitVec.ofNat 64 1599 := h.r13
  have h15 : E.regs .r15 = BitVec.ofNat 64 (L m - c16 m s) := h.r15
  have hsz := hpre.sz
  have hL : L m ≤ 2 ^ 46 := by
    have := log_le hpre.s40
    have : 2 ^ slotLog m ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) this
    unfold L
    omega
  have hcs : c16 m s + 1600 ≤ L m := by simp only [c16]; omega_only [hsz, hlt]
  have hw16 := hpre.w16
  ok_split v100_call with cdi csi cdx ccx csp ckp cret cww crg
  walk_open hp v100 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .eq .W64 (E.load 0 16 8) (E.regs .r13) = true at hc
    rw [hl16, h13, eqN64 (a := wL m) (BitVec.isLt _) (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    omega_only [hc, hw16]
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .eq .W64 (E.regs .r15) (E.regs .r13) = true at hc
    rw [h15, h13, eqN64 (by omega_only [hL]) (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    omega_only [hc, hcs]
  · have hcf1 : CallFrame m (B m) (ws m ++ lwA m blk) st1.data :=
      hM.cf.walk hm1 hwf cww (r := 0) (sz := 152) rfl rfl fun q hq hne => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact absurd rfl hne
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf cww (r := 0) (sz := 152) (lo := 0) (hi := 8) rfl (hBm.2.mono (by decide))
        (by decide)
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 csp).trans (ptr0 rfl)
    have hk1 : Kept m.dmem st1.data.dmem := hcf1.kept
    have htb := hpre.tm
    have hP : FieldMul.Pre st1.data := by
      refine ⟨htb.map.of_kept hk1, htb.nw, by rw [show (2 : Nat) ^ 4 = 16 from rfl]; exact htb.al, ?_, ?_, ?_⟩
      · rw [hsp1]; exact (hBm.1.mono (by decide)).of_kept (hm1.kept hwf)
      · rw [hsp1]; exact hBm.2.mono (by decide)
      · rw [hsp1]; exact win_apart hs htb.win (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])
    refine CallFrame.step hcf1 hpc1 hmul hP (X := fun _ => False)
      (fun d' hq => ⟨SameOutside.of_eq hq.2.2.1 _, hq.2.2.2⟩) (fun _ _ _ _ h => h)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    obtain ⟨hax, hdx2, hd2, -⟩ := hq
    have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) := by
      rw [hd2]; exact hf1
    have hdf2 : st2.data.df = st.data.df := hcf2.df.trans hM.cf.df.symm
    have hk2 : Kept st.data.dmem st2.data.dmem := by rw [hd2]; exact hm1.kept hwf
    have hT : TblAt st2.data.dmem p (valB m (c16 m s + j)) (L m) := tbl_keep hM.pT hM.pF.1 hf2 fun a ha hin =>
      RustAlloc.not_fresh hM.pF (win_some hs (fr_win hs (by decide) ha)) hin
    have hM2 := Mem.upd hpre hM (lo := 0) (hi := 8) (.inl (Nat.le_refl _)) hf2 (fun q h => .inl h) hdf2 hk2 hT
    have hreg : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      (hcs2 r hr).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp ckp r (calleeSaved_mem hr))))
    have hrsi : reg st1.data .rsi = (eqV m s).2 :=
      (reg_of hm1 csi).trans ((load_eq (r := 1) rfl r1.1 (by decide)).trans (hM.bT s hsn).2)
    have hrdi : reg st1.data .rdi = (eqV m s).1 := by
      refine (reg_of hm1 cdi).trans ((load_eq (r := 1) rfl r1.1 (by decide)).trans ?_)
      rw [BitVec.add_zero]
      exact (hM.bT s hsn).1
    have hwk : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (wP m + BitVec.ofNat 64 (16 * j + o)) :=
      fun o ho => by
      rw [load_eq (r := 2) rfl r2.1 ho, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact keep_at hpre hM hpre.wM hpre.wN hpre.wW hpre.wG hpre.oWt.symm (by omega_only [hjl, ho])
    have hrdx : reg st1.data .rdx = (wV m j).1 := by
      refine (reg_of hm1 cdx).trans ((hwk 0 (by decide)).trans ?_)
      rw [Nat.add_zero]
      rfl
    have hrcx : reg st1.data .rcx = (wV m j).2 := by
      refine (reg_of hm1 ccx).trans ((hwk 8 (by decide)).trans ?_)
      show _ = word m.dmem (wP m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hg8 := keep_at hpre hM2 htb.map htb.nw htb.win htb.g htb.o (o := 8) (by decide)
    have hg0 := keep_at hpre hM2 htb.map htb.nw htb.win htb.g htb.o (o := 0) (by decide)
    rw [hd2, BitVec.add_zero] at hg0
    rw [hd2] at hg8
    have hg : word128 st1.data.dmem FieldMul.tableAddr = BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0 := by
      unfold word128
      rw [hg8, hg0, htb.w1, htb.w0]
    have hprod : FieldMul.prod st1.data = mulF128 (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)
        (pair (eqV m s).2 (eqV m s).1) (pair (wV m j).2 (wV m j).1) := by
      unfold FieldMul.prod FieldMul.a FieldMul.b
      rw [hg, hrsi, hrdi, hrcx, hrdx]
    refine ⟨hpc2, ⟨hsp2.trans (by rw [hsp1]), hM2, out_keep hpre hM h.out (lo := 0) (hi := 8) (by decide) hf2
      (fun q h => .inl h), h.lw.keep hf2 (fun w hw i hi hx => ?_), (hreg .rbx rfl).trans h.rbx,
      (hreg .rbp rfl).trans h.rbp, (hreg .r13 rfl).trans h.r13, (hreg .r15 rfl).trans h.r15,
      (hreg .r12 rfl).trans h.r12, (hreg .r14 rfl).trans h.r14, hlt, hjl⟩, hax.trans (by rw [hprod]; rfl),
      hdx2.trans (by rw [hprod]; rfl)⟩
    have h16 := List.all_eq_true.mp (lwl_ge m blk s) w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h16
    have := fr_off hs (by decide) h16.2 hi hx
    omega_only [this, h16]

end

end

end X86.Pilot.OSW
