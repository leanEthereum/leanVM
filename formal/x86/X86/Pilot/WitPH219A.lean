module

public import X86.Pilot.WitPH219Kit

/-!
# `Witness::prove`'s head: the word weights' block (walk `w219c`, `malloc`, cut 219 to 236)

Walk `w219c` (`slot_weights`' pointer in R15 and length in R12, `(len - 1) / 64 + 1` entries in R13, `malloc` of 16
bytes each; the stop at 259 needs an empty `slot_weights`, refuted), then `malloc` by libc's contract (`mlCall`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

/-- The entries' count `(64 c - 1) / 64 + 1`. -/
theorem cnt219 {s : Nat} (hs : s ≤ 10) :
    BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (64 * 2 ^ s))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (2 ^ s) := by
  have : ∀ s < 11, BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
      (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (2 ^ s) := by decide +kernel
  exact this s (by omega)

/-- The block's size, 16 bytes per entry. -/
theorem size219 {s : Nat} (hs : s ≤ 10) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
      (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 4) = BitVec.ofNat 64 (2 ^ s * 16) := by
  have : ∀ s < 11, BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
      (BitVec.ofNat 64 (64 * 2 ^ s)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 4) = BitVec.ofNat 64 (2 ^ s * 16) := by decide +kernel
  exact this s (by omega)

theorem cn_le {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHost] [AllocModel] (hpre : Pre C R K m) :
    (shapeOf m).slotLog ≤ 10 ∧ cn m ≤ 1024 := by
  have hsl := (shArith hpre.sh).2.2.2.2.1
  exact ⟨hsl, Nat.pow_le_pow_right (by decide) hsl⟩

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **`slot_weights`' length word**: `64 c`. -/
theorem swLen {m : MachineData} {d : DataMem} {seg rl : List V} (hsw : OwnV m d (ab m 8224) (swOf m seg rl))
    (hc : cn m ≤ 1024) : word d (G m + BitVec.ofNat 64 8272) = BitVec.ofNat 64 (64 * cn m) := by
  obtain ⟨-, hE, -⟩ := hsw
  have hl : lenAt d (ab m 8224) = 64 * cn m := by
    have := congrArg List.length hE
    simp only [vecE, esAt, List.length_map, List.length_range, swOf_length] at this
    exact this
  unfold lenAt ab at hl
  rw [aG, BitVec.add_assoc, ← BitVec.ofNat_add] at hl
  apply BitVec.eq_of_toNat_eq
  rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Cut 236 from `malloc`'s return.** -/
theorem m236_of {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : H219 C R K k m seg rl st) (h : CS m 8 st st1)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 stack st1.data))
    (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hr0 : reg st2.data .rax ≠ 0) (hF : Fresh st1.data.dmem st2.data.dmem (reg st2.data .rax) (cn m * 16))
    (hAd : Adds st1.data.dmem st2.data.dmem (reg st2.data .rax) (cn m * 16))
    (hpc2 : st2.pc = Host.addrOf (k + 236))
    (hr1 : ∀ r ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r)
    (r12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (64 * cn m))
    (r13 : st1.data.regs.get64 .r13 = BitVec.ofNat 64 (cn m))
    (r14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 576460752303423488)
    (r15 : st1.data.regs.get64 .r15 = word st.data.dmem (G m + BitVec.ofNat 64 8264)) :
    M236 C R K k m seg rl (reg st2.data .rax) st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have bd := a.hk.bd
  have hx : CXOk K 32 0 stack := ⟨by decide, by decide, by omega⟩
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hcOwn hK hpre bd h hx hf hk hlv (by omega) h2 (.inr (by omega)) hO
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have sw' : OwnV m st.data.dmem (at' (B m) 8224) _ := a.sw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp' sw'
  rw [e1464] at cw'
  have hnone : ∀ i < cn m * 16, st1.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = none := hF.2.1
  have hps2 := hcPsSame hK hpre bd a.hk.sep h hx hf
  refine ⟨hpc2, ⟨hkCall hK hpre a.hk h (by decide) hx (.inr ⟨rfl, rfl⟩) hsp2 hf hk hlv hcf2
    ((hcs2 .rbp rfl).trans (hr1 .rbp (by simp))), hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr,
    ⟨(kf 544 (by decide) (by decide)).trans a.kp.o544, (kf 536 (by decide) (by decide)).trans a.kp.t536, ?_, ?_,
      ?_⟩, ?_, ⟨hr0, hAd.1, hF.2.2.1, hF.1, hF.2.2.2, fun i hi => bd_gone bd (none_of_kept h.k1 (hnone i hi))⟩, ?_,
    (hcs2 .rbx rfl).trans ((hr1 .rbx (by simp)).trans a.rbx), (hcs2 .r13 rfl).trans r13,
    (hcs2 .r14 rfl).trans r14, ?_⟩, rfl, (hcs2 .r12 rfl).trans r12⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) cp'
  · show OwnV m st2.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx' => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hf (by omega) (by omega) (.inr (by omega))
  · show OwnV m st2.data.dmem (at' (B m) 8224) _
    rw [aG]; exact own _ _ (by decide) (by decide) sw'
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 8224 (by decide) (by decide)) (kf 8232 (by decide) (by decide)),
      vb_fw (kf 1440 (by decide) (by decide)) (kf 1448 (by decide) (by decide)),
      vb_fw (kf 1464 (by decide) (by decide)) (kf 1472 (by decide) (by decide))]
    have hm' : ∀ r ∈ [vb st.data.dmem (ab m 8224), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)] ++
        old m st.data.dmem, r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr
      simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact vecAt_map a.sw.1
      · exact vecAt_map cp.1
      · have e : vb st.data.dmem (ab m 1464) = (ptrAt st.data.dmem (G m + BitVec.ofNat 64 1496),
            capAt st.data.dmem (G m + BitVec.ofNat 64 1496) * 16) := by
          unfold vb ab; rw [aG]
        rw [e]
        exact vecAt_map cw'.1
      · exact vecAt_map a.hk.seg.1
      · exact vecAt_map a.hk.rl.1
    exact ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob hm' hnone hps2
  · show st2.data.regs.get64 .r15 = _
    rw [hcs2 .r15 rfl, r15, kf 8232 (by decide) (by decide)]
    unfold fw; rw [aG]

/-- **The word weights' block** (219 to 236). -/
theorem s219m {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st : MachineState} (a : H219 C R K k m seg rl st) :
    Eventually stepX (fun st' => ∃ p, M236 C R K k m seg rl p st') st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨hsl, hc⟩ := cn_le hpre
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 236)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S219c st.data := by match_with using [S219c] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hlen : E.load 0 8272 8 = BitVec.ofNat 64 (64 * 2 ^ (shapeOf m).slotLog) :=
    (hld 8272 (by decide)).trans (swLen a.sw hc)
  walk_keep hp w219c hwf a.pc hm as st1 hm1 hc1 hpc1
  · ok_split w219c_ok with kp di sp r12 r13 r14 r15 l24 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
        (by decide)
    have h : CS m 8 st st1 :=
      ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
    have hdi : reg st1.data .rdi = BitVec.ofNat 64 (cn m * 16) := by
      refine (reg_of hm1 di).trans ?_
      show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
        (E.load 0 8272 8) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4) = _
      rw [hlen, size219 hsl]; rfl
    have hdn : (reg st1.data .rdi).toNat = cn m * 16 := by
      rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine mlCall hK hml hpre bd h (by rw [hdn]; have := cn_pos m; omega) hpc1
      fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hr0 hF _ hAd => .done _ ⟨reg st2.data .rax, ?_⟩
    rw [hdn] at hF hAd
    refine m236_of hK hpre a h hsp2 hf hk hlv hcf2 hcs2 hr0 hF hAd hpc2
      (fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> simp)) ((reg_of hm1 r12).trans hlen) ?_ (reg_of hm1 r14)
      ((reg_of hm1 r15).trans (hld 8264 (by decide)))
    refine (reg_of hm1 r13).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64
      (E.load 0 8272 8) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 1) = _
    rw [hlen, cnt219 hsl]; rfl
  · exfalso
    have hl1 : ∀ s < 11, (BitVec.ofNat 64 (64 * 2 ^ s)).ult 1#64 = false := by decide +kernel
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hlen] at hc1
    rw [hl1 _ (by omega)] at hc1
    exact absurd hc1 (by decide)

end

end

end X86.Pilot.WitPHead
